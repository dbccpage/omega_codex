import Gln.GaussianModel.AllRanks.MirrorAutomorphism.SplitPrimeResidues
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.PrimeDivisor
import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.Count
import Gln.GaussianModel.AllRanks.ShtukaField.ScaleShiftLattice

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset Function Far 𝔸 Matrix
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Motives (Qbar)
open NumberField Lifting
noncomputable section

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} (t : FarTest L n) (g : GL (Fin n) 𝔸) (α : Fin n → Qbar) {β : Fin n → ℤ} {p : Nat.Primes} {s ε δ η H : ℝ}
  {u : Pos → L.Map Unit Unit}

def turned (u : Pos → L.Map Unit Unit) (s : ℝ) : FarModel L n := fun w l => (u w).image ((FarPoint.model W ⟨g, α⟩).scale s.log w l)

theorem turned_eq (z : 0 < s) (m : ℕ) (w l) : turned W g α u ((p : ℕ) ^ m * s) w l =
    (u w).image (FarPoint.frame ⟨g, α⟩ ((levels W).frame ((p : ℕ) ^ m * (w * (s * density g)))).toActs w l) := by
  have := p.2.pos
  rw [turned, FarPoint.model_scale, Real.exp_log (by positivity), mul_assoc, mul_left_comm s]

theorem value_turned (b : ∀ w, Bijective (u w)) (s) : t.value (constants L).incl (turned W g α u s) = FarPoint.count W ⟨g, α⟩ t :=
  (SameCounts.of_alike _ (fun w => (Alike.image (b w) _).symm) t).trans (FarPoint.sameCounts_scale W _ _ t)

def AreLow (p : Nat.Primes) : Prop := ∀ s, ∀ x ∈ vectors g (t.label s).1, IsLow p x

structure Keeps (p : Nat.Primes) (s ε : ℝ) : Prop where
  pos : 0 < s
  low : AreLow t g p
  loss : ∃ u : Pos → L.Map Unit Unit, (∀ w, Bijective (u w)) ∧
    ∀ᶠ θ : ℝ in atTop, ∀ m : ℕ, t.redLoss (constants L).incl (turned W g α u ((p : ℕ) ^ m * s)) (θ • W.splitting.div p) ≤ ε

variable {W t g α}

theorem lim_image (𝕜 : Residue W p) {u : L.Map Unit Unit} (b : Bijective u) (X : ℕ → L.Sub Unit) :
    (𝕜.lim fun m => u.image (X m)) = (𝕜.emb.onMap u).image (𝕜.lim X) := by
  have k := (Auto.graphIso (.ofMap u b))
  rw [Auto.val_ofMap] at k
  have := 𝕜.point.relLoss_le (udiag _ L u.graph) (ulim _ X)
  simp only [Spec.mapLoss, Spec.relLoss, 𝕜.point_udiag, ← Hom.map_map, ← Hom.map_comap, k.source, k.kernel, Emb.rk_eq] at this
  simp only [Residue.lim, Lin.Map.image, ultralimit_relImage, ulim_const_eq_ultrapowerDiagonal, ← Hom.map_graph]
  simpa [Spec.loss] using this

theorem AreLow.value_lim (low : AreLow t g p) (𝕜 : Residue W p) (z : 0 < s) (b : ∀ w, Bijective (u w)) (has : ∀ i, 𝕜.Has (α i) (β i)) :
    t.value 𝕜.neutral (fun w l => 𝕜.lim fun m => turned W g α u ((p : ℕ) ^ m * s) w l) = t.value 𝕜.neutral (𝕜.farModel g β s) := by
  rw [← sub_eq_zero, ← abs_nonpos_iff, ← zero_mul t.weight]
  refine t.abs_value_sub_le _ fun f => ?_
  have pos := mul_pos (t.kind f).2 (mul_pos z (density_pos g))
  simp only [turned_eq W g α z, lim_image 𝕜 (b _)]
  exact ((Alike.image (Auto.bijective (Auto.hom 𝕜.emb.toHom (.ofMap _ (b _)))) _).trans (𝕜.alike_lim _ (levels W) pos (𝕜.frames.scale_width pos) _ _ _
    fun i x m => ⟨𝕜.norm_natCast_le _, has_site (x := ⟨g, α⟩) has (low i x m)⟩).symm).akin

theorem AreLow.count_le (low : AreLow t g p) (𝕜 : Residue W p) (z : 0 < s) (has : ∀ i, 𝕜.Has (α i) (β i)) :
    FarPoint.count W ⟨g, α⟩ t ≤ t.value 𝕜.neutral (𝕜.farModel g β s) :=
  have b (_ : Pos) : Bijective (1 : L.Map Unit Unit) := bijective_id
  (𝕜.le_value t _ fun _ => (value_turned W t g α b _).ge).trans_eq (low.value_lim 𝕜 z b has)

variable [HasField n] {α : Fin n → 𝓞 (Fld n)}

theorem exists_keeps {S : Finset Nat.Primes} (z : 0 < s) (d0 : 0 < δ) (b : ∀ w, Bijective (u w)) (low : ∀ p ∈ S, AreLow t g p) (split : ∀ p ∈ S, SplitsIn (Fld n) p)
    (unit : ∀ p ∈ S, ∀ w, ∀ θ > (0 : ℝ), ∀ X Y, distAt (θ • W.splitting.div p) ((u w).image X) ((u w).image Y) ≤ distAt (θ • W.splitting.div p) X Y)
    (bdl : ∀ i, Bdl (t.kernels (turned W g (intDir α) u s) i)) (thin : ∑ i, 2 * (δ / (t.kind (t.frame i) * (s * density g))) * #(vectors g (t.label i).1) ≤ ε)
    (deep : ∑ i, ht (t.kernels (turned W g (intDir α) u s) i) < ε * δ * ∑ p ∈ S, Real.log p) : ∃ p ∈ S, Keeps W t g (intDir α) p s (2 * ε) := by
  have pos (p : Nat.Primes) := mul_pos d0 (Integers.log_prime_pos p)
  have c : Neutral ((constants L).incl t.coeff) := (constants L).incl_mem _
  have sum := t.sum_redLoss_le (constants L).incl _ (primeDivisorsOfAllFields W) (S := S) (fun p _ => pos p) c.1 bdl
  rw [c.2, add_zero] at sum
  obtain ⟨p, mem, lt⟩ := exists_lt_of_sum_lt ((sum.trans_lt deep).trans_eq (mul_sum ..))
  have lt := lt_of_mul_lt_mul_left (lt.trans_eq (show _ = _ * ε by ring)) (pos p).le
  refine ⟨p, mem, z, low p mem, u, b, (eventually_ge_atTop (δ * Real.log p)).mono fun θ le m => ?_⟩
  have o {θ : ℝ} (z : 0 < θ) : PosDiv (θ • W.splitting.div p) := Reduction.posDiv_prime (primeDivisorsOfAllFields W) p z
  obtain ⟨k, e, e'⟩ := ((t.eventually_redLoss (constants L).incl (turned W g (intDir α) u ((p : ℕ) ^ m * s)) (o (pos p))).and
    (t.eventually_redLoss (constants L).incl (turned W g (intDir α) u ((p : ℕ) ^ m * s)) (o ((pos p).trans_le le)))).exists
  refine (e'.ge.trans ((loss_red_anti (by simpa using o one_pos) (pos p) le _ _).trans e.le)).trans ?_
  have := t.value_add_redLoss_le (constants L).incl (turned W g (intDir α) u s) (turned W g (intDir α) u ((p : ℕ) ^ m * s)) (o (pos p))
  rw [value_turned W t g (intDir α) b, value_turned W t g (intDir α) b, add_assoc, add_le_add_iff_left] at this
  refine this.trans ((add_le_add lt.le ((sum_le_sum fun i _ => ?_).trans thin)).trans (two_mul ε).ge)
  have l := mul_pos (t.kind (t.frame i)).2 (mul_pos z (density_pos g))
  have e := turned_eq W g (intDir α) (p := p) (u := u) z 0 (t.kind (t.frame i)) (t.label i)
  rw [pow_zero, one_mul, one_mul] at e
  rw [Layout.kernels, e, Layout.kernels, turned_eq W g (intDir α) z]
  refine (unit p mem _ _ (pos p) _ _).trans ((levels W).lucas l m (o (pos p)) (div_pos d0 l).le (by rw [div_mul_cancel₀ _ l.ne']) fun x h => ?_)
  obtain ⟨N, ne, k⟩ := low p mem i x h
  choose a e using ratToFinite_mem_lattice.1 k
  have := fact_infty (W := W) (p := p) (o (pos p)).1 le_rfl
  convert (Fermat.of_den (o (pos p)).1 le_rfl (y := .divInt 1 N) fun d => ne ((ZMod.natCast_eq_zero_iff ..).2 (d.trans (Int.natCast_dvd_natCast.1 (Rat.den_dvd ..))))).mul
    ((split p mem).fermat (embeddingInAlgebraicClosure₂ n) (o (pos p)).1 le_rfl ((a ·) ⬝ᵥ α)) using 1
  simp [FarPoint.site, ← e, dotProduct, mul_sum, mul_assoc, Rat.divInt_eq_div, -Rat.divInt_ofNat]

variable (W t g α) in
theorem eventually_keeps (z : 0 < s) (pos : 0 < ε) : ∀ᶠ p in largeSplit n, Keeps W t g (intDir α) p s ε := by
  obtain ⟨δ, d0, thin⟩ : ∃ δ > 0, ∑ i, 2 * (δ / ((t.kind (t.frame i)).1 * (s * density g))) * #(vectors g (t.label i).1) < ε / 2 :=
    Eventually.exists_gt (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))
  refine eventually_inf_principal.2 ?_
  filter_upwards [eventually_all.2 fun i => (vectors g (t.label i).1).eventually_all.2 fun x _ => eventually_isLow x,
    (Integers.tendsto_log_prime.const_mul_atTop (mul_pos (half_pos pos) d0)).eventually_gt_atTop (∑ i, ht (t.kernels (turned W g (intDir α) 1 s) i))] with p low deep split
  simpa [mul_div_cancel₀] using exists_keeps (W := W) (α := α) (u := 1) (S := {p}) z d0 (fun _ => bijective_id) (fun _ m => mem_singleton.1 m ▸ low)
    (fun _ m => mem_singleton.1 m ▸ split) (by simp)
    (fun i => by simp only [Layout.kernels, turned, Pi.one_apply, Lin.Map.image_one]; exact Frame.bdl_monomialModel _) thin.le (by simpa)

theorem exists_residue [HasCopies L] {J : Type} [Fintype J] {g : J → GL (Fin n) 𝔸} {α : J → Fin n → 𝓞 (Fld n)} {s ε : J → ℝ} (split : SplitsIn (Fld n) p)
    (k : ∀ j, Keeps W t (g j) (intDir (α j)) p (s j) (ε j)) (l : ∑ j, ε j < η) :
    ∃ 𝕜 : Residue W p, ∀ j, t.value 𝕜.neutral (𝕜.farModel (g j) (resDir 𝕜 (intDir (α j))) (s j)) ≤ FarPoint.count W ⟨g j, intDir (α j)⟩ t + η := by
  choose u b h using fun j => (k j).loss
  obtain ⟨θ, z, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 h)).exists
  let T j (m : ℕ) := turned W (g j) (intDir (α j)) (u j) ((p : ℕ) ^ m * s j)
  have (j : J) : ∃ f, (∀ m, rk (red (θ • W.splitting.div p) (t.input (T j m) f) ⊓ red _ ((constants L).incl t.coeff)) ≤ FarPoint.count W ⟨g j, intDir (α j)⟩ t + ε j) ∧
      ∀ 𝕜 : Residue W p, rk (𝕜.lim (fun m => t.input (T j m) f) ⊓ 𝕜.lim fun _ => (constants L).incl t.coeff) =
        t.value 𝕜.neutral (𝕜.farModel (g j) (resDir 𝕜 (intDir (α j))) (s j)) := by
    obtain ⟨S, c, o, on'⟩ := Site.exists_large ((eventually_on ((constants L).incl t.coeff)).and
      (eventually_countable_forall.2 fun x : ℕ × t.Slots => eventually_on (t.kernels (T j x.1) x.2)))
    obtain ⟨f, new, e⟩ := ((eventually_isFresh (c.union c)).and (eventually_countable_forall.2 fun m => (t.eventually_value (constants L).incl (T j m)).and
      (t.eventually_redLoss (constants L).incl (T j m) (Reduction.posDiv_prime (primeDivisorsOfAllFields W) p z)))).exists
    refine ⟨f, fun m => ?_, fun 𝕜 => ?_⟩
    · rw [← sub_le_iff_le_add', ← (e m).1.trans (value_turned W t _ _ (b j) _)]; exact (e m).2.trans_le (h j m)
    rw [← (k j).low.value_lim 𝕜 (k j).pos (b j) (has_resDir 𝕜 split _), RankTest.value, ← solCount_perm _ _ _ f]
    refine .trans ?_ ((new.placed _ fun s => 𝕜.point.on (on_ultralimit (.of_forall fun m => on' (m, s)))).solCount_eq (𝕜.emb.on o)).symm
    simp [Residue.lim, Layout.input, spread, directSumSub₂, 𝕜.point_udiag]
  choose f old new using this
  obtain ⟨𝕜, lt⟩ := Residue.exists_rk_inf_lt (W := W) (p := p) (a := fun _ => 1) (X := fun j m => t.input (T j m) (f j))
    (Y := fun _ _ => (constants L).incl t.coeff) (fun _ => zero_le_one) z (sum_add_distrib.trans_lt ((add_lt_add_iff_left _).2 l))
    (.of_forall fun m => sum_le_sum fun j _ => (one_mul _).trans_le (old j m))
  simp only [one_mul, new] at lt
  rw [← sub_lt_iff_lt_add', ← sum_sub_distrib] at lt
  exact ⟨𝕜, fun j => sub_le_iff_le_add'.1 ((single_le_sum (fun j _ => sub_nonneg.2 ((k j).low.count_le 𝕜 (k j).pos (has_resDir 𝕜 split _))) (mem_univ j)).trans lt.le)⟩

end
end Grand.Mirror
