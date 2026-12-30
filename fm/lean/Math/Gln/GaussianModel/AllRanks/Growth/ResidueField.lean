import Gln.GaussianModel.AllRanks.Growth.LangPencil
import Gln.GaussianModel.AllRanks.Growth.RegularReduction
import Gln.GaussianModel.AllRanks.Growth.FirstFamily

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois RankTwoForms.Planes Filter Topology 𝔸 Matrix Finset Real Function NumberField
open Maass hiding Frame
open Far hiding res
open Mirror (res)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n N : ℕ} [HasField n] {p : Nat.Primes} (𝕜 : Residue W p) {s : Finset (Pos × Cond n)} {G G' g g' : GL (Fin n) 𝔸}
  {α : Fin n → ℤ} {x : Fin n → ZMod p} {r t : ℝ}

def Selects (σ : 𝓞 (Fld n) →+* ZMod p) : Prop := ∀ c : 𝓞 (Fld n), ‖𝕜.num (embeddingInAlgebraicClosure₂ n c)‖ ≤ 1 ∧ (σ c = 0 → ‖𝕜.num (embeddingInAlgebraicClosure₂ n c)‖ < 1)

variable {σ : 𝓞 (Fld n) →+* ZMod p} {β : Fin n → 𝓞 (Fld n)}

theorem has_site (sel : Selects 𝕜 σ) (lift : ∀ i, σ (β i) = α i) (unit : (N : ZMod p) ≠ 0) (g) (z : Fin n → ℤ) :
    letI c := FarPoint.site ⟨g, intDir β⟩ (frac N z); ‖𝕜.num c‖ ≤ 1 ∧ 𝕜.Has c (res p α (frac N z)) := by
  have ne : N ≠ 0 := fun z => unit (by simp [z])
  have small (a : ℤ) : ‖𝕜.num a‖ < 1 ↔ (a : ZMod p) = 0 := by rw [𝕜.norm_intCast, Padic.norm_intCast_lt_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have le (a : ℤ) : ‖𝕜.num a‖ ≤ 1 := 𝕜.norm_intCast a ▸ Padic.norm_int_le_one a
  have norm (c : Qbar) : ‖𝕜.num c‖ = ‖𝕜.num ((N : ℤ) * c)‖ := by rw [map_mul, norm_mul, (le N).antisymm (not_lt.1 (mt (small N).1 (mod_cast unit))), one_mul]
  have e : (N : ℤ) * FarPoint.site ⟨g, intDir β⟩ (frac N z) = embeddingInAlgebraicClosure₂ n (β ⬝ᵥ (z ·) : 𝓞 (Fld n)) := by simp [FarPoint.site, frac, dotProduct, mul_sum]; congr! 1; field_simp
  refine ⟨by rw [norm, e]; exact (sel _).1, ?_⟩
  rw [Residue.Has, norm, mul_sub, e, ← neg_sub, map_neg, norm_neg]
  convert (sel (β ⬝ᵥ (z ·) - N * (res p α (frac N z)).val)).2 ?_ using 3
  · simp only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul, map_natCast, Int.cast_natCast]
  rw [map_sub, map_mul, map_natCast, map_natCast, ZMod.natCast_zmod_val, (Mirror.hasResidue_of_eq α (t := frac N z) (z := z) (by ext; simp [frac, ne]) unit).2]
  simp [dotProduct, lift]

theorem close_farModel (sel : Selects 𝕜 σ) (lift : ∀ i, σ (β i) = α i) (level : ∀ y ∈ s, HasLevel N y.2.1) (unit : (N : ZMod p) ≠ 0) (int : finiteGL g ∈ integralGL _) (ξ) {u : Pos → L.Map Unit Unit}
    (bij : ∀ w, Bijective (u w)) :
    Close s 0 (reduce 𝕜 fun m w l => (u w).image ((FarPoint.model W ⟨g, intDir β⟩).scale (ξ + m * log (p : ℕ)) w l)) (𝕜.farModel g (α : Fin n → ℤ) (exp ξ)) := fun w => by
  obtain ⟨Λ, -, lim⟩ := 𝕜.exists_levels_of (levels W)
  have ⟨_, _⟩ := And.intro w.2 (density_pos g)
  have scale := Λ.scale_width (l := exp ξ * (w * density g)) (by positivity)
  have pos := scale.trans_gt (by positivity : 0 < exp ξ * (w * density g))
  obtain ⟨v, bij', turn⟩ := (Λ.frame _).exists_turn (𝕜.frames.frame (w * (exp ξ * density g))) (by rw [scale, 𝕜.frames.scale_width (by positivity), mul_left_comm]) pos
  let K (l : {l // (w, l) ∈ s}) := (Λ.frame (exp ξ * (w * density g))).model (l.1.2 / w) (vectors g l.1.1) (fun t => (res p α t).val)
    fun t => l.1.1 (address g t) / (w * density g)
  have alike := (Alike.image (𝕜.emb.onMap_bijective (bij w)) K).trans (Alike.image bij' K).symm
  have e (l : {l // (w, l) ∈ s}) : (𝕜.emb.onMap (u w)).image (K l) = 𝕜.lim fun m => (u w).image ((FarPoint.model W ⟨g, intDir β⟩).scale (ξ + m * log (p : ℕ)) w l) := by
    have has (t) (m : t ∈ vectors g l.1.1) : letI c := FarPoint.site ⟨g, intDir β⟩ t; ‖𝕜.num c‖ ≤ 1 ∧ 𝕜.Has c (res p α t) := by
      obtain ⟨z, rfl⟩ := ratToFinite_mem_lattice_inv_iff_exists.1 ((integralGL_mem_iff int).1 (finite_address_eq g t ▸ (level _ l.2).finite_mem (mem_vectors.1 m)))
      exact has_site 𝕜 sel lift unit g z
    rw [Residue.lim, ultralimit_image, 𝕜.point.map_image (f' := 𝕜.emb.onMap (u w)) (by simpa using 𝕜.point_udiag (u w).graph) _ (𝕜.emb.onMap_bijective (bij w)).1]
    simp only [K]
    rw [Ordinary.Frame.model_eq_residueOrderPolys (a := res p α) _ pos fun _ _ => by simp [Residue.Has], ← Ordinary.Frame.model_eq_residueOrderPolys _ pos fun t m => (has t m).2,
      lim _ (by positivity) _ _ _ _ fun t m => (has t m).1, Residue.lim]
    congr! 4 with m
    rw [FarPoint.model_scale, exp_add, exp_nat_mul, exp_log (mod_cast p.2.pos), mul_comm (exp ξ) (_ ^ m), mul_assoc]; rfl
  simp only [e] at alike
  simp only [K, turn _ _ _ _ fun _ _ => Powers.nat _] at alike
  exact ⟨alike.le, alike.ge⟩

omit [HasField n]

theorem Crosses.close_family (c : Crosses N G g α x) (level : ∀ y ∈ s, HasLevel N y.2.1) (unit : (N : ZMod p) ≠ 0) (pos : 0 < t) :
    Close s 0 (𝕜.farModel g α t) (family 𝕜 N G (density g) t x) := .of_dist fun y m => by rw [c.family_eq unit (level y m) pos, dist_self]

theorem close_family_smul (r0 : 0 < r) (t0 : 0 < t) {c : ZMod p} (ne : c ≠ 0) : Close s 0 (family 𝕜 N G r t x) (family 𝕜 N G r t (c • x)) := .of_alike fun w => by
  have w0 := w.2
  have norm : ‖𝕜.num (c.val : ℤ)‖ = 1 := by
    rw [𝕜.norm_intCast]; exact (Padic.norm_int_le_one _).antisymm (not_lt.1 (by rw [Padic.norm_intCast_lt_one_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa))
  have nz : ((c.val : ℤ) : Qbar) ≠ 0 := fun z => by rw [z] at norm; simp at norm
  have inv : Powers (Residue.Moderate τ 𝕜.num) ((c.val : ℤ) : Qbar)⁻¹ := Residue.powers_of_norm (by rw [map_inv₀, norm_inv, norm, inv_one])
  let F := 𝕜.frames.frame (w * (t * r))
  have e (v) (o : ZMod p → ℝ) : F.residueOrderPolys v (fun j => o (j * c)) = (F.affine Unit (c.val : ℤ) (0 : ℤ)).image (F.residueOrderPolys v o) := by
    rw [Ordinary.Frame.residueOrderPolys, ← F.image_affine_model (fun _ _ => .nat _) nz (.int _) inv (.int 0), F.model_eq_residueOrderPolys (a := (· * c)) (by rw [𝕜.frames.scale_width] <;> positivity)
      fun j _ => by convert 𝕜.has_int (c.val * j.val) using 1; exacts [by push_cast; ring, by simp [mul_comm]]]
    simp only [← eq_div_iff ne, sum_filter, Fintype.sum_ite_eq', Ordinary.Frame.residueOrderPolys, Acts.model_max, div_mul_cancel₀ _ ne]
  have := (Alike.image (F.bijective_affine (κ := Unit) nz (.int _) inv (.int 0)) (family 𝕜 N G r t x w)).symm
  unfold family at this ⊢
  simpa only [← e, smul_smul, F] using this

theorem close_near {η η' K K' : ℝ} (t0 : 0 < t) (r0 : 0 < r) (lo : r ≤ density g) (lo' : r ≤ density g') (near : |density g - density g'| ≤ η * r) (z : 0 ≤ η')
    (h : ∀ y ∈ s, (y.1 : ℝ)⁻¹ ≤ K ∧ (∀ u, |y.2.1 u| ≤ K) ∧ #(vectors g y.2.1) + #(vectors g' y.2.1) ≤ K' * r ∧ ∀ t, |y.2.1 (address g t) - y.2.1 (address g' t)| ≤ η') :
    Close s (2 * η + K' * K * (η' + K * η)) (𝕜.farModel g α t) (𝕜.farModel g' α t) := by
  have ⟨d, d', e0⟩ := And.intro (density_pos g) (And.intro (density_pos g') (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans near) r0))
  refine Close.trans (T' := fun (w : Pos) (l : Cond n) => (𝕜.frames.frame (w * (t * density g'))).model (l.2 / w) (vectors g l.1) (fun t => (res p α t).val)
    fun t => l.1 (address g t) / (w * density g)) (.of_akin fun w => ?_) (.of_dist fun y m => ?_)
  · have w0 := w.2
    have log_le {a b : ℝ} (x : r ≤ a) (y : r ≤ b) (h : a - b ≤ η * r) : log a - log b ≤ η := by
      have ⟨_, _⟩ := And.intro (r0.trans_le x) (r0.trans_le y)
      grw [← log_div (by positivity) (by positivity), log_le_sub_one_of_pos (by positivity), div_sub_one (by positivity), div_le_iff₀ ‹_›, h, y]
    refine (Ordinary.Frame.akin_model _ _ (by rw [𝕜.frames.scale_width] <;> positivity) (by rw [𝕜.frames.scale_width] <;> positivity) _ _ fun _ _ _ => .nat _).mono ?_
    simp (disch := positivity) only [𝕜.frames.scale_width, log_mul, add_sub_add_left_eq_sub]
    gcongr; exact abs_sub_le_iff.2 ((abs_sub_le_iff.1 near).imp (log_le lo lo') (log_le lo' lo))
  obtain ⟨wide, le, card, diff⟩ := h y m
  have ⟨w0, K0⟩ := And.intro y.1.2 ((abs_nonneg _).trans (le 0))
  rw [𝕜.farModel_eq g' α t y.1 (subset_union_right (s₁ := vectors g y.2.1)), Acts.model_subset _ (subset_union_left (s₂ := vectors g' y.2.1)) (by simp +contextual)]
  grw [Acts.dist_model_le _ fun _ _ => .nat _, sum_le_sum (g := fun _ => K * (η' + K * η) / r) fun t _ => ?_]
  · grw [sum_const, nsmul_eq_mul, card_union_le, Nat.cast_add, card, sub_self, abs_zero, zero_add]; exact le_of_eq (by field_simp)
  rw [show ∀ a b : ℝ, a / (y.1 * density g) - b / (y.1 * density g') = (y.1 : ℝ)⁻¹ * (a - b - b * ((density g - density g') / density g')) / density g from
    fun _ _ => by field_simp; ring]
  grw [abs_div, abs_mul, abs_sub, abs_mul, abs_div, diff, le, near, abs_of_pos d, abs_of_pos d', abs_of_pos (inv_pos.2 w0), wide, ← lo, ← lo', mul_div_cancel_right₀ _ r0.ne']

theorem exists_round {J κ : Type} [Fintype J] [DecidableEq J] [Fintype κ] (f : J → κ → ℝ) {T : ℝ} (one : 1 ≤ T) (le : ∀ b i, |f b i| ≤ T) :
    ∃ rep : J → J, #(univ.image rep) ≤ (5 * T) ^ Fintype.card κ ∧ ∀ b i, |f (rep b) i - f b i| < 1 := by
  classical
  obtain _ | _ := isEmpty_or_nonempty J
  · exact ⟨id, by simp; positivity, by simp⟩
  let key b i := ⌊f b i⌋
  refine ⟨invFun key ∘ key, ?_, fun b i => Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (invFun_eq (f := key) ⟨b, rfl⟩) i)⟩
  grw [← image_image, card_image_le, card_le_card (t := Fintype.piFinset fun _ => Icc ⌊-T⌋ ⌊T⌋) (image_subset_iff.2 fun b _ =>
    Fintype.mem_piFinset.2 fun i => mem_Icc.2 ((abs_le.1 (le b i)).imp (Int.floor_mono ·) (Int.floor_mono ·)))]
  rw [Fintype.card_piFinset, prod_const, Nat.cast_pow, card_univ]; gcongr
  rw [← Int.cast_natCast, Int.card_Icc_of_le _ _ ((Int.floor_mono (by linarith : -T ≤ T)).trans (by simp))]
  push_cast; linarith [Int.floor_le T, Int.lt_floor_add_one (-T)]

theorem exists_classes {J : Type} [Fintype J] [DecidableEq J] {G : J → GL (Fin n) 𝔸} {d : J → ℝ} {Θ : J → Matrix (Fin n) (Fin n) ℤ} {R R' T : ℝ} (coarse : ∀ b, Coarse p R R' (G b)) (R0 : 0 < R) (r0 : 0 < r)
    (range : ∀ b, d b ∈ Set.Icc r (2 * r)) (ne : N ≠ 0) (big : N ≤ T) (small : ∀ b i j, |(Θ b i j : ℝ)| ≤ T) :
    ∃ rep : J → J, #(univ.image rep) ≤ (5 * T) ^ (n * n + (n * n + n * n) + 1) ∧ (∀ b, Θ (rep b) = Θ b) ∧ ∀ b, |d b - d (rep b)| ≤ T⁻¹ * r ∧
      (∀ i j, |(realGL (G (rep b))).1 i j - (realGL (G b)).1 i j| ≤ R / (p : ℕ) / T) ∧ ∀ i j, (finiteGL (G (rep b))).1 i j - (finiteGL (G b)).1 i j ∈ multiples N := by
  have ⟨_, _, one⟩ := And.intro (NeZero.mk ne) (And.intro p.2.pos (big.trans' (mod_cast Nat.pos_of_ne_zero ne : (1 : ℝ) ≤ N)))
  choose c level using fun b i => (existsUnique_cellPoint one_ne_zero (mem_lattice_one.2 ((mem_integralGL.1 (coarse b).integral).1 i)) N).exists
  obtain ⟨rep, card, near⟩ := exists_round (κ := Option (Fin n × Fin n ⊕ Fin n × Fin n ⊕ Fin n × Fin n)) (fun b o => o.elim ((d b - r) / (T⁻¹ * r))
    (Sum.elim (fun y => (realGL (G b)).1 y.1 y.2 / (R / (p : ℕ) / T)) (Sum.elim (fun y => (c b y.1 y.2).val) fun y => Θ b y.1 y.2))) one <| by
      rintro b (_ | y | y | y) <;> dsimp
      · rw [abs_div, abs_of_nonneg (sub_nonneg.2 (range b).1), abs_of_pos (by positivity)]; field_simp; linarith [(range b).2]
      · grw [abs_div, (coarse b).le, abs_of_pos (by positivity)]; exact le_of_eq (by field_simp)
      · grw [Nat.abs_cast, ZMod.val_le, big]
      · apply small
  refine ⟨rep, by simpa using card, fun b => Matrix.ext fun i j => ?_, fun b => ⟨?_, fun i j => ?_, fun i j => ?_⟩⟩
  · have : |(Θ (rep b) i j - Θ b i j : ℝ)| < 1 := near b (some (.inr (.inr (i, j))))
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (mod_cast this))
  · have := (near b none).le
    dsimp at this
    rwa [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < T⁻¹ * r), div_le_one (by positivity)] at this
  · have := (near b (some (.inl (i, j)))).le
    dsimp at this
    rwa [← sub_div, abs_div, abs_of_pos (by positivity : 0 < R / (p : ℕ) / T), div_le_one (by positivity)] at this
  · have : |(((c (rep b) i j).val - (c b i j).val : ℤ) : ℝ)| < 1 := by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; exact near b (some (.inr (.inl (i, j))))
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero, Nat.cast_inj] at this
    have h := sub_mem (mem_lattice.1 (level (rep b) i) j) (mem_lattice.1 (level b i) j)
    simpa only [Test.cellPoint, Pi.sub_apply, ratToFinite_apply, this, sub_sub_sub_cancel_right, one_mul] using h

end Grand.Growth
