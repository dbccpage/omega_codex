import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.Determinant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime]
theorem p2_p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
variable (p) in
def p2B (r : ℤ) : AddSubgroup ℂ_[p] where
  carrier := {x | ‖x‖ ≤ (p : ℝ) ^ (-r)}
  zero_mem' := by simpa using zpow_nonneg (Nat.cast_nonneg p) r
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  neg_mem' h := (norm_neg _).trans_le h
theorem p2_mono {r s : ℤ} {x : ℂ_[p]} (h : x ∈ p2B p r) (l : s ≤ r) : x ∈ p2B p s := le_trans h (zpow_le_zpow_right₀ p2_p1.le (neg_le_neg l))
theorem p2_mul {r s t : ℤ} {x y : ℂ_[p]} (h : x ∈ p2B p r) (k : y ∈ p2B p s) (l : t ≤ r + s) : x * y ∈ p2B p t := p2_mono (show ‖x * y‖ ≤ _ by
  rw [norm_mul, neg_add, zpow_add₀ (zero_lt_one.trans p2_p1).ne']; exact mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h)) l
theorem norm_natCast_prime_padicComplex : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), padicComplex_norm_algebraMap, Padic.norm_p]
theorem prime_pow_mem_and_inv_mem (j : ℕ) : (p : ℂ_[p]) ^ j ∈ p2B p j ∧ ((p : ℂ_[p]) ^ j)⁻¹ ∈ p2B p (-j) :=
  ⟨show ‖_‖ ≤ _ by simp [norm_natCast_prime_padicComplex], show ‖_‖ ≤ _ by simp [norm_natCast_prime_padicComplex]⟩
theorem p2_one {x : ℂ_[p]} (h : ‖x‖ ≤ 1) : x ∈ p2B p 0 := show ‖x‖ ≤ _ by simpa using h
theorem norm_padicInt_cast_padicComplex (a : ℤ_[p]) : ‖zC p a‖ = ‖a‖ := padicComplex_norm_algebraMap (a : ℚ_[p])
theorem p2_z (a : ℤ_[p]) : zC p a ∈ p2B p 0 := p2_one ((norm_padicInt_cast_padicComplex a).trans_le a.norm_le_one)
theorem p2_dvd {a : ℤ_[p]} {n : ℕ} (h : zC p a ∈ p2B p n) : (p : ℤ_[p]) ^ n ∣ a := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow a n).1 ((norm_padicInt_cast_padicComplex a).symm.trans_le h))
theorem p2_in {x : ℂ_[p]} {n c : ℕ} (h : ‖x‖ * p ^ n ≤ p ^ c) : x ∈ p2B p (n - c) := show ‖x‖ ≤ _ by
  rwa [neg_sub, zpow_sub₀ (zero_lt_one.trans p2_p1).ne', zpow_natCast, zpow_natCast, le_div_iff₀ (pow_pos (zero_lt_one.trans p2_p1) n)]
theorem p2_div {x z : ℂ_[p]} {j : ℕ} {c : ℤ} (h : x - p ^ j * z ∈ p2B p (2 * j - c)) : ((p : ℂ_[p]) ^ j)⁻¹ * x - z ∈ p2B p (j - c) := by
  have := p2_mul (prime_pow_mem_and_inv_mem j).2 h (t := j - c) (by omega)
  rwa [mul_sub, inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))] at this
theorem p2_tend {f : ℕ → ℂ_[p]} {z : ℂ_[p]} {c : ℤ} (h : ∀ᶠ j : ℕ in atTop, f j - z ∈ p2B p (j - c)) : Tendsto f atTop (𝓝 z) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) h ?_)
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (Nat.cast_nonneg p)) (inv_lt_one_of_one_lt₀ (p2_p1 (p := p)))).const_mul ((p : ℝ) ^ c)
  rw [mul_zero] at this
  exact this.congr fun j => by rw [neg_sub, zpow_sub₀ (zero_lt_one.trans p2_p1).ne', zpow_natCast, inv_pow, div_eq_mul_inv]
section
variable {Q E I : Type} [Group Q] [Group E] [Fintype I] {O : Subgroup Q} (k : E →* MulAut Q) (km : ∀ e, ∀ u ∈ O, k e u ∈ O) {Z : Set (Q → ℂ_[p])} (b1 : ∀ c ∈ Z, ∀ u ∈ O, ‖c u‖ ≤ 1)
  {L : E → (Q → ℂ_[p]) → Q → ℂ_[p]} {c₀ : ℕ} (ha : ∀ e, ∀ c ∈ Z, ∀ u ∈ O, ∀ j : ℕ, c (k (e ^ p ^ j) u) - c u - p ^ j * L e c u ∈ p2B p (2 * j - c₀))
include km b1 ha
theorem p2_L (e : E) : ∀ c ∈ Z, ∀ u ∈ O, L e c u ∈ p2B p (-c₀) := fun c hc u hu => by
  have := ha e c hc u hu 0
  rw [pow_zero, pow_one] at this
  simpa using sub_mem (p2_mono (sub_mem (p2_one (b1 c hc _ (km e u hu))) (p2_one (b1 c hc u hu))) (by omega)) this
variable {t : I → E} (hb : ∀ i e, ∀ c ∈ Z, ∀ u ∈ O, ∀ j : ℕ, L (t i) c (k (e ^ p ^ j) u) - L (t i) c u ∈ p2B p (j - c₀))
include hb in
theorem p2_A (j : ℕ) (a : I → ℤ_[p]) : ∃ g, ∀ c ∈ Z, ∀ u ∈ O, c (k g u) - c u - p ^ j * ∑ i, zC p (a i) * L (t i) c u ∈ p2B p (2 * j - c₀) := by
  classical
  let A : AddSubmonoid (I → ℤ_[p]) :=
    { carrier := {a | ∃ g, ∀ c ∈ Z, ∀ u ∈ O, c (k g u) - c u - p ^ j * ∑ i, zC p (a i) * L (t i) c u ∈ p2B p (2 * j - c₀) ∧ ∀ i, L (t i) c (k g u) - L (t i) c u ∈ p2B p (j - c₀)}
      zero_mem' := ⟨1, fun c _ u _ => by simp⟩
      add_mem' := fun {a a'} ⟨g, h⟩ ⟨g', h'⟩ => ⟨g * g', fun c hc u hu => by
        obtain ⟨h1, h2⟩ := h c hc _ (km g' u hu)
        obtain ⟨h3, h4⟩ := h' c hc u hu
        refine ⟨?_, fun i => by simpa using add_mem (h2 i) (h4 i)⟩
        convert add_mem (add_mem h1 h3) (p2_mul (prime_pow_mem_and_inv_mem j).1 (sum_mem fun i (_ : i ∈ Finset.univ) => p2_mul (p2_z (a i)) (h4 i) le_rfl) (by omega)) using 1
        simp only [map_mul, MulAut.mul_apply, Pi.add_apply, map_add, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring⟩ }
  choose b hb' using fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec j (a i))
  have e : a = ∑ i, (a i).appr j • Pi.single i 1 + fun i => (p : ℤ_[p]) ^ j * b i := funext fun i => by simp [Pi.single_apply, ← hb']
  obtain ⟨g, h⟩ : a ∈ A := by
    rw [e]
    refine A.add_mem (A.sum_mem fun i _ => A.nsmul_mem ⟨t i ^ p ^ j, fun c hc u hu => ⟨?_, fun i' => hb i' _ c hc u hu j⟩⟩ _) ⟨1, fun c hc u hu => ⟨?_, by simp⟩⟩
    · simpa [Pi.single_apply, apply_ite] using ha (t i) c hc u hu j
    · simpa using p2_mul (t := 2 * j - c₀) (prime_pow_mem_and_inv_mem j).1 (sum_mem fun i (_ : i ∈ Finset.univ) => p2_mul (p2_mul (prime_pow_mem_and_inv_mem j).1 (p2_z (b i)) le_rfl) (p2_L k km b1 ha (t i) c hc u hu) le_rfl) (by omega)
  exact ⟨g, fun c hc u hu => (h c hc u hu).1⟩
variable [TopologicalSpace E] [IsTopologicalGroup E] (ct : ∀ c ∈ Z, ∀ u ∈ O, Continuous fun e => c (k e u))
include ct
theorem p2_B (m : ℕ) (T : Set E) : ∀ g ∈ (Subgroup.closure ((· ^ p ^ m) '' T)).topologicalClosure, ∀ c ∈ Z, ∀ u ∈ O, c (k g u) - c u ∈ p2B p (m - c₀) := by
  let H : Subgroup E :=
    { carrier := {g | ∀ c ∈ Z, ∀ u ∈ O, c (k g u) - c u ∈ p2B p (m - c₀)}
      one_mem' := fun c _ u _ => by simp
      mul_mem' := fun {g g'} h h' c hc u hu => by simpa using add_mem (h c hc _ (km g' u hu)) (h' c hc u hu)
      inv_mem' := fun {g} h c hc u hu => by simpa using neg_mem (h c hc _ (km g⁻¹ u hu)) }
  refine Subgroup.topologicalClosure_minimal _ (t := H) ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨e, -, rfl⟩ c hc u hu
    simpa using add_mem (p2_mono (ha e c hc u hu m) (s := m - c₀) (by omega)) (p2_mul (prime_pow_mem_and_inv_mem m).1 (p2_L k km b1 ha e c hc u hu) (by omega))
  · show IsClosed {g | ∀ c ∈ Z, ∀ u ∈ O, ‖c (k g u) - c u‖ ≤ _}
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun c hc => isClosed_biInter fun u hu => isClosed_le ((ct c hc u hu).sub continuous_const).norm continuous_const
include hb in
theorem p2_lim (c9 : C9) (hp : p ≠ 2) [CompactSpace E] {d : ℕ} (ρ : E →* Matrix (Fin d) (Fin d) ℤ_[p]) (rc : Continuous ρ) {l : Fin d → Q → ℂ_[p]} {y : Fin d → Q} (hl : ∀ i, l i ∈ Z ∧ y i ∈ O)
    (hρ : ∀ e i j, zC p (ρ e i j) = l i (k e (y j))) (a : I → ℤ_[p]) (h : ∀ i j, ∑ s, zC p (a s) * L (t s) (l i) (y j) = 0) :
    ∃ n : ℕ → E, (∀ j, ρ (n j) = 1) ∧ ∀ c ∈ Z, ∀ u ∈ O, Tendsto (fun j => ((p : ℂ_[p]) ^ j)⁻¹ * (c (k (n j) u) - c u)) atTop (𝓝 (∑ s, zC p (a s) * L (t s) c u)) := by
  obtain ⟨T, c₁, H⟩ := c9 p d E ρ hp rc
  have : ∀ j : ℕ, ∃ n, ρ n = 1 ∧ (c₀ + c₁ ≤ j → ∀ c ∈ Z, ∀ u ∈ O, c (k n u) - c u - p ^ j * ∑ i, zC p (a i) * L (t i) c u ∈ p2B p (2 * j - (2 * c₀ + c₁))) := fun j => by
    by_cases o : c₀ + c₁ ≤ j
    swap; · exact ⟨1, map_one ρ, (absurd · o)⟩
    obtain ⟨g, hg⟩ := p2_A k km b1 ha hb j a
    obtain ⟨g', m, e⟩ := H (2 * j - c₀ - c₁) g fun i i' => p2_dvd (by
      have := hg _ (hl i).1 _ (hl i').2
      rw [h, mul_zero, sub_zero] at this
      rw [Matrix.sub_apply, map_sub, ← map_one ρ, hρ, hρ, map_one]
      exact p2_mono this (by omega))
    refine ⟨g'⁻¹ * g, by rw [map_mul, ← e, ← map_mul, inv_mul_cancel, map_one], fun _ c hc u hu => ?_⟩
    convert add_mem (p2_mono (p2_B k km b1 ha ct _ _ _ (inv_mem m) c hc _ (km g u hu)) (s := 2 * j - (2 * c₀ + c₁)) (by omega)) (p2_mono (hg c hc u hu) (by omega)) using 1
    simp only [map_mul, MulAut.mul_apply]; ring
  choose n h1 h2 using this
  exact ⟨n, h1, fun c hc u hu => p2_tend ((eventually_ge_atTop _).mono fun j o => p2_div (h2 j o c hc u hu))⟩
end
theorem p2_S {Z O : Type} (ι : Z → O → ℂ_[p]) (w : O → ℂ_[p]) : ∃ S : Submodule ℂ_[p] (Z → O → ℂ_[p]), IsClosed (S : Set (Z → O → ℂ_[p])) ∧ ∀ F, F ∈ S ↔ ∃ a : ℂ_[p], ∀ c, ∃ b : ℂ_[p], F c - a • ι c = b • w := by
  let B := Submodule.span ℂ_[p] {w}
  have : IsClosed (B : Set (O → ℂ_[p])) := B.closed_of_finiteDimensional
  refine ⟨(Submodule.span ℂ_[p] {B.mkQ ∘ ι}).comap (B.mkQ.compLeft Z), (Submodule.span ℂ_[p] {B.mkQ ∘ ι}).closed_of_finiteDimensional.preimage (f := B.mkQ.compLeft Z)
    (continuous_pi fun c => B.continuous_mkQ.comp (continuous_apply c)), fun F => Submodule.mem_span_singleton.trans (exists_congr fun a => funext_iff.trans (forall_congr' fun c => ?_))⟩
  exact eq_comm.trans ((Submodule.Quotient.eq B (x := F c) (y := a • ι c)).trans (Submodule.mem_span_singleton.trans (exists_congr fun _ => eq_comm)))
theorem p2_rat {I J V : Type} [Fintype I] [AddCommGroup V] [Module ℂ_[p] V] (S : Submodule ℂ_[p] V) (v : I → V) (q : J → I → ℚ_[p])
    (h : ∀ a : I → ℤ_[p], (∀ j, ∑ i, zC p (a i) * algebraMap _ ℂ_[p] (q j i) = 0) → ∑ i, zC p (a i) • v i ∈ S) (θ : I → ℂ_[p]) (z : ∀ j, ∑ i, θ i * algebraMap _ ℂ_[p] (q j i) = 0) : ∑ i, θ i • v i ∈ S := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ_[p] ℂ_[p]
  have e : ∀ i, θ i = ∑ s ∈ Finset.univ.biUnion fun i => (b.repr (θ i)).support, b s * algebraMap _ ℂ_[p] (b.repr (θ i) s) := fun i => by
    rw [← Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (b.repr (θ i)).support) (Finset.mem_univ i)) (fun s a => b s * algebraMap _ ℂ_[p] a) (by simp)]
    refine (b.linearCombination_repr _).symm.trans ?_
    simp only [Finsupp.linearCombination_apply, Algebra.smul_def, mul_comm]
  rw [Finset.sum_congr rfl fun i _ => congrArg (· • v i) (e i)]
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine sum_mem fun s _ => ?_
  rw [← Finset.smul_sum]
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) fun i => b.repr (θ i) s
  choose a ha using hr
  have k : ∀ i, zC p (a i) = zC p r * algebraMap _ ℂ_[p] (b.repr (θ i) s) := fun i => (congrArg (algebraMap ℚ_[p] ℂ_[p]) (ha i)).trans (map_mul _ (r.1 : ℚ_[p]) _)
  have := h a fun j => by
    have := congrArg (algebraMap ℚ_[p] ℂ_[p] ∘ b.coord s) (z j)
    simp only [mul_comm (θ _), ← Algebra.smul_def, Function.comp, map_sum, map_smul, map_zero, smul_eq_mul, map_mul, Module.Basis.coord_apply] at this
    simp only [k, mul_comm _ (algebraMap ℚ_[p] ℂ_[p] (q j _)), ← Algebra.smul_def, ← mul_smul_comm, ← Finset.mul_sum, this, mul_zero]
  simp only [k, mul_smul, ← Finset.smul_sum] at this
  exact S.smul_mem _ ((S.smul_mem_iff ((map_ne_zero_iff _ e1_iso.injective).2 (nonZeroDivisors.coe_ne_zero r))).1 this)
end ProPGrothendieck.HyperbolicCurves
