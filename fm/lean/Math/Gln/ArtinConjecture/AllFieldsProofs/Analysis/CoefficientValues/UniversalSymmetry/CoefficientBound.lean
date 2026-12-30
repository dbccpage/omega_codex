import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K]
  {A : Type} [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [CompleteSpace A] [IsUltrametricDist A]

theorem coef_bound (P : Par N) {R : Type} [CommRing R] [Algebra (NormalClosureIntegers K)[X] R] (j : R →+* A) {M : ℝ} (hM : ∀ z, ‖j z‖ ≤ M)
    (ok : ∀ a : NormalClosureIntegers K, j (algebraMap (NormalClosureIntegers K)[X] R (Polynomial.C a)) = algebraMap ℂ_[p] A (a : PadicAlgCl p))
    (φ : GL (Fin N) K → R) (hφ : P.IsCoef φ) (T : Finset (GL (Fin N) K × (NormalClosureIntegers K)[X])) (a : GL (Fin N) K × (NormalClosureIntegers K)[X] → ℂ_[p])
    (ha : ∀ t, a t ∈ CritCl.NormalClosureCoefficientField K) {r : ℝ} (hr : 0 < r)
    (h : ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), ‖∑ t ∈ T, a t * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1)‖ ≤ r) :
    ‖∑ t ∈ T, a t • j (algebraMap (NormalClosureIntegers K)[X] R t.2 * φ t.1)‖ ≤ p * M * r := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have nP (k : ℕ) : ‖((p : ℂ_[p]) ^ k)‖ = ((p : ℝ)⁻¹) ^ k := by
    rw [norm_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ t ∈ T, ‖(p : ℂ_[p]) ^ k * a t‖ ≤ 1 := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ t ∈ T, ‖a t‖) hp1
    refine ⟨k, fun t ht => ?_⟩
    rw [norm_mul, nP, inv_pow, inv_mul_le_iff₀ (pow_pos hp k), mul_one]
    exact (Finset.single_le_sum (fun t _ => norm_nonneg (a t)) ht).trans hk.le
  have lift (t : GL (Fin N) K × (NormalClosureIntegers K)[X]) (ht : t ∈ T) :
      ∃ c : NormalClosureIntegers K, algebraMap (NormalClosureIntegers K) ℂ_[p] c = (p : ℂ_[p]) ^ k * a t := by
    obtain ⟨x, hx, hxa⟩ := ha t
    refine ⟨⟨(p : PadicAlgCl p) ^ k * x, mul_mem (pow_mem (natCast_mem _ _) _) hx, ?_⟩, ?_⟩
    · show ‖algebraMap (PadicAlgCl p) ℂ_[p] ((p : PadicAlgCl p) ^ k * x)‖ ≤ 1
      rw [map_mul, map_pow, map_natCast, hxa]
      exact hk t ht
    · show algebraMap (PadicAlgCl p) ℂ_[p] ((p : PadicAlgCl p) ^ k * x) = _
      rw [map_mul, map_pow, map_natCast, hxa]
  choose! c hc using lift
  let d : GL (Fin N) K →₀ (NormalClosureIntegers K)[X] := ∑ t ∈ T, Finsupp.single t.1 (Polynomial.C (c t) * t.2)
  have dsum (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N) :
      (d.sum fun x Q => Polynomial.aeval ω.w Q * P.coef f ω x) =
        (p : ℂ_[p]) ^ k * ∑ t ∈ T, a t * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1) := by
    rw [← Finsupp.sum_finsetSum_index (by simp) (fun _ _ _ => by rw [map_add, add_mul]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finsupp.sum_single_index (by simp), map_mul, Polynomial.aeval_C, hc t ht]
    ring
  have esum : j (d.sum fun x Q => Q • φ x) =
      (p : ℂ_[p]) ^ k • ∑ t ∈ T, a t • j (algebraMap (NormalClosureIntegers K)[X] R t.2 * φ t.1) := by
    rw [← Finsupp.sum_finsetSum_index (by simp) (fun _ _ _ => add_smul ..), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finsupp.sum_single_index (h := fun x Q => Q • φ x) (zero_smul ..), Algebra.smul_def, map_mul (algebraMap (NormalClosureIntegers K)[X] R), mul_assoc,
      map_mul j, ok, smul_smul,
      ← hc t ht, Algebra.smul_def]
    rfl
  have hd (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N) :
      ‖d.sum fun x Q => Polynomial.aeval ω.w Q * P.coef f ω x‖ ≤ ((p : ℝ)⁻¹) ^ k * r := by
    rw [dsum, norm_mul, nP]
    exact mul_le_mul_of_nonneg_left (h f ω) (by positivity)
  suffices key : ‖j (d.sum fun x Q => Q • φ x)‖ ≤ p * M * (((p : ℝ)⁻¹) ^ k * r) by
    rw [esum, norm_smul, nP] at key
    refine le_of_mul_le_mul_left (key.trans_eq ?_) (pow_pos (inv_pos.2 hp) k)
    ring
  have hr' : 0 < ((p : ℝ)⁻¹) ^ k * r := by positivity
  rcases lt_or_ge 1 (((p : ℝ)⁻¹) ^ k * r) with h1 | h1
  · refine (hM _).trans ?_
    calc M = 1 * M * 1 := by ring
      _ ≤ p * M * (((p : ℝ)⁻¹) ^ k * r) := by gcongr
  · obtain ⟨e, he, he'⟩ := exists_nat_pow_near_of_lt_one hr' h1 (inv_pos.2 hp) (inv_lt_one_of_one_lt₀ hp1)
    obtain ⟨z, hz⟩ := hφ d e fun f ω => (hd f ω).trans he'
    have hje : j (d.sum fun x Q => Q • φ x) = (p : ℂ_[p]) ^ e • j z := by
      rw [hz, map_mul, map_pow, map_natCast, Algebra.smul_def, map_pow, map_natCast]
    rw [hje, norm_smul, nP]
    rw [pow_succ] at he
    calc ((p : ℝ)⁻¹) ^ e * ‖j z‖ ≤ ((p : ℝ)⁻¹) ^ e * M := mul_le_mul_of_nonneg_left (hM z) (by positivity)
      _ = p * M * (((p : ℝ)⁻¹) ^ e * (p : ℝ)⁻¹) := by field_simp
      _ ≤ p * M * (((p : ℝ)⁻¹) ^ k * r) := by gcongr

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
