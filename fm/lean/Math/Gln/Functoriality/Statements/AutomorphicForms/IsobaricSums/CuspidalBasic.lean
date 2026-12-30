import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G)
namespace Big
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def kTypeSubmodule (π : Cusp K (Fin n)) (T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)) : Submodule ℂ (Fa K n) where
  carrier := UnitaryWhittaker.CuspidalAdmissibility.VectorsWithPrescribedKTypes π T
  add_mem' := fun {a b} ha hb => ⟨π.1.add_mem ha.1 hb.1, fun x => T.add_mem (ha.2 x) (hb.2 x)⟩
  zero_mem' := ⟨π.1.zero_mem, fun x => T.zero_mem⟩
  smul_mem' := fun c a ha => ⟨π.1.smul_mem c ha.1, fun x => T.smul_mem c (ha.2 x)⟩
theorem finite_translates_of_mem_kTypeSpace (π : Cusp K (Fin n)) (T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)) [FiniteDimensional ℂ T] {φ : Fa K n}
    (hφ : φ ∈ UnitaryWhittaker.CuspidalAdmissibility.VectorsWithPrescribedKTypes π T) : IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (G K n)) φ := by
  obtain ⟨m, ψ, b, c, -, h⟩ := UnitaryWhittaker.CuspidalAdmissibility.lagrange_exists_interpolation_formula_VT π T
  let u : Fin m → Fa K n := fun j => ∑ x ∈ (c j).support, c j x • rt x.1 φ
  have fd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range u)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e : rt k φ = ∑ j, ψ j (b j * k) • u j := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt, u]
    rw [h φ hφ a ⟨k, hk⟩]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.sum, mul_comm]
  show rt k φ ∈ _
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
theorem norm_cuspForm_le_exp_logAbsDet (hB : Bas) (hn : 0 < n) (π : Cusp K (Fin n)) {s₀ : ℂ} (hs : Cen π.1 s₀) {φ : Fa K n} (hφ : φ ∈ π.fin) :
    ∃ C, ∀ g, ‖φ g‖ ≤ C * Real.exp (s₀.re / (dK K * n) * LogAbsDet g) := by
  obtain ⟨-, hmul, -, hK, -⟩ := hB K n
  have d : (dK K : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := K)).ne'
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set x : ℝ := s₀.re / (dK K * n) with hx
  let z : ℂ := ((-x : ℝ) : ℂ)
  let c : Fa K n := fun g => (abI (adelicDet g) : ℂ) ^ z
  have hc : ∀ g, c g = ((Real.exp (-x * LogAbsDet g) : ℝ) : ℂ) := fun g => by
    show (abI (adelicDet g) : ℂ) ^ ((-x : ℝ) : ℂ) = _
    rw [← Complex.ofReal_cpow (ideleNorm_pos₂ _).le, Real.rpow_def_of_pos (ideleNorm_pos₂ _), LogAbsDet, mul_comm]
  have hcK : ∀ g, ∀ k ∈ StandardMaximalCompactAdelic K n, c (g * k) = c g := fun g k hk => by
    rw [hc, hc, hmul, hK k hk, add_zero]
  let φ' : Fa K n := mulFn c φ
  have h1 : φ' ∈ (π.twAbs z).1 := by
    rw [Cusp.twAbs_val]
    exact Submodule.mem_map_of_mem hφ.1
  have hu : (π.twAbs z).Unitary := ⟨_, by
    simp only [Fintype.card_fin, z, hx, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im]
    simp
    field_simp
    ring, π.cen_twAbs z hs⟩
  have h2 : φ' ∈ (π.twAbs z).fin := ⟨h1, by
    have := hφ.2
    have e : Submodule.span ℂ ((fun k => rt k φ') '' (StandardMaximalCompactAdelic K n : Set (G K n))) =
        (Submodule.span ℂ ((fun k => rt k φ) '' (StandardMaximalCompactAdelic K n : Set (G K n)))).map (mulFn c) := by
      rw [Submodule.map_span, ← Set.image_comp]
      refine congrArg _ (Set.image_congr fun k hk => funext fun g => ?_)
      show c (g * k) * φ (g * k) = c g * φ (g * k)
      rw [hcK g k hk]
    unfold IsRightTranslationFinite at this ⊢
    rw [e]
    infer_instance⟩
  have hn' : ∀ g, ‖φ' g‖ = Real.exp (-x * LogAbsDet g) * ‖φ g‖ := fun g => by
    show ‖c g * φ g‖ = _
    rw [norm_mul, hc, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hm : ∀ g, ‖φ g‖ = ‖φ' g‖ * Real.exp (x * LogAbsDet g) := fun g => by
    rw [hn', mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    simp
  by_cases h0 : φ' = 0
  · exact ⟨0, fun g => by rw [hm, h0]; simp⟩
  · obtain ⟨C, hC⟩ := (RamanujanSelberg.bdd K n _ hn hu φ' h2 h0).bdd
    exact ⟨C, fun g => by
      rw [hm]
      exact mul_le_mul_of_nonneg_right (hC g) (Real.exp_pos _).le⟩
end Big
theorem big_main : Big := fun hB K _ _ n hn π => by
  refine ⟨?_, fun φ hφ => ⟨π.cont hφ, fun γ g => π.rat hφ γ g, fun g => π.rinv g φ hφ⟩, fun T hT => ?_⟩
  · obtain ⟨s₀, hs⟩ := π.2.1
    have d : (dK K : ℂ) ≠ 0 := by exact_mod_cast (dK_pos (K := K)).ne'
    have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    refine ⟨s₀.re / (dK K * n), fun φ hφ => Big.norm_cuspForm_le_exp_logAbsDet hB hn π hs hφ, s₀ / (dK K * n), ?_, fun φ hφ τ g => ?_⟩
    · have : ((dK K : ℂ) * n) = (((dK K : ℝ) * n : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.div_ofReal_re]
    · have := hs φ hφ τ g
      rw [aSc, this]
      congr 2
      field_simp
  · obtain ⟨W', fd, h⟩ := UnitaryWhittaker.CuspidalAdmissibility.cuspidal_representation_admissible π T
    refine ⟨Big.kTypeSubmodule π T, Submodule.finiteDimensional_of_le (S₂ := W') fun φ hφ => h φ hφ,
      fun φ hφ => ⟨hφ.1, Big.finite_translates_of_mem_kTypeSpace π T hφ⟩, fun φ hφ ht => ⟨hφ, ht⟩⟩
end IsobaricSumTheory
end
