import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.CommonVector

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalRightTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SphericalVectors

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

lemma Kp_refl_self (v : Pl k) (p : G k n → ℂ) : KeepsSatakeParametersAndLevels v p p := ⟨fun _ h => h, fun _ h => h⟩

lemma Kp_trans_of_Kp {v : Pl k} {p q r : G k n → ℂ} (h : KeepsSatakeParametersAndLevels v p q) (h' : KeepsSatakeParametersAndLevels v q r) : KeepsSatakeParametersAndLevels v p r :=
  ⟨fun a x => h'.1 a (h.1 a x), fun e x => h'.2 e (h.2 e x)⟩

def RightTranslationLinear₃ (y : G k n) : (G k n → ℂ) →ₗ[ℂ] (G k n → ℂ) where
  toFun f := fun g => f (g * y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma On_insert_mul {v : Pl k} {T : Finset (Pl k)} {y z : G k n} (hy : IsTrivialOffPlaces {v} y) (hz : IsTrivialOffPlaces T z) : IsTrivialOffPlaces (insert v T) (y * z) := by
  refine ⟨by rw [map_mul, hy.1, hz.1, one_mul], fun u hu => ?_⟩
  have hu' : u ≠ v ∧ u ∉ T := by simpa using hu
  rw [map_mul, hy.2 u (by simpa using hu'.1), hz.2 u (by simpa using hu'.2), one_mul]

lemma mem_spn_insert_of_mem_spn {v : Pl k} {T : Finset (Pl k)} {φ ψ χ : G k n → ℂ} (h : ψ ∈ spn T φ) (h' : χ ∈ spn {v} ψ) :
    χ ∈ spn (insert v T) φ := by
  refine (Submodule.span_le.2 ?_ : spn {v} ψ ≤ spn (insert v T) φ) h'
  rintro _ ⟨y, hy, rfl⟩
  have : spn T φ ≤ (spn (insert v T) φ).comap (RightTranslationLinear₃ y) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    refine Submodule.subset_span ⟨y * z, On_insert_mul hy hz, ?_⟩
    funext g
    show φ (g * y * z) = φ (g * (y * z))
    rw [mul_assoc]
  exact this h

theorem main : St_mv → St_all := by
  intro mv k _ _ _ _ f T p φ hφ
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨φ, Submodule.subset_span ⟨1, ⟨map_one _, fun _ _ => map_one _⟩, by simp⟩, hφ, by simp, fun u _ => Kp_refl_self u φ⟩
  | insert v T hv ih =>
    intro hp
    obtain ⟨φ1, h1, c1, k1, o1⟩ := ih fun w hw => hp w (Finset.mem_insert_of_mem hw)
    obtain ⟨φ', h2, c2, k2, o2⟩ := mv k v f (p v) φ1 (hp v (Finset.mem_insert_self _ _)) c1
    refine ⟨φ', mem_spn_insert_of_mem_spn h1 h2, c2, fun w hw => ?_, fun u hu => ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact k2
      · exact Kp_trans_of_Kp (k1 w hw) (o2 w fun e => hv (e ▸ hw))
    · have hu' : u ≠ v ∧ u ∉ T := by simpa using hu
      exact Kp_trans_of_Kp (o1 u hu'.2) (o2 u hu'.1)

end GeneralLinearForms.Proofs₂.SphericalRightTranslates
