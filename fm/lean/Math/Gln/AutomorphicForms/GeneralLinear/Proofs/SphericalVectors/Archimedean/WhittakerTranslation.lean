import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanGlobal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ArchimedeanSphericalVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SphericalVectors

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem fourierCoefficient_zero₃ (c : k) (j : ℕ) : coF c (0 : G k n → ℂ) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext g
    simp [coF, ih, step, RankinSelbergDefinitions.avg]

theorem co_zero (c : k) (p : ℕ) : co c p (0 : G k n → ℂ) = 0 := fourierCoefficient_zero₃ c _

theorem fourierCoefficient_translate (c : k) (F : G k n → ℂ) (x : G k n) (j : ℕ) :
    coF c (fun g => F (g * x)) j = fun g => coF c F j (g * x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext g
    simp only [coF, ih, step, mul_assoc]

theorem co_tr (c : k) (p : ℕ) (F : G k n → ℂ) (x g : G k n) :
    co c p (fun g => F (g * x)) g = co c p F (g * x) := congrFun (fourierCoefficient_translate c F x _) g

theorem cu_rightTranslate {F : G k n → ℂ} (h : IsCuspidalFunction₂ F) (x : G k n) : IsCuspidalFunction₂ fun g => F (g * x) :=
  ⟨fun γ g hγ => by simpa [mul_assoc] using h.1 γ (g * x) hγ,
   fun i h0 h1 g => by simpa [mul_assoc] using h.2 i h0 h1 (g * x)⟩

end

theorem wf_tr {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜) {n : ℕ} (c : 𝕜) (L : List CharacterEntry)
    (f : GL (Fin n) 𝕜 → ℂ) (g h : GL (Fin n) 𝕜) :
    Wf μ c L (fun y => f (y * h)) g = Wf μ c L f (g * h) := by
  simp only [Wf, mul_assoc]

end GeneralLinearForms.Proofs₂.ArchimedeanSphericalVectors
