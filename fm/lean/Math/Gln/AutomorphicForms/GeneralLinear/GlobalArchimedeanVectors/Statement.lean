import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GlobalArchimedeanVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

def UniformBoundSmoothCuspidalVectors : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (S : Finset (Pl k)) (a : Sys k), 0 < n → WhittakerRays.IsUnramifiedCharacterOff (1 : k) S → satakeSystemTheory.Cusp S a → ∃ x : ℝ, x < 1 ∧ ∀ η M (w : AdelicBoundedContinuous k n) (Φ : (Fin n → EE k) → ℝ), IsChar η → IsModulus₂ S M →
  In η S a w → Lev Set.univ M w → IsSmoothVector₃ w → ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ → Φ 0 = 0 → (∀ y, 0 ≤ Φ y) →
  ∫⁻ g in {g | (∀ u ∉ S, ReductionTheory.NK u g) ∧ RankinSelbergIntegrals.cut M (RankinSelbergDefinitions.lastRow₄ g)}, ENNReal.ofReal (Φ (pinf ∘ RankinSelbergDefinitions.lastRow₄ g) * ‖co 1 0 w g‖ ^ 2 * Real.exp (x * lnd g)) ∂qm k n 0 < ⊤
def RieszRepresentationCuspidalSpace : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) M (α : G k n → ℝ) (V : Submodule ℂ (AdelicBoundedContinuous k n)) (Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ), 0 < n → KernelsHeckeCharacters.Ker M α → IsClosed (V : Set (AdelicBoundedContinuous k n)) →
  (∀ w ∈ V, IsCuspidalFunction₂ w ∧ IsPositiveScalarInvariant w ∧ ∃ w' ∈ V, ⇑w' = cv α w) → ∃ p ∈ V, ∀ w ∈ V, ∀ w' : AdelicBoundedContinuous k n, ⇑w' = cv α (cv α w) → ip w p = Λ w'
def St_pkg : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) φ hφ, Eigen ⟨m + 1, m.succ_pos, φ, hφ⟩ → ∃ (p : G k (m + 1) → ℂ) (M : (Ad k)ˣ) (σ₀ C₀ : ℝ) (Ω₀ : Set (GL (Fin (m + 1)) (EE k))),
  InCuspidalClass ⟨m + 1, m.succ_pos, φ, hφ⟩ p ∧ Lev Set.univ M p ∧ σ₀ < 1 / 2 ∧ IsCompact Ω₀ ∧
  (∀ w B, InCuspidalClass ⟨m + 1, m.succ_pos, φ, hφ⟩ w → Lev Set.univ M w → (∀ y ∈ Ω₀, ‖co 1 0 w (jE y)‖ ≤ B) → ‖ip w p‖ ≤ C₀ * B) ∧
  ∀ (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) (Y : Set (GL (Fin (m + 1)) (EE k))), P.Inf → IsCompact Y → UniformTorusBound (ArchimedeanWhittaker.dd 𝕜) σ₀ fun (y : Y) g => co 1 0 p (P.j g * jE y.1)
def ArchimedeanConvolutionPreservesLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) α, P.Inf → IsBiInvariantHaarMeasure ν → IsContinuousCompactSupport₅ α →
  (∀ w : AdelicBoundedContinuous k n, ∃ w' : AdelicBoundedContinuous k n, ⇑w' = cj ν P.j α w ∧ (∀ M, Lev Set.univ M w → Lev Set.univ M w') ∧ (∀ η S a, In η S a w → In η S a w') ∧ ∀ c, co c 0 w' = cj ν P.j α (co c 0 w)) ∧
  ∀ h φ hφ w, InCuspidalClass ⟨n, h, φ, hφ⟩ w → (cj ν P.j α w ≠ 0 → InCuspidalClass ⟨n, h, φ, hφ⟩ (cj ν P.j α w)) ∧ ∀ w', InCuspidalClass ⟨n, h, φ, hφ⟩ w' → ip (cj ν P.j α w) w' = ip w (cj ν P.j (fun x => conj (α x⁻¹)) w')
def WeakInfinitesimalCharacterTransfer : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) (f : Form k) (ν : Measure (GL (Fin f.n) 𝕜)) l, P.Inf → IsBiInvariantHaarMeasure ν →
  (∀ v₀ v, InCuspidalClass f v₀ → WkI ν P.j l v₀ → InCuspidalClass f v → WkI ν P.j l v) ∧ (∀ (g : Form k) v, Same f g → InfAt P.j g.φ l → InCuspidalClass f v → WkI ν P.j l v) ∧
  (l.card = f.n → ∃ Q : Submodule ℂ (AdelicBoundedContinuous k f.n), ClassicalMaassForms.Good Q ∧ ∀ w : AdelicBoundedContinuous k f.n, w ∈ Q ↔ WkI ν P.j l w)
def St_endI : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) (m : ℕ) (ν : Measure (GL (Fin (m + 1)) 𝕜)) φ hφ l r, P.Inf → IsBiInvariantHaarMeasure ν → Eigen ⟨m + 1, m.succ_pos, φ, hφ⟩ →
  (∀ v, InCuspidalClass ⟨m + 1, m.succ_pos, φ, hφ⟩ v → WkI ν P.j l v) → SmoothingImprovesBound ν l r → ∃ ψ, InCuspidalClass ⟨m + 1, m.succ_pos, φ, hφ⟩ ψ ∧ HasAlmostSquareIntegrableCoefficient P.j ψ
def St_vec : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) (f : Form k), P.Inf → Eigen f → ∃ v l, InCuspidalClass f v ∧ InfAt P.j v l
def ArchimedeanVectorProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (T : Finset (Pl k)) a (l : (k →+* ℂ) → Multiset ℂ), Par f T a → (∀ σ, ∃ g : Form k, Same f g ∧ RamanujanSelberg.HasInfinitesimalCharacter σ g.φ (l σ)) → CayleyRelation.HasVectorWithParameters T a l
def TemperedAtInfinityOfWeakInduction : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], WeakInduction k K → HalfIntegralAtInfinity k → HalfIntegralAtInfinity K

end GeneralLinearForms.GlobalArchimedeanVectors
