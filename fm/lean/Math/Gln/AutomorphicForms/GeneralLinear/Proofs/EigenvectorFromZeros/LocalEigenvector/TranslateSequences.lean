import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.CoefficientLocality
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part04

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CoefficientSequences
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.HeckeSeriesPolynomialOperators

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

abbrev io (v : Pl k) : GL (Fin m) (v.adicCompletion k) →* G k (m + 1) := (uh : G k m →* G k (m + 1)).comp (finitePlaceEmbedding v)

theorem T_act (v : Pl k) (a : MonoidAlgebra ℂ (GL (Fin m) (v.adicCompletion k))) (F : G k (m + 1) → ℂ) :
    T (io v) a F = act (a.coeff.mapDomain (io v)) F := by
  funext g
  rw [T_apply, act, Finsupp.sum_mapDomain_index (fun _ => by rw [zero_mul]) (fun _ _ _ => by rw [add_mul])]

theorem T_sum (v : Pl k) {ι : Type} (s : Finset ι) (c : ι → ℂ) (a : ι → MonoidAlgebra ℂ (GL (Fin m) (v.adicCompletion k)))
    (F : G k (m + 1) → ℂ) (g) : T (io v) (∑ i ∈ s, c i • a i) F g = ∑ i ∈ s, c i * T (io v) (a i) F g := by
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

theorem T_cont (v : Pl k) (a : MonoidAlgebra ℂ (GL (Fin m) (v.adicCompletion k))) {F : G k (m + 1) → ℂ} (hF : Continuous F) :
    Continuous (T (io v) a F) := by
  have : T (io v) a F = fun g => ∑ x ∈ a.coeff.support, a.coeff x * F (g * io v x) := by
    funext g; rw [T_apply]; rfl
  rw [this]
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (hF.comp (continuous_mul_const _))

theorem T_inv (v : Pl k) (a : MonoidAlgebra ℂ (GL (Fin m) (v.adicCompletion k))) {F : G k (m + 1) → ℂ} {p : ℕ} (hF : IsInvariantRationalUnipotentFromRow p F) :
    IsInvariantRationalUnipotentFromRow p (T (io v) a F) := by
  intro γ g hγ
  rw [T_apply, T_apply]
  simp only [mul_assoc, hF γ _ hγ]

variable [AdeleTopologyProperties k]

theorem coT (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (v : Pl k) (a : MonoidAlgebra ℂ (GL (Fin m) (v.adicCompletion k))) {F : G k (m + 1) → ℂ}
    (hF : Continuous F) (c : k) (p : ℕ) : co c p (T (io v) a F) = T (io v) a (co c p F) := by
  rw [T_act, T_act, hL k (m + 1) c p _ F hF]

def R1 (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (c : k) (Φ₀ : G k (m + 1) → ℂ) (y : G k (m + 1)) (F : G k (m + 1) → ℂ)
    (s : (Fin m → ℤ) → ℂ) : Prop := ∃ a, F = T (io v) a Φ₀ ∧ F ∈ CompactFixedSubmodule (m := m) v ∧ s = sq v ϖ c F y

theorem lin_R1 (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (c : k) {Φ₀ : G k (m + 1) → ℂ} (h0 : Continuous Φ₀)
    (y : G k (m + 1)) : Lin (R1 v ϖ c Φ₀ y) := by
  intro ι s w F F' h
  choose! a h1 h2 h3 using h
  have e : (fun g => ∑ i ∈ s, w i * F i g) = T (io v) (∑ i ∈ s, w i • a i) Φ₀ := by
    funext g
    rw [T_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [← h1 i hi]
  refine ⟨_, e, ?_, ?_⟩
  · have : (fun g => ∑ i ∈ s, w i * F i g) = ∑ i ∈ s, w i • F i := by
      funext g; rw [Finset.sum_apply]; rfl
    rw [this]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (h2 i hi)
  · funext l
    rw [e, EigenvectorFromZeros.sq, coT hL v _ h0, T_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h3 i hi, EigenvectorFromZeros.sq, h1 i hi, coT hL v _ h0, mul_assoc]

theorem translate_sequence_identity [IsTotallyReal k] (hW : HeckeSumOnWhittakerFunction) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} {c : k} {Φ₀ : G k (m + 1) → ℂ}
    (h0 : Continuous Φ₀) (hq : IsInvariantRationalUnipotentFromRow (m + 1) Φ₀) {y : G k (m + 1)} (hU : Unif v ϖ) (hc : IsUnramifiedCharacterOff c {v}ᶜ) (hy : gv v y = 1)
    {ν} (o : Ops (io v) (CompactFixedSubmodule (m := m) v) (ep v ϖ) m ν) (i : ℕ) (hi : i < m) (F s) (h : R1 v ϖ c Φ₀ y F s) :
    R1 v ϖ c Φ₀ y (ep v ϖ (i + 1) F) (ElementaryShiftOnSequences (i + 1) s) := by
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨ν (i + 1) * a, ?_, ?_, ?_⟩
  · rw [o.h1 _ hi F h2, h1, map_mul]; rfl
  · rw [o.h1 _ hi F h2]; exact o.h2 _ hi F h2
  · rw [h3]
    exact ((hW k m v ϖ c F y hU hc (h1 ▸ T_cont v a h0) (h1 ▸ T_inv v a hq) h2 hy).2 (i + 1) hi).symm

end GeneralLinearForms.Proofs₂.CoefficientSequences
