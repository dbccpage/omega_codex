import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.LocalEigenvalues
import Gln.Functoriality.Statements.AutomorphicRepresentations.LocalComponentSatake
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
open NumberField Filter
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.ParameterFrobeniusEigenvalues
open TransferCuspidality.R.LocalFrobeniusEigenvalues TransferCuspidality.R.LocalEigenvalueOperations
theorem unitary_of_exponent_zero {F : Type} [Field F] [NumberField F] {n : ℕ} (π : AutomorphicRepresentation.Rep F n) (h : π.HasCentralExponent₃ 0) : π.Unitary := by
  intro z
  obtain ⟨c, hc, H⟩ := h z
  exact ⟨c, by simpa using hc, H⟩
end TransferCuspidality.R.ParameterFrobeniusEigenvalues
namespace TransferCuspidality.R
open TransferCuspidality.R.LocalFrobeniusEigenvalues TransferCuspidality.R.LocalEigenvalueOperations TransferCuspidality.R.ParameterFrobeniusEigenvalues
theorem rd1 (kt : AutomorphicRepComparison.AutomorphicHypotheses) (js : TransferCuspidality.JacquetShalikaCuspidalityCriterion) : ParameterFamilyComparison := by
  intro a ε rec hL F _ _
  have SL := AutomorphicRepComparison.tLa (WeilDeligneDictionary.checksS kt.sch) a ε rec hL F
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  have eR : ∀ n (π : AutomorphicRepresentation.Rep F n) φ b, π.Rec rec φ → Par π b → Eig φ b := fun n π φ b hR hP =>
    hP.mono fun v hv => ⟨(SL n π φ hR.1 v).1.2 ⟨_, hv⟩, (SL n π φ hR.1 v).2 _ hv⟩
  refine ⟨fun n π φ b _ hR hP => eR n π φ b hR hP, ?_, ?_, ?_, ?_, ?_⟩
  · intro n ψ b b' hb
    constructor
    · intro hb'
      exact (hb.and hb').mono fun v h => uniqAt h.1 h.2
    · intro hi
      exact (hb.and hi).mono fun v h => ⟨h.1.1, fun Φ hΦ => (h.1.2 Φ hΦ).trans h.2⟩
  · intro n ψ ψ' b hI hb
    exact hb.mono fun v h => isoAt kt σ v _ _ (hI v) _ h
  · intro n r m τ ψ t hI hP
    obtain ⟨⟨φ, hφ, hv, -⟩, -⟩ := hI
    have E : ∀ i, Eig (φ i) (t i) := fun i => eR _ (τ i) (φ i) (t i) (hφ i).2 (hP i)
    refine (Filter.eventually_all.2 E).mono fun v h => ?_
    show EigAt (ψ.fin v) ((∑ i, t i) v)
    rw [Finset.sum_apply]
    exact sumAt kt σ v _ _ (hv v) _ h
  · intro n n' φ φ' ψ b b' hT hb hb'
    exact (hb.and hb').mono fun v h => tenAt kt σ v _ _ _ (hT.1 v) _ _ h.1 h.2
  · intro n r m τ ψ hI hr
    subst hr
    have LC := AutomorphicRepComparison.cuspidalModelLifting_holds kt a ε rec hL k F σ
    have LS := AutomorphicRepComparison.formalSumModelLifting_holds kt a ε rec hL k F σ
    choose π' hπ' using fun i => (LC (m i)).1 (τ i) ((hI.1.choose_spec.1 i).1)
    obtain ⟨h0, hF⟩ := LS.2.2 n ψ 1 m τ π' hπ' hI.1
    have e : AutomorphicRepComparison.sumParameterFamily (fun i => AutomorphicRepComparison.famC (π' i)) = AutomorphicRepComparison.famC (π' 0) := by
      unfold AutomorphicRepComparison.sumParameterFamily
      simp only [Fin.sum_univ_one]
    rw [e] at hF
    rw [Fin.sum_univ_one] at h0
    have A : (τ 0).Cuspidal ∧ (τ 0).Unitary := ⟨(hI.1.choose_spec.1 0).1, unitary_of_exponent_zero _ (hI.2 0)⟩
    have B := (hπ' 0).rc
    clear e hI LS LC
    revert A B hF
    generalize τ 0 = T
    generalize π' 0 = Q
    subst h0
    intro hF A B
    exact ⟨T, ⟨A.1, A.2⟩, (B ψ).2 hF⟩
end TransferCuspidality.R
