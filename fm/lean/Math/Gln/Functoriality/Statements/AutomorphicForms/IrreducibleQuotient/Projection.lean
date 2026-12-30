import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Places
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.LocalTypes
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
open AutomorphicRepComparison (Fin' InIndI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
set_option synthInstance.maxHeartbeats 400000 in
theorem rk_closed (hP : PlaceStructureHolds) (u : Place K) : IsClosed (PlaceProjectionKernel (n := n) u : Set (GK K n)) := by
  rcases u with (w | w) | v
  · exact isClosed_singleton.preimage (((hP K).1.1 w).cR n)
  · exact isClosed_singleton.preimage (((hP K).1.2 w).cR n)
  · exact isClosed_singleton.preimage (((hP K).2 v).cR n)
theorem isCompact_compactAwayFromPlace (hG : Grp) (hP : PlaceStructureHolds) (u : Place K) : IsCompact (CompactSubgroupAwayFrom₂ (n := n) u : Set (GK K n)) := by
  have hK : IsCompact (StandardMaximalCompactAdelic K n : Set (GK K n)) := by
    have := (hG K 1 (fun _ => n)).2.2.2.2.2.2.2.2.2.2.2.2 n
    exact this
  exact hK.inter_right (rk_closed hP u)
theorem finU_mono {H : Type} [Group H] {S T : Set H} (h : S ⊆ T) {φ : H → ℂ} (hφ : IsRightTranslationFinite T φ) : IsRightTranslationFinite S φ :=
  haveI : FiniteDimensional ℂ _ := hφ
  Submodule.finiteDimensional_of_le (Submodule.span_mono (Set.image_mono h))
theorem rt_comm_of_mem_placeCompact_of_mem_away (hP : PlaceStructureHolds) (u : Place K) {k c : GK K n} (hk : k ∈ PlaceCompactSubgroup u) (hc : c ∈ CompactSubgroupAwayFrom₂ u) (φ : GK K n → ℂ) :
    rt k (rt c φ) = rt c (rt k φ) := by
  funext g
  simp only [SymplecticTransfer.rt]
  rw [mul_assoc, mul_assoc, (placeCompactSubgroup_decomp_properties hP u).2.1 k hk c hc.2]
def rtL {H : Type} [Group H] (k : H) : (H → ℂ) →ₗ[ℂ] (H → ℂ) := LinearMap.funLeft ℂ ℂ (· * k)
theorem rtL_apply {H : Type} [Group H] (k : H) (φ : H → ℂ) : rtL k φ = rt k φ := rfl
theorem proj_u (hG : Grp) (hF : SmoothKFiniteClosure₂) (hP : PlaceStructureHolds) (hPr : Proj) {I : Submodule ℂ (GK K n → ℂ)}
    (hI : ∀ φ ∈ I, Fin' φ ∧ ∀ k ∈ StandardMaximalCompactAdelic K n, rt k φ ∈ I) (u : Place K) {f : GK K n → ℂ} (hf : f ∈ I) :
    ∃ e : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ), e f = f ∧ (∀ φ ∈ I, e φ ∈ I) ∧
      (∀ D : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ), (∀ φ ∈ I, D φ ∈ I ∧ ∀ c ∈ CompactSubgroupAwayFrom₂ u, D (rt c φ) = rt c (D φ)) →
        ∀ φ ∈ I, e (D φ) = D (e φ)) ∧
      (∀ (𝔞 : Set (GK K n →₀ ℂ)) (u' : Place K), u ≠ u' → (∀ x ∈ 𝔞, ∀ c ∈ x.support, c ∈ PlaceCompactSubgroup (n := n) u') →
        f ∈ LocalTypeFunctions 𝔞 (PlaceCompactSubgroup u') → ∀ φ ∈ I, e φ ∈ LocalTypeFunctions 𝔞 (PlaceCompactSubgroup u')) ∧
      (∀ 𝔞 : Set (GK K n →₀ ℂ), (∀ x ∈ 𝔞, ∀ c ∈ x.support, c ∈ PlaceCompactSubgroup (n := n) u) →
        ∀ ψ ∈ I, ψ ∈ LocalTypeFunctions 𝔞 (PlaceCompactSubgroup u) → e ψ ∈ LocalTypeFunctions 𝔞 (PlaceCompactSubgroup u)) := by
  have hI' : ∀ φ ∈ I, Continuous φ ∧ IsRightTranslationFinite (CompactSubgroupAwayFrom₂ (n := n) u : Set (GK K n)) φ ∧ ∀ c ∈ CompactSubgroupAwayFrom₂ (n := n) u, rt c φ ∈ I :=
    fun φ hφ => by
      obtain ⟨h1, h2, -⟩ := (hF K n).2.2.1 φ (hI φ hφ).1
      exact ⟨h1, finU_mono (fun c hc => hc.1) h2, fun c hc => (hI φ hφ).2 c hc.1⟩
  obtain ⟨e, h1, h2, h3, h4⟩ := hPr (GK K n) (CompactSubgroupAwayFrom₂ u) I (isCompact_compactAwayFromPlace hG hP u) hI' f hf
  have hKl := (placeCompactSubgroup_decomp_properties (n := n) hP u).2.2
  have hcomm : ∀ k ∈ PlaceCompactSubgroup (n := n) u, ∀ φ ∈ I, e (rt k φ) = rt k (e φ) := fun k hk φ hφ =>
    h3 (rtL k) (fun ψ hψ => ⟨(hI ψ hψ).2 k (hKl hk), fun c hc => (rt_comm_of_mem_placeCompact_of_mem_away hP u hk hc ψ)⟩) φ hφ
  refine ⟨e, h1, h2, h3, fun 𝔞 u' hne hs hfT => ?_, fun 𝔞 hs ψ hψ hT => ?_⟩
  · obtain ⟨d1, d2⟩ := compactAwayFromPlace_decomp_of_ne (n := n) hP hne
    exact projection_mem_localTypeFunctions hs d1 d2 (fun x hx hx' φ hφ => h4 x hx hx' φ hφ) hfT
  · exact mem_localTypeFunctions_of_comm_rt hcomm (fun k hk φ hφ => (hI φ hφ).2 k (hKl hk)) hs hψ hT
end InducedModule.TypeSpaceFiniteDim
