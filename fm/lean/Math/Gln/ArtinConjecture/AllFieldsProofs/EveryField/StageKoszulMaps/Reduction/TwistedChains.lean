import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.TwistedModuleInduced
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.ChainTwist
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.TwistedQuotient
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta ArtinAllFields.Zeta.FrameConstruction ArtinAllFieldsProofs.FineGroupModule ArtinAllFieldsProofs.StepFrameModP
variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)}

theorem bij_piTw {F : Type} [AddCommGroup F] [Module R F] {θ : (Af K)ˣ →* Rˣ} (cl : IsClassFn S θ) (π₀ : Submodule R (GA K n → F)) :
    Set.BijOn (X.twist fun z => (θ z : R)) (coef S (cong p K n) (pi p S S π₀) : Set (GA K n → F)) (coef S (cong p K n) (piTw X S S θ π₀)) := by
  rw [coef_pi le_rfl]
  refine ⟨fun f hf => (twist_mem_piTw X le_rfl cl π₀ f).2 hf, fun f _ g _ h => ?_, fun g hg => ?_⟩
  · rw [← twist_inv X θ f, h, twist_inv X θ g]
  · refine ⟨X.twist (fun x => ((θ⁻¹) x : R)) g, (twist_mem_piTw X le_rfl cl π₀ _).1 ?_, twist_inv' X θ g⟩
    rw [twist_inv' X θ g]
    exact hg

theorem exists_twisted_low_reduction [IsSt p R] (κ : X.KroneckerData R) (pos : n ≠ 0) {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {θ : (Af K)ˣ →* Rˣ}
    (cl : IsClassFn S θ) (𝔟 : Ideal R) (ι : Type) {V : _root_.Rep.{0} R (GroupTimesTorus n M K)} (e : V ≅ 𝔫.basic R S (ι →₀ R)) {κ' : X.KroneckerData (R ⧸ 𝔟)}
    (km : IsKroneckerKernelImage (Ideal.Quotient.mk 𝔟) κ κ') {χ₁ : (Af K)ˣ →* Rˣ} {χ₂ : (Af K)ˣ →* (R ⧸ 𝔟)ˣ} {π₂ : Submodule (R ⧸ 𝔟) (GA K n → (ι →₀ R ⧸ 𝔟))}
    (q : FrameConstruction.Quo (hypT n R X S (ι →₀ R) (piTw X S S θ (piZero X 𝔫 S R (ι →₀ R) (blockDiagonalScalar X 𝔫 S (Fin.init δ))))) (hypT n (R ⧸ 𝔟) X S (ι →₀ R ⧸ 𝔟) π₂) χ₁ χ₂
      (mapRangeSL ι (Ideal.Quotient.mk 𝔟))) :
    ∃ (oE : Ops K ((lowChainFunctor X S B (Fin.init δ)).obj V)) (a : FrameConstruction.Red (hypT n (R ⧸ 𝔟) X S (ι →₀ R ⧸ 𝔟) π₂).low.Ch 𝔟 (Ideal.Quotient.mk 𝔟) ((lowChainFunctor X S B (Fin.init δ)).obj V)),
      FrameConstruction.Twisted S κ' θ oE a ∧ ∀ (T' : Set (Pl K)) (la : (Af K)ˣ → R),
        oE.Z T' la = (Oper.nat (torRel X S (Fin.init δ) B id) (Oper.zeta X S T' (kernel κ n n) la) ∅).app V := by
  have hδ' : IsChar p S (Fin.init δ) := ⟨hδ.lev, hδ.nil, fun i => hδ.smooth i.castSucc⟩
  obtain ⟨oE, a, tw, hz⟩ := twist_core X κ pos hδ.lev le_rfl hδ' (evalOneCompIso 𝔫 e) (same X 𝔫 (Fin.init δ) e hδ' hδ.lev le_rfl pos) cl
    (bij_piTw X cl _) q.goodLow.good.1
  have := IsSt.artinian p (R := R)
  obtain ⟨a', -, tw'⟩ := tw.push q.goodLow km (Ideal.mk_ker) (IsNoetherian.noetherian 𝔟)
  exact ⟨oE, a', tw', hz⟩


theorem twisted_module_eq_piZero (𝔟 : Ideal R) {F : Type} [AddCommGroup F] [Module (R ⧸ 𝔟) F] (δ : Fin n → (Af K)ˣ →* Rˣ) (θ : (Af K)ˣ →* Rˣ)
    (hθ : IsLocallyConstant θ) (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part S)) :
    piTw X S S ((Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp θ) (piZero X 𝔫 S (R ⧸ 𝔟) F (wB X 𝔫 S δ 𝔟)) =
      piZero X 𝔫 S (R ⧸ 𝔟) F (wT X 𝔫 S δ 𝔟 θ) := by
  have hθ₂ : IsLocallyConstant ((Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp θ) := by
    rw [MonoidHom.coe_comp]; exact hθ.comp _
  show ArtinAllFields.EF.Op.DualOperator.tsub X S _ (pi p S S _) = _
  rw [pi_piZero_self X 𝔫 (exists_nhds_wB_eq_one X 𝔫 δ 𝔟 nil sm), tsub_piZero X 𝔫 _ hθ₂]
  rfl


theorem twisted_low_reduction_comm_zeta [IsSt p R] (κ : X.KroneckerData R) (pos : n ≠ 0) {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {χ : (Af K)ˣ →* Rˣ}
    (cl : IsClassFn S χ) (𝔟 : Ideal R) (ι : Type) {V : _root_.Rep.{0} R (GroupTimesTorus n M K)} (e : V ≅ 𝔫.basic R S (ι →₀ R)) {κ' : X.KroneckerData (R ⧸ 𝔟)}
    (km : IsKroneckerKernelImage (Ideal.Quotient.mk 𝔟) κ κ') {χ₁ : (Af K)ˣ →* Rˣ} {χ₂ : (Af K)ˣ →* (R ⧸ 𝔟)ˣ} {π₂ : Submodule (R ⧸ 𝔟) (GA K n → (ι →₀ R ⧸ 𝔟))}
    (q : FrameConstruction.Quo (hypT n R X S (ι →₀ R) (piTw X S S χ (piZero X 𝔫 S R (ι →₀ R) (blockDiagonalScalar X 𝔫 S (Fin.init δ))))) (hypT n (R ⧸ 𝔟) X S (ι →₀ R ⧸ 𝔟) π₂)
      χ₁ χ₂ (mapRangeSL ι (Ideal.Quotient.mk 𝔟))) :
    ∃ a : FrameConstruction.Red (hypT n (R ⧸ 𝔟) X S (ι →₀ R ⧸ 𝔟) π₂).low.Ch 𝔟 (Ideal.Quotient.mk 𝔟) ((lowChainFunctor X S B (Fin.init δ)).obj V),
      ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
        FrameConstruction.Rep a a 0 (ArtinAllFields.CyclicPatchedModules.mat ((Oper.nat (torRel X S (Fin.init δ) B id) (Oper.zeta X S T (kernel κ n n) la) ∅).app V))
          (X.zeta T (kernel κ' n n) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) (hypT n (R ⧸ 𝔟) X S (ι →₀ R ⧸ 𝔟) π₂).low) := by
  obtain ⟨oE, a, tw, hz⟩ := exists_twisted_low_reduction X 𝔫 κ pos hδ cl 𝔟 ι e km q
  refine ⟨a, fun T la lev le c => ?_⟩
  rw [← hz T la]
  exact tw.zeta lev le c

end ArtinAllFieldsProofs.StageKoszulMapReduction
