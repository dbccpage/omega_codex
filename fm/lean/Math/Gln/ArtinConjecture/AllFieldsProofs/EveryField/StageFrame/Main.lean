import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrameAssembly
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.ChainTwist
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.TwistedComplex
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.TwistedQuotient
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.ParabolicScalarCharacter
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.TwistedModule
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.TwistedBound
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open CategoryTheory ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Zeta.FrameConstruction (Quo Deforms Modp cls_map₂ cls_eps cls_map exists_isKroneckerKernelImage)

variable {p n M q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) [NeZero q]

abbrev twistedBasicHypothesis (S T : Set (Pl K)) (δ : Fin n → (Af K)ˣ →* Rˣ) (θ : (Af K)ˣ →* Rˣ) (ι : Type) : Hyp n R X T :=
  hypT n R X T (ι →₀ R) (piTw X S T θ (piZero X 𝔫 S R (ι →₀ R) (blockDiagonalScalar X 𝔫 S δ)))

abbrev hypP (S T : Set (Pl K)) (δ : Fin n → (Af K)ˣ →* Rˣ) (θ : (Af K)ˣ →* Rˣ) (ι : Type) : Hyp n (R ⧸ Ideal.span {(p : R)}) X T :=
  hypT n (R ⧸ Ideal.span {(p : R)}) X T (ι →₀ R ⧸ Ideal.span {(p : R)})
    (piTw X S T ((Units.map (Ideal.Quotient.mk (Ideal.span {(p : R)}) : R →* R ⧸ Ideal.span {(p : R)})).comp θ)
      (piZero X 𝔫 S (R ⧸ Ideal.span {(p : R)}) (ι →₀ R ⧸ Ideal.span {(p : R)})
        fun x => Units.map (Ideal.Quotient.mk (Ideal.span {(p : R)}) : R →* R ⧸ Ideal.span {(p : R)}) (blockDiagonalScalar X 𝔫 S δ x)))

theorem stage_core_of [IsSt p R] (pos : n ≠ 0) (κ : X.KroneckerData R) {S T : Set (Pl K)} (lev : IsLev p T) (le : S ⊆ T) {δ : Fin n → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ)
    {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} (ba : IsBasis T u 0 τ ψ) {χ : (Af K)ˣ →* Rˣ} (cl : IsClassFn T χ)
    {V : Rep.{0} R (GroupTimesTorus n M K)} (hV : 𝔫.IsBasic S V)
    (hq : ∀ ι : Type, Quo (twistedBasicHypothesis X 𝔫 S T δ (χ / eps p .univ R) ι) (hypP X 𝔫 S T δ (χ / eps p .univ R) ι) 1 1
      (mapRangeSL ι (Ideal.Quotient.mk (Ideal.span {(p : R)}))))
    (hdf : ∀ ι : Type, Deforms q (hypP X 𝔫 S T δ (χ / eps p .univ R) ι) ∧ Deforms q ((hypP X 𝔫 S T δ (χ / eps p .univ R) ι).ext q))
    (hctl : ∀ ι : Type, ∃ Bd, ExactAbove ((hypP X 𝔫 S T δ (χ / eps p .univ R) ι).high 1 {true}).Ch Bd) :
    let Z la : End ((lowChainFunctor X S B δ).obj V) := ((Oper.zeta X S T (kernel κ n n) la).nat _ _).app V
    ∃ (B' W Y : CyclicPatchedModules.Cx R) (i : B' ⟶ W) (π : W ⟶ Y) (Φ : Maps r ⟨(lowChainFunctor X S B δ).obj V, _, _, _, i, π⟩) (op : {la : (Af K)ˣ → R // IsClassFn T la} → _),
      Φ.Core p (.span {(p : R)}) (deg K * n : ℕ) (Z fun a => χ a⁻¹) (fun b => Z fun a => (ψ b a).toAdd.val * χ a⁻¹) op .univ ∧
        ∀ ν, (op ν).E = Z (bdLetter κ T χ ν.1) := by
  intro Z
  obtain ⟨ι, ⟨e⟩⟩ := hV
  have nil : IsNilpotent (p : R) := hδ.nil
  have clθ : IsClassFn T ⇑(χ / eps p .univ R : (Af K)ˣ →* Rˣ) := cls_map₂ cl (cls_eps X lev nil) (· / ·)
  have qu := hq ι
  obtain ⟨oE, a, tE, hZ⟩ := twist_core_piTw X κ pos lev le hδ (evalOneCompIso 𝔫 e) (same X 𝔫 δ e hδ lev le pos) clθ qu.goodLow.good.1
  obtain ⟨Y, oY, aY, tY⟩ := exists_twisted_high_complex qu κ cl true
  obtain ⟨κ₂, k₂⟩ := exists_isKroneckerKernelImage κ nil (Ideal.Quotient.mk (Ideal.span {(p : R)}))
  have ch : ((p : R ⧸ Ideal.span {(p : R)})) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R)})), Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  have modp : Modp (hypP X 𝔫 S T δ (χ / eps p .univ R) ι) u 0 τ ψ := ⟨qu.tgt, ch, ba, (hdf ι).1, (hdf ι).2⟩
  obtain ⟨B', W, Y', i, π, Φ, op, h, hop⟩ := core_of_inputs κ Ideal.mk_ker Ideal.Quotient.mk_surjective k₂ qu modp (hctl ι) tE tY
  simp only [hZ] at h hop
  exact ⟨B', W, Y', i, π, Φ, op, ⟨h.split, h.augmentation_compatibility, h.Theta_isChainMap, h.m_isChainMap, h.iZero_isChainMap, h.cap_isChainMap, h.cap_incl, h.cap_proj, h.Θ_incl, h.proj_m,
    h.i₀_Z, h.mirror, h.root, h.op_aug, h.op_capB, h.op_i₀, h.op_capX⟩, hop⟩

theorem stage_core_of_quo [IsSt p R] (pos : n ≠ 0) (κ : X.KroneckerData R) {S T : Set (Pl K)} (lev : IsLev p T) (le : S ⊆ T) {δ : Fin n → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ)
    {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} (ba : IsBasis T u 0 τ ψ) {χ : (Af K)ˣ →* Rˣ} (cl : IsClassFn T χ)
    {V : Rep.{0} R (GroupTimesTorus n M K)} (hV : 𝔫.IsBasic S V)
    (hq : ∀ ι : Type, Quo (twistedBasicHypothesis X 𝔫 S T δ (χ / eps p .univ R) ι) (hypP X 𝔫 S T δ (χ / eps p .univ R) ι) 1 1
      (mapRangeSL ι (Ideal.Quotient.mk (Ideal.span {(p : R)})))) :
    let Z la : End ((lowChainFunctor X S B δ).obj V) := ((Oper.zeta X S T (kernel κ n n) la).nat _ _).app V
    ∃ (B' W Y : CyclicPatchedModules.Cx R) (i : B' ⟶ W) (π : W ⟶ Y) (Φ : Maps r ⟨(lowChainFunctor X S B δ).obj V, _, _, _, i, π⟩) (op : {la : (Af K)ˣ → R // IsClassFn T la} → _),
      Φ.Core p (.span {(p : R)}) (deg K * n : ℕ) (Z fun a => χ a⁻¹) (fun b => Z fun a => (ψ b a).toAdd.val * χ a⁻¹) op .univ ∧
        ∀ ν, (op ν).E = Z (bdLetter κ T χ ν.1) := by
  have nil : IsNilpotent (p : R) := hδ.nil
  have clθ : IsClassFn T ⇑(χ / eps p .univ R : (Af K)ˣ →* Rˣ) := cls_map₂ cl (cls_eps X lev nil) (· / ·)
  have clθ₂ : IsClassFn T ⇑((Units.map (Ideal.Quotient.mk (Ideal.span {(p : R)}) : R →* R ⧸ Ideal.span {(p : R)})).comp (χ / eps p .univ R)) :=
    cls_map clθ (Units.map (Ideal.Quotient.mk (Ideal.span {(p : R)}) : R →* R ⧸ Ideal.span {(p : R)}))
  have ch : ((p : R ⧸ Ideal.span {(p : R)})) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R)})), Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  have mul : ∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S,
      Units.map (Ideal.Quotient.mk (Ideal.span {(p : R)}) : R →* R ⧸ Ideal.span {(p : R)}) (blockDiagonalScalar X 𝔫 S δ (a * b)) =
        Units.map (Ideal.Quotient.mk (Ideal.span {(p : R)}) : R →* R ⧸ Ideal.span {(p : R)}) (blockDiagonalScalar X 𝔫 S δ a) *
          Units.map (Ideal.Quotient.mk (Ideal.span {(p : R)}) : R →* R ⧸ Ideal.span {(p : R)}) (blockDiagonalScalar X 𝔫 S δ b) :=
    fun a ha b hb => by rw [parabolic_weight_mul X 𝔫 δ a ha b hb, map_mul]
  have sm : ∃ U ∈ nhds (1 : GA K n), ∀ a ∈ 𝔫.fine X S, part S a ∈ U →
      Units.map (Ideal.Quotient.mk (Ideal.span {(p : R)}) : R →* R ⧸ Ideal.span {(p : R)}) (blockDiagonalScalar X 𝔫 S δ a) = 1 := by
    obtain ⟨U, hU, h⟩ := parabolic_weight_eq_one_nhds X 𝔫 δ nil hδ.smooth
    exact ⟨U, hU, fun a ha hp => by rw [h a ha hp, map_one]⟩
  exact stage_core_of X 𝔫 pos κ lev le hδ ba cl hV hq
    (fun ι => ⟨deforms_tw X 𝔫 _ (ι →₀ R ⧸ Ideal.span {(p : R)}) _ clθ₂ hδ.lev lev le mul sm q,
      deforms_ext_tw X 𝔫 _ (ι →₀ R ⧸ Ideal.span {(p : R)}) _ clθ₂ hδ.lev lev le mul sm q⟩)
    (fun ι => exists_bound_high_tw X 𝔫 pos _ (ι →₀ R ⧸ Ideal.span {(p : R)}) S T _ _ ch hδ.lev lev le clθ₂)

end ArtinAllFieldsProofs.StepFrameModP
