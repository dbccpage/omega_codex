import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestHypotheses
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.RankOneKoszul
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.MetaplecticCaps
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ChainFunctors
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Main
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh ArtinAllFields.Zeta
variable {p n M Q q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']

variable (p R) in
structure StageLetter (S : Set (Pl K)) where
  (T : Set (Pl K)) (la : (Af K)ˣ → R)
  lev : IsLev p T
  le : S ⊆ T
  cls : IsClassFn T la

variable (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) [NeZero q]

theorem stage_core [IsSt p R] (pos : n ≠ 0) (κ : X.KroneckerData R) {S T : Set (Pl K)} (lev : IsLev p T) (le : S ⊆ T) {δ : Fin n → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ)
    {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} (ba : IsBasis T u 0 τ ψ) {χ : (Af K)ˣ →* Rˣ} (cl : IsClassFn T χ)
    {V : Rep.{0} R (GroupTimesTorus n M K)} (hV : 𝔫.IsBasic S V) :
    let Z la : End ((lowChainFunctor X S B δ).obj V) := ((Oper.zeta X S T (kernel κ n n) la).nat _ _).app V
    ∃ (B' W Y : CyclicPatchedModules.Cx R) (i : B' ⟶ W) (π : W ⟶ Y) (Φ : Maps r ⟨(lowChainFunctor X S B δ).obj V, _, _, _, i, π⟩) (op : {la : (Af K)ˣ → R // IsClassFn T la} → _),
      Φ.Core p (.span {(p : R)}) (deg K * n : ℕ) (Z fun a => χ a⁻¹) (fun b => Z fun a => (ψ b a).toAdd.val * χ a⁻¹) op .univ ∧ ∀ ν, (op ν).E = Z (bdLetter κ T χ ν.1) :=
  ArtinAllFieldsProofs.StepFrameModP.stage_core_of_quo X 𝔫 pos κ lev le hδ ba cl hV fun ι =>
    ArtinAllFieldsProofs.StepFrameModP.quo_core X 𝔫 pos lev le hδ (ArtinAllFields.Zeta.FrameConstruction.cls_map₂ cl (ArtinAllFields.Zeta.FrameConstruction.cls_eps X lev hδ.nil) (· / ·)) ι _ Ideal.Quotient.mk_surjective Ideal.mk_ker

theorem stage_laws (pos : n ≠ 0) (s : ℕ) : ∃ bound, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (κ : X.KroneckerData R) (S) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ)
    (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) (𝔟 : Ideal R), IsChar p S δ → S.ncard ≤ s → IsBasis S u 0 τ ψ → IsClassFn S χ →
    (∀ ζ, IsPrimitiveRoot ζ p → ∃ k, Meta.IsCocycle (q := q) X S ⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩ ζ k) →
    (∃ e, δ (.last n) ^ p ^ e = 1 ∧ χ ^ p ^ e = 1) → δ (.last n) (part S (princ (u 0))) = 1 → 𝔟 ≠ ⊤ → (p : R) ∈ 𝔟 → (∀ a, (δ (.last n) (part S a) : R) - χ (part S a) ∈ 𝔟) →
    ∃ φ : ∀ V, Finset (Fin r) → CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E,
      (∀ V, IsKos (deg K * n : ℕ) (fun a : Fin r => (δ (.last n) (part S (princ (u a.succ))) : R) - 1) (φ V)) ∧
      (∀ V V' (f : V ⟶ V') J i j y, φ V' J i j ((((highChainRestrictionKernel X S B δ).map f).f i).hom y) = (((lowChainFunctor X S B (Fin.init δ)).map f).f j).hom (φ V J i j y)) ∧
      ∀ V, 𝔫.IsBasic S V →
        let Z T la : End (chainBoundarySequence X S B δ V).E := ((Oper.zeta X S T (kernel κ n n) la).nat _ _).app V
        ∃ (Φ : Maps r (chainBoundarySequence X S B δ V)) (op : StageLetter p R S → _), Φ.Laws p 𝔟 (deg K * n : ℕ) (Z S fun a => χ a⁻¹) (fun b => Z S fun a => (ψ b a).toAdd.val * χ a⁻¹) op {ν | ν.T = S}
          {ν | ν.T = S ∧ RankOneChains.IsPolar p S fun a => Ideal.Quotient.mk 𝔟 (ν.la a * χ a)} bound (φ V) ∧
          ∀ ν, (op ν).E = Z ν.T (bdLetter κ ν.T χ ν.la) ∧ (op ν).W = ((Oper.zeta X S ν.T (kernel κ _ _) ν.la).nat _ _).app V := by
  obtain ⟨Bd, hBd⟩ := ArtinAllFieldsProofs.StageKoszulMapReduction.bridge_fromE (q := q) (r := r) X 𝔫 pos s (ArtinAllFieldsProofs.StageKoszulMapReduction.hP_final X 𝔫 pos s)
  refine ⟨ArtinAllFieldsProofs.StageKoszulMapReduction.wordDegreeBound n r Bd (deg K), fun R _ _ _ κ S δ χ u τ ψ 𝔟 hδ hs ba cl co ord root ne hp hb => ?_⟩
  obtain ⟨φ, kos, nat, hbr⟩ := hBd R κ S δ χ u τ ψ 𝔟 hδ hs ba cl ord root ne hp hb
  refine ⟨φ, kos, nat, fun V hV => ?_⟩
  obtain ⟨br⟩ := hbr V hV
  obtain ⟨Φ, op, L, hop⟩ := ArtinAllFieldsProofs.StageKoszulMapReduction.koszulMapLaws_of_comparison X 𝔫 κ S δ χ u τ ψ 𝔟 Bd hδ ba cl co ne hp V (φ V) br
    StageLetter.T StageLetter.la (fun ν => ν.lev) (fun ν => ν.le) (fun ν => ν.cls)
  exact ⟨Φ, op, ⟨⟨L.split, L.augmentation_compatibility, L.Theta_isChainMap, L.m_isChainMap, L.iZero_isChainMap, L.cap_isChainMap, L.cap_incl, L.cap_proj, L.Θ_incl, L.proj_m, L.i₀_Z, L.mirror, L.root,
    L.op_aug, L.op_capB, L.op_i₀, L.op_capX⟩, L.cap_comm, L.kos, L.ends, L.pole, L.one, L.two⟩, hop⟩

end ArtinAllFields.EF.BlockStep₂
