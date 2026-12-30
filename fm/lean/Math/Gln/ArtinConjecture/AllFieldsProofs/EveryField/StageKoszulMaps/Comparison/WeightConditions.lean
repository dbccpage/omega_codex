import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.WeightCharacter
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.QuotientConditions
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.OrderDivides
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.EndSplitting
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta
variable {p n M q r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [NeZero q]
variable (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B)

theorem hyp_w (pos : n ≠ 0) (s : ℕ) : ∃ Bd : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (S : Set (Pl K))
    (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) (𝔟 : Ideal R) (ι : Type),
    IsChar p S δ → S.ncard ≤ s → IsBasis S u 0 τ ψ → 𝔟 ≠ ⊤ → (p : R) ∈ 𝔟 →
    let 𝔅 : Set (GA K n × Unit × (R ⧸ 𝔟)) := {b | b.1 ∈ 𝔫.fine X S ∧ b.2.2 = wB X 𝔫 S (Fin.init δ) 𝔟 b.1}
    let H : Hyp n (R ⧸ 𝔟) X S := ⟨ι →₀ R ⧸ 𝔟, indSub 𝔅 (.trivial (R ⧸ 𝔟) Unit (ι →₀ R ⧸ 𝔟)), ∅, ∅⟩
    (∀ a : GA K n, (part Sᶜ a, (1 : Unit), (1 : R ⧸ 𝔟)) ∈ 𝔅) ∧
    (∀ b ∈ 𝔅, ∃ g t, (succBlk B).IsTri X (levi (part S b.1, 1)) g t ∧ g ∈ cong (p * q ^ 2) K M ∧ ∃ s, t = s ^ q) ∧
    FrameConstruction.Modp H u 0 τ ψ ∧ ExactAbove H.low.Ch Bd ∧ ∃ b, ExactAbove (H.high 1 {true}).Ch b := by
  obtain ⟨Bd, h⟩ := hyp_facts (r := r) (q := q) X 𝔫 pos s
  refine ⟨Bd, fun R _ _ _ S δ u τ ψ 𝔟 ι hδ hs ba ne hp => ?_⟩
  exact h R S u τ ψ 𝔟 ι (wB X 𝔫 S (Fin.init δ) 𝔟) (q_dvd X 𝔫 ba) hδ.lev hs ba ne hp (wB_mul_of_mem_fine X 𝔫 (Fin.init δ) 𝔟)
    (exists_nhds_wB_eq_one X 𝔫 (Fin.init δ) 𝔟 hδ.nil fun i => hδ.smooth i.castSucc) (wB_part_compl X 𝔫 (Fin.init δ) 𝔟)


theorem split_basic {R : Type} [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (pos : n ≠ 0) {S : Set (Pl K)} {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ}
    (h : IsChar p S δ) {V : Rep.{0} R (GroupTimesTorus n M K)} (hV : 𝔫.IsBasic S V) : ArtinAllFields.CyclicPatchedModules.IsSplit (chainBoundarySequence X S B δ V).incl (chainBoundarySequence X S B δ V).proj :=
  isSplit_of_hasBlockLattices X B pos (𝔫.wild.trans h.lev.wild) h (IsBasic.hasBlockLattices_of_isBasic 𝔫 hV) (IsBasic.free 𝔫 h.lev.finite hV)

end ArtinAllFieldsProofs.StageKoszulMapReduction
