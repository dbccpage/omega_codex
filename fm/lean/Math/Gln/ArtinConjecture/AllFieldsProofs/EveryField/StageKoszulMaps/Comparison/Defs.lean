import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestHypotheses
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.RankOneKoszul
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.MetaplecticCaps
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ChainFunctors
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta
variable {p n M q r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [NeZero q]

variable (X : Side p K) {B : Blk n M K}

structure Br (R : Type) [CommRing R] [Algebra ℤ_[p] R] (κ : X.KroneckerData R) (S : Set (Pl K)) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ)
    (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) (𝔟 : Ideal R) (Bd : ℕ) (V : Rep.{0} R (GroupTimesTorus n M K))
    (φ : Finset (Fin r) → ArtinAllFields.CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E) where
  (G : Type) [grp : Group G] (V' : Rep.{0} (R ⧸ 𝔟) G) (𝔅 : Set (GA K n × G × (R ⧸ 𝔟)))
  H : Hyp n (R ⧸ 𝔟) X S
  hH : H = ⟨V', indSub 𝔅 V', ∅, ∅⟩
  off : ∀ a : GA K n, (part Sᶜ a, 1, 1) ∈ 𝔅
  fine : ∀ b ∈ 𝔅, ∃ g t, (⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩ : Blk (n + 1) M K).IsTri X (levi (part S b.1, 1)) g t ∧
    g ∈ cong (p * q ^ 2) K M ∧ ∃ s, t = s ^ q
  κ' : X.KroneckerData (R ⧸ 𝔟)
  km : IsKroneckerKernelImage (Ideal.Quotient.mk 𝔟) κ κ'
  modp : FrameConstruction.Modp H u 0 τ ψ
  low : ExactAbove H.low.Ch Bd
  control : ∃ b, ExactAbove (H.high 1 {true}).Ch b
  E : FrameConstruction.Red H.low.Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).E
  Y : FrameConstruction.Red (H.high 1 {true}).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).X
  W : FrameConstruction.Red (H.high 1 .univ).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).W
  Bf : FrameConstruction.Red (H.edge 1 false).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).B
  incl : FrameConstruction.Rep Bf W 0 (ArtinAllFields.CyclicPatchedModules.mat (chainBoundarySequence X S B δ V).incl) (FrameConstruction.endIn H 1 false)
  proj : FrameConstruction.Rep W Y 0 (ArtinAllFields.CyclicPatchedModules.mat (chainBoundarySequence X S B δ V).proj) (inc (H.high 1 .univ) (H.high 1 {true}))
  split : ArtinAllFields.CyclicPatchedModules.IsSplit (chainBoundarySequence X S B δ V).incl (chainBoundarySequence X S B δ V).proj
  zE : ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
    FrameConstruction.Rep E E 0 (ArtinAllFields.CyclicPatchedModules.mat (((Oper.zeta X S T (kernel κ n n) la).nat _ _).app V)) (X.zeta T (kernel κ' n n) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) H.low)
  zW : ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
    FrameConstruction.Rep W W 0 (ArtinAllFields.CyclicPatchedModules.mat (((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V))
      (X.zeta T (kernel κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) (H.high 1 .univ))
  zY : ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
    FrameConstruction.Rep Y Y 0 (ArtinAllFields.CyclicPatchedModules.mat (((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V))
      (X.zeta T (kernel κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) (H.high 1 {true}))
  zProj : ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
    ((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V ≫ (chainBoundarySequence X S B δ V).proj =
      (chainBoundarySequence X S B δ V).proj ≫ ((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V
  zB : ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la → ∀ z : End (chainBoundarySequence X S B δ V).B,
    z ≫ (chainBoundarySequence X S B δ V).incl = (chainBoundarySequence X S B δ V).incl ≫ ((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V →
    FrameConstruction.Rep Bf Bf 0 (ArtinAllFields.CyclicPatchedModules.mat z) (X.zeta T (kernel κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) (H.edge 1 false))
  kos : ∀ cB : ArtinAllFields.CyclicPatchedModules.Cap r → Module.End (R ⧸ 𝔟) (H.edge 1 false).Ch, FrameConstruction.EdgeCaps 0 τ cB → ∀ J : Finset (Fin r),
    ∃ (c : (R ⧸ 𝔟)ˣ) (f : (H.edge 1 false).Ch → H.low.Ch), FrameConstruction.Rep Bf E ((deg K * n : ℕ) + J.card) (φ J) f ∧
      FrameConstruction.Sim (R ⧸ 𝔟) f fun x => c.val • H.aug false (((J.sort (· ≤ ·)).map (fun a => cB (some a.succ))).prod x)

attribute [instance] Br.grp

variable {B : Blk n M K} (𝔫 : NeatLevel p B)


end ArtinAllFieldsProofs.StageKoszulMapReduction
