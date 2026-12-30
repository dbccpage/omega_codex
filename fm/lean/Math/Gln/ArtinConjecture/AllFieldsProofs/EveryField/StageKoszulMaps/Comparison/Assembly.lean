import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Reduction.InclusionOperators
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.WeightConditions
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.TwistedWeightCharacter
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta ArtinAllFieldsProofs.FineGroupModule ArtinAllFieldsProofs.StepFrameModP
variable {p n M q r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [NeZero q] (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B)

abbrev bB {R : Type} [CommRing R] [Algebra ℤ_[p] R] (S : Set (Pl K)) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (𝔟 : Ideal R) (χ : (Af K)ˣ →* Rˣ) :
    Set (GA K n × Unit × (R ⧸ 𝔟)) := {b | b.1 ∈ 𝔫.fine X S ∧ b.2.2 = wT X 𝔫 S (Fin.init δ) 𝔟 χ b.1}

abbrev hB {R : Type} [CommRing R] [Algebra ℤ_[p] R] (S : Set (Pl K)) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (𝔟 : Ideal R) (χ : (Af K)ˣ →* Rˣ)
    (ι : Type) : Hyp n (R ⧸ 𝔟) X S := ⟨ι →₀ R ⧸ 𝔟, indSub (bB X 𝔫 S δ 𝔟 χ) (.trivial (R ⧸ 𝔟) Unit (ι →₀ R ⧸ 𝔟)), ⟨∅, ∅⟩⟩

theorem koszulComparison_of_reductions {R : Type} [CommRing R] [Algebra ℤ_[p] R] (κ : X.KroneckerData R) {S : Set (Pl K)} {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ}
    {χ : (Af K)ˣ →* Rˣ} {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} {𝔟 : Ideal R} {Bd : ℕ} {ι : Type}
    {V : _root_.Rep.{0} R (GroupTimesTorus n M K)} {φ : Finset (Fin r) → ArtinAllFields.CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E}
    (off : ∀ a : GA K n, (part Sᶜ a, (1 : Unit), (1 : R ⧸ 𝔟)) ∈ bB X 𝔫 S δ 𝔟 χ)
    (fine : ∀ b ∈ bB X 𝔫 S δ 𝔟 χ, ∃ g t, (⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩ : Blk (n + 1) M K).IsTri X (levi (part S b.1, 1)) g t ∧
      g ∈ cong (p * q ^ 2) K M ∧ ∃ s, t = s ^ q)
    {κ' : X.KroneckerData (R ⧸ 𝔟)} (km : IsKroneckerKernelImage (Ideal.Quotient.mk 𝔟) κ κ') (modp : FrameConstruction.Modp (hB X 𝔫 S δ 𝔟 χ ι) u 0 τ ψ)
    (low : ExactAbove (hB X 𝔫 S δ 𝔟 χ ι).low.Ch Bd) (control : ∃ b, ExactAbove ((hB X 𝔫 S δ 𝔟 χ ι).high 1 {true}).Ch b)
    (E : FrameConstruction.Red (hB X 𝔫 S δ 𝔟 χ ι).low.Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).E)
    (Y : FrameConstruction.Red ((hB X 𝔫 S δ 𝔟 χ ι).high 1 {true}).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).X)
    (W : FrameConstruction.Red ((hB X 𝔫 S δ 𝔟 χ ι).high 1 .univ).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).W)
    (Bf : FrameConstruction.Red ((hB X 𝔫 S δ 𝔟 χ ι).edge 1 false).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).B)
    (incl : FrameConstruction.Rep Bf W 0 (ArtinAllFields.CyclicPatchedModules.mat (chainBoundarySequence X S B δ V).incl) (FrameConstruction.endIn (hB X 𝔫 S δ 𝔟 χ ι) 1 false))
    (proj : FrameConstruction.Rep W Y 0 (ArtinAllFields.CyclicPatchedModules.mat (chainBoundarySequence X S B δ V).proj) (inc ((hB X 𝔫 S δ 𝔟 χ ι).high 1 .univ) ((hB X 𝔫 S δ 𝔟 χ ι).high 1 {true})))
    (split : ArtinAllFields.CyclicPatchedModules.IsSplit (chainBoundarySequence X S B δ V).incl (chainBoundarySequence X S B δ V).proj)
    (zE : ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
      FrameConstruction.Rep E E 0 (ArtinAllFields.CyclicPatchedModules.mat (((Oper.zeta X S T (kernel κ n n) la).nat _ _).app V))
        (X.zeta T (kernel κ' n n) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) (hB X 𝔫 S δ 𝔟 χ ι).low))

    (zW : ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
      FrameConstruction.Rep W W 0 (ArtinAllFields.CyclicPatchedModules.mat (((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V))
        (X.zeta T (kernel κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) ((hB X 𝔫 S δ 𝔟 χ ι).high 1 .univ)))
    (zY : ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
      FrameConstruction.Rep Y Y 0 (ArtinAllFields.CyclicPatchedModules.mat (((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V))
        (X.zeta T (kernel κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) ((hB X 𝔫 S δ 𝔟 χ ι).high 1 {true})))
    (zProj : ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
      ((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V ≫ (chainBoundarySequence X S B δ V).proj =
        (chainBoundarySequence X S B δ V).proj ≫ ((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V)
    (zB : ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la → ∀ z : End (chainBoundarySequence X S B δ V).B,
      z ≫ (chainBoundarySequence X S B δ V).incl = (chainBoundarySequence X S B δ V).incl ≫ ((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V →
      FrameConstruction.Rep Bf Bf 0 (ArtinAllFields.CyclicPatchedModules.mat z) (X.zeta T (kernel κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) ((hB X 𝔫 S δ 𝔟 χ ι).edge 1 false)))
    (kos : ∀ cB : ArtinAllFields.CyclicPatchedModules.Cap r → Module.End (R ⧸ 𝔟) ((hB X 𝔫 S δ 𝔟 χ ι).edge 1 false).Ch, FrameConstruction.EdgeCaps 0 τ cB → ∀ J : Finset (Fin r),
      ∃ (c : (R ⧸ 𝔟)ˣ) (f : ((hB X 𝔫 S δ 𝔟 χ ι).edge 1 false).Ch → (hB X 𝔫 S δ 𝔟 χ ι).low.Ch), FrameConstruction.Rep Bf E ((deg K * n : ℕ) + J.card) (φ J) f ∧
        FrameConstruction.Sim (R ⧸ 𝔟) f fun x => c.val • (hB X 𝔫 S δ 𝔟 χ ι).aug false (((J.sort (· ≤ ·)).map (fun a => cB (some a.succ))).prod x)) :
    Nonempty (Br X R κ S δ χ u τ ψ 𝔟 Bd V φ) :=
  ⟨⟨Unit, .trivial (R ⧸ 𝔟) Unit (ι →₀ R ⧸ 𝔟), bB X 𝔫 S δ 𝔟 χ, hB X 𝔫 S δ 𝔟 χ ι, rfl, off, fine, κ', km, modp, low, control,
    E, Y, W, Bf, incl, proj, split, zE, zW, zY, zProj, zB, kos⟩⟩


theorem low_reduction_comm_zeta {R : Type} [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] {S : Set (Pl K)} (κ : X.KroneckerData R) (pos : n ≠ 0) {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {χ : (Af K)ˣ →* Rˣ}
    (cl : IsClassFn S χ) (𝔟 : Ideal R) (ι : Type) {V : _root_.Rep.{0} R (GroupTimesTorus n M K)} (e : V ≅ 𝔫.basic R S (ι →₀ R)) {κ' : X.KroneckerData (R ⧸ 𝔟)}
    (km : IsKroneckerKernelImage (Ideal.Quotient.mk 𝔟) κ κ') {χ₁ : (Af K)ˣ →* Rˣ} {χ₂ : (Af K)ˣ →* (R ⧸ 𝔟)ˣ} {π₂ : Submodule (R ⧸ 𝔟) (GA K n → (ι →₀ R ⧸ 𝔟))}
    (q : FrameConstruction.Quo (hypT n R X S (ι →₀ R) (piTw X S S χ (piZero X 𝔫 S R (ι →₀ R) (blockDiagonalScalar X 𝔫 S (Fin.init δ))))) (hypT n (R ⧸ 𝔟) X S (ι →₀ R ⧸ 𝔟) π₂)
      χ₁ χ₂ (mapRangeSL ι (Ideal.Quotient.mk 𝔟)))
    (hπ : π₂ = piZero X 𝔫 S (R ⧸ 𝔟) (ι →₀ R ⧸ 𝔟) (wT X 𝔫 S (Fin.init δ) 𝔟 χ)) :
    ∃ E : FrameConstruction.Red (hB X 𝔫 S δ 𝔟 χ ι).low.Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).E,
      ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
        FrameConstruction.Rep E E 0 (ArtinAllFields.CyclicPatchedModules.mat (((Oper.zeta X S T (kernel κ n n) la).nat _ _).app V))
          (X.zeta T (kernel κ' n n) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) (hB X 𝔫 S δ 𝔟 χ ι).low) := by
  subst hπ
  exact twisted_low_reduction_comm_zeta X 𝔫 κ pos hδ cl 𝔟 ι e km q


theorem comparisonHyp_modp_and_exactAbove (pos : n ≠ 0) (s : ℕ) : ∃ Bd : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (S : Set (Pl K))
    (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ) (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K)
    (𝔟 : Ideal R) (ι : Type), IsChar p S δ → IsLocallyConstant χ → S.ncard ≤ s → IsBasis S u 0 τ ψ → 𝔟 ≠ ⊤ → (p : R) ∈ 𝔟 →
    (∀ a : GA K n, (part Sᶜ a, (1 : Unit), (1 : R ⧸ 𝔟)) ∈ bB X 𝔫 S δ 𝔟 χ) ∧
    (∀ b ∈ bB X 𝔫 S δ 𝔟 χ, ∃ g t, (⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩ : Blk (n + 1) M K).IsTri X (levi (part S b.1, 1)) g t ∧
      g ∈ cong (p * q ^ 2) K M ∧ ∃ s, t = s ^ q) ∧
    FrameConstruction.Modp (hB X 𝔫 S δ 𝔟 χ ι) u 0 τ ψ ∧ ExactAbove (hB X 𝔫 S δ 𝔟 χ ι).low.Ch Bd ∧ ∃ b, ExactAbove ((hB X 𝔫 S δ 𝔟 χ ι).high 1 {true}).Ch b := by
  obtain ⟨Bd, h⟩ := hyp_wT (r := r) (q := q) X 𝔫 pos s
  exact ⟨Bd, fun R _ _ _ S δ χ u τ ψ 𝔟 ι hδ hχ hs ba ne hp => h R S δ χ u τ ψ 𝔟 ι hδ hχ hs ba ne hp⟩


theorem low_reduction_comm_zeta_unconditional {R : Type} [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (κ : X.KroneckerData R) (pos : n ≠ 0) {S : Set (Pl K)}
    {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {χ : (Af K)ˣ →* Rˣ} (cl : IsClassFn S χ) (𝔟 : Ideal R) (ι : Type)
    {V : _root_.Rep.{0} R (GroupTimesTorus n M K)} (e : V ≅ 𝔫.basic R S (ι →₀ R)) {κ' : X.KroneckerData (R ⧸ 𝔟)} (km : IsKroneckerKernelImage (Ideal.Quotient.mk 𝔟) κ κ') :
    ∃ E : FrameConstruction.Red (hB X 𝔫 S δ 𝔟 χ ι).low.Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).E,
      ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
        FrameConstruction.Rep E E 0 (ArtinAllFields.CyclicPatchedModules.mat (((Oper.zeta X S T (kernel κ n n) la).nat _ _).app V))
          (X.zeta T (kernel κ' n n) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) (hB X 𝔫 S δ 𝔟 χ ι).low) := by
  have hδ' : IsChar p S (Fin.init δ) := ⟨hδ.lev, hδ.nil, fun i => hδ.smooth i.castSucc⟩
  have q := quo_core_gen X 𝔫 pos hδ.lev le_rfl hδ' cl ι (Ideal.Quotient.mk 𝔟) Ideal.Quotient.mk_surjective (χ := 1)
    (IsLocallyConstant.of_constant _ fun _ _ => by simp) (fun _ => by simp)
  exact low_reduction_comm_zeta X 𝔫 κ pos hδ cl 𝔟 ι e km q (twisted_module_eq_piZero X 𝔫 𝔟 (Fin.init δ) χ cl.smooth hδ.nil fun i => hδ.smooth i.castSucc)


def Pieces {R : Type} [CommRing R] [Algebra ℤ_[p] R] (κ : X.KroneckerData R) (S : Set (Pl K)) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ)
    (τ : Fin (r + 1) → Chr q K) (𝔟 : Ideal R) (ι : Type) (V : _root_.Rep.{0} R (GroupTimesTorus n M K))
    (φ : Finset (Fin r) → ArtinAllFields.CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E) (κ' : X.KroneckerData (R ⧸ 𝔟))
    (E : FrameConstruction.Red (hB X 𝔫 S δ 𝔟 χ ι).low.Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).E) : Prop :=
  ∃ (Y : FrameConstruction.Red ((hB X 𝔫 S δ 𝔟 χ ι).high 1 {true}).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).X)
    (W : FrameConstruction.Red ((hB X 𝔫 S δ 𝔟 χ ι).high 1 .univ).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).W)
    (Bf : FrameConstruction.Red ((hB X 𝔫 S δ 𝔟 χ ι).edge 1 false).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).B),
    FrameConstruction.Rep Bf W 0 (ArtinAllFields.CyclicPatchedModules.mat (chainBoundarySequence X S B δ V).incl) (FrameConstruction.endIn (hB X 𝔫 S δ 𝔟 χ ι) 1 false) ∧
    FrameConstruction.Rep W Y 0 (ArtinAllFields.CyclicPatchedModules.mat (chainBoundarySequence X S B δ V).proj) (inc ((hB X 𝔫 S δ 𝔟 χ ι).high 1 .univ) ((hB X 𝔫 S δ 𝔟 χ ι).high 1 {true})) ∧
    (∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
      FrameConstruction.Rep W W 0 (ArtinAllFields.CyclicPatchedModules.mat (((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V))
        (X.zeta T (kernel κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) ((hB X 𝔫 S δ 𝔟 χ ι).high 1 .univ))) ∧
    (∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
      FrameConstruction.Rep Y Y 0 (ArtinAllFields.CyclicPatchedModules.mat (((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V))
        (X.zeta T (kernel κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) ((hB X 𝔫 S δ 𝔟 χ ι).high 1 {true}))) ∧
    (∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la → ∀ z : End (chainBoundarySequence X S B δ V).B,
      z ≫ (chainBoundarySequence X S B δ V).incl = (chainBoundarySequence X S B δ V).incl ≫ ((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V →
      FrameConstruction.Rep Bf Bf 0 (ArtinAllFields.CyclicPatchedModules.mat z) (X.zeta T (kernel κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) ((hB X 𝔫 S δ 𝔟 χ ι).edge 1 false))) ∧
    (∀ cB : ArtinAllFields.CyclicPatchedModules.Cap r → Module.End (R ⧸ 𝔟) ((hB X 𝔫 S δ 𝔟 χ ι).edge 1 false).Ch, FrameConstruction.EdgeCaps 0 τ cB → ∀ J : Finset (Fin r),
      ∃ (c : (R ⧸ 𝔟)ˣ) (f : ((hB X 𝔫 S δ 𝔟 χ ι).edge 1 false).Ch → (hB X 𝔫 S δ 𝔟 χ ι).low.Ch), FrameConstruction.Rep Bf E ((deg K * n : ℕ) + J.card) (φ J) f ∧
        FrameConstruction.Sim (R ⧸ 𝔟) f fun x => c.val • (hB X 𝔫 S δ 𝔟 χ ι).aug false (((J.sort (· ≤ ·)).map (fun a => cB (some a.succ))).prod x))

theorem nonempty_koszulComparisonData {R : Type} [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (κ : X.KroneckerData R) (pos : n ≠ 0) {S : Set (Pl K)}
    {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} {χ : (Af K)ˣ →* Rˣ} {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K}
    {𝔟 : Ideal R} {Bd : ℕ} (hδ : IsChar p S δ) (cl : IsClassFn S χ)
    (facts : (∀ ι : Type, (∀ a : GA K n, (part Sᶜ a, (1 : Unit), (1 : R ⧸ 𝔟)) ∈ bB X 𝔫 S δ 𝔟 χ) ∧
      (∀ b ∈ bB X 𝔫 S δ 𝔟 χ, ∃ g t, (⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩ : Blk (n + 1) M K).IsTri X (levi (part S b.1, 1)) g t ∧
        g ∈ cong (p * q ^ 2) K M ∧ ∃ s, t = s ^ q) ∧
      FrameConstruction.Modp (hB X 𝔫 S δ 𝔟 χ ι) u 0 τ ψ ∧ ExactAbove (hB X 𝔫 S δ 𝔟 χ ι).low.Ch Bd ∧ ∃ b, ExactAbove ((hB X 𝔫 S δ 𝔟 χ ι).high 1 {true}).Ch b))
    {V : _root_.Rep.{0} R (GroupTimesTorus n M K)} (hV : 𝔫.IsBasic S V) (φ : Finset (Fin r) → ArtinAllFields.CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E)
    (pieces : ∀ ι (κ' : X.KroneckerData (R ⧸ 𝔟)) E, Pieces X 𝔫 κ S δ χ τ 𝔟 ι V φ κ' E) :
    Nonempty (Br X R κ S δ χ u τ ψ 𝔟 Bd V φ) := by
  obtain ⟨ι, ⟨e⟩⟩ := hV
  obtain ⟨κ', km⟩ := exists_quotient_kernels κ 𝔟
  obtain ⟨off, fine, modp, low, control⟩ := facts ι
  obtain ⟨E, zE⟩ := low_reduction_comm_zeta_unconditional X 𝔫 κ pos hδ cl 𝔟 ι e km
  obtain ⟨Y, W, Bf, incl, proj, zW, zY, zB, kos⟩ := pieces ι κ' E
  exact koszulComparison_of_reductions X 𝔫 κ off fine km modp low control E Y W Bf incl proj (split_basic X 𝔫 pos hδ ⟨ι, ⟨e⟩⟩) zE zW zY
    (fun T la _ _ _ => operator_comm_sqn_proj X B δ hδ.lev (Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la) V) zB kos


def PiecesE {R : Type} [CommRing R] [Algebra ℤ_[p] R] (κ : X.KroneckerData R) (S : Set (Pl K)) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ)
    (τ : Fin (r + 1) → Chr q K) (𝔟 : Ideal R) (ι : Type) (V : _root_.Rep.{0} R (GroupTimesTorus n M K))
    (φ : Finset (Fin r) → ArtinAllFields.CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E) (κ' : X.KroneckerData (R ⧸ 𝔟)) : Prop :=
  ∃ E : FrameConstruction.Red (hB X 𝔫 S δ 𝔟 χ ι).low.Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).E,
    (∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
      FrameConstruction.Rep E E 0 (ArtinAllFields.CyclicPatchedModules.mat (((Oper.zeta X S T (kernel κ n n) la).nat _ _).app V))
        (X.zeta T (kernel κ' n n) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) (hB X 𝔫 S δ 𝔟 χ ι).low)) ∧
    Pieces X 𝔫 κ S δ χ τ 𝔟 ι V φ κ' E

theorem of_piecesE {R : Type} [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (κ : X.KroneckerData R) (pos : n ≠ 0) {S : Set (Pl K)}
    {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} {χ : (Af K)ˣ →* Rˣ} {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K}
    {𝔟 : Ideal R} {Bd : ℕ} (hδ : IsChar p S δ)
    (facts : (∀ ι : Type, (∀ a : GA K n, (part Sᶜ a, (1 : Unit), (1 : R ⧸ 𝔟)) ∈ bB X 𝔫 S δ 𝔟 χ) ∧
      (∀ b ∈ bB X 𝔫 S δ 𝔟 χ, ∃ g t, (⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩ : Blk (n + 1) M K).IsTri X (levi (part S b.1, 1)) g t ∧
        g ∈ cong (p * q ^ 2) K M ∧ ∃ s, t = s ^ q) ∧
      FrameConstruction.Modp (hB X 𝔫 S δ 𝔟 χ ι) u 0 τ ψ ∧ ExactAbove (hB X 𝔫 S δ 𝔟 χ ι).low.Ch Bd ∧ ∃ b, ExactAbove ((hB X 𝔫 S δ 𝔟 χ ι).high 1 {true}).Ch b))
    {V : _root_.Rep.{0} R (GroupTimesTorus n M K)} (hV : 𝔫.IsBasic S V) (φ : Finset (Fin r) → ArtinAllFields.CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E)
    (pieces : ∀ ι (κ' : X.KroneckerData (R ⧸ 𝔟)), IsKroneckerKernelImage (Ideal.Quotient.mk 𝔟) κ κ' → (Nonempty (V ≅ 𝔫.basic R S (ι →₀ R))) →
      PiecesE X 𝔫 κ S δ χ τ 𝔟 ι V φ κ') :
    Nonempty (Br X R κ S δ χ u τ ψ 𝔟 Bd V φ) := by
  obtain ⟨ι, ⟨e⟩⟩ := hV
  obtain ⟨κ', km⟩ := exists_quotient_kernels κ 𝔟
  obtain ⟨off, fine, modp, low, control⟩ := facts ι
  obtain ⟨E, zE, Y, W, Bf, incl, proj, zW, zY, zB, kos⟩ := pieces ι κ' km ⟨e⟩
  exact koszulComparison_of_reductions X 𝔫 κ off fine km modp low control E Y W Bf incl proj (split_basic X 𝔫 pos hδ ⟨ι, ⟨e⟩⟩) zE zW zY
    (fun T la _ _ _ => operator_comm_sqn_proj X B δ hδ.lev (Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la) V) zB kos

end ArtinAllFieldsProofs.StageKoszulMapReduction
