import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.EigenformModP
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.LocalDecomposition
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

theorem not_mem_badPlaces_conjTransposeFrame (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) : ∀ w, w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB := by
  intro w; simp [UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame]

theorem frameLocalDescription_conjTransposeFrame (hD : SplitPlaceDecomposition) (hn : 1 ≤ n) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) : FrameLocalDescription (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) where
  gl_j w hw hc := (hD k n unr so w hw hn hc).1
  off w hw hc := (hD k n unr so w hw hn hc).2.1
  mul w hw hc := (hD k n unr so w hw hn hc).2.2.1
  split w hw hc := (hD k n unr so w hw hn hc).2.2.2.2.1

theorem exists_half {p : ℕ} (hp : p ≠ 0) {W₀ : Finset (Pl k)}
    (hW : ∀ w ∈ W₀, (p : 𝓞 k) ∈ w.asIdeal ∧ cP w ∉ W₀) (hc : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w) :
    ∃ P : Finset (Pl k), IsHalf p W₀ P := by
  have hfin : {w : Pl k | (p : 𝓞 k) ∈ w.asIdeal}.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 k)}) ?_).subset fun w hw => ?_
    · simp [hp]
    · exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)
  let good : Pl k → Prop := fun w => w ∈ W₀ ∨ (cP w ∉ W₀ ∧ WellOrderingRel w (cP w))
  refine ⟨hfin.toFinset.filter good, ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩⟩
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, good] at hw ⊢
    refine ⟨hw.1, fun h => ?_⟩
    rcases hw.2 with h0 | ⟨h0, h1⟩
    · rcases h.2 with h2 | ⟨h2, -⟩
      · exact (hW w h0).2 h2
      · exact h2 (by rwa [UnitaryLift.conjPlace_conjPlace₆])
    · rcases h.2 with h2 | ⟨-, h3⟩
      · exact h0 h2
      · rw [UnitaryLift.conjPlace_conjPlace₆] at h3
        exact asymm h1 h3
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, good, UnitaryLift.conjPlace_conjPlace₆]
    by_cases h0 : w ∈ W₀
    · exact Or.inl ⟨hw, Or.inl h0⟩
    by_cases h1 : cP w ∈ W₀
    · exact Or.inr ⟨(UnitarySimilitudeShimura.E.nat_mem_cPl w p).2 hw, Or.inl h1⟩
    rcases trichotomous_of WellOrderingRel w (cP w) with h | h | h
    · exact Or.inl ⟨hw, Or.inr ⟨h1, h⟩⟩
    · exact absurd h.symm (hc w hw)
    · exact Or.inr ⟨(UnitarySimilitudeShimura.E.nat_mem_cPl w p).2 hw, Or.inr ⟨h0, h⟩⟩
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, good]
    exact ⟨(hW w hw).1, Or.inl hw⟩

theorem modEig_of (hD : SplitPlaceDecomposition) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ)
    {κ : ℕ} (l : UnitaryBaseChange.AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) {w₁ : Pl k} {W₀ P : Finset (Pl k)} (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB)
    {E : LocalLiftingRing.Cf p} {dξ : ℕ} {ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)}
    {e : Fin dξ ≃ ((j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I) → Fin (l.d j))}
    {Y : GL ((j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I) → Fin (l.d j)) ℂ} {Δ : Subgroup (UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))} {g₀ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)}
    (hn : 1 ≤ n) (hκ : 0 < κ) (hdvd : 2 * (p ^ 2 - 1) ∣ κ)
    (hsp : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w ∧ SymplecticTransfer.qv w = p ^ 2 ∧ ∃ ζ : Fv k w, IsPrimitiveRoot ζ p)
    (hw₁ : (p : 𝓞 k) ∈ w₁.asIdeal) (C : IsPadicCoefficientSystem unr so ι κ l W₀ E ξ e Y) (G : RationalAbelianPGroupData (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) p Δ g₀)
    (half : IsHalf p W₀ P) (iwa : HasIwasawaDecomposition (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) p P) (M : IntegralHighestWeightModel (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) κ W₀ P ξ)
    (hFin : HasFinitelyManyLevelClasses (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁) (hPicZeroTorsionFree : RationalPointsActFreely (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁)
    (hTE : ∀ η : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p), TopEq (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) κ W₀ η)
    (hTC : ∀ η : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p),
      TopComm (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁ κ W₀ η) :
    ∃ f, IsPadicFormOfLevel (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁ ξ f ∧ (∀ g r, f g r ∈ LocalLiftingRing.OE E) ∧ (∃ g r, ‖f g r‖ = 1) ∧
      ∀ (b : Pl k × ℕ) (hb : b.1 ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (J : Finset (GLv (Fin (2 * n + 1)) b.1)),
        OkD (n := n) p W₀ w₁ b → IsHeckeCosetRepresentatives W₀ b.1 b.2 J →
          ∃ c : AutomorphyLiftingStatement.Ql p, (b.1 ∉ W₀ → c = (J.card : AutomorphyLiftingStatement.Ql p)) ∧ (b.1 ∈ W₀ → ‖c‖ = 1) ∧
            ∀ g r, ‖PadicHeckeOperator₂ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) κ W₀ ξ b hb J f g r - c * f g r‖ < 1 := by
  have hp := (Fact.out : p.Prime).two_le
  have h2 : 2 ≤ κ := by
    have h4 : 2 ≤ 2 * (p ^ 2 - 1) := by
      have : 4 ≤ p ^ 2 := by nlinarith
      omega
    exact h4.trans (Nat.le_of_dvd hκ hdvd)
  let A : PGroupSetting (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) p κ W₀ P w₁ ξ Δ g₀ :=
    { hS := not_mem_badPlaces_conjTransposeFrame unr so
      dec := frameLocalDescription_conjTransposeFrame hD hn unr so
      half := half
      iwasawaDecomposition₄ := iwa
      M := M
      split := fun w hw => (hsp w hw).1
      w₁p := hw₁
      qp := fun w hw => by rw [(hsp w hw).2.1]
      two_le := h2
      pg := G
      free := hPicZeroTorsionFree }
  refine A.modEig hFin (hTE _) (hTC _) (hTE _) E (fun u hu r s => C.int u hu r s) (fun b c hc r s => ?_)
  obtain ⟨hcc, -, -, hi, hor⟩ := A.operator_place_conditions b
  by_cases hW : b.w ∈ W₀
  · obtain ⟨x, hx, y, hy, ec⟩ := b.reps.1 c hc
    rw [ec, if_pos hW, sc, if_pos hW]
    exact C.w0 b.w hW (A.hS b.w) b.i hi x hx y hy r s
  · have hq : (p : 𝓞 k) ∉ b.w.asIdeal := hor.resolve_left hW
    rw [sc, if_neg hW, one_mul, C.coefficientTrivialAwayFromP _ (fun u hu => A.dec.off b.w (A.hS b.w) hcc c u (fun e => hq (e ▸ hu))
      (fun e => hq (prime_mem_conjPlace_asIdeal_iff.1 (e ▸ hu))))]
    rw [Matrix.one_apply]
    split
    · exact one_mem _
    · exact zero_mem _

end ArtinAllFieldsProofs.ResidualEigenfunction
