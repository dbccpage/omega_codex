import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
section gen
variable {G : Type} [Group G] (ρ : Rp G)
def hk (J : Subgroup G) (t : G) (y : ρ.Y) : ρ.Y := ∑ᶠ c ∈ UnitaryTraceComparison.dc J t, ρ.π c.out y
abbrev fx (J : Subgroup G) : Submodule ℂ ρ.Y := Representation.invariants (ρ.π.comp J.subtype)
def gen (J : Subgroup G) {X : Type} (Λ : Set X) (t : X → G) (χ : X → ℂ) : Submodule ℂ ρ.Y := Submodule.span ℂ
  {y | y ∈ fx ρ J ∧ ∀ x ∈ Λ, ∃ m : ℕ, (fun y => hk ρ J (t x) y - χ x • y)^[m] y = 0}
def IsIrreducibleSubrepresentation (N : Submodule ℂ ρ.Y) : Prop := N ≠ ⊥ ∧ (∀ g, ∀ y ∈ N, ρ.π g y ∈ N) ∧
  ∀ N' ≤ N, (∀ g, ∀ y ∈ N', ρ.π g y ∈ N') → N' = ⊥ ∨ N' = N
def trOn {Y : Type} [AddCommGroup Y] [Module ℂ Y] (X : Submodule ℂ Y) (A : Module.End ℂ Y) : ℂ :=
  if h : ∀ y ∈ X, A y ∈ X then LinearMap.trace ℂ X (A.restrict h) else 0
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section loc
variable {v : V E}
def inG : LocalOddUnitary n v →* LocalInvolutionMatrixUnits n v := (UnitaryLift.UG _).subtype
def toH (w : Ov v) : LocalInvolutionMatrixUnits n v →* GLv (Fin (2 * n + 1)) w.1 :=
  (Units.map (Matrix.reindexAlgEquiv (Fv E w.1) (Fv E w.1) (ixE n)).toMulEquiv.toMonoidHom).comp (UnitaryLift.gw w)
def nG (t : LocalInvolutionMatrixUnits n v) : LocalOddUnitary n v := Classical.epsilon fun s => inG s = twistedNorm₂ t
abbrev UnitaryLevelPullback (J : Subgroup (LocalInvolutionMatrixUnits n v)) : Subgroup (LocalOddUnitary n v) := J.comap inG
def vl (t : LocalInvolutionMatrixUnits n v) (i : Fin (2 * n + 1)) : ℤ := Classical.epsilon fun m : ℤ =>
  ‖t.val.m ((ixE n).symm i) ((ixE n).symm i)‖ = UnitaryLift.residueCardAbove v ^ (-m)
def chT (α : Fin (2 * n + 1) → ℂ) (t : LocalInvolutionMatrixUnits n v) : ℂ := ∏ i, (α i * (UnitaryLift.residueCardAbove v : ℂ) ^ ((n : ℤ) - (i : ℕ))) ^ vl t i
def ΛI (n : ℕ) (v : V E) : Set (LocalInvolutionMatrixUnits n v) := {t | Kind (IwH n v) t}
def Neg (z : Fin n → ℂˣ) : Prop := Antitone fun i => ‖uEig z i‖
def mz (z : Fin n → ℂˣ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin (2 * n + 1)) // (∀ i, σ i.rev = (σ i).rev) ∧ uEig z ∘ σ = uEig z}
def μ3 (n i : ℕ) (a a' : ℕ) (p : Fin (2 * n + 1)) : ℤ := if (p : ℕ) < i then a else if 2 * n < p + i then -a' else 0
end loc
def ForAllInertPlaces (P : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), V E → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E), UnitaryLift.Unr E → ¬ Split v → 1 ≤ n → P E n v
def ForallInertPlace (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ), V E → Prop) : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (v : V E), UnitaryLift.Unr E → ¬ Split v → 1 ≤ n → P E n v
def InertHeckeMultiplicativity : Prop := ForAllInertPlaces fun _ _ _ _ n v => (∀ g : LocalInvolutionMatrixUnits n v, g ∈ UnitarySubgroupOfUnits _ ↔ g ∈ inG.range) ∧ Function.Bijective (toH (n := n) (chosenPlaceAbove₂ v)) ∧
  IwH n v = (AutomorphicRepresentationsGL.Iw _ _).comap (toH (chosenPlaceAbove₂ v)) ∧ IntegralLevelSubgroup n v = (SymplecticTransfer.IntegralGLSubgroup _ _).comap (toH (chosenPlaceAbove₂ v)) ∧ UnitaryLevelPullback (IntegralLevelSubgroup n v) = UnitaryLift.OddUnitaryIntegralPoints n v ∧
  ∀ J (t t' : LocalInvolutionMatrixUnits n v), Kind J t → Kind J t' → Kind J (t * t') ∧ Kind J (star t)⁻¹ ∧ nG (t * t') = nG t * nG t' ∧
    nG (star t)⁻¹ = nG t ∧ (∀ (ρ : Rp (LocalInvolutionMatrixUnits n v)), ∀ y ∈ fx ρ J, hk ρ J t (hk ρ J t' y) = hk ρ J (t * t') y) ∧
    ∀ (ρ : Rp (LocalOddUnitary n v)), ∀ y ∈ fx ρ (UnitaryLevelPullback J), hk ρ (UnitaryLevelPullback J) (nG t) (hk ρ (UnitaryLevelPullback J) (nG t') y) = hk ρ (UnitaryLevelPullback J) (nG (t * t')) y
def UnitarySphericalHeckeStatement : Prop := ForallInertPlace fun _ _ _ n v => ∀ σ : Rp (LocalOddUnitary n v), SymplecticTransfer.Smooth σ.π → SymplecticTransfer.Irred σ.π → SymplecticTransfer.Admis σ.π →
  (AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) → Module.finrank ℂ (fx σ (UnitaryLift.OddUnitaryIntegralPoints n v)) = 1 ∧ ∃ z, Neg z ∧
    AutomorphicComparison.IsSubquotientRep (Submodule.span ℂ (UnitaryLift.unramifiedPrincipalSeriesInert v z)) σ ∧
    Module.finrank ℂ (gen σ (UnitaryLevelPullback (IwH n v)) (ΛI n v) nG (chT (uEig z))) = mz z ∧
    ∀ z', AutomorphicComparison.IsSubquotientRep (Submodule.span ℂ (UnitaryLift.unramifiedPrincipalSeriesInert v z')) σ → AutomorphicRepresentationsGL.ms (uEig z') = AutomorphicRepresentationsGL.ms (uEig z)) ∧
  ∀ z, Neg z → gen σ (UnitaryLevelPullback (IwH n v)) (ΛI n v) nG (chT (uEig z)) ≠ ⊥ →
    AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) ∧ AutomorphicComparison.IsSubquotientRep (Submodule.span ℂ (UnitaryLift.unramifiedPrincipalSeriesInert v z)) σ
def KHs : Prop := ForallInertPlace fun E _ _ n v => ∀ ρ : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v).1), ρ.Good → ∀ z, Neg z →
  ((∃ ψ : AddChar (Fv E (chosenPlaceAbove₂ v).1) Circle, Continuous ψ ∧ ψ ≠ 1 ∧ AutomorphicRepresentationsGL.Generic ρ ψ) →
    gen ρ (AutomorphicRepresentationsGL.Iw _ _) (ΛI n v) (toH (chosenPlaceAbove₂ v)) (chT (uEig z)) ≠ ⊥ → SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv (chosenPlaceAbove₂ v).1) (uEig z) ∧
      ∀ α, AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms (uEig z) → AutomorphicRepresentationsGL.HeckeM ρ α) ∧
  (AutomorphicRepresentationsGL.HeckeM ρ (uEig z) → SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv (chosenPlaceAbove₂ v).1) (uEig z) → ∀ (k : Module.End ℂ ρ.Y) (η : ℂ),
    (∀ x : LocalInvolutionMatrixUnits n v, k * ρ.π (toH (chosenPlaceAbove₂ v) x) = ρ.π (toH (chosenPlaceAbove₂ v) (star x)⁻¹) * k) →
    (∀ y ∈ fx ρ (SymplecticTransfer.IntegralGLSubgroup _ _), k y = η • y) →
    trOn (gen ρ (AutomorphicRepresentationsGL.Iw _ _) (ΛI n v) (toH (chosenPlaceAbove₂ v)) (chT (uEig z))) k = η * mz z)
def GenericUnramifiedUnlinked : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (w : Pl E) (N : ℕ) (ρ : Rp (GLv (Fin N) w)) α, 0 < N → ρ.Good →
  (∃ ψ : AddChar (Fv E w) Circle, Continuous ψ ∧ ψ ≠ 1 ∧ AutomorphicRepresentationsGL.Generic ρ ψ) → AutomorphicRepresentationsGL.HeckeM ρ α → SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv w) α
def InertDoubleCosetStatement : Prop := ForAllInertPlaces fun _ _ _ _ n v => ∀ i, 1 ≤ i → i ≤ n → ∃ t : ℕ × ℕ → LocalInvolutionMatrixUnits n v,
  (∀ p, toH (chosenPlaceAbove₂ v) (t p) = SymplecticTransfer.tμ _ _ (μ3 n i p.1 p.2)) ∧
  (∀ j, 1 ≤ j → ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 → Kind (PrincipalLevelSubgroup n v j) (t p)) ∧
  (∀ σ : Rp (LocalOddUnitary n v), SymplecticTransfer.Smooth σ.π → SymplecticTransfer.Admis σ.π → ∀ lam,
    UnitaryLift.IsJacquetModuleEigenvalue σ (UnitaryLift.contractedUnipotentRadical (UnitaryLift.omV (chosenPlaceAbove₂ v) n i)) (UnitaryLift.mG (UnitaryLift.tA (UnitaryLift.omV (chosenPlaceAbove₂ v) n i))) lam → ∃ j₀, ∀ j ≥ j₀,
    ∃ (y : σ.Y) (χ : LocalInvolutionMatrixUnits n v → ℂ), y ≠ 0 ∧ y ∈ fx σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v j)) ∧
      (∀ x ∈ Subsemigroup.closure ({t (1, 1), (star (t (1, 1)))⁻¹} : Set (LocalInvolutionMatrixUnits n v)), χ x ≠ 0 ∧
        hk σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v j)) (nG x) y = χ x • y) ∧
      ‖χ (t (1, 1))‖ = (‖lam‖ / UnitaryLift.δG (UnitaryLift.omV (chosenPlaceAbove₂ v) n i) ^ 2) ^ 2) ∧
  (∀ ρ : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v).1), SymplecticTransfer.Smooth ρ.π → ∀ j, 1 ≤ j → ∀ y c, y ≠ 0 → c ≠ 0 →
    y ∈ fx ρ ((PrincipalLevelSubgroup n v j).map (toH (chosenPlaceAbove₂ v))) → hk ρ ((PrincipalLevelSubgroup n v j).map (toH (chosenPlaceAbove₂ v))) (toH (chosenPlaceAbove₂ v) (t (1, 1))) y = c • y →
    UnitaryLift.IsJacquetModuleEigenvalue ρ (SymplecticTransfer.unipotentRadicalGL (μ3 n i 1 1) _) (SymplecticTransfer.tμ _ _ (μ3 n i 1 1)) (c * (SymplecticTransfer.δnh (chosenPlaceAbove₂ v).1 (μ3 n i 1 1) : ℂ) ^ 2)) ∧
  SymplecticTransfer.δnh (chosenPlaceAbove₂ v).1 (μ3 n i 1 1) = UnitaryLift.δG (UnitaryLift.omV (chosenPlaceAbove₂ v) n i) ^ 2
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
section glob
def IsSplitLocalComponent₂ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y) (w : Pl E) (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) : Prop := SymplecticTransfer.Smooth ρ.π ∧ SymplecticTransfer.Irred ρ.π ∧
  ∃ j : ρ.Y →ₗ[ℂ] M.Y, j ≠ 0 ∧ (∀ y, j y ∈ N) ∧ ∀ g : FiniteAdelicUnitaryGroup₃ E 𝔅, (∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1) →
    ∀ y, j (ρ.π (prW w g.1) y) = M.π g (j y)
def IsUnitsLocalComponent (M : Rp (FiniteAdelicUnits₃ E 𝔅)) (N : Submodule ℂ M.Y) (w : Pl E) (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) : Prop := SymplecticTransfer.Smooth ρ.π ∧ SymplecticTransfer.Irred ρ.π ∧
  ∃ j : ρ.Y →ₗ[ℂ] M.Y, j ≠ 0 ∧ (∀ y, j y ∈ N) ∧ ∀ x : FiniteAdelicUnits₃ E 𝔅, (∀ u, u ≠ w → prW u x = 1) →
    ∀ y, j (ρ.π (prW w x) y) = M.π x (j y)
variable (Z : Fr E n 𝔅)
def IsInertLocalComponent (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y) {v : V E} (hv : ¬ Split v) (σ : Rp (LocalOddUnitary n v)) : Prop :=
  SymplecticTransfer.Smooth σ.π ∧ SymplecticTransfer.Irred σ.π ∧ ∃ j : σ.Y →ₗ[ℂ] M.Y, j ≠ 0 ∧ (∀ y, j y ∈ N) ∧
    ∀ (g : FiniteAdelicUnitaryGroup₃ E 𝔅) (s : LocalOddUnitary n v), (∀ u ∉ v.1, prW u g.1 = 1) → Z.prI hv g.1 = inG s → ∀ y, j (σ.π s y) = M.π g (j y)
def nF (x : FiniteAdelicUnits₃ E 𝔅) : FiniteAdelicUnitaryGroup₃ E 𝔅 := Classical.epsilon fun s => s.1 = twistedNorm₂ x
variable {Z}
structure Sg (L : FrameLevel₂ Z) (Λ : Set (FiniteAdelicUnits₃ E 𝔅)) : Prop where
  ne : Λ.Nonempty
  mul : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ Λ
  st : ∀ x ∈ Λ, (star x)⁻¹ ∈ Λ
  spl : ∀ x ∈ Λ, ∀ w, cP w ≠ w → prW w x = 1
  kind : ∀ x ∈ Λ, ∀ v (hv : ¬ Split v), Kind (L.Jv v) (Z.prI hv x)
variable {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E}
def LevelTestFunction.f₀ (τ : LevelTestFunction L W) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) : ℂ := if ∀ v (hv : ¬ Split v), Z.prI hv g.1 ∈ L.Jv v then τ.F g.1 else 0
def LevelTestFunction.φ₀ (τ : LevelTestFunction L W) (x : FiniteAdelicUnits₃ E 𝔅) : ℂ := if ∀ w ∉ W.W, prW w x ∈ L.Jw w then τ.F x else 0
def okT (u : Pl E) (c : Finset (Pl E)) (L : FrameLevel₂ Z) (τ : LevelTestFunction L W) : Prop := τ.Reg u ∧ ∀ w ∈ c, τ.Cusp w
end glob
def AllId (P : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅) (W : UnitaryTraceComparison.Half E) (u : Pl E) (c : Finset (Pl E))
    (MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (MH : Rp (FiniteAdelicUnits₃ E 𝔅)), Module.End ℂ MH.Y → ℂ → Prop) : Prop :=
  AllF fun E _ _ _ n 𝔅 _ _ _ _ _ _ Z => 1 ≤ n → ∀ W u c MG MH I a, Ident Z W (okT u c) MG MH I a → P E n 𝔅 Z W u c MG MH I a
def GenEigenspaceTraceIdentity : Prop := Soft → AdelicMatchingOfLocalMatching → InertPointwiseMatching → InertHeckeMultiplicativity → AllId fun E _ _ _ n 𝔅 _ _ _ _ _ Z W u c MG MH I a =>
  ∀ (μG : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅)) (μH : Measure (FiniteAdelicUnits₃ E 𝔅)), μG.IsHaarMeasure → μH.IsHaarMeasure →
  ∀ (L : FrameLevel₂ Z) Λ (χ : FiniteAdelicUnits₃ E 𝔅 → ℂ), Sg L Λ → (∀ x ∈ Λ, χ x ≠ 0 ∧ χ (star x)⁻¹ = χ x ∧ ∀ y ∈ Λ, χ (x * y) = χ x * χ y) →
  ∀ τ : LevelTestFunction L W, okT u c L τ → a * μH.real L.J * trOn (gen MG L.U Λ nF χ) (SimpleTraceFormula.opR μG MG τ.f₀) =
    μG.real L.U * trOn (gen MH L.J Λ id χ) (I * SimpleTraceFormula.opR μH MH τ.φ₀)
def FiniteLevelAscent : Prop := Soft → AdelicMatchingOfLocalMatching → InertPointwiseMatching → InertHeckeMultiplicativity → GenEigenspaceTraceIdentity → AllId fun E _ _ _ n 𝔅 _ _ _ _ _ Z W u c MG MH I a => u ∈ W.W → ∀ hu : u ∉ Z.SB,
  ∀ (L : FrameLevel₂ Z) Λ (χ : FiniteAdelicUnits₃ E 𝔅 → ℂ), Sg L Λ → (∀ x ∈ Λ, χ x ≠ 0 ∧ χ (star x)⁻¹ = χ x ∧ ∀ y ∈ Λ, χ (x * y) = χ x * χ y) →
  L.Jw u = (AutomorphicRepresentationsGL.Iw u _).comap (Z.gl hu) → ∀ N, IsIrreducibleSubrepresentation MG N → N ⊓ gen MG L.U Λ nF χ ≠ ⊥ →
  ∀ (S : Finset (Pl E)) (ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ), u ∉ S → c ⊆ S → (∀ w ∈ S, w ∈ W.W ∧ IsSplitLocalComponent₂ MG N w (ρ w)) →
  (∀ w ∈ c, ∃ (hw : w ∉ Z.SB) (σ : Rp (GLv (Fin (2 * n + 1)) w)), AutomorphicRepresentationsGL.SC σ ∧ AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) ⟨σ.Y, σ.π.comp (Z.gl hw)⟩) →
  ∃ N', IsIrreducibleSubrepresentation MH N' ∧ N' ⊓ gen MH L.J Λ id χ ≠ ⊥ ∧ (∀ w ∈ S, IsUnitsLocalComponent MH N' w (ρ w)) ∧
    ∃ k : MH.Y →ₗ[ℂ] MH.Y, (∀ y ∈ N', k y ∈ N' ∧ ∀ x, k (MH.π x y) = MH.π (star x)⁻¹ (k y)) ∧ ∃ y ∈ N', k y ≠ 0
end UnitaryBaseChange
end
end
section
open scoped Classical
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
noncomputable section
namespace UnitaryBaseChange.InertHeckeOperators
variable {G : Type} [Group G] (ρ : Rp G) {J : Subgroup G}
theorem mem_fixedVectors_iff₄ {y : ρ.Y} : y ∈ fx ρ J ↔ ∀ j ∈ J, ρ.π j y = y := ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.1 j.2⟩
theorem act_mk {y : ρ.Y} (hy : y ∈ fx ρ J) (x : G) : ρ.π ((x : G ⧸ J).out) y = ρ.π x y := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul J x
  rw [hu, map_mul, Module.End.mul_apply, (mem_fixedVectors_iff₄ ρ).1 hy u u.2]
theorem hk_eq {X : Type} (t : G) (f : X → G) (hi : Function.Injective fun x => (f x : G ⧸ J))
    (hr : Set.range (fun x => (f x : G ⧸ J)) = dc J t) {y : ρ.Y} (hy : y ∈ fx ρ J) :
    hk ρ J t y = ∑ᶠ x, ρ.π (f x) y := by
  rw [hk, ← hr, finsum_mem_range hi]
  exact finsum_congr fun x => act_mk ρ hy _
theorem hecke_mem_fx {t : G} {y : ρ.Y} (hy : y ∈ fx ρ J) (hf : (dc J t).Finite) : hk ρ J t y ∈ fx ρ J := (mem_fixedVectors_iff₄ ρ).2 fun j hj => by
  have := hf.to_subtype
  have e := hk_eq ρ t (fun c : dc J t => c.1.out) (fun a b h => Subtype.ext (by simpa using h)) (by ext; simp) hy
  have e' := hk_eq ρ t (fun c : dc J t => j * c.1.out) (fun a b h => Subtype.ext (by
      have : ((a.1.out : G) : G ⧸ J) = b.1.out := by
        simp only [QuotientGroup.eq] at h ⊢; simpa [mul_assoc] using h
      simpa using this)) (by
    ext c; constructor
    · rintro ⟨⟨c, u, hu, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J (u * t)
      exact ⟨j * u, mul_mem hj hu, by simp [hk, ← mul_assoc]⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J (j⁻¹ * u * t)
      exact ⟨⟨_, j⁻¹ * u, mul_mem (inv_mem hj) hu, rfl⟩, by simp [hk, ← mul_assoc]⟩) hy
  conv_lhs => rw [e, map_finsum _ (Set.toFinite _)]
  rw [e']; simp
theorem heckeOperator_one₂ {y : ρ.Y} (hy : y ∈ fx ρ J) : hk ρ J 1 y = y := by
  rw [hk_eq ρ 1 (fun _ : Unit => 1) (fun _ _ _ => rfl) _ hy, finsum_unique, map_one]; rfl
  ext c; constructor
  · rintro ⟨_, rfl⟩; exact ⟨1, one_mem _, by simp⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨(), by simpa [QuotientGroup.eq] using hu⟩
theorem map_heckeOperator₄ {G' : Type} [Group G'] (ρ' : Rp G') {t : G} (hf : (dc J t).Finite) (A : ρ.Y →ₗ[ℂ] ρ'.Y) (y) :
    A (hk ρ J t y) = ∑ᶠ c ∈ dc J t, A (ρ.π c.out y) := by
  rw [hk, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
theorem doubleCoset_cosets_finite [TopologicalSpace G] [IsTopologicalGroup G] (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (t : G) :
    (dc J t).Finite := by
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology ho
  have h : dc J t = (fun u => ((u * t : G) : G ⧸ J)) '' J := by ext; simp [dc, eq_comm]
  rw [h]
  exact (hc.image (QuotientGroup.continuous_mk.comp (continuous_mul_const t))).finite_of_discrete
structure IsLocalProductDecomposition (J : Subgroup G) {Gv : Type} [Group Gv] (Jv : Subgroup Gv) (i : Gv →* G) (p : G →* Gv) : Prop where
  pi : ∀ s, p (i s) = s
  comm : ∀ s c, p c = 1 → Commute (i s) c
  iJ : ∀ s ∈ Jv, i s ∈ J
  pJ : ∀ g ∈ J, p g ∈ Jv
variable {Gv : Type} [Group Gv] {Jv : Subgroup Gv} {i : Gv →* G} {p : G →* Gv} (P : IsLocalProductDecomposition J Jv i p)
include P
theorem IsLocalProductDecomposition.p1 (g : G) : p ((i (p g))⁻¹ * g) = 1 := by simp [P.pi]
theorem IsLocalProductDecomposition.mem {s c} (hc : p c = 1) : i s * c ∈ J ↔ s ∈ Jv ∧ c ∈ J := ⟨fun h => by
  have a : s ∈ Jv := by simpa [P.pi, hc] using P.pJ _ h
  exact ⟨a, by simpa using mul_mem (inv_mem (P.iJ _ a)) h⟩, fun h => mul_mem (P.iJ _ h.1) h.2⟩
theorem IsLocalProductDecomposition.rep (c : G) (hc : p c = 1) (d : dc J c) : ∃ r, p r = 1 ∧ (r : G ⧸ J) = d.1 ∧ ∃ b ∈ J, r = b * c := by
  obtain ⟨_, u, hu, rfl⟩ := d
  refine ⟨(i (p u))⁻¹ * u * c, by simp [P.pi, hc], ?_, _, mul_mem (inv_mem (P.iJ _ (P.pJ _ hu))) hu, rfl⟩
  have h := (P.comm (p u) ((i (p u))⁻¹ * u * c) (by simp [P.pi, hc])).eq
  rw [QuotientGroup.eq, show u * c = i (p u) * ((i (p u))⁻¹ * u * c) by group, h, inv_mul_cancel_left]
  exact P.iJ _ (P.pJ _ hu)
theorem IsLocalProductDecomposition.heckeOperator_mul (t : Gv) (c : G) (hc : p c = 1) (h1 : (dc Jv t).Finite) (h2 : (dc J c).Finite) {y : ρ.Y}
    (hy : y ∈ fx ρ J) : hk ρ J (i t * c) y = hk ⟨ρ.Y, ρ.π.comp i⟩ Jv t (hk ρ J c y) := by
  choose r r1 r2 r3 using P.rep c hc
  have := h1.to_subtype; have := h2.to_subtype
  have := Fintype.ofFinite (dc Jv t); have := Fintype.ofFinite (dc J c)
  rw [hk_eq ρ c r (fun a b h => Subtype.ext (by simpa [r2] using h)) (by ext; simp [r2]) hy,
    hk_eq ρ (i t * c) (fun x : dc Jv t × dc J c => i x.1.1.out * r x.2) _ _ hy, hk, ← finsum_set_coe_eq_finsum_mem]
  · simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, map_sum, map_mul, Module.End.mul_apply]; rfl
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have e : (i a.1.out * r b)⁻¹ * (i a'.1.out * r b') = i (a.1.out⁻¹ * a'.1.out) * ((r b)⁻¹ * r b') := by
      have := (P.comm (a.1.out⁻¹ * a'.1.out) (r b)⁻¹ (by simp [r1])).eq
      rw [← mul_assoc (i _) (r b)⁻¹, this, map_mul, map_inv]; group
    simp only [QuotientGroup.eq, e] at h
    rw [P.mem (by simp [r1]), ← QuotientGroup.eq, ← QuotientGroup.eq, r2, r2] at h
    exact Prod.ext (Subtype.ext (by simpa using h.1)) (Subtype.ext h.2)
  · ext d; constructor
    · rintro ⟨⟨⟨_, u, hu, rfl⟩, b⟩, rfl⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul Jv (u * t)
      obtain ⟨b', hb, e⟩ := r3 b
      have pb : p b' = 1 := by simpa [e, hc] using r1 b
      refine ⟨i u * b', mul_mem (P.iJ _ hu) hb, ?_⟩
      have c1 := (P.comm k (r b) (r1 b)).eq
      have c2 := (P.comm t b' pb).eq
      simp only [hk, map_mul, mul_assoc, c1]
      rw [QuotientGroup.eq, e, ← mul_assoc b' (i t), ← c2]
      simpa [mul_assoc] using P.iJ _ k.2
    · rintro ⟨u, hu, rfl⟩
      have hb : (i (p u))⁻¹ * u ∈ J := mul_mem (inv_mem (P.iJ _ (P.pJ _ hu))) hu
      refine ⟨(⟨_, p u, P.pJ _ hu, rfl⟩, ⟨_, _, hb, rfl⟩), ?_⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul Jv (p u * t)
      have c1 := (P.comm k _ (r1 ⟨_, _, hb, rfl⟩)).eq
      have c2 := (P.comm t _ (P.p1 u)).eq
      have e := QuotientGroup.eq.1 (r2 ⟨_, _, hb, rfl⟩)
      simp only [hk, map_mul]
      rw [mul_assoc _ (i k), c1, QuotientGroup.eq, show u * (i t * c) = i (p u) * (((i (p u))⁻¹ * u * i t) * c) by group, ← c2]
      simpa [mul_assoc] using mul_mem (inv_mem (P.iJ _ k.2)) e
theorem IsLocalProductDecomposition.heckeOperator_eq_local (t : Gv) (h1 : (dc Jv t).Finite) {y : ρ.Y} (hy : y ∈ fx ρ J) :
    hk ρ J (i t) y = hk ⟨ρ.Y, ρ.π.comp i⟩ Jv t y := by
  have := P.heckeOperator_mul ρ t 1 (map_one _) h1 ((Set.finite_singleton ((1 : G) : G ⧸ J)).subset (by
    rintro _ ⟨u, hu, rfl⟩; simpa [QuotientGroup.eq] using hu)) hy
  rwa [mul_one, heckeOperator_one₂ ρ hy] at this
theorem IsLocalProductDecomposition.mem_fx_comp_local {y : ρ.Y} (hy : y ∈ fx ρ J) : y ∈ fx ⟨ρ.Y, ρ.π.comp i⟩ Jv :=
  (mem_fixedVectors_iff₄ _).2 fun j hj => (mem_fixedVectors_iff₄ ρ).1 hy _ (P.iJ j hj)
theorem IsLocalProductDecomposition.local_heckeOperator_comm (t : Gv) (c : G) (hc : p c = 1) (h1 : (dc Jv t).Finite) (h2 : (dc J c).Finite) {y : ρ.Y}
    (hy : y ∈ fx ρ J) : hk ⟨ρ.Y, ρ.π.comp i⟩ Jv t (hk ρ J c y) = hk ρ J c (hk ρ J (i t) y) := by
  choose r r1 r2 r3 using P.rep c hc
  have := h2.to_subtype; have := Fintype.ofFinite (dc J c)
  have f1 : (dc J (i t)).Finite := (h1.image fun d => ((i d.out : G) : G ⧸ J)).subset (by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨_, ⟨p u, P.pJ _ hu, rfl⟩, ?_⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul Jv (p u * t)
    have c2 := (P.comm t _ (P.p1 u)).eq
    simp only [hk, map_mul]
    rw [QuotientGroup.eq, show u * i t = i (p u) * ((i (p u))⁻¹ * u * i t) by group, ← c2]
    simpa [mul_assoc] using mul_mem (inv_mem (P.iJ _ k.2)) (mul_mem (inv_mem (P.iJ _ (P.pJ _ hu))) hu))
  have R := fun y (hy : y ∈ fx ρ J) => hk_eq ρ c r (fun a b h => Subtype.ext (by simpa [r2] using h)) (by ext; simp [r2]) hy
  rw [R y hy, R _ (hecke_mem_fx ρ hy f1), P.heckeOperator_eq_local ρ t h1 hy]
  simp only [finsum_eq_sum_of_fintype, hk, finsum_mem_eq_finite_toFinset_sum _ h1, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  show ρ.π (i _) (ρ.π _ y) = ρ.π _ (ρ.π (i _) y)
  rw [← Module.End.mul_apply, ← map_mul, (P.comm _ _ (r1 b)).eq, map_mul, Module.End.mul_apply]
end UnitaryBaseChange.InertHeckeOperators
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix cP Split LocalOddUnitary chosenPlaceAbove₂)
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.InertHeckeOperators
open AdelicMatching
theorem glob_mul {G ι : Type} [Group G] (ρ : Rp G) {J : Subgroup G} {Gv : ι → Type} [∀ v, Group (Gv v)]
    {Jv : ∀ v, Subgroup (Gv v)} {i : ∀ v, Gv v →* G} {p : ∀ v, G →* Gv v} (P : ∀ v, IsLocalProductDecomposition J (Jv v) (i v) (p v))
    (cr : ∀ u v s, u ≠ v → p u (i v s) = 1) (B : Subgroup G) (iB : ∀ v s, i v s ∈ B)
    (ext : ∀ x ∈ B, (∀ v, p v x = 1) → x = 1) (f : ∀ t, (dc J t).Finite) (fv : ∀ v t, (dc (Jv v) t).Finite)
    (T : Finset ι) : ∀ x ∈ B, ∀ x' ∈ B, (∀ v ∉ T, p v x = 1 ∧ p v x' = 1) →
    (∀ v ∈ T, ∀ y ∈ fx ⟨ρ.Y, ρ.π.comp (i v)⟩ (Jv v), hk ⟨ρ.Y, ρ.π.comp (i v)⟩ (Jv v) (p v x)
      (hk ⟨ρ.Y, ρ.π.comp (i v)⟩ (Jv v) (p v x') y) = hk ⟨ρ.Y, ρ.π.comp (i v)⟩ (Jv v) (p v x * p v x') y) →
    ∀ y ∈ fx ρ J, hk ρ J x (hk ρ J x' y) = hk ρ J (x * x') y := by
  induction T using Finset.induction_on with
  | empty =>
    intro x hx x' hx' h _ y hy
    rw [ext x hx fun v => (h v (by simp)).1, one_mul, heckeOperator_one₂ ρ (hecke_mem_fx ρ hy (f _))]
  | insert v T hv ih =>
    intro x hx x' hx' h m y hy
    have d : ∀ x : G, x = i v (p v x) * ((i v (p v x))⁻¹ * x) := fun x => by group
    have q : ∀ (x : G) u, u ≠ v → p u ((i v (p v x))⁻¹ * x) = p u x := fun x u e => by simp [cr _ _ _ e]
    set c := (i v (p v x))⁻¹ * x with hc
    set c' := (i v (p v x'))⁻¹ * x' with hc'
    have p1 : p v c = 1 := (P v).p1 x
    have p2 : p v c' = 1 := (P v).p1 x'
    have I := ih c (mul_mem (inv_mem (iB _ _)) hx) c' (mul_mem (inv_mem (iB _ _)) hx') (fun u hu => by
      by_cases e : u = v
      · subst e; exact ⟨p1, p2⟩
      · rw [q x u e, q x' u e]; exact h u (by simp [e, hu])) (fun u hu => by
      have e : u ≠ v := fun e => hv (e ▸ hu)
      rw [q x u e, q x' u e]; exact m u (by simp [hu])) y hy
    have e : x * x' = i v (p v x * p v x') * (c * c') := by
      have := ((P v).comm (p v x') c p1).eq
      conv_lhs => rw [d x, d x', ← hc, ← hc', mul_assoc, ← mul_assoc c, ← this]
      simp [mul_assoc]
    have z := hecke_mem_fx ρ hy (f c')
    rw [e, (P v).heckeOperator_mul ρ _ _ (by simp [p1, p2]) (fv _ _) (f _) hy, ← I,
      ← m v (by simp) _ ((P v).mem_fx_comp_local ρ (hecke_mem_fx ρ z (f _))), (P v).local_heckeOperator_comm ρ _ c p1 (fv _ _) (f _) z,
      (P v).heckeOperator_eq_local ρ _ (fv _ _) z, ← (P v).heckeOperator_mul ρ _ c' p2 (fv _ _) (f _) hy, ← d x',
      ← (P v).heckeOperator_mul ρ _ c p1 (fv _ _) (f _) (hecke_mem_fx ρ hy (f _)), ← d x]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
def iH {v : V E} (hv : ¬ Split v) : LocalInvolutionMatrixUnits n v →* FiniteAdelicUnits₃ E 𝔅 := (Z.inc (chosenPlaceAbove₂ v).1).comp
  ((Units.map (Z.ψ _ (Z.nS hv _ (chosenPlaceAbove₂ v).2)).symm.toRingEquiv.toRingHom.toMonoidHom).comp (ev' (chosenPlaceAbove₂ v)))
variable {v : V E} (hv : ¬ Split v)
theorem prI_iH_eq_self (s) : Z.prI hv (iH Z hv s) = s := prI_inc_psU_eq_self Z hv (chosenPlaceAbove₂ v).2 s
theorem prW_iH_eq_one (s) {u} (hu : u ∉ v.1) : prW u (iH Z hv s) = 1 := Z.inc_ne _ _ _ fun e => hu (e ▸ (chosenPlaceAbove₂ v).2)
theorem ext_at {x y : FiniteAdelicUnits₃ E 𝔅} (h : Z.prI hv x = Z.prI hv y) (h' : ∀ u ∉ v.1, prW u x = prW u y) : x = y :=
  Z.ext _ _ fun u => if e : u ∈ v.1 then prW_eq_of_pr_eq Z _ h e else h' u e
theorem cP_notMem_of_not_split {u} (hu : u ∉ v.1) (hv : ¬ Split v) : cP u ∉ v.1 := fun h => hu (by
  have := conjPlace_eq_of_inert hv h; rw [cPP] at this; exact this ▸ h)
theorem star_iH (s) : star (iH Z hv s) = iH Z hv (star s) := ext_at Z hv (by rw [prI_map_star, prI_iH_eq_self, prI_iH_eq_self]) fun u hu => by
  rw [prW_iH_eq_one Z hv _ hu, prW_star_congr Z (y := 1) (by rw [prW_iH_eq_one Z hv _ (cP_notMem_of_not_split hu hv), map_one]), star_one, map_one]
theorem cross {v' : V E} (hv' : ¬ Split v') (e : v' ≠ v) (s) : Z.prI hv' (iH Z hv s) = 1 := by
  rw [← map_one (Z.prI hv')]
  exact pr_eq_of_prW_eq Z _ fun w hw => by
    rw [map_one]; exact prW_iH_eq_one Z hv _ fun h => e ((orb_eq hv' hw).symm.trans (orb_eq hv h))
theorem spl_not (hv : ¬ Split v) {w : Pl E} (h : cP w ≠ w) : w ∉ v.1 := fun e => h (conjPlace_eq_of_inert hv e)
variable {Z} (L : FrameLevel₂ Z)
theorem placeFactor_units : IsLocalProductDecomposition L.J (L.Jv v) (iH Z hv) (Z.prI hv) where
  pi := prI_iH_eq_self Z hv
  comm s c hc := ext_at Z hv (by simp [hc]) fun u hu => by simp [prW_iH_eq_one Z hv _ hu]
  iJ s hs := (mem_J Z).2 fun u => if e : u ∈ v.1 then (L.inert v hv ⟨u, e⟩ _).2 (by rwa [prI_iH_eq_self]) else by
    rw [prW_iH_eq_one Z hv _ e]; exact one_mem _
  pJ g hg := prI_mem_Jv hv hg
theorem mem_unitarySubgroupOfUnits_iff_mem_UG (g : LocalInvolutionMatrixUnits n v) : g ∈ UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n (SemilocalCompletion v)) ↔ g ∈ UnitaryLift.UG (OddFormMatrix n (SemilocalCompletion v)) := by
  have a : g ∈ UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n (SemilocalCompletion v)) ↔ OddFormMatrix n _ * g.val.mᴴ * OddFormMatrix n _ * g.val.m = 1 := ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
  rw [a, mul_eq_one_comm]
  show _ ↔ g.val.m * OddFormMatrix n _ * g.val.mᴴ = OddFormMatrix n _
  constructor
  · intro h
    have := congrArg (· * OddFormMatrix n (SemilocalCompletion v)) h
    simpa [Matrix.mul_assoc, UnitaryLift.oddFormMatrix_mul_self] using this
  · intro h; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.oddFormMatrix_mul_self]
variable (Z)
def pG : FiniteAdelicUnitaryGroup₃ E 𝔅 →* LocalOddUnitary n v := ((Z.prI hv).comp (UnitarySubgroupOfUnits _).subtype).codRestrict _ fun g => (mem_unitarySubgroupOfUnits_iff_mem_UG _).1 (by
  have h : star g.1 * g.1 = 1 := g.2
  show star (Z.prI hv g.1) * Z.prI hv g.1 = 1
  rw [← prI_map_star, ← map_mul, h, map_one])
def iG : LocalOddUnitary n v →* FiniteAdelicUnitaryGroup₃ E 𝔅 := ((iH Z hv).comp inG).codRestrict _ fun s => by
  have h : star (inG s) * inG s = 1 := (mem_unitarySubgroupOfUnits_iff_mem_UG _).2 s.2
  show star (iH Z hv (inG s)) * iH Z hv (inG s) = 1
  rw [star_iH, ← map_mul, h, map_one]
theorem inG_pG_eq_prI (g) : inG (pG Z hv g) = Z.prI hv g.1 := rfl
theorem coe_iG_eq_iH_inG (s) : (iG Z hv s).1 = iH Z hv (inG s) := rfl
theorem inG_injective : Function.Injective (inG (n := n) (v := v)) := Subtype.val_injective
variable {Z}
theorem placeFactor_unitary : IsLocalProductDecomposition L.U (UnitaryLevelPullback (L.Jv v)) (iG Z hv) (pG Z hv) where
  pi s := inG_injective (prI_iH_eq_self Z hv _)
  comm s c hc := Subtype.ext ((placeFactor_units hv L).comm (inG s) c.1 (congrArg inG hc)).eq
  iJ s hs := (placeFactor_units hv L).iJ _ hs
  pJ g hg := prI_mem_Jv hv hg
def TrivialAtSplitPlaces (E 𝔅 : Type) [Field E] [NumberField E] [IsCMField E] [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅]
    [FiniteDimensional E 𝔅] : Subgroup (FiniteAdelicUnits₃ E 𝔅) := ⨅ w ∈ {w : Pl E | cP w ≠ w}, (prW w).ker
theorem mem_trivialAtSplitPlaces_iff {x : FiniteAdelicUnits₃ E 𝔅} : x ∈ TrivialAtSplitPlaces E 𝔅 ↔ ∀ w, cP w ≠ w → prW w x = 1 := by simp [TrivialAtSplitPlaces, Subgroup.mem_iInf]
theorem BH_ext_prI (Z : Fr E n 𝔅) {x y : FiniteAdelicUnits₃ E 𝔅} (hx : x ∈ TrivialAtSplitPlaces E 𝔅) (hy : y ∈ TrivialAtSplitPlaces E 𝔅)
    (h : ∀ v (hv : ¬ Split v), Z.prI hv x = Z.prI hv y) : x = y := Z.ext _ _ fun w =>
  if e : cP w = w then prW_eq_of_pr_eq Z _ (h _ (orb_inert e)) (mem_orb w) else by rw [mem_trivialAtSplitPlaces_iff.1 hx w e, mem_trivialAtSplitPlaces_iff.1 hy w e]
theorem star_mem_trivialAtSplitPlaces (Z : Fr E n 𝔅) {x : FiniteAdelicUnits₃ E 𝔅} (hx : x ∈ TrivialAtSplitPlaces E 𝔅) : star x ∈ TrivialAtSplitPlaces E 𝔅 := mem_trivialAtSplitPlaces_iff.2 fun w h => by
  rw [prW_star_congr Z (y := 1) (by rw [mem_trivialAtSplitPlaces_iff.1 hx _ (by rw [cPP]; exact h.symm), map_one]), star_one, map_one]
theorem iH_mem_trivialAtSplitPlaces (s) : iH Z hv s ∈ TrivialAtSplitPlaces E 𝔅 := mem_trivialAtSplitPlaces_iff.2 fun _ h => prW_iH_eq_one Z hv _ (spl_not hv h)
theorem prI_nrmT (Z : Fr E n 𝔅) (x : FiniteAdelicUnits₃ E 𝔅) : Z.prI hv (twistedNorm₂ x) = twistedNorm₂ (Z.prI hv x) := by
  simp only [twistedNorm₂, map_mul, map_inv, prI_map_star]
end UnitaryBaseChange.InertHeckeOperators
end
end
