import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.InvariantSurjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Filter Topology IntermediateField MvPowerSeries Matrix ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.IR (ContinuousTwistedCocycles HomologyTrivialStabilizer₂ ActsIrreduciblyOnLayer DetectsOrderPTranslations cs IsUniversalSurfaceCharacter SurfacePowerSeriesRing)
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {A Q : Type} [Group A] [TopologicalSpace A] [Group Q] [TopologicalSpace Q] (O : Subgroup Q) (ψ : O →* ℂ_[p])
def ActAlikeAlong (k k' : Q → Q) : Prop := ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y z z' : O, z = k y → z' = k' y → ψ z = 1 → c z = c z'
def ActionPairRelation (ρ ρ' : A →* MulAut Q) : Prop := ∀ᶠ a in 𝓝 1, ActAlikeAlong O ψ (ρ a) (ρ' a)
def LocalGroupMaps {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] {M : IntermediateField (PadicAlgCl p) Ω} (h : Ge M →* Q) (S : Finset Ω) : Set (Q → Q) := {k | ∃ (γ : RingAut Ω) (q : Q), (∀ z ∈ S, γ z = z) ∧
  (∀ c : ℚ_[p], γ (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) = algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) ∧ ActsByRelation h γ fun y z => k y = q * z * q⁻¹}
end
def ForAllActionsAgreeingOnCompact (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (A : Type) [Group A] [TopologicalSpace A], (_ _ : A →* MulAut Y.Q) → Subgroup (MulAut Y.Q) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (A D : Type) [Group A] [TopologicalSpace A]
  [IsTopologicalGroup A] [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (ρ ρ' : A →* MulAut Y.Q) (i : D →* A), (Continuous fun z : A × Y.Q => ρ z.1 z.2) → (Continuous fun z : A × Y.Q => ρ' z.1 z.2) →
  Continuous i → ρ.comp i = ρ'.comp i → MulAut.conj.range ≤ (ρ.comp i).range → T p Y A ρ ρ' (ρ.comp i).range
def CharacterBallsDense : Prop := IR.ForallSurfaceLayer fun p _ _ _ _ _ _ h _ χ => ∀ R (f : SurfacePowerSeriesRing p h), ContainsCharacterBall p R → (∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → R (ev.toMonoidHom.comp χ) → IsOfFinOrder (ev.toMonoidHom.comp χ) → ev f = 0) → f = 0
def SmoothVectorsLemma : Prop := ∀ (p n : ℕ) [Fact p.Prime], ∃ m ≠ 0, ∀ (N W : Type) [Group N] [AddCommGroup W] [Module ℂ_[p] W] [FiniteDimensional ℂ_[p] W] (τ : N →* Module.End ℂ_[p] W) (U : Subgroup N) w, Module.finrank ℂ_[p] W ≤ n → U.index ≠ 0 →
  (∀ u ∈ U, τ u w = w) → (∀ u c, (τ u).HasEigenvalue c → ‖c - 1‖ < 1) → ∀ P, P = Subgroup.closure (Set.range fun u : N => u ^ m) → ∀ u ∈ ⁅P, P⁆, τ u w = w
def SmoothCharacterLemma : Prop := ForAllActionsAgreeingOnCompact fun p _ Y _ _ _ ρ ρ' G => ContainsCharacterBall p (ActionPairRelation ⊤ · ρ ρ') → ∃ m ≠ 0, ∀ P, P = Subgroup.closure ((· ^ m) '' {k ∈ G | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y}) → ∀ u ∈ ⁅P, P⁆, ∀ a κ, κ = ρ a * (ρ' a)⁻¹ →
  ∀ ψ : Y.Q →* ℂ_[p], Continuous ψ → ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y ∈ commutator Y.Q, c (κ (u y)) = c (u (κ y))
def L0 : Prop := ForAllActionsAgreeingOnCompact fun p _ _ _ _ _ ρ ρ' G => ActsIrreduciblyOnLayer p (cs G) ⊤ → DetectsOrderPTranslations p (cs G) ⊤ → ContainsCharacterBall p (ActionPairRelation ⊤ · ρ ρ') → ActionPairRelation (p := p) ⊤ 1 ρ ρ'
def L1 : Prop := ForAllActionsAgreeingOnCompact fun p _ Y _ _ _ ρ ρ' G => ∀ O : OpenSubgroup Y.Q, ActsIrreduciblyOnLayer p (cs G) O.toSubgroup → DetectsOrderPTranslations p (cs G) O.toSubgroup → ContainsCharacterBall p (ActionPairRelation O.toSubgroup · ρ ρ') → ∀ S, O ≤ S → ActionPairRelation (p := p) S.toSubgroup 1 ρ ρ'
def ForAllEndomorphismsAndOpenNormal (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), (Y.Q →* Y.Q) → OpenNormalSubgroup Y.Q → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) t (O : OpenNormalSubgroup Y.Q), IsRetractionOfRank Y.g t → (∀ y ∈ O, t y ∈ O) → ¬ t.ker ≤ O → T p Y t O
def ConjugatesIndependentOnKernel {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] (t : Q →* Q) (O : Subgroup Q) [O.Normal] (l : O →* Multiplicative ℤ_[p]) : Prop := ∃ x : O, t x = 1 ∧ ∀ f ∈ t.range, (p : ℤ_[p]) ∣ (l (MulAut.conjNormal f x)).toAdd ↔ f ∉ O
def R1 : Prop := ForAllEndomorphismsAndOpenNormal fun p _ _ t O => ∃ l, ConjugatesIndependentOnKernel (p := p) t O.toSubgroup l ∧ Continuous l
def R2 : Prop := ForAllEndomorphismsAndOpenNormal fun p _ Y t O => ∀ l (m : ℕ), ConjugatesIndependentOnKernel (p := p) t O.toSubgroup l → Continuous l → ∃ S : OpenSubgroup Y.Q, S.toSubgroup.map t = t.range ∧ S.toSubgroup ≤ O.toSubgroup ⊔ t.range ∧ ∀ y : O.toSubgroup, y.1 ∈ S → (p : ℤ_[p]) ^ m ∣ (l y).toAdd
def L2 : Prop := ForAllActionsAgreeingOnCompact fun p _ Y _ _ _ ρ ρ' _ => ∀ t, IsRetractionOfRank Y.g t → (∀ S : OpenSubgroup Y.Q, S.toSubgroup.map t = t.range → ActionPairRelation (p := p) S.toSubgroup 1 ρ ρ') → ∀ U : OpenSubgroup Y.Q, ∃ O ≤ U, ContainsCharacterBall (p := p) (ActionPairRelation O.toSubgroup · ρ ρ')
def DeeperRetractionLayers : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) t (S : OpenSubgroup Y.Q), IsRetractionOfRank Y.g t → S.toSubgroup.map t = t.range → ∃ S' ≤ S, S'.toSubgroup.map t = t.range ∧ 5 ≤ S'.toSubgroup.index
def ForAllGeometricGroupMaps (T : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω] (Y : ClosedProPSurfaceGroup p) (M : IntermediateField (PadicAlgCl p) Ω), (Ge M →* Y.Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] (Y : ClosedProPSurfaceGroup p) M h, HyperbolicCurves.IsProPCurveGroup p ∅ h → T p Ω Y M h
def LayerIndependenceLemma : Prop := ForAllGeometricGroupMaps fun p _ _ _ _ Y M h => 6 ≤ Y.g → (∀ t : M, Module.finrank (PadicAlgCl p)⟮t⟯ M ≠ 2) → ∀ S, ActsIrreduciblyOnLayer p (LocalGroupMaps h S) ⊤
def ActionAuxStatement : Prop := ForAllGeometricGroupMaps fun p _ _ _ _ Y M h => 6 ≤ Y.g → (∀ t : M, Module.finrank (PadicAlgCl p)⟮t⟯ M ≠ 2) → ∀ S, DetectsOrderPTranslations p (LocalGroupMaps h S) ⊤
def ProperLayersNotHyperelliptic : Prop := ForAllGeometricGroupMaps fun p _ Ω _ _ Y _ h => ∀ (O : OpenSubgroup Y.Q) (L : IntermediateField (PadicAlgCl p) Ω), O ≠ ⊤ → (∀ z, z ∈ L ↔ ∀ u, h u ∈ O → u.1 z = z) → ∀ t : L, Module.finrank (PadicAlgCl p)⟮t⟯ L ≠ 2
def LayerAuxiliaryLemma : Prop := ForAllGeometricGroupMaps fun p _ _ _ _ Y _ h => ∀ O : OpenSubgroup Y.Q, 5 ≤ O.toSubgroup.index → ∀ S, ActsIrreduciblyOnLayer p (LocalGroupMaps h S) O.toSubgroup ∧ DetectsOrderPTranslations p (LocalGroupMaps h S) O.toSubgroup
def E1 : Prop := AV fun _ _ g _ _ _ Q _ _ _ _ _ _ _ _ _ _ _ ι h j π => ∀ t, IsRetractionOfRank g t → HasRigidBallsUnderRetraction ι h j π t → ∀ O : OpenSubgroup Q, ActAlikeOnCohomology ι h j π O.toSubgroup 1
def GeometricExtensionCompatibility {p : ℕ} [Fact p.Prime] {K κ Ω Q E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [Group E] {M : IntermediateField (PadicAlgCl p) Ω}
  (ι : κ →+* PadicAlgCl p) (h : Ge M →* Q) (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ)) : Prop := ∃ S : Finset Ω, ∀ γ : RingAut Ω, (∀ z ∈ S, γ z = z) → ∀ e, ExtendsImageOnConstants ι π γ e → ∃ q, ActsByRelation h γ fun y z => j (q * z * q⁻¹) = e * j y * e⁻¹
def E2 : Prop := AV fun _ _ _ _ _ _ Q _ _ _ _ _ _ _ _ _ _ _ ι h j π => (∀ O : OpenSubgroup Q, ActAlikeOnCohomology ι h j π O.toSubgroup 1) → GeometricExtensionCompatibility ι h j π
def E3 : Prop := AV fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ι h j π => GeometricExtensionCompatibility ι h j π → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π
def OfE : Prop := (IR.ProjectivePGroupCommutingPowers → SmoothVectorsLemma) ∧ (CharacterBallsDense → SmoothVectorsLemma → SmoothCharacterLemma) ∧ (IR.NormalSubgroupsSpanEqually → IR.B1 → IR.T3 → SmoothCharacterLemma → L0) ∧ (L0 → L1) ∧ (R1 → R2 → L2) ∧ (HyperbolicCurves.NonhyperellipticGaloisAction → LayerIndependenceLemma) ∧ (HyperbolicCurves.NonhyperellipticGenusSixCondition → HyperbolicCurves.T9 → HyperbolicCurves.TwistedCanonicalSystemsSameRatios → IR.NormalSubgroupsSpanEqually → LayerIndependenceLemma → ActionAuxStatement) ∧ (LayerIndependenceLemma → ActionAuxStatement → ProperLayersNotHyperelliptic → LayerAuxiliaryLemma) ∧
  (L1 → L2 → LayerAuxiliaryLemma → DeeperRetractionLayers → E1) ∧ (HyperbolicCurves.NonabelianMapGeometricIff → E2) ∧ (E1 → E2 → E3 → CurveOfCurveAtOnePlace)
end ProPGrothendieck.CurveTowers
