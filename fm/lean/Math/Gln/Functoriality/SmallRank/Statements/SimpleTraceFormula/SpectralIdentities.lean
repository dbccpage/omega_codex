import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.CyclicBaseChange
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.IsotypicTrace
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.AbstractFlath
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
section
variable {H G G' : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
def MultiplicitySpaceRep (e : H ≃ₜ* G × G') (X : SymplecticTransfer.URep G) (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) (b : G') :
    Module.End ℂ (LocalHarmonicAnalysis.BoundedIntertwiners X π (e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _))) where
  toFun j := ⟨π.L (e.symm (1, b)) ∘L j.1, fun g u => by
    have h : e.symm (1, b) * e.symm (g, 1) = e.symm (g, 1) * e.symm (1, b) := by
      rw [← map_mul, ← map_mul]; simp
    show π.ρ _ (j.1 _) = π.ρ (e.symm (g, 1)) (π.ρ _ (j.1 u))
    rw [j.2 g u, ← π.mul, ← π.mul, ← h]; rfl⟩
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.comp_add _ _ _)
  map_smul' _ _ := Subtype.ext (ContinuousLinearMap.comp_smul _ _ _)
def Has (X : SymplecticTransfer.URep G) (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) (j : G →* H) (Z : Submodule ℂ π.E) : Prop :=
  ∃ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X π j, T ≠ 0 ∧ ∀ u, T u ∈ Z
end
def IrreducibleIsotypicUnderFactor : Prop := ∀ (H G G' : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] (j : G →* H) (j' : G' →* H)
  (f : LocalHarmonicAnalysis.Gen2 j j') (π : LocalHarmonicAnalysis.UnitaryContinuousRep H), π.Disc → ∀ Z, π.IrrSub Z → ∀ X : SymplecticTransfer.URep G,
  (Has X π j Z → Z ≤ Iso X (π.comp j f.c1)) ∧ (¬ Has X π j Z → Z ⟂ Iso X (π.comp j f.c1))
def JacquetLanglandsComponentIdentity : Prop := Cmp fun n E _ _ B _ _ _ A S _ _ _ _ _ hD' fr =>
  ∀ (e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1), IsSplA S e →
  ∀ [LG (GA E (Fin n))] [Countable (Gam E n (Real.log 2))] (μ : Measure (GA E (Fin n))) [IsTwoSidedHaarMeasure μ] (D : Set (GA E (Fin n)))
    (hD : IsFundamentalDomain (Gam E n (Real.log 2)) D μ) (m : ∀ w : S, Measure (GLv (Fin n) w.1))
    (m' : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ), (∀ w, (m w).IsHaarMeasure) → (∀ w, (m' w).IsHaarMeasure) →
  ∀ X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S),
  (∃ g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S, AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) = 1 ∧ X.ρ g ≠ 1) →
  ∀ (f : ∀ w : S, GLv (Fin n) w.1 → ℂ) (f' : ∀ w : S, (LocalAlgebraAt B w.1)ˣ → ℂ),
    (∀ w, IsLocallyConstantCompactSupport₂ (f w) ∧ IsLocallyConstantCompactSupport₂ (f' w) ∧ AreMatchingFunctions (v := w.1) (m w) (m' w) (f w) (f' w)) →
    (∃ w, (∀ g, f w g ≠ 0 → Ell g) ∧ ∀ g, f' w g ≠ 0 → IsEllipticRegularDivision w.1 n g) →
    ((∃ w, CuspLoc (f w)) ∨ ∃ u ∉ S, ∃ (ρ : Rp (GLv (Fin n) u)) (φ : ρ.Y →ₗ[ℂ] X.E), AutomorphicRepresentationsGL.SC ρ ∧ φ ≠ 0 ∧
      ∀ g y, φ (ρ.π g y) = X.ρ (e (finitePlaceEmbeddingGL u g)).1 (φ y)) →
    let r : ℂ := ∫ b, (∏ w, f' w (b w)) * LinearMap.trace ℂ _ (MultiplicitySpaceRep fr.e X (LC ∅ hD') b) ∂Measure.pi m'
    let j := e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) (∀ w : S, GLv (Fin n) w.1))
    (∀ Pi : Cusp E (Fin n), Triv (Real.log 2) Pi → Has X (LC (AdelicUnipotentRadicals E n) hD) j (LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) Pi.1) →
      r = ∏ w, trR (m w) (Pi.loc w.1) (f w)) ∧
    ((∀ Pi : Cusp E (Fin n), Triv (Real.log 2) Pi → ¬ Has X (LC (AdelicUnipotentRadicals E n) hD) j (LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) Pi.1)) → r = 0)
section
open CharactersWithLocalConditions AutomorphicRepresentationsGL AutomorphicTensorProduct
def WeakBaseChangeFibres : Prop := BaseChangeAndInduction.Cyc fun k k' _ _ _ _ _ η C => ∀ (n : ℕ) (τ τ' : Cusp k (Fin n)), 0 < n → τ.Unitary → τ'.Unitary →
  (∀ᶠ w : AutomorphicTensorProduct.Pl k' in cofinite, (sat (τ.loc (und C.le w))).map (· ^ fd C.le w) = (sat (τ'.loc (und C.le w))).map (· ^ fd C.le w)) →
  ∃ j : ℕ, τ'.1 = τ.1.map (mulFn fun g => (η.χ (adelicDet g) : ℂ) ^ j)
def PrimeCyclicExtensionProperties : Prop := BaseChangeAndInduction.Cyc fun k k' _ _ d _ σ η C => IsTotallyComplex k → letI := (incl C.le).toAlgebra
  IsGalois k k' ∧ Module.finrank k k' = d ∧ (∃ σ' : k' ≃ₐ[k] k', σ'.toRingEquiv = σ ∧ orderOf σ' = d) ∧
  (∀ (u : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k'), (∃ ι : Fv k u →+* Fv k' w, IsExt ι) ↔ und C.le w = u) ∧
  (∀ u, SplitIn C.le u ↔ Splits k' u) ∧ (∀ w, SymplecticTransfer.qv w = SymplecticTransfer.qv (und C.le w) ^ fd C.le w) ∧
  (∀ a, η.χ a ^ d = 1) ∧ (∀ x, η.χ (x, 1) = 1) ∧ (∀ u x, Splits k' u → η.χ (localIdeleEmbedding₂ u x) = 1) ∧
  (∀ u (x : (Fv k u)ˣ), Unram k' u → ‖x.val‖ = 1 → η.χ (localIdeleEmbedding₂ u x) = 1) ∧
  ∀ (S : Finset (AutomorphicTensorProduct.Pl k)) (a : IdeleGroup₃ k), (∀ u ∉ S, η.χ (localIdeleEmbedding₂ u (Units.map (ev u).toMonoidHom a.2)) = 1) →
    η.χ a = ∏ u ∈ S, η.χ (localIdeleEmbedding₂ u (Units.map (ev u).toMonoidHom a.2))
def I1 : Prop := BaseChangeAndInduction.Cyc fun k k' _ _ _ _ _ _ C => IsTotallyComplex k → ∀ (n : ℕ) (hn : 0 < n) (τ : Cusp k (Fin n))
  (v : AutomorphicTensorProduct.Pl k) (t : SimpleSupercuspidalType v n) (l : ℂ), τ.Unitary → SplitIn C.le v → t.In (τ.loc v) l →
  ∃ T : Cusp k' (Fin n), T.Unitary ∧ AutomorphicTensorProduct.WBC C.le {cf τ hn} {cf T hn} ∧
    ∀ u w (e : Fv k u ≃+* Fv k' w), BaseChangeAndInduction.IsSplitCompletionIso (incl C.le) u w e → u ≠ v ∨ Odd n →
      IsIsomorphicRep (τ.loc u) ⟨(T.loc w).Y, (T.loc w).π.comp (GeneralLinearGroup.map e.toRingHom)⟩
end
end SimpleTraceFormula
end
end
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace Res
open SymplecticTransfer LocalHarmonicAnalysis _root_.SimpleTraceFormula.Sep
variable {H G G' : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group G']
  [TopologicalSpace G'] [IsTopologicalGroup G']
theorem iso_ci {j : G →* H} {j' : G' →* H} (f : LocalHarmonicAnalysis.Gen2 j j') (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) (X : URep G) :
    π.IsClosedInvariant (Iso X (π.comp j f.c1)) := by
  refine ⟨Submodule.isClosed_topologicalClosure _, fun h x hx => ?_⟩
  obtain ⟨a, b, rfl⟩ := f.surj h
  rw [π.mul]
  have step : ∀ (B : π.E →L[ℂ] π.E), (∀ T : BoundedIntertwiners X (π.comp j f.c1) (MonoidHom.id G), ∀ u, B (T.1 u) ∈ Iso X (π.comp j f.c1)) →
      ∀ y ∈ Iso X (π.comp j f.c1), B y ∈ Iso X (π.comp j f.c1) := fun B h y hy => by
    have := iso_le X (π := π.comp j f.c1) (W := (Iso X (π.comp j f.c1)).comap B.toLinearMap)
      ((Submodule.isClosed_topologicalClosure _).preimage B.continuous) h
    exact this hy
  have h2 := step (π.L (j' b)) (fun T u => iso_mem X (π := π.comp j f.c1) ⟨π.L (j' b) ∘L T.1, fun g v => by
    show π.ρ (j' b) (T.1 _) = π.ρ (j g) (π.ρ (j' b) (T.1 v))
    rw [T.2 g v]
    show π.ρ (j' b) (π.ρ (j g) _) = _
    rw [← π.mul, ← π.mul, f.comm]⟩ u) x hx
  exact step (π.L (j a)) (fun T u => by
    have := iso_mem X T (X.ρ a u)
    rwa [T.2 a u] at this) _ h2
end Res
open Res _root_.SimpleTraceFormula.Sep in
theorem res : IrreducibleIsotypicUnderFactor := fun H G G' _ _ _ _ _ _ _ _ _ j j' f π _ Z hZ X => by
  refine ⟨fun ⟨T, hT, T0, hTZ⟩ => ?_, fun hn => ?_⟩
  · have hI := iso_ci f π X
    have hc : π.IsClosedInvariant (Z ⊓ Iso X (π.comp j f.c1)) := ⟨hZ.1.1.inter hI.1, fun g x hx => ⟨hZ.1.2 g x hx.1, hI.2 g x hx.2⟩⟩
    rcases hZ.2.2 _ inf_le_left hc with h | h
    · exfalso
      apply T0
      refine ContinuousLinearMap.ext fun u => ?_
      have : T u ∈ Z ⊓ Iso X (π.comp j f.c1) := ⟨hTZ u, iso_mem X (π := π.comp j f.c1) ⟨T, hT⟩ u⟩
      rw [h] at this
      simpa using this
    · exact h ▸ inf_le_right
  · have := hZ.1.1.completeSpace_coe
    refine Submodule.isOrtho_iff_le.2 ?_
    have key := iso_le X (π := π.comp j f.c1) (W := (Zᗮ : Submodule ℂ π.E)) Z.isClosed_orthogonal fun T u => by
      have hT0 : (Z.starProjection ∘L T.1) = 0 := by
        by_contra h0
        exact hn ⟨Z.starProjection ∘L T.1, fun g v => by
          show Z.starProjection (T.1 _) = π.ρ (j g) (Z.starProjection (T.1 v))
          rw [T.2 g v]; exact hZ.1.proj _ _, h0, fun v => Z.starProjection_apply_mem _⟩
      exact (Submodule.starProjection_apply_eq_zero_iff _).1 (DFunLike.congr_fun hT0 u)
    exact (Submodule.le_orthogonal_orthogonal Z).trans (Submodule.orthogonal_le key)
theorem exX {H G G' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [MeasurableSpace H] [OpensMeasurableSpace H]
    {j : G →* H} {j' : G' →* H} (f : LocalHarmonicAnalysis.Fl j j') (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) {Z : Submodule ℂ π.E} (hZ : π.IrrSub Z)
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ] (c : LocalHarmonicAnalysis.CompactApproximateIdentity (π.sub hZ.1) μ) :
    ∃ X : SymplecticTransfer.URep G, Has X π j Z := by
  obtain ⟨E, hE⟩ := (LocalHarmonicAnalysis.unitaryFlathProperty_holds G G' j j' f hZ.irreducibleSubrep μ c).1
  obtain ⟨T, hT, h0⟩ := (Submodule.ne_bot_iff _).1 hE
  refine ⟨E, Z.subtypeL ∘L T, fun g u => congrArg Subtype.val (hT.1 g u), fun e => h0 ?_, fun u => (T u).2⟩
  exact ContinuousLinearMap.ext fun u => Subtype.ext (DFunLike.congr_fun e u)
end SimpleTraceFormula
end
end
