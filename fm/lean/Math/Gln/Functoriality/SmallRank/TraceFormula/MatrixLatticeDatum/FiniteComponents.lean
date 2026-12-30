import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.Statements
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.LocalComponents
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.MatrixFrames
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA Cusp)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumFiniteComponent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅}
def glE (Z : Fr E n 𝔅) {w : Pl E} (hw : w ∉ Z.SB) : (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ ≃ₜ* GLv (Fin (2 * n + 1)) w :=
  haveI : IsModuleTopology (Fv E w) (UnitaryBaseChange.LocalisedAlgebra 𝔅 w) := ⟨rfl⟩
  UnitaryBaseChange.MatrixAlgebraFrames.hU (Z.ψ w hw)
theorem lgw {w : Pl E} (hw : w ∉ Z.SB) : @LG (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ _ _ (borel _) := by
  letI : MeasurableSpace (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ := borel _
  haveI : BorelSpace (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ := ⟨rfl⟩
  let e := glE Z hw
  have : IsTopologicalGroup (GLv (Fin (2 * n + 1)) w) := (SimpleTraceFormula.gl_borel (n := 2 * n + 1) (v := w)).toIsTopologicalGroup
  have l : LocallyCompactSpace (GLv (Fin (2 * n + 1)) w) := (SimpleTraceFormula.gl_borel (n := 2 * n + 1) (v := w)).toLocallyCompactSpace
  have t : T2Space (GLv (Fin (2 * n + 1)) w) := (SimpleTraceFormula.gl_borel (n := 2 * n + 1) (v := w)).toT2Space
  have s : SecondCountableTopology (GLv (Fin (2 * n + 1)) w) :=
    (SimpleTraceFormula.gl_borel (n := 2 * n + 1) (v := w)).toSecondCountableTopology
  haveI : IsTopologicalGroup (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ := e.toHomeomorph.isInducing.topologicalGroup e
  haveI : LocallyCompactSpace (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ := e.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  haveI : T2Space (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ := e.toHomeomorph.symm.t2Space
  haveI : SecondCountableTopology (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ := e.toHomeomorph.secondCountableTopology
  exact {}
theorem gl_eq {w : Pl E} (hw : w ∉ Z.SB) : (Z.gl hw : _ → _) = glE Z hw := funext fun a => Units.ext rfl
theorem gl_cont {w : Pl E} (hw : w ∉ Z.SB) : Continuous (Z.gl hw) := by rw [gl_eq]; exact (glE Z hw).continuous
theorem gl_surj {w : Pl E} (hw : w ∉ Z.SB) : Function.Surjective (Z.gl hw) := by rw [gl_eq]; exact (glE Z hw).surjective
theorem iso_isoOfPullbackFstId {w : Pl E} {hw : w ∉ Z.SB} {ρ ρ' : Rp (GLv (Fin (2 * n + 1)) w)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep (Z.pull hw ρ) (Z.pull hw ρ')) :
    AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
  let ⟨e, he⟩ := h; ⟨e, fun g y => by obtain ⟨g, rfl⟩ := gl_surj hw g; exact he g y⟩
theorem good_pull {w : Pl E} (hw : w ∉ Z.SB) {ρ : Rp (GLv (Fin (2 * n + 1)) w)} (h : ρ.Good) : (Z.pull hw ρ).Good :=
  ⟨fun y => (h.1 y).preimage (gl_cont hw), h.2.1, fun W hW => h.2.2 W fun a y hy => by
    obtain ⟨a, rfl⟩ := gl_surj hw a; exact hW a y hy⟩
theorem e_inc (q : MatFr A Z) {w : Pl E} (hw : w ∉ Z.SB) (a : (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ) :
    q.e (Z.inc w a) = (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w ((q.g w)⁻¹ * Z.gl hw a * q.g w)).2 := AutomorphicRepresentationsGL.Loc.gl_ext fun u => by
  by_cases e : u = w
  · subst e
    rw [AutomorphicRepresentationsGL.Loc.cp_jF_snd]
    have := q.loc u hw (Z.inc u a)
    rw [Z.inc_self] at this
    rw [this]
    group
    rfl
  · rw [AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e]
    have hu : u ∉ Z.SB := by simp [q.SB]
    have := q.loc u hu (Z.inc w a)
    rw [Z.inc_ne _ _ _ e, map_one] at this
    have h2 : SimpleTraceFormula.cp u (q.e (Z.inc w a)) = 1 := by
      have := congrArg (fun t => (q.g u)⁻¹ * t * q.g u) this
      simpa [mul_assoc] using this.symm
    exact h2
theorem eq_conj {G Y V : Type} [Group G] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V] (π : G →* Module.End ℂ Y)
    (φ : Y →ₗ[ℂ] V) (R : G → V → V) (h : ∀ g y, φ (π g y) = R g (φ y)) (c a : G) (y : Y) :
    φ (π c⁻¹ (π a y)) = R (c⁻¹ * a * c) (φ (π c⁻¹ y)) := by
  rw [← h, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  congr 3
  group
variable {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
theorem eqv_pull (d : MatrixLatticeDatum.LatticeDatumChoices₂ A Z) (hB : SimpleTraceFormula.CuspidalModelComparison) (Pi : Cusp E (Fin (2 * n + 1))) (t : Triv (Real.log 2) Pi) {w : Pl E}
    (hw : w ∉ Z.SB) : ConjSelfDualComponents.Eqv d.g.π (ConjSelfDualComponents.jw Z d.g w) (MatrixLatticeDatum.LatticeDatumChoices₂.Zs d Pi) (Z.pull hw (Pi.loc w)) := by
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  obtain ⟨il, φ, φ0, φm, φe⟩ := (hB E (2 * n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) MatrixLatticeDatum.LatticeDatumChoices₂.two_pos).2.2.2.2.2.2.1 Pi t w
  have jw_eq : ∀ a, ConjSelfDualComponents.jw Z d.g w a = AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w ((d.q.g w)⁻¹ * Z.gl hw a * d.q.g w) := fun a =>
    Prod.ext (map_one _) (e_inc d.q hw a)
  refine ⟨good_pull hw il.1, φ ∘ₗ (Pi.loc w).π (d.q.g w)⁻¹, fun z => φ0 (LinearMap.ext fun y => ?_), fun y => φm _, fun a y => ?_⟩
  · have := LinearMap.congr_fun z ((Pi.loc w).π (d.q.g w) y)
    simpa [← Module.End.mul_apply, ← map_mul] using this
  · have h := eq_conj (Pi.loc w).π φ (fun g v => (LC (AdelicUnipotentRadicals E (2 * n + 1)) (d.hD d.μ)).ρ (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w g) v) φe (d.q.g w) (Z.gl hw a) y
    have e2 := congrArg (fun t => (LC (AdelicUnipotentRadicals E (2 * n + 1)) (d.hD d.μ)).ρ t (φ ((Pi.loc w).π (d.q.g w)⁻¹ y))) (jw_eq a)
    exact h.trans e2.symm
end UnitaryBaseChange.LatticeDatumFiniteComponent
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA Cusp)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumFiniteComponent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} (Z : Fr E n 𝔅)
variable {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
theorem locHg {M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)} {N w} {ρ : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ} : IsUnitsLocalComponent M N w ρ ↔ ρ.Good ∧ ∃ j : ρ.Y →ₗ[ℂ] M.Y, j ≠ 0 ∧
    (∀ y, j y ∈ N) ∧ ∀ a y, j (ρ.π a y) = M.π (Z.inc w a) (j y) :=
  (LocB.localComponent_units_iff_occurs Z M N w ρ).trans ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨a, c⟩ => ⟨a.1, a.2, c⟩⟩
include Z in
theorem moduleLocalComponent_congr_repIso {M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)} {N w} {ρ ρ' : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ} (a : IsUnitsLocalComponent M N w ρ) (q : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') :
    IsUnitsLocalComponent M N w ρ' := by
  obtain ⟨gd, j, j0, jm, je⟩ := (locHg Z).1 a
  obtain ⟨j', j0', k⟩ := ConjSelfDualComponents.iso_map q j j0
  refine (locHg Z).2 ⟨ConjSelfDualComponents.iso_good q gd, j', j0', fun y => ?_, fun g y => ?_⟩
  · obtain ⟨y, e, -⟩ := k y; rw [e]; exact jm y
  · obtain ⟨y, e, e'⟩ := k y; rw [e, e', je]
variable {g : Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)} [LG A.ArchimedeanGLProduct] [LG (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)] {S : Sym A.ArchimedeanGLProduct A' ι κ} {w₀ : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct}
  {M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
include Z in
theorem emb_loc (h : IsHarm g w₀ s₀ M i I) {N Y} (hE : EmbedsInCochains₃ g M i N Y) {w} {ρ : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ} (a : IsUnitsLocalComponent M N w ρ) :
    ConjSelfDualComponents.Eqv g.π (ConjSelfDualComponents.jw Z g w) Y ρ := by
  obtain ⟨gd, j, j0, jm, je⟩ := (locHg Z).1 a
  obtain ⟨e, he⟩ := hE
  obtain ⟨y₀, y0⟩ := DFunLike.ne_iff.1 j0
  have : i (e (j y₀)) ≠ 0 := fun z => y0 ((he _ (jm y₀)).2.1 (h.inj (z.trans (map_zero i).symm)))
  obtain ⟨p, hp⟩ := Function.ne_iff.1 this
  refine ⟨gd, LinearMap.proj p ∘ₗ i ∘ₗ e ∘ₗ j, fun z => hp (DFunLike.congr_fun z y₀),
    fun y => (FlathDecompositionLemmas.mem_part g).1 (he _ (jm y)).1 p, fun b y => ?_⟩
  show i (e (j _)) p = g.π.ρ (g.j2 (Z.inc w b)) (i (e (j y)) p)
  rw [je, (he _ (jm y)).2.2, h.eqv]
end UnitaryBaseChange.LatticeDatumFiniteComponent
namespace UnitaryBaseChange.MatrixLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} (d : LatticeDatumChoices₂ A Z)
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
variable {S : Sym A.ArchimedeanGLProduct A' ι κ} (w : S.CoefficientSystem δ) {s₀ : A.ArchimedeanGLProduct} {M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E 𝔅)}
  {i : M.Y →ₗ[ℂ] (Finset ι × δ → d.g.π.E)} {I : Module.End ℂ M.Y}
theorem clLoc (hM : IsHarm d.g w s₀ M i I) : ClLoc d w hM := by
  intro hB _ Pi t N hN e
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  have := d.lgH
  have := d.lgF
  have hY : d.g.π.IrrSub (LatticeDatumChoices₂.Zs d Pi) :=
    ((hB E (2 * n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) LatticeDatumChoices₂.two_pos).2.2.1 _).2 ⟨Pi, t, rfl⟩
  refine ⟨fun u hu => ?_, fun u hu => absurd hu (by simp [d.q.SB])⟩
  letI : MeasurableSpace (UnitaryBaseChange.LocalisedAlgebra 𝔅 u)ˣ := borel _
  haveI := LatticeDatumFiniteComponent.lgw (Z := Z) hu
  obtain ⟨⟨ρ, b, -⟩, -⟩ := LocA.occ M N hN (LocB.localSplitting_finiteAdelicUnits Z u) hM.hm
  have b' : IsUnitsLocalComponent M N u ρ := (LocB.localComponent_units_iff_occurs Z M N u ρ).2 b
  exact LatticeDatumFiniteComponent.moduleLocalComponent_congr_repIso Z b' (ConjSelfDualComponents.unq d.g.hD d.g.disc d.g.compactApproximateIdentity₂ (ConjSelfDualComponents.localUnits_placeDecomposition Z d.g u) hY (LatticeDatumFiniteComponent.emb_loc Z hM e b') (LatticeDatumFiniteComponent.eqv_pull d hB Pi t hu))
theorem clRel (hM : IsHarm d.g w s₀ M i I) : ClRel d w hM := by
  intro Pi Pi' N hN r r' v
  have hv : v ∉ Z.SB := by simp [d.q.SB]
  letI : MeasurableSpace (UnitaryBaseChange.LocalisedAlgebra 𝔅 v)ˣ := borel _
  haveI := LatticeDatumFiniteComponent.lgw (Z := Z) hv
  exact LatticeDatumFiniteComponent.iso_isoOfPullbackFstId (((LocA.occ M N hN (LocB.localSplitting_finiteAdelicUnits Z v) hM.hm).2 _ _) ((LocB.localComponent_units_iff_occurs Z M N v _).1 (r.1 v hv))
    ((LocB.localComponent_units_iff_occurs Z M N v _).1 (r'.1 v hv)))
end UnitaryBaseChange.MatrixLatticeDatum
end
end
