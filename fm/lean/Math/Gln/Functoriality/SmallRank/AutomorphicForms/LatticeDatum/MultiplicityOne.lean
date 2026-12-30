import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.InvolutionAction
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.LocalComponents
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (GA Cusp)
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.MatrixAlgebraLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
def placeInclusion (w : Pl E) : AutomorphicComparison.GLv (Fin (n + 1)) w →* FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) :=
  (e0 E (n + 1)).symm.toMulEquiv.toMonoidHom.comp ((MonoidHom.snd _ _).comp (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w))
def standardPlaceComponent (w : Pl E) : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) →* AutomorphicComparison.GLv (Fin (n + 1)) w :=
  (SimpleTraceFormula.cp w).comp (e0 E (n + 1)).toMulEquiv.toMonoidHom
theorem e0_placeInclusion (w : Pl E) (a) : e0 E (n + 1) (placeInclusion (n := n) w a) = (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2 :=
  ContinuousMulEquiv.apply_symm_apply _ _
theorem prw_placeInclusion (w : Pl E) (a) : standardPlaceComponent w (placeInclusion (n := n) w a) = a := by
  show SimpleTraceFormula.cp w (e0 E (n + 1) (placeInclusion w a)) = a
  rw [e0_placeInclusion]; exact AutomorphicRepresentationsGL.Loc.cp_jF_snd w a
theorem cp_placeInclusion {w u : Pl E} (h : u ≠ w) (a) : SimpleTraceFormula.cp u (e0 E (n + 1) (placeInclusion (n := n) w a)) = 1 := by
  rw [e0_placeInclusion]; exact AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h a
theorem placeInclusion_prw {w : Pl E} {x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))} (hx : ∀ u ≠ w, SimpleTraceFormula.cp u (e0 E (n + 1) x) = 1) :
    placeInclusion w (SimpleTraceFormula.cp w (e0 E (n + 1) x)) = x := by
  refine (e0 E (n + 1)).injective (AutomorphicRepresentationsGL.Loc.gl_ext fun u => ?_)
  by_cases e : u = w
  · subst e
    exact prw_placeInclusion u _
  · exact (cp_placeInclusion e _).trans (hx u e).symm
theorem cont_placeInclusion (w : Pl E) : Continuous (placeInclusion (n := n) w) :=
  (e0 E (n + 1)).symm.continuous.comp (continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w))
include d in
theorem spl (w : Pl E) : LocA.Spl (placeInclusion (n := n) w) (standardPlaceComponent w) where
  c1 := cont_placeInclusion w
  cp := (d.hS.continuousLocalComponent w).comp (e0 E (n + 1)).continuous
  pj := prw_placeInclusion w
  comm a b hb := (e0 E (n + 1)).injective (AutomorphicRepresentationsGL.Loc.gl_ext fun u => by
    have hb' : SimpleTraceFormula.cp w (e0 E (n + 1) b) = 1 := hb
    simp only [map_mul]
    by_cases e : u = w
    · subst e; rw [show AutomorphicRepresentationsGL.Loc.cp u (e0 E (n + 1) b) = 1 from hb', mul_one, one_mul]
    · rw [show AutomorphicRepresentationsGL.Loc.cp u (e0 E (n + 1) (placeInclusion w a)) = 1 from cp_placeInclusion e a, mul_one, one_mul])
  lg := lGrp_standardMatrixAlgebra_finiteAdelic
theorem j2_placeInclusion (w : Pl E) (a) : d.g.j2 (placeInclusion w a) = AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a :=
  Prod.ext (by show ((eI (A0 E n) 1).symm 1) = _; rw [map_one]; rfl)
    (e0_placeInclusion w a)
include d in
theorem plc_localEmbedding (w : Pl E) : SimpleTraceFormula.GlobalJacquetLanglandsLemmas.TotallyDisconnectedFactor (GA E (Fin (n + 1))) (AutomorphicComparison.GLv (Fin (n + 1)) w) (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w) := by
  refine ⟨LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w, (spl d w).lg1, (SimpleTraceFormula.cp w).comp (MonoidHom.snd _ _), (d.hS.continuousLocalComponent w).comp continuous_snd,
    fun g => AutomorphicRepresentationsGL.Loc.cp_jF_snd w g, fun x g hx => Prod.ext ?_ (AutomorphicRepresentationsGL.Loc.gl_ext fun u => ?_)⟩
  · show x.1 * 1 = 1 * x.1
    rw [mul_one, one_mul]
  · have hx' : SimpleTraceFormula.cp w x.2 = 1 := hx
    show SimpleTraceFormula.cp u (x.2 * (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w g).2) = SimpleTraceFormula.cp u ((AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w g).2 * x.2)
    simp only [map_mul]
    by_cases e : u = w
    · subst e; rw [hx', mul_one, one_mul]
    · rw [show SimpleTraceFormula.cp u (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w g).2 = 1 from AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e g, mul_one, one_mul]
end UnitaryTraceFormula.MatrixAlgebraLatticeDatum
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (GA Cusp)
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.MatrixAlgebraLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
  {S : Sym (A0 E n).ArchimedeanGLProduct A' ι κ} {w₀ : S.CoefficientSystem δ} {s₀ : (A0 E n).ArchimedeanGLProduct} {M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))}
  {i : M.Y →ₗ[ℂ] (Finset ι × δ → d.g.π.E)} {I : Module.End ℂ M.Y}
theorem emb_eqv (hM : IsHarm d.g w₀ s₀ M i I) {N Y} (hE : EmbedsInCochains d.g M i N Y) {w : Pl E}
    {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (n + 1)) w)} (a : LocA.OccursAlong (placeInclusion w) M N ρ) : ConjSelfDualComponents.Eqv d.g.π (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w) Y ρ := by
  have := d.lgH
  have := d.lgF
  obtain ⟨s, ir, j, j0, jm, je⟩ := a
  obtain ⟨e, he⟩ := hE
  obtain ⟨y₀, y0⟩ := DFunLike.ne_iff.1 j0
  have : i (e (j y₀)) ≠ 0 := fun z => y0 ((he _ (jm y₀)).2.1 (hM.inj (z.trans (map_zero i).symm)))
  obtain ⟨p, hp⟩ := Function.ne_iff.1 this
  refine ⟨⟨s, ir⟩, LinearMap.proj p ∘ₗ i ∘ₗ e ∘ₗ j, fun z => hp (DFunLike.congr_fun z y₀),
    fun y => (FlathDecompositionLemmas.mem_part d.g).1 (he _ (jm y)).1 p, fun b y => ?_⟩
  have h1 := hM.eqv (placeInclusion w b) (e (j y)) p
  rw [← (he _ (jm y)).2.2, ← je, j2_placeInclusion] at h1
  exact h1
theorem eqv_pi (hB : SimpleTraceFormula.CuspidalModelComparison) (Pi : Cusp E (Fin (n + 1))) (t : Triv (Real.log 2) Pi) (w : Pl E) :
    ConjSelfDualComponents.Eqv d.g.π (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w) (d.Zs Pi) (Pi.loc w) := by
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  obtain ⟨il, φ, φ0, φm, φe⟩ :=
    (hB E (n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos).2.2.2.2.2.2.1 Pi t w
  exact ⟨il.1, φ, φ0, φm, φe⟩
theorem irreducible_cuspSubspace (hB : SimpleTraceFormula.CuspidalModelComparison) (Pi : Cusp E (Fin (n + 1))) (t : Triv (Real.log 2) Pi) : d.g.π.IrrSub (d.Zs Pi) := by
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  exact ((hB E (n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos).2.2.1 _).2 ⟨Pi, t, rfl⟩
theorem iso_loc (hB : SimpleTraceFormula.CuspidalModelComparison) (hM : IsHarm d.g w₀ s₀ M i I) (Pi : Cusp E (Fin (n + 1))) (t : Triv (Real.log 2) Pi)
    {N} (hE : EmbedsInCochains d.g M i N (d.Zs Pi)) {w : Pl E} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (n + 1)) w)} (b : LocA.OccursAlong (placeInclusion w) M N ρ) :
    AutomorphicRepresentationsGL.IsIsomorphicRep ρ (Pi.loc w) := by
  have := d.lgH
  have := d.lgF
  have := d.hS.hasCompactOpenSubgroupBasis_local w
  exact ConjSelfDualComponents.unq d.g.hD d.g.disc d.g.compactApproximateIdentity₂ (plc_localEmbedding d w) (irreducible_cuspSubspace d hB Pi t) (emb_eqv d hM hE b) (eqv_pi d hB Pi t w)
theorem loc (hB : SimpleTraceFormula.CuspidalModelComparison) (hM : IsHarm d.g w₀ s₀ M i I) (Pi : Cusp E (Fin (n + 1))) (t : Triv (Real.log 2) Pi)
    (N : Submodule ℂ M.Y) (hN : IsIrreducibleSubrepresentation M N) (hE : EmbedsInCochains d.g M i N (d.Zs Pi)) (w : Pl E) :
    ∃ j : (Pi.loc w).Y →ₗ[ℂ] M.Y, j ≠ 0 ∧ (∀ y, j y ∈ N) ∧ ∀ x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)),
      (∀ u ≠ w, SimpleTraceFormula.cp u (e0 E (n + 1) x) = 1) → ∀ y, j ((Pi.loc w).π (SimpleTraceFormula.cp w (e0 E (n + 1) x)) y) = M.π x (j y) := by
  obtain ⟨⟨ρ, b, -⟩, -⟩ := LocA.occ M N hN (spl d w) hM.hm
  have r := iso_loc d hB hM Pi t hE b
  obtain ⟨-, -, j, j0, jm, je⟩ := b
  obtain ⟨j', j0', k⟩ := ConjSelfDualComponents.iso_map r j j0
  refine ⟨j', j0', fun y => ?_, fun x hx y => ?_⟩
  · obtain ⟨y, e, -⟩ := k y; rw [e]; exact jm y
  · obtain ⟨y', e, e'⟩ := k y; rw [e, e', je, placeInclusion_prw hx]
theorem strong_multiplicity_one_subspace (hB : SimpleTraceFormula.CuspidalModelComparison) (hM : IsHarm d.g w₀ s₀ M i I)
    (hs : ∀ Pi Pi' : Cusp E (Fin (n + 1)), Pi.Unitary → Pi'.Unitary → (∀ v, AutomorphicRepresentationsGL.IsIsomorphicRep (Pi.loc v) (Pi'.loc v)) → Pi = Pi')
    (Zs Zs' : Submodule ℂ d.g.π.E) (h : d.g.π.IrrSub Zs) (h' : d.g.π.IrrSub Zs') (N : Submodule ℂ M.Y) (hN : IsIrreducibleSubrepresentation M N)
    (hE : EmbedsInCochains d.g M i N Zs) (hE' : EmbedsInCochains d.g M i N Zs') : Zs = Zs' := by
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  have B := hB E (n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
  obtain ⟨Pi, t, rfl⟩ := (B.2.2.1 Zs).1 h
  obtain ⟨Pi', t', rfl⟩ := (B.2.2.1 Zs').1 h'
  suffices e : Pi = Pi' by rw [e]
  refine hs Pi Pi' (B.2.1 Pi t) (B.2.1 Pi' t') fun v => ?_
  obtain ⟨⟨ρ, b, -⟩, -⟩ := LocA.occ M N hN (spl d v) hM.hm
  exact ConjSelfDualComponents.iso_trans (ConjSelfDualComponents.iso_symm (iso_loc d hB hM Pi t hE b)) (iso_loc d hB hM Pi' t' hE' b)
end UnitaryTraceFormula.MatrixAlgebraLatticeDatum
end
end
