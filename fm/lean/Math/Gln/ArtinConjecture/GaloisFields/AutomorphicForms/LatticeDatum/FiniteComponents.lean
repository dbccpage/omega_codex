import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LatticeDatum.InfiniteComponents
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.CoefficientSystem
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical ComplexConjugate
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (GA Cusp coE CP)
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange
open ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.TotallyComplexLatticeDatum
section smoothInverse
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] {N : ℕ}
  (A : ArtinGalois.ArchimedeanStandardDatum.Arc (E := E) 𝔅 N)
theorem isOpenEmbedding_matrixEntries : Topology.IsOpenEmbedding (fun (x : A.ArchGeneralLinear) (i : A.I) (a b : Fin N) => (x i).val a b) :=
  Topology.IsOpenEmbedding.piMap fun _ => RankinSelbergTheory.GodementJacquetTestFunction₂.isOpenEmbedding_vL (𝕜 := ℂ) (n := N)
def twistedEntries (gi : A.I → GL (Fin N) ℂ) (m : CP E → Fin N → Fin N → ℂ) (i : A.I) (a b : Fin N) : ℂ :=
  ∑ c, ∑ e, (gi i).val a c * (if A.φ i = coE (wI A i) then m (wI A i) c e else conj (m (wI A i) c e)) * ((gi i)⁻¹).val e b
theorem contDiff_twistedEntries₂ (gi : A.I → GL (Fin N) ℂ) : ContDiff ℝ (⊤ : ℕ∞) (twistedEntries A gi) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  refine ContDiff.sum fun c _ => ContDiff.sum fun e _ => (contDiff_const.mul ?_).mul contDiff_const
  have h : ContDiff ℝ (⊤ : ℕ∞) fun m : CP E → Fin N → Fin N → ℂ => m (wI A i) c e :=
    (contDiff_apply ℝ ℂ e).comp ((contDiff_apply ℝ _ c).comp (contDiff_apply ℝ _ (wI A i)))
  split_ifs
  · exact h
  · exact Complex.conjCLE.contDiff.comp h
theorem eI_val_eq_twistedEntries (gi : A.I → GL (Fin N) ℂ) (x : SimpleTraceFormula.ArchimedeanGL₄ E N) (i : A.I) (a b : Fin N) :
    (eI A gi x i).val a b = twistedEntries A gi (fun w c e => (x.2 w).val c e) i a b := by
  have hs : ∀ c e, (ArtinGalois.ArchimedeanStandardDatum.conjAtIndex A i (x.2 (wI A i))).val c e =
      if A.φ i = coE (wI A i) then (x.2 (wI A i)).val c e else conj ((x.2 (wI A i)).val c e) := fun c e => by
    unfold ArtinGalois.ArchimedeanStandardDatum.conjAtIndex; split_ifs <;> simp [UnitaryBaseChange.MatrixLatticeDatum.cj]
  rw [archimedeanConjugation_apply, twistedEntries]
  simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_mul, hs]
  rw [Finset.sum_comm]
theorem smI_comp_eI_of_locally_smooth (gi : A.I → GL (Fin N) ℂ) {a : A.ArchGeneralLinear → ℂ} (hc : HasCompactSupport a)
    (h : ∀ x, ∃ G : (A.I → Fin N → Fin N → ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ᶠ y in 𝓝 x, a y = G fun i a b => (y i).val a b) :
    SmI fun x : SimpleTraceFormula.ArchimedeanGL₄ E N => a (eI A gi x) := by
  obtain ⟨Ψ, hΨ, e⟩ := UnitaryBaseChange.SmoothedCuspFormBound.ext_zero (isOpenEmbedding_matrixEntries A) hc h
  refine ⟨hc.comp_homeomorph (eI A gi).toHomeomorph, fun p => Ψ (twistedEntries A gi p.2),
    hΨ.comp ((contDiff_twistedEntries₂ A gi).comp contDiff_snd), fun x => ?_⟩
  show a (eI A gi x) = Ψ (twistedEntries A gi fun w i j => (x.2 w).val i j)
  rw [e]
  congr 1
  funext i a b
  exact eI_val_eq_twistedEntries A gi x i a b
end smoothInverse
section port
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ} (d : LatticeDatumChoices₃ E n)
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
theorem smooth_of_contDiff (S : Sym (A0 E n).ArchGeneralLinear A' ι κ)
    (hL : ∃ L : ((A0 E n).I → Fin (n + 1) → Fin (n + 1) → ℂ) → A', ContDiff ℝ (⊤ : ℕ∞) L ∧
      ∀ x, S.r x = L fun i a b => (x i).val a b) : d.g.SmoothedCuspFormsBounded₃ S := by
  obtain ⟨L, hL, hr⟩ := hL
  intro a f hc ha hf φ hφ
  have sa : SmI fun x : SimpleTraceFormula.ArchimedeanGL₄ E (n + 1) => a (eI (A0 E n) 1 x) := by
    refine smI_comp_eI_of_locally_smooth (A0 E n) 1 hc fun x => ?_
    obtain ⟨F, hF, ev⟩ := ha x
    exact ⟨F ∘ L, hF.comp hL, ev.mono fun y hy => by rw [hy, hr]; rfl⟩
  have sf : IsLocallyConstantCompactSupport₂ fun x => f ((UnitaryTraceFormula.e0 E (n + 1)).symm x) :=
    ⟨hf.1.comp_continuous (UnitaryTraceFormula.e0 E (n + 1)).symm.continuous, hf.2.comp_homeomorph (UnitaryTraceFormula.e0 E (n + 1)).symm.toHomeomorph⟩
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  obtain ⟨C, hC⟩ := d.secondHypothesis E _ _ d.μ d.D (d.hD _) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos _ _ sa sf φ hφ
  exact ⟨C, fun y => hC y⟩
def placeInclusion (w : Pl E) : AutomorphicComparison.GLv (Fin (n + 1)) w →* FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)) :=
  (UnitaryTraceFormula.e0 E (n + 1)).symm.toMulEquiv.toMonoidHom.comp ((MonoidHom.snd _ _).comp (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w))
def finiteComponentAt (w : Pl E) : FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)) →* AutomorphicComparison.GLv (Fin (n + 1)) w :=
  (SimpleTraceFormula.cp w).comp (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv.toMonoidHom
theorem e0_placeInclusion (w : Pl E) (a) : UnitaryTraceFormula.e0 E (n + 1) (placeInclusion (n := n) w a) = (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2 :=
  ContinuousMulEquiv.apply_symm_apply _ _
theorem prw_placeInclusion (w : Pl E) (a) : finiteComponentAt w (placeInclusion (n := n) w a) = a := by
  show SimpleTraceFormula.cp w (UnitaryTraceFormula.e0 E (n + 1) (placeInclusion w a)) = a
  rw [e0_placeInclusion]; exact AutomorphicRepresentationsGL.Loc.cp_jF_snd w a
theorem cp_placeInclusion {w u : Pl E} (h : u ≠ w) (a) : SimpleTraceFormula.cp u (UnitaryTraceFormula.e0 E (n + 1) (placeInclusion (n := n) w a)) = 1 := by
  rw [e0_placeInclusion]; exact AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h a
theorem placeInclusion_prw {w : Pl E} {x : FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1))} (hx : ∀ u ≠ w, SimpleTraceFormula.cp u (UnitaryTraceFormula.e0 E (n + 1) x) = 1) :
    placeInclusion w (SimpleTraceFormula.cp w (UnitaryTraceFormula.e0 E (n + 1) x)) = x := by
  refine (UnitaryTraceFormula.e0 E (n + 1)).injective (AutomorphicRepresentationsGL.Loc.gl_ext fun u => ?_)
  by_cases e : u = w
  · subst e
    exact prw_placeInclusion u _
  · exact (cp_placeInclusion e _).trans (hx u e).symm
theorem cont_placeInclusion (w : Pl E) : Continuous (placeInclusion (n := n) w) :=
  (UnitaryTraceFormula.e0 E (n + 1)).symm.continuous.comp (continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w))
include d in
theorem spl (w : Pl E) : LocA.Spl (placeInclusion (n := n) w) (finiteComponentAt w) where
  c1 := cont_placeInclusion w
  cp := (d.hS.continuousLocalComponent w).comp (UnitaryTraceFormula.e0 E (n + 1)).continuous
  pj := prw_placeInclusion w
  comm a b hb := (UnitaryTraceFormula.e0 E (n + 1)).injective (AutomorphicRepresentationsGL.Loc.gl_ext fun u => by
    have hb' : SimpleTraceFormula.cp w (UnitaryTraceFormula.e0 E (n + 1) b) = 1 := hb
    simp only [map_mul]
    by_cases e : u = w
    · subst e; rw [show AutomorphicRepresentationsGL.Loc.cp u (UnitaryTraceFormula.e0 E (n + 1) b) = 1 from hb', mul_one, one_mul]
    · rw [show AutomorphicRepresentationsGL.Loc.cp u (UnitaryTraceFormula.e0 E (n + 1) (placeInclusion w a)) = 1 from cp_placeInclusion e a, mul_one, one_mul])
  lg := lGrp_HF
theorem j2_placeInclusion (w : Pl E) (a) : d.g.j2 (placeInclusion w a) = AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a :=
  Prod.ext (by show ((eI (A0 E n) 1).symm 1) = _; rw [map_one]; rfl)
    (e0_placeInclusion w a)
include d in
theorem placeEmbedding_generalLinear (w : Pl E) : SimpleTraceFormula.GlobalJacquetLanglandsLemmas.TotallyDisconnectedFactor (GA E (Fin (n + 1))) (AutomorphicComparison.GLv (Fin (n + 1)) w) (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w) := by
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
variable {S : Sym (A0 E n).ArchGeneralLinear A' ι κ} {w₀ : S.CoefficientSystem δ} {s₀ : (A0 E n).ArchGeneralLinear} {M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)))}
  {i : M.Y →ₗ[ℂ] (Finset ι × δ → d.g.π.E)} {I : Module.End ℂ M.Y}
theorem emb_eqv (hM : IsHarm d.g w₀ s₀ M i I) {N Y} (hE : EmbedsInCochains₄ d.g M i N Y) {w : Pl E}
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
theorem irrSub_Zs (hB : SimpleTraceFormula.CuspidalModelComparison) (Pi : Cusp E (Fin (n + 1))) (t : Triv (Real.log 2) Pi) : d.g.π.IrrSub (d.Zs Pi) := by
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  exact ((hB E (n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos).2.2.1 _).2 ⟨Pi, t, rfl⟩
theorem iso_loc (hB : SimpleTraceFormula.CuspidalModelComparison) (hM : IsHarm d.g w₀ s₀ M i I) (Pi : Cusp E (Fin (n + 1))) (t : Triv (Real.log 2) Pi)
    {N} (hE : EmbedsInCochains₄ d.g M i N (d.Zs Pi)) {w : Pl E} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (n + 1)) w)} (b : LocA.OccursAlong (placeInclusion w) M N ρ) :
    AutomorphicRepresentationsGL.IsIsomorphicRep ρ (Pi.loc w) := by
  have := d.lgH
  have := d.lgF
  have := d.hS.hasCompactOpenSubgroupBasis_local w
  exact ConjSelfDualComponents.unq d.g.hD d.g.disc d.g.compactApproximateIdentity₂ (placeEmbedding_generalLinear d w) (irrSub_Zs d hB Pi t) (emb_eqv d hM hE b) (eqv_pi d hB Pi t w)
theorem exists_local_component_intertwiner (hB : SimpleTraceFormula.CuspidalModelComparison) (hM : IsHarm d.g w₀ s₀ M i I) (Pi : Cusp E (Fin (n + 1))) (t : Triv (Real.log 2) Pi)
    (N : Submodule ℂ M.Y) (hN : IsIrreducibleSubrepresentation M N) (hE : EmbedsInCochains₄ d.g M i N (d.Zs Pi)) (w : Pl E) :
    ∃ j : (Pi.loc w).Y →ₗ[ℂ] M.Y, j ≠ 0 ∧ (∀ y, j y ∈ N) ∧ ∀ x : FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)),
      (∀ u ≠ w, SimpleTraceFormula.cp u (UnitaryTraceFormula.e0 E (n + 1) x) = 1) → ∀ y, j ((Pi.loc w).π (SimpleTraceFormula.cp w (UnitaryTraceFormula.e0 E (n + 1) x)) y) = M.π x (j y) := by
  obtain ⟨⟨ρ, b, -⟩, -⟩ := LocA.occ M N hN (spl d w) hM.hm
  have r := iso_loc d hB hM Pi t hE b
  obtain ⟨-, -, j, j0, jm, je⟩ := b
  obtain ⟨j', j0', k⟩ := ConjSelfDualComponents.iso_map r j j0
  refine ⟨j', j0', fun y => ?_, fun x hx y => ?_⟩
  · obtain ⟨y, e, -⟩ := k y; rw [e]; exact jm y
  · obtain ⟨y', e, e'⟩ := k y; rw [e, e', je, placeInclusion_prw hx]
theorem irrSub_eq_of_embedding (hB : SimpleTraceFormula.CuspidalModelComparison) (hM : IsHarm d.g w₀ s₀ M i I)
    (hs : ∀ Pi Pi' : Cusp E (Fin (n + 1)), Pi.Unitary → Pi'.Unitary → (∀ v, AutomorphicRepresentationsGL.IsIsomorphicRep (Pi.loc v) (Pi'.loc v)) → Pi = Pi')
    (Zs Zs' : Submodule ℂ d.g.π.E) (h : d.g.π.IrrSub Zs) (h' : d.g.π.IrrSub Zs') (N : Submodule ℂ M.Y) (hN : IsIrreducibleSubrepresentation M N)
    (hE : EmbedsInCochains₄ d.g M i N Zs) (hE' : EmbedsInCochains₄ d.g M i N Zs') : Zs = Zs' := by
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
theorem latticeDatum_smooth_of_isHarmonic (hM : IsHarm d.g w₀ s₀ M i I) : SpectralCorrespondence d.g M i d.cor := by
  have hB := SimpleTraceFormula.cuspidalModelComparison_holds
  have hs : ∀ Pi Pi' : Cusp E (Fin (n + 1)), Pi.Unitary → Pi'.Unitary → (∀ v, AutomorphicRepresentationsGL.IsIsomorphicRep (Pi.loc v) (Pi'.loc v)) → Pi = Pi' :=
    fun Pi Pi' _ _ h => SimpleTraceFormula.strongMultiplicityOne_of_isobaric₄ CyclicBaseChange.Top.inn.smo CyclicBaseChange.Top.inn.glob _ _ Pi Pi' (Filter.Eventually.of_forall h)
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  have b := hB E (n + 1) (Real.log 2) d.μ d.D (d.hD _) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
  obtain ⟨-, b2, b3, b4, -, b6, -, -, -⟩ := b
  have un : ∀ Zs Pi, d.cor Zs Pi → Pi.Unitary := fun Zs Pi h => b2 Pi h.1
  have ex : ∀ Zs, d.g.π.IrrSub Zs → ∃ Pi, d.cor Zs Pi := fun Zs h => (b3 Zs).1 h
  refine { ex := ex, irr := ?_, fn := ?_, inj := ?_, loc := ?_, smo := ?_, inf := ?_, same := ?_, occ := ?_, orth := b6 }
  · exact fun Zs Pi h => ⟨(b3 Zs).2 ⟨Pi, h⟩, un _ _ h⟩
  · rintro Zs Pi Pi' ⟨t, rfl⟩ ⟨t', e⟩
    exact b4 _ _ t t' e
  · rintro Zs Zs' Pi ⟨t, rfl⟩ ⟨t', rfl⟩
    rfl
  · rintro Zs Pi ⟨t, rfl⟩ N hN hE w
    exact exists_local_component_intertwiner d hB hM Pi t N hN hE w
  · exact fun Zs Zs' h h' N hN hE hE' => irrSub_eq_of_embedding d hB hM hs Zs Zs' h h' N hN hE hE'
  · rintro Zs Pi ⟨t, rfl⟩ X hX j Y hY u₀ hu φ hφ
    exact clInf d hB UnitaryBaseChange.arc RankinSelbergTheory.Main.ms Pi t X hX j Y hY u₀ hu φ hφ
  · rintro Zs Zs' Pi Pi' a ⟨t, rfl⟩ ⟨t', rfl⟩ hw hw' X hX
    exact clSame d hB UnitaryBaseChange.arc RankinSelbergTheory.Main.h2 ExteriorWeightCohomology.w5 Pi Pi' a t t' hw hw' X hX
  · rintro Zs Pi ⟨t, rfl⟩ X hX j
    exact clOcc d hB UnitaryBaseChange.arc Pi t X hX j
end port
end ArtinGaloisProofs.TotallyComplexLatticeDatum
