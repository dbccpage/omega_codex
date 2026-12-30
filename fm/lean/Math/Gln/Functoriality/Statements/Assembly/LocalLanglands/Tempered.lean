import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.IntegrabilityDefs
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.MatrixCoefficientDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.LocalConverse
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.UnitaryInduction
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.TemperedBound
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GeometricLemma
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.LinkedSegments
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Segments
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.LanglandsEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Gln.Functoriality.Statements.LocalFields.Transport.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Consistency
import Gln.Functoriality.Statements.LocalFields.Transport.ValuationRing
import Gln.Functoriality.Statements.LocalFields.Transport.WeilDeligne
import Gln.Functoriality.Statements.LocalFields.Transport.IrreducibleRepresentations
import Gln.Functoriality.Statements.LocalFields.Transport.Measures
import Gln.Functoriality.Statements.LocalFields.Transport.LocalFactors
import Gln.Functoriality.Statements.LocalFields.Transport.ArtinMap
import Gln.Functoriality.Statements.LocalFields.Transport.EpsilonInduction
import Gln.Functoriality.Statements.LocalFields.Transport.HenniartUniqueness
import Gln.Functoriality.Statements.LocalFields.Transport.PushPull
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
namespace LocalCorrespondence
namespace SquareIntegrableTempered
variable {x : LF} {n : ℕ}
theorem good (I : GenericInducedData) (M : LocalFieldModel x) (σ : Irr x n) : (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp).Good := M.tp.good (I.good x n σ)
theorem adm {pt : WeilDeligneTheory.Pt} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) pt.v)} (g : ρ.Good) : SymplecticTransfer.Admis ρ.π := LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL pt.v ρ.π g.1 g.2
theorem lp_of {pt : WeilDeligneTheory.Pt} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) pt.v)} {B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ} (hB : RamanujanSelberg.IsInvariantInnerProduct₂ ρ B)
    (h : ∀ y y', RamanujanSelberg.L2e fun g => B (ρ.π g y) y') : LpR ρ (Set.Ioi 2) :=
  ⟨B, hB, fun ν hν p hp a b => h a b ν hν p hp⟩
theorem l2_of {pt : WeilDeligneTheory.Pt} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) pt.v)} {B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ}
    (h : ∀ ν : Measure (GeneralLinearGroup.det : AutomorphicComparison.GLv (Fin n) pt.v →* (pt.v.adicCompletion pt.k)ˣ).ker, ν.IsHaarMeasure →
      ∀ p ∈ Set.Ioi (2 : ℝ), ∀ a b, MemLp (fun h => B (ρ.π h.1 a) b) (ENNReal.ofReal p) ν) :
    ∀ y y', RamanujanSelberg.L2e fun g => B (ρ.π g y) y' := fun a b ν hν p hp => h ν hν p hp a b
end SquareIntegrableTempered
open SquareIntegrableTempered
theorem harmonic (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (I : GenericInducedData) (hM : MOD) (h0 : ModelNonempty) (h1 : PSp) (h2 : WeilDeligneDictionary.ParameterTemperedCompat) (h3 : LpT) (h4 : LpD) (h5 : LpA) (h6 : LpB) : Harmonic := by
  intro a ε r hL
  have par : ∀ x (M : LocalFieldModel x) n (σ : Irr x n), M.par (r x n σ) = AutomorphicRepresentationsGL.rec' M.pt _ (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) :=
    fun x M n σ => (hM a ε r hL x M).2.2 n σ
  refine ⟨fun x n σ hn => ?_, fun x n σ => ?_⟩
  · obtain ⟨M⟩ := h0 x
    have g := good I M σ
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [h3 x M n σ, h4 M.pt n _ g, (LocalCoefficients.Det.locP S).z93 M.pt (Fin n) _ ‹_› g, (h1 x M).2.2 n _ 0, par]
  · obtain ⟨M⟩ := h0 x
    have g := good I M σ
    rw [h3 x M n σ, (h2 x M n _).1, par]
    constructor
    · rintro ⟨B, hB, h⟩
      exact h6 S M.pt n _ B g hB (RamanujanSelberg.casselmanCriterionConverse_holds _ n M.pt.v _ B g (adm g) hB |>.1 (l2_of h))
    · intro h
      obtain ⟨⟨B, hB⟩, hJ⟩ := h5 S M.pt n _ g h
      exact lp_of hB (RamanujanSelberg.l2F _ n M.pt.v _ B (adm g) hJ hB.1 hB.2.1 hB.2.2)
end LocalCorrespondence
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCorrespondence.InvariantFormStandard
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open AutomorphicRepresentationsGL (rec' reidx IsIsomorphicRep reindexToFin)
open WeilDeligneTheory (Pt)
open LocalHarmonicAnalysis.LinkedSegments (cl)
variable {x : Pt} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem form_of {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {ρ : Rp (GLv ι v)} {δ : SymplecticTransfer.SqInt v ι}
    (h : IsIsomorphicRep ρ (AutomorphicComparison.squareIntegrableRep δ)) : ∃ B : ρ.Y →ₗ⋆[ℂ] ρ.Y →ₗ[ℂ] ℂ, LocalHarmonicAnalysis.GelfandKazhdan.IsPositiveSemidefiniteForm B ∧
      (∀ z, B z z = 0 → z = 0) ∧ ∀ g y y', B (ρ.π g y) (ρ.π g y') = B y y' := by
  obtain ⟨e, he⟩ := h
  have ne : ∀ y, y ≠ 0 → 0 < (δ.ip y y).re := δ.ip_pos
  refine ⟨LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun a b => δ.ip (e a) (e b))
    (fun a a' b => by simp) (fun c a b => by simp) (fun a b b' => by simp) (fun c a b => by simp),
    ⟨fun a b => ?_, fun a => ?_⟩, fun z hz => ?_, fun g y y' => ?_⟩
  · simpa using δ.ip_symm (e a) (e b)
  · by_cases z : a = 0
    · simp [z]
    · exact (ne _ (by simpa using z)).le
  · by_contra c
    have := ne (e z) (by simpa using c)
    simp only [LinearMap.mk₂'ₛₗ_apply] at hz
    simp [hz] at this
  · simp only [LinearMap.mk₂'ₛₗ_apply, he]
    exact δ.ip_inv g _ _
theorem centralExponent_eq_zero_of_invariant_form [Nonempty ι] {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {B : ρ.Y →ₗ⋆[ℂ] ρ.Y →ₗ[ℂ] ℂ} (hp : ∀ z, B z z = 0 → z = 0)
    (hi : ∀ g y y', B (ρ.π g y) (ρ.π g y') = B y y') : LocalHarmonicAnalysis.GeometricLemma.nx (cl ρ) = 0 := by
  obtain ⟨ω, h1, h2⟩ := LocalHarmonicAnalysis.GeometricLemma.CE_card_mul_nx_cl (x := x) (ρ := ρ) g (1 : ℤ)
  have := g.2.1
  obtain ⟨y, y0⟩ := exists_ne (0 : ρ.Y)
  have e := hi (LocalHarmonicAnalysis.Jac.tG x.v fun _ => (1 : ℤ)) y y
  rw [h1] at e
  simp only [Module.End.one_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at e
  have b0 : B y y ≠ 0 := mt (hp y) y0
  have e1 : starRingEnd ℂ ω * ω = 1 := mul_right_cancel₀ b0 (by rw [one_mul]; linear_combination e)
  have n1 : ‖ω‖ = 1 := by
    have := congrArg norm e1
    simp only [norm_mul, Complex.norm_conj, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) two_ne_zero).1 (by rw [_root_.sq]; exact this)
  rw [n1] at h2
  have q1 := SymplecticTransfer.one_lt_residueCard₇ x.v
  have l0 : Real.log (SymplecticTransfer.qv x.v) ≠ 0 := (Real.log_pos q1).ne'
  have := congrArg Real.log h2
  rw [Real.log_one, Real.log_rpow (by linarith)] at this
  have c0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have := (mul_eq_zero.1 this.symm).resolve_right l0
  simpa [c0] using this
theorem std' (L : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems) (R : AutomorphicRepresentationsGL.IsRec x (rec' x)) (W : AutomorphicRepresentationsGL.WeilGroupTheorems) {ρ : Rp (GLv (Fin n) x.v)} (h : ρ.Good)
    (t : ∀ a ∈ rec' x _ ρ, a.2 = 0) : ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → WeilDeligneTheory.IrrF x × ℝ) (π : ∀ i, Rp (GLv (β.B i) x.v)),
      (∀ i, (π i).Good ∧ rec' x _ (π i) = {a i}) ∧ (∀ i, (a i).2 = 0) ∧ AutomorphicRepresentationsGL.IrrFn (ParabolicInducedSpace β π 0) ∧ AutomorphicComparison.Quo (ParabolicInducedSpace β π 0) ρ := by
  obtain ⟨β, a, e, c, -⟩ := AutomorphicComparison.exists_blocks (rec' x _ ρ) (fun a => (WeilDeligneTheory.locOf x).dim a.1) Prod.snd
    (fun _ _ => (W.laws x).dim_pos _) ((R.dim _ ρ h).trans (Fintype.card_fin n))
  choose π g using fun i => R.surj (β.B i) {a i} (by simp [parameterDim, c])
  have a0 : ∀ i, (a i).2 = 0 := fun i => t _ (e ▸ AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩)
  have np : ∀ b c : WeilDeligneTheory.IrrF x × ℝ, b.2 = 0 → c.2 = 0 → ¬ ZelevinskySegmentPrecedes (l := WeilDeligneTheory.locOf x) b c := fun b c hb hc ⟨_, k, k1, _, k3, k4⟩ => by
    rw [hb, hc] at k3
    have : ((WeilDeligneTheory.locOf x).len b.1 : ℝ) < k + (WeilDeligneTheory.locOf x).len c.1 := by exact_mod_cast k4
    have : (1 : ℝ) ≤ k := by exact_mod_cast k1
    linarith
  obtain ⟨⟨ρ', g', q⟩, u⟩ := (L.z1 x n β π).2 a g (fun i j _ => np _ _ (a0 i) (a0 j))
  refine ⟨β, a, π, g, a0, u.2 fun p hp q hq => ?_, AutomorphicRepresentationsGL.Lc.quo_iso q (R.inj _ ρ' ρ g' h ?_)⟩
  · obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 hp
    obtain ⟨j, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 hq
    exact np _ _ (a0 i) (a0 j)
  · rw [R.lang _ β π a ρ' g (fun i j _ => np _ _ (a0 i) (a0 j)) g' q, e]
end LocalCorrespondence.InvariantFormStandard
namespace LocalCorrespondence
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open AutomorphicRepresentationsGL (rec' reidx IsIsomorphicRep reindexToFin)
open LocalHarmonicAnalysis.LinkedSegments (cl)
theorem lpa : LpA := fun S pt n ρ g h => by
  have L := LocalCoefficients.Det.locP S
  have R := (LocalCoefficients.recs S).1 pt
  obtain ⟨β, a, π, gp, a0, ir, T, hT, hE⟩ := InvariantFormStandard.std' L R LocalCoefficients.wlf g h
  have gi := fun i => (gp i).1
  have ne : ∀ i, Nonempty (β.B i) := fun i => ⟨⟨(β.surj i).choose, (β.surj i).choose_spec⟩⟩
  have ea : ∀ i, a i = ((a i).1, 0) := fun i => Prod.ext rfl (a0 i)
  have sq : ∀ i, ∃ δ : SymplecticTransfer.SqInt pt.v (β.B i), IsIsomorphicRep (π i) (AutomorphicComparison.squareIntegrableRep δ) := fun i =>
    (L.z93 pt (β.B i) (π i) (ne i) (gi i)).2 ⟨(a i).1, by rw [(gp i).2, ← ea]⟩
  choose δ hδ using sq
  have fm := fun i => InvariantFormStandard.form_of (hδ i)
  obtain ⟨Bf, pB, zB, iB⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.unitary_blockInducedRepresentation gi fm
  have hI := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_fn.1 ir
  let T' : ParabolicInducedSpace β π 0 →ₗ[ℂ] ρ.Y := T ∘ₗ (ParabolicInducedSpace β π 0).subtype
  have eq : ∀ l f, T' (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.BlockInducedRepresentation π l f) = ρ.π l (T' f) := fun l f => hE l f.1 f.2
  have sj : Function.Surjective T' := fun y => by
    obtain ⟨f, hf, e⟩ := (Submodule.mem_map).1 (hT.ge (Submodule.mem_top (x := y)))
    exact ⟨⟨f, hf⟩, e⟩
  have := g.2.1
  have ij : Function.Injective T' := LinearMap.ker_eq_bot.1 ((hI.2 (LinearMap.ker T') fun l f hf => by
    rw [LinearMap.mem_ker, eq, LinearMap.mem_ker.1 hf, map_zero]).resolve_right fun e => by
      obtain ⟨y, y0⟩ := exists_ne (0 : ρ.Y)
      obtain ⟨f, rfl⟩ := sj y
      exact y0 (LinearMap.mem_ker.1 (e.ge (Submodule.mem_top (x := f)))))
  let e := LinearEquiv.ofBijective T' ⟨ij, sj⟩
  have es : ∀ l y, e.symm (ρ.π l y) = LocalHarmonicAnalysis.BernsteinZelevinskyTheory.BlockInducedRepresentation π l (e.symm y) := fun l y => e.injective (by
    rw [e.apply_symm_apply]
    exact ((eq l _).trans (congrArg _ (e.apply_symm_apply y))).symm)
  refine ⟨⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun a b => Bf (e.symm b) (e.symm a))
    (fun a a' b => by simp) (fun c a b => by simp) (fun a b b' => by simp) (fun c a b => by simp),
    fun l a b => ?_, fun a b => ?_, fun a a0 => ?_⟩, ?_⟩
  · simp only [LinearMap.mk₂'ₛₗ_apply, es, iB]
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    exact pB.symm _ _
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    refine lt_of_le_of_ne (pB.pos _) fun c => ?_
    have z : Bf (e.symm a) (e.symm a) = 0 := Complex.ext c.symm (by
      simpa using Complex.conj_eq_iff_im.1 (pB.symm (e.symm a) (e.symm a)).symm)
    exact a0 (by simpa using zB _ z)
  by_cases n0 : n = 0
  · exact fun i i0 hi => by omega
  have dc : ∀ i, LocalHarmonicAnalysis.GeometricLemma.IsSegmentClass (cl (π i)) := fun i => by
    have := ne i
    have gf : (reindexToFin (π i)).Good := AutomorphicRepresentationsGL.Lc.good_reidx _ (gi i)
    have er : rec' pt _ (reindexToFin (π i)) = {((a i).1, 0)} := by
      rw [← R.iso _ _ (Fintype.equivFin (β.B i)).symm (π i) (reindexToFin (π i)) (gi i) ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩,
        (gp i).2, ← ea]
    obtain ⟨δ', h'⟩ := (L.z93 pt _ (reindexToFin (π i)) ⟨⟨0, Fintype.card_pos⟩⟩ gf).2 ⟨_, er⟩
    obtain ⟨Δ, sg⟩ := LocalHarmonicAnalysis.LinkedSegments.sq_seg LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_holds Fintype.card_pos δ'
    exact ⟨_, _, _, _, _, _, AutomorphicRepresentationsGL.ZelevinskyClassification.seg_iso (AutomorphicRepresentationsGL.ZelevinskyClassification.sy h') sg, LocalHarmonicAnalysis.LinkedSegments.class_reindex _ (gi i), rfl⟩
  have hom : LocalHarmonicAnalysis.GeometricLemma.Hom (List.ofFn fun i => cl (π i)) 0 := fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    obtain ⟨B, -, z, hi⟩ := fm i
    have := ne i
    exact ⟨dc i, InvariantFormStandard.centralExponent_eq_zero_of_invariant_form (gi i) z hi⟩
  have E : AutomorphicRepresentationsGL.Lc.Emb (ParabolicInducedSpace β π 0) ρ := (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0)).2
    ⟨e.symm.toLinearMap, fun l y _ => es l y, e.symm.injective⟩
  refine RamanujanSelberg.TemperedCasselmanBound₂.casselmanExponentBound_of_tempered g (LocalHarmonicAnalysis.GeometricLemma.twistedTempered_of_homogeneous (fun z => ?_) hom ⟨n, ρ, β, π, g, rfl, ⟨gi, rfl⟩, E⟩).2.1
  have p := (β.blk ⟨0, Nat.pos_of_ne_zero n0⟩).pos
  have := congrArg List.length z
  simp at this
  omega
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace CentralExponentUnitary
open AutomorphicComparison (Rp GLv)
theorem hasCentralExponent_zero_of_unitary {K : Type} [Field K] [NumberField K] {v : RamanujanSelberg.Pl K} {n : ℕ} {ρ : Rp (GLv (Fin n) v)} {B}
    (g : ρ.Good) (u : RamanujanSelberg.IsInvariantInnerProduct₂ ρ B) : LocalHarmonicAnalysis.SquareIntegrableExponents.HasCentralExponent ρ 0 := fun m => by
  obtain ⟨ω, a, -⟩ := LocalHarmonicAnalysis.SquareIntegrableExponents.exists_central_scalar_QE_iff g m
  refine ⟨ω, a, ?_⟩
  obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
  have i := u.1 (LocalHarmonicAnalysis.Jac.tG v fun _ => m) y y
  rw [a] at i
  have p := u.2.2 y hy
  have k : (ω * (starRingEnd ℂ) ω) * B y y = B y y := by
    simp at i
    linear_combination i
  have b0 : B y y ≠ 0 := fun z => by simp [z] at p
  have k1 : ω * (starRingEnd ℂ) ω = 1 := mul_right_cancel₀ b0 (by simpa using k)
  have k2 : ‖ω‖ * ‖ω‖ = 1 := by
    have := congrArg norm k1
    simpa using this
  have k3 : ‖ω‖ = 1 := by nlinarith [norm_nonneg ω, sq_nonneg (‖ω‖ - 1)]
  simp [k3]
end CentralExponentUnitary
open CentralExponentUnitary in
theorem lpb : LpB := fun S pt n ρ B g u j => by
  have R := (LocalCoefficients.recs S).1 pt
  have P := LocalCoefficients.Det.locP S
  rcases n.eq_zero_or_pos with rfl | n0
  · intro a ha
    obtain ⟨t, e⟩ := Multiset.exists_cons_of_mem ha
    have d := R.dim _ ρ g
    have := (LocalCoefficients.wlf.laws pt).dim_pos a.1
    rw [e] at d
    simp [parameterDim] at d
    omega
  obtain ⟨β, d, e, m, h, E⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_embedding_essentiallySquareIntegrable_product n0 g
  have ce : ∀ i, LocalHarmonicAnalysis.SquareIntegrableExponents.HasCentralExponent (d i) (Fintype.card (β.B i) * e i) := fun i => by
    have := AutomorphicRepresentationsGL.Lc.ne_B β i
    have := LocalHarmonicAnalysis.GeometricLemma.CE_card_mul_nx_cl (h i).1
    rwa [(LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ (h i).2).2] at this
  have z := RamanujanSelberg.SegmentExponentVanishing.zero g j E m ce (hasCentralExponent_zero_of_unitary g u)
  choose d' g' dd using fun i => AutomorphicRepresentationsGL.Red.exists_dual (h i).1
  obtain ⟨τ, gτ, dτ, q⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.emb_dual (fun i => (h i).1) g' dd g E
  have r0 : ∀ i, ∃ a, AutomorphicRepresentationsGL.rec' pt _ (d' i) = {(a, 0)} := fun i => by
    have ne := AutomorphicRepresentationsGL.Lc.ne_B β i
    have k := LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_dual (h i).1 (g' i) (dd i) (h i).2
    rw [z i, neg_zero] at k
    obtain ⟨δ, t⟩ := k
    rw [Complex.ofReal_zero, AutomorphicComparison.tw_zero] at t
    exact (P.z93 pt _ (d' i) ne (g' i)).1 ⟨δ, t⟩
  choose a ha using r0
  have l := R.lang _ β d' (fun i => (a i, 0)) τ (fun i => ⟨g' i, ha i⟩)
    (AutomorphicRepresentationsGL.Lc.noPrec fun _ _ _ => le_rfl) gτ q
  have r := R.dual _ τ ρ gτ g (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.dual_symm dτ)
  intro c hc
  rw [r, l] at hc
  simp only [dualP, Multiset.mem_map] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  simp only [AutomorphicComparison.sum_sing, Multiset.mem_map] at hb
  obtain ⟨i, -, rfl⟩ := hb
  simp
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc Topology
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace LpIntegrabilityPullback
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] {S C H : Subgroup G} [MeasurableSpace S] [BorelSpace S]
  [LocallyCompactSpace S] [SecondCountableTopology S]

theorem unfold (hCo : IsOpen (C : Set G)) (hHo : IsOpen (H : Set G)) (hCH : C ≤ H) (hSH : S ≤ H)
    (cov : ∀ g ∈ H, ∃ s : S, s.1⁻¹ * g ∈ C)
    (ν : Measure S) [ν.IsHaarMeasure] (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ] (φ : G → ℝ≥0∞) (hφ : Measurable φ) :
    ν {x : S | x.1 ∈ C} * ∫⁻ g in (H : Set G), φ g ∂μ = ∫⁻ k in (C : Set G), ∫⁻ s : S, φ (s.1 * k) ∂ν ∂μ := by
  have mv : Measurable (Subtype.val : S → G) := continuous_subtype_val.measurable
  have mC : MeasurableSet (C : Set G) := hCo.measurableSet
  have mH : MeasurableSet (H : Set G) := hHo.measurableSet
  have θ : ∀ g ∈ H, ν {s : S | s.1⁻¹ * g ∈ C} = ν {x : S | x.1 ∈ C} := fun g hg => by
    obtain ⟨s0, h0⟩ := cov g hg
    have e : {s : S | s.1⁻¹ * g ∈ C} = (fun h => s0⁻¹ * h) ⁻¹' {x : S | x.1 ∈ C} := Set.ext fun s => by
      have e1 : s.1⁻¹ * g = (s0⁻¹ * s).1⁻¹ * (s0.1⁻¹ * g) := by simp [mul_assoc]
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [e1, C.mul_mem_cancel_right h0, C.inv_mem_iff]
    rw [e, measure_preimage_mul]
  have mI : Measurable fun p : S × G => (C : Set G).indicator (1 : G → ℝ≥0∞) (p.1.1⁻¹ * p.2) :=
    (measurable_one.indicator mC).comp ((mv.comp measurable_fst).inv.mul measurable_snd)
  let F : S → G → ℝ≥0∞ := fun s g => (H : Set G).indicator φ g * (C : Set G).indicator 1 (s.1⁻¹ * g)
  have mF : Measurable (Function.uncurry F) :=
    ((hφ.indicator mH).comp measurable_snd).mul mI
  have s1 : ν {x : S | x.1 ∈ C} * ∫⁻ g in (H : Set G), φ g ∂μ = ∫⁻ g, ∫⁻ s, F s g ∂ν ∂μ := by
    rw [← lintegral_indicator mH, ← lintegral_const_mul _ (hφ.indicator mH)]
    refine lintegral_congr fun g => ?_
    by_cases hg : g ∈ H
    · have ms : MeasurableSet {s : S | s.1⁻¹ * g ∈ C} :=
        mC.preimage (mv.inv.mul_const g)
      have : ∀ s : S, F s g = (H : Set G).indicator φ g * {s : S | s.1⁻¹ * g ∈ C}.indicator 1 s := fun s => by
        show _ * _ = _ * _
        congr 1
      simp only [this]
      rw [lintegral_const_mul _ (measurable_one.indicator ms), lintegral_indicator_one ms, θ g hg, mul_comm]
    · simp [F, hg]
  have s2 : ∀ s : S, ∫⁻ g, F s g ∂μ = ∫⁻ g in (C : Set G), φ (s.1 * g) ∂μ := fun s => by
    rw [← lintegral_mul_left_eq_self (F s) s.1, ← lintegral_indicator mC]
    refine lintegral_congr fun g => ?_
    by_cases hg : g ∈ C
    · have : s.1 * g ∈ H := H.mul_mem (hSH s.2) (hCH hg)
      simp [F, hg, this]
    · simp [F, hg]
  rw [s1, lintegral_lintegral_swap (f := fun g s => F s g) (mF.comp measurable_swap).aemeasurable]
  simp only [s2]
  exact lintegral_lintegral_swap ((hφ.comp ((mv.comp measurable_fst).mul measurable_snd)).aemeasurable)

theorem nh {ρ : AutomorphicComparison.Rp G} (hs : SymplecticTransfer.Smooth ρ.π) (a : ρ.Y) (k : G) : {x | ρ.π x a = ρ.π k a} ∈ 𝓝 k := by
  have o : IsOpen ((fun x => k⁻¹ * x) ⁻¹' {h | ρ.π h a = a}) := (hs a).preimage (by fun_prop)
  refine Filter.mem_of_superset (o.mem_nhds (by simp)) fun x hx => ?_
  have hx' : ρ.π (k⁻¹ * x) a = a := hx
  show ρ.π x a = ρ.π k a
  conv_rhs => rw [← hx']
  rw [← Module.End.mul_apply, ← map_mul]; simp

theorem coef_cont {ρ : AutomorphicComparison.Rp G} (hs : SymplecticTransfer.Smooth ρ.π) (B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ) (a b : ρ.Y) :
    Continuous fun g => B (ρ.π g a) b := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have : (fun x => B (ρ.π x a) b) =ᶠ[𝓝 g] fun _ => B (ρ.π g a) b :=
    Filter.mem_of_superset (nh hs a g) fun x hx => by
      have hx' : ρ.π x a = ρ.π g a := hx
      simp [hx']
  exact continuousAt_const.congr this.symm

theorem coef_meas {ρ : AutomorphicComparison.Rp G} (hs : SymplecticTransfer.Smooth ρ.π) (B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ) (a b : ρ.Y) :
    Measurable fun g => ‖B (ρ.π g a) b‖ₑ ^ 2 := (coef_cont hs B a b).measurable.enorm.pow_const 2

theorem mul_coef {ρ : AutomorphicComparison.Rp G} (x k : G) (a : ρ.Y) : ρ.π (x * k) a = ρ.π x (ρ.π k a) := by
  rw [map_mul, Module.End.mul_apply]

theorem fwd (hCo : IsOpen (C : Set G)) (hCc : IsCompact (C : Set G)) (hHo : IsOpen (H : Set G)) (hCH : C ≤ H) (hSH : S ≤ H)
    (cov : ∀ g ∈ H, ∃ s : S, s.1⁻¹ * g ∈ C)
    (ν : Measure S) [ν.IsHaarMeasure] (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ]
    {ρ : AutomorphicComparison.Rp G} (hs : SymplecticTransfer.Smooth ρ.π) (B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ) (b : ρ.Y)
    (h : ∀ a, ∫⁻ s : S, ‖B (ρ.π s.1 a) b‖ₑ ^ 2 ∂ν < ⊤) (a : ρ.Y) :
    ∫⁻ g in (H : Set G), ‖B (ρ.π g a) b‖ₑ ^ 2 ∂μ < ⊤ := by
  obtain ⟨T, -, hT⟩ := hCc.elim_nhds_subcover (fun k => {x | ρ.π x a = ρ.π k a}) fun k _ => nh hs a k
  set M : ℝ≥0∞ := ∑ t ∈ T, ∫⁻ s : S, ‖B (ρ.π s.1 (ρ.π t a)) b‖ₑ ^ 2 ∂ν
  have hM : M < ⊤ := ENNReal.sum_lt_top.2 fun t _ => h _
  have e := unfold hCo hHo hCH hSH cov ν μ _ (coef_meas hs B a b)
  have le : ∫⁻ k in (C : Set G), ∫⁻ s : S, ‖B (ρ.π (s.1 * k) a) b‖ₑ ^ 2 ∂ν ∂μ ≤ ∫⁻ k in (C : Set G), M ∂μ := by
    refine setLIntegral_mono' hCo.measurableSet fun k hk => ?_
    obtain ⟨t, ht, hk'⟩ := Set.mem_iUnion₂.1 (hT hk)
    have hk'' : ρ.π k a = ρ.π t a := hk'
    simp only [mul_coef, hk'']
    exact Finset.single_le_sum (f := fun t => ∫⁻ s : S, ‖B (ρ.π s.1 (ρ.π t a)) b‖ₑ ^ 2 ∂ν) (fun _ _ => bot_le) ht
  rw [setLIntegral_const] at le
  have lt : ν {x : S | x.1 ∈ C} * ∫⁻ g in (H : Set G), ‖B (ρ.π g a) b‖ₑ ^ 2 ∂μ < ⊤ :=
    e ▸ le.trans_lt (ENNReal.mul_lt_top hM hCc.measure_lt_top)
  have pos : ν {x : S | x.1 ∈ C} ≠ 0 :=
    (IsOpen.measure_pos ν (hCo.preimage continuous_subtype_val) ⟨1, C.one_mem⟩).ne'
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.mul_top pos] at lt
  exact lt_irrefl _ lt

theorem bwd (hCo : IsOpen (C : Set G)) (hHo : IsOpen (H : Set G)) (hCH : C ≤ H) (hSH : S ≤ H)
    (hW : IsCompact {x : S | x.1 ∈ C})
    (cov : ∀ g ∈ H, ∃ s : S, s.1⁻¹ * g ∈ C)
    (ν : Measure S) [ν.IsHaarMeasure] (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ]
    {ρ : AutomorphicComparison.Rp G} (hs : SymplecticTransfer.Smooth ρ.π) (B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ) (a b : ρ.Y)
    (h : ∫⁻ g in (H : Set G), ‖B (ρ.π g a) b‖ₑ ^ 2 ∂μ < ⊤) :
    ∫⁻ s : S, ‖B (ρ.π s.1 a) b‖ₑ ^ 2 ∂ν < ⊤ := by
  set A : Set G := (C : Set G) ∩ {g | ρ.π g a = a}
  have oA : IsOpen A := hCo.inter (hs a)
  have pA : μ A ≠ 0 := (IsOpen.measure_pos μ oA ⟨1, C.one_mem, by simp⟩).ne'
  set c := ∫⁻ s : S, ‖B (ρ.π s.1 a) b‖ₑ ^ 2 ∂ν
  have e := unfold hCo hHo hCH hSH cov ν μ _ (coef_meas hs B a b)
  have le : c * μ A ≤ ∫⁻ k in (C : Set G), ∫⁻ s : S, ‖B (ρ.π (s.1 * k) a) b‖ₑ ^ 2 ∂ν ∂μ := by
    calc c * μ A = ∫⁻ k in A, c ∂μ := (setLIntegral_const _ _).symm
      _ = ∫⁻ k in A, ∫⁻ s : S, ‖B (ρ.π (s.1 * k) a) b‖ₑ ^ 2 ∂ν ∂μ := setLIntegral_congr_fun oA.measurableSet fun k hk => by
          have hk' : ρ.π k a = a := hk.2
          simp only [mul_coef, hk', c]
      _ ≤ _ := lintegral_mono_set Set.inter_subset_left
  have lt : c * μ A < ⊤ := le.trans_lt (e ▸ ENNReal.mul_lt_top hW.measure_lt_top h)
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_mul pA] at lt
  exact lt_irrefl _ lt
end gen
section loc
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : RamanujanSelberg.Pl K}
open RamanujanSelberg.GlobalConverseIntegrability
def H1 (n : ℕ) (v : RamanujanSelberg.Pl K) : Subgroup (AutomorphicComparison.GLv (Fin n) v) where
  carrier := {g | ‖g.val.det‖ = 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Matrix.det_mul, ha, hb]
  one_mem' := by simp
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h : ‖(a⁻¹).val.det‖ * ‖a.val.det‖ = 1 := by
      rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul]; simp
    rwa [ha, mul_one] at h
theorem K_le : SymplecticTransfer.IntegralGLSubgroup v (Fin n) ≤ H1 n v := fun _ h => SymplecticTransfer.norm_det_integralGLSubgroup h
theorem SL_le : SL n v ≤ H1 n v := fun g h => by
  have : GeneralLinearGroup.det g = 1 := h
  have e : g.val.det = 1 := congrArg Units.val this
  show ‖g.val.det‖ = 1
  simp [e]
theorem H1_open : IsOpen (H1 n v : Set (AutomorphicComparison.GLv (Fin n) v)) := Subgroup.isOpen_mono K_le SymplecticTransfer.integralGLSubgroup_open
theorem cov : ∀ g ∈ H1 n v, ∃ s : SL n v, s.1⁻¹ * g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := fun g hg => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, ?_⟩
    have : g = 1 := Subsingleton.elim _ _
    simp [this, one_mem]
  let i0 : Fin n := ⟨0, hn⟩
  let d : AutomorphicComparison.GLv (Fin n) v := SymplecticTransfer.dg (Pi.mulSingle i0 (GeneralLinearGroup.det g))
  have hd : GeneralLinearGroup.det d = GeneralLinearGroup.det g := Units.ext (by
    show (SymplecticTransfer.dg _).val.det = g.val.det
    rw [SymplecticTransfer.diagonalGL_val, Matrix.det_diagonal, Finset.prod_eq_single i0 (fun b _ hb => by simp [hb]) (by simp)]
    simp)
  have hk : d ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun i => by
    by_cases e : i = i0
    · subst e
      have hg' : ‖g.val.det‖ = 1 := hg
      simpa using hg'
    · simp [e]
  have hs : g * d⁻¹ ∈ SL n v := by
    show GeneralLinearGroup.det (g * d⁻¹) = 1
    rw [map_mul, map_inv, hd, mul_inv_cancel]
  refine ⟨⟨_, hs⟩, ?_⟩
  simpa using hk

theorem memLp2 {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f ν) :
    MemLp f (ENNReal.ofReal 2) ν ↔ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν < ⊤ := by
  have q0 : ENNReal.ofReal 2 ≠ 0 := by simp
  have e : ∀ x, ‖f x‖ₑ ^ (2 : ℝ) = ‖f x‖ₑ ^ 2 := fun x => ENNReal.rpow_two _
  unfold MemLp
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top q0 ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal (by norm_num)]
  simp [hf, e]

def ge {K' : Type} [Field K'] [NumberField K'] {w : RamanujanSelberg.Pl K'} {c : AdelicSymplecticBasics.Fv K v ≃+* AdelicSymplecticBasics.Fv K' w} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) :
    SL n v ≃ₜ* SL n w where
  toFun x := ⟨AutomorphicRepresentationsGL.Ld.gm c x.1, Units.ext ((AutomorphicRepresentationsGL.Ld.gm_det _).trans (by
    have e : x.1.val.det = 1 := congrArg Units.val x.2
    simp [e]))⟩
  invFun x := ⟨AutomorphicRepresentationsGL.Ld.gm c.symm x.1, Units.ext ((AutomorphicRepresentationsGL.Ld.gm_det _).trans (by
    have e : x.1.val.det = 1 := congrArg Units.val x.2
    simp [e]))⟩
  left_inv x := Subtype.ext (AutomorphicRepresentationsGL.Ld.gm_gm (c := c.symm) x.1)
  right_inv x := Subtype.ext (AutomorphicRepresentationsGL.Ld.gm_gm x.1)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  continuous_toFun := (h.gcont.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (h.symm.gcont.comp continuous_subtype_val).subtype_mk _

theorem lpRange_iff_pull {K' : Type} [Field K'] [NumberField K'] {w : RamanujanSelberg.Pl K'} {c : AdelicSymplecticBasics.Fv K v ≃+* AdelicSymplecticBasics.Fv K' w}
    (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)) (T : Set ℝ) : LpR ρ T ↔ LpR (AutomorphicRepresentationsGL.Ld.pull c ρ) T := by
  constructor
  · rintro ⟨B, ⟨u1, u2, u3⟩, l⟩
    refine ⟨B, ⟨fun g a b => u1 _ a b, u2, u3⟩, fun ν hν p hp a b => ?_⟩
    have := (l (ν.map (ge h)) ((ge h).isHaarMeasure_map ν) p hp a b).comp_of_map (ge h).continuous.aemeasurable
    exact this
  · rintro ⟨B, ⟨u1, u2, u3⟩, l⟩
    refine ⟨B, ⟨fun g a b => ?_, u2, u3⟩, fun ν hν p hp a b => ?_⟩
    · obtain ⟨g, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := c) g
      exact u1 g a b
    · have := (l (ν.map (ge h).symm) ((ge h).symm.isHaarMeasure_map ν) p hp a b).comp_of_map
        (ge h).symm.continuous.aemeasurable
      have e : ((fun x : SL n v => B ((AutomorphicRepresentationsGL.Ld.pull c ρ).π x.1 a) b) ∘ (ge h).symm) = fun x : SL n w => B (ρ.π x.1 a) b :=
        funext fun x => by
          show B (ρ.π (AutomorphicRepresentationsGL.Ld.gm c (AutomorphicRepresentationsGL.Ld.gm c.symm x.1)) a) b = _
          rw [AutomorphicRepresentationsGL.Ld.gm_gm]
      rwa [e] at this
end loc
end LpIntegrabilityPullback
theorem lp_third_statement : LpT := fun _ M _ σ T => (lp_iff σ T).trans (LpIntegrabilityPullback.lpRange_iff_pull M.tp σ.rp T)
section
open RamanujanSelberg.GlobalConverseIntegrability LpIntegrabilityPullback
theorem localPotDiagonalizable₂ : LpD := fun pt n ρ hρ => by
  have hC := SymplecticTransfer.integralGLSubgroup_open (v := pt.v) (ι := Fin n)
  have hK := SymplecticTransfer.integralGLSubgroup_compact (v := pt.v) (ι := Fin n)
  let μ := SymplecticTransfer.normalizedHaar (AutomorphicComparison.GLv (Fin n) pt.v) (SymplecticTransfer.IntegralGLSubgroup pt.v (Fin n))
  have hμ : μ.IsHaarMeasure := SymplecticTransfer.haarGL_haar
  constructor
  · rintro ⟨B, ⟨u1, u2, u3⟩, l⟩
    let ν : Measure (SL n pt.v) := Measure.haar
    have fin : ∀ a b, ∫⁻ s : SL n pt.v, ‖B (ρ.π s.1 a) b‖ₑ ^ 2 ∂ν < ⊤ := fun a b =>
      (memLp2 ((coef_cont hρ.1 B a b).comp continuous_subtype_val).aestronglyMeasurable).1 (l ν inferInstance 2 rfl a b)
    let δ : SymplecticTransfer.SqInt pt.v (Fin n) :=
      { V := ρ.Y, π := ρ.π, smooth := hρ.1, irr := hρ.2, ip := B.flip
        ip_pos := fun x hx => u3 x hx
        ip_symm := fun x y => u2 x y
        ip_inv := fun g x y => u1 g y x
        sq := fun x y => fwd hC hK H1_open K_le SL_le cov ν μ hρ.1 B x (fun a => fin a x) y }
    exact ⟨δ, LinearEquiv.refl ℂ _, fun _ _ => rfl⟩
  · rintro ⟨δ, e, he⟩
    let B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ := ((δ.ip.comp e.toLinearMap).flip).comp e.toLinearMap
    have hB : ∀ a b, B a b = δ.ip (e b) (e a) := fun _ _ => rfl
    refine ⟨B, ⟨fun g a b => ?_, fun a b => ?_, fun a ha => ?_⟩, fun ν hν p hp a b => ?_⟩
    · rw [hB, he, he]; exact δ.ip_inv _ _ _
    · rw [hB, hB]; exact δ.ip_symm _ _
    · rw [hB]; exact δ.ip_pos _ (by simpa using ha)
    · obtain rfl : p = 2 := hp
      refine (memLp2 ((coef_cont hρ.1 B a b).comp continuous_subtype_val).aestronglyMeasurable).2 ?_
      refine bwd hC H1_open K_le SL_le RamanujanSelberg.CoefficientDecayFromExponents.MatrixCoefficientDecay.ker_compact cov ν μ hρ.1 B a b ?_
      have := δ.sq (e b) (e a)
      simp only [hB, he]
      exact this
end
end LocalCorrespondence
end
end
section
open Matrix
noncomputable section
namespace LocalFieldTransport
namespace WeilGroupIsoTransport
section gen
variable {K K' L L' : Type} [Field K] [Field K'] [Field L] [Field L'] [Algebra K L] [Algebra K' L']

def cj (c : K ≃+* K') (b : L ≃+* L') (h : ∀ a, b (algebraMap K L a) = algebraMap K' L' (c a)) :
    (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L') where
  toFun g := AlgEquiv.ofRingEquiv (f := (b.symm.trans g.toRingEquiv).trans b) fun a => by
    have e : b.symm (algebraMap K' L' a) = algebraMap K L (c.symm a) := by
      rw [RingEquiv.symm_apply_eq, h, c.apply_symm_apply]
    simp [e, h]
  map_one' := AlgEquiv.ext fun z => by simp
  map_mul' g g' := AlgEquiv.ext fun z => by simp

theorem galoisConj_apply₂ (c : K ≃+* K') (b : L ≃+* L') (h : ∀ a, b (algebraMap K L a) = algebraMap K' L' (c a))
    (g : L ≃ₐ[K] L) (z : L') : cj c b h g z = b (g (b.symm z)) := by
  simp [cj]

theorem symm_comm {c : K ≃+* K'} {b : L ≃+* L'} (h : ∀ a, b (algebraMap K L a) = algebraMap K' L' (c a))
    (a : K') : b.symm (algebraMap K' L' a) = algebraMap K L (c.symm a) := by
  rw [RingEquiv.symm_apply_eq, h, c.apply_symm_apply]

theorem continuous_galoisConj [Algebra.IsAlgebraic K L] (c : K ≃+* K') (b : L ≃+* L')
    (h : ∀ a, b (algebraMap K L a) = algebraMap K' L' (c a)) : Continuous (cj c b h) := by
  refine continuous_of_continuousAt_one _ fun S hS => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hS
  obtain ⟨N, fd, hN⟩ := hS
  obtain ⟨s, hs⟩ := Module.finite_def.1 fd
  let T : Set L := (fun a : N => b.symm a) '' (s : Set N)
  have hT : T.Finite := s.finite_toSet.image _
  have : Finite T := hT.to_subtype
  refine (krullTopology_mem_nhds_one_iff _ _ _).2 ⟨IntermediateField.adjoin K T,
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z, fun g hg => hN ?_⟩
  have hg' : ∀ z ∈ IntermediateField.adjoin K T, g z = z :=
    fun z hz => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_
  have key : N.val.toLinearMap = ((cj c b h g).toAlgHom.toLinearMap).comp N.val.toLinearMap := by
    refine LinearMap.ext_on hs fun a ha => ?_
    have e := hg' _ (IntermediateField.subset_adjoin K T ⟨a, ha, rfl⟩)
    change (a : L') = cj c b h g a
    rw [galoisConj_apply₂, e, b.apply_symm_apply]
  exact (LinearMap.congr_fun key ⟨z, hz⟩).symm

theorem galoisConj_symm_galoisConj (c : K ≃+* K') (b : L ≃+* L') (h : ∀ a, b (algebraMap K L a) = algebraMap K' L' (c a))
    (g : L ≃ₐ[K] L) : cj c.symm b.symm (symm_comm h) (cj c b h g) = g :=
  AlgEquiv.ext fun z => by simp [galoisConj_apply₂]

variable (K L) in
def WeilGroup₃ (q : ℕ) : Subgroup ((L ≃ₐ[K] L) × Multiplicative ℤ) := Subgroup.closure
  {w | w.2 = .ofAdd 1 ∧ ∀ (ζ : L) (m : ℕ), 0 < m → ζ ^ q ^ m = ζ → w.1 ζ = ζ ^ q}

def pm (c : K ≃+* K') (b : L ≃+* L') (h : ∀ a, b (algebraMap K L a) = algebraMap K' L' (c a)) :
    ((L ≃ₐ[K] L) × Multiplicative ℤ) →* ((L' ≃ₐ[K'] L') × Multiplicative ℤ) :=
  (cj c b h).prodMap (MonoidHom.id _)

theorem transport_mem_weilGroup (q : ℕ) (c : K ≃+* K') (b : L ≃+* L') (h : ∀ a, b (algebraMap K L a) = algebraMap K' L' (c a))
    {w} (hw : w ∈ WeilGroup₃ K L q) : pm c b h w ∈ WeilGroup₃ K' L' q := by
  have hle : WeilGroup₃ K L q ≤ (WeilGroup₃ K' L' q).comap (pm c b h) := by
    refine (Subgroup.closure_le _).2 fun v hv => Subgroup.subset_closure ⟨hv.1, fun ζ m hm hz => ?_⟩
    change cj c b h v.1 ζ = _
    have e : (b.symm ζ) ^ q ^ m = b.symm ζ := by rw [← map_pow, hz]
    rw [galoisConj_apply₂, hv.2 _ m hm e, map_pow, b.apply_symm_apply]
  exact hle hw

def th (q : ℕ) (c : K ≃+* K') (b : L ≃+* L') (h : ∀ a, b (algebraMap K L a) = algebraMap K' L' (c a)) :
    WeilGroup₃ K L q ≃* WeilGroup₃ K' L' q where
  toFun w := ⟨pm c b h w.1, transport_mem_weilGroup q c b h w.2⟩
  invFun w := ⟨pm c.symm b.symm (symm_comm h) w.1, transport_mem_weilGroup q _ _ _ w.2⟩
  left_inv w := Subtype.ext (Prod.ext (galoisConj_symm_galoisConj c b h _) rfl)
  right_inv w := Subtype.ext (Prod.ext (AlgEquiv.ext fun z => by simp [pm, galoisConj_apply₂]) rfl)
  map_mul' v w := Subtype.ext (map_mul (pm c b h) v.1 w.1)

theorem th_cont [Algebra.IsAlgebraic K L] (q : ℕ) (c : K ≃+* K') (b : L ≃+* L')
    (h : ∀ a, b (algebraMap K L a) = algebraMap K' L' (c a)) : Continuous (th q c b h) :=
  Continuous.subtype_mk (((continuous_galoisConj c b h).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)) _

theorem th_symm_cont [Algebra.IsAlgebraic K' L'] (q : ℕ) (c : K ≃+* K') (b : L ≃+* L')
    (h : ∀ a, b (algebraMap K L a) = algebraMap K' L' (c a)) : Continuous (th q c b h).symm :=
  Continuous.subtype_mk (((continuous_galoisConj c.symm b.symm (symm_comm h)).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)) _

theorem gen [Algebra.IsAlgebraic K L] [Algebra.IsAlgebraic K' L'] {q q' : ℕ} (hq : q = q') (c : K ≃+* K') (b : L ≃+* L')
    (h : ∀ a, b (algebraMap K L a) = algebraMap K' L' (c a)) :
    ∃ θ : WeilGroup₃ K L q ≃* WeilGroup₃ K' L' q', (∀ w z, b (w.1.1 z) = (θ w).1.1 (b z)) ∧
      (∀ w, (θ w).1.2 = w.1.2) ∧ Continuous θ ∧ Continuous θ.symm := by
  subst hq
  refine ⟨th q c b h, fun w z => ?_, fun w => rfl, th_cont q c b h, th_symm_cont q c b h⟩
  change _ = cj c b h w.1.1 (b z)
  rw [galoisConj_apply₂, b.symm_apply_apply]
end gen
end WeilGroupIsoTransport

theorem fieldIsoExtendsToWeilGroup_holds : FieldIsoExtendsToWeilGroup := by
  intro k x c hq
  let b : k.Kb ≃+* x.Kb := IsAlgClosure.equivOfEquiv k.Kb x.Kb c
  have hb : ∀ a, b (algebraMap _ _ a) = algebraMap _ _ (c a) := IsAlgClosure.equivOfEquiv_algebraMap _ _ c
  obtain ⟨θ, h1, h2, h3, h4⟩ := WeilGroupIsoTransport.gen (K := k.K) (K' := x.K) (L := k.Kb) (L' := x.Kb) hq c b hb
  exact ⟨b, θ, hb, h1, fun w => congrArg Multiplicative.toAdd (h2 w), h3, h4⟩

theorem existenceProperty (hA : ValuationPreservedByHomeomorphicIso) (hB : FieldIsoExtendsToWeilGroup) (hF : LocalCorrespondence.Fields) : TEx := by
  have mk : ∀ (k : LocalLanglandsLocalField.LF) (x : LocalCorrespondence.LF) (c : k.K ≃+* x.K), Continuous c → Continuous c.symm → Nonempty (Tr k x) := by
    intro k x c h1 h2
    obtain ⟨a, i, q⟩ := hA k x c h1 h2
    obtain ⟨b, θ, e1, e2, e3, e4, e5⟩ := hB k x c q
    exact ⟨⟨c, h1, h2, a, i, q, b, e1, θ, e2, e3, e4, e5⟩⟩
  refine ⟨fun k => ?_, fun x => ?_⟩
  · obtain ⟨x, c, h1, h2⟩ := hF.1 k.K
    exact ⟨x, mk k x c.symm h2 h1⟩
  · obtain ⟨-, v, l, -⟩ := hF.2 x
    have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
    exact ⟨⟨x.K⟩, mk ⟨x.K⟩ x (RingEquiv.refl _) continuous_id continuous_id⟩
end LocalFieldTransport
end
end
section
namespace LocalFieldTransport
theorem localLanglands_of_transport (h : LocalCorrespondence.LLC) : LocalLanglandsLocalField.LocalLanglandsCorrespondence₅ :=
  have l := tl tm ti LocalCorrespondence.Fin1.aux_term_four
  localLanglands_localField_of_transport h (existenceProperty fieldIso_preserves_valuation fieldIsoExtendsToWeilGroup_holds LocalCorrespondence.checks.1) tw ti tm tx pa (pe tw ti tm l) (pi tw ti tm tx) (auxCondition tw ti) (plb tw ti tm l tq)
    (ph tw ti tm l) (pn tw ti tm tx)
end LocalFieldTransport
namespace LocalCorrespondence
theorem llc_localField_of_supercuspidal_correspondence (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : LocalLanglandsLocalField.LocalLanglandsCorrespondence₅ := LocalFieldTransport.localLanglands_of_transport (local_langlands_of_supercuspidal_correspondence S)
theorem harmonicS (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : Harmonic :=
  harmonic S generic_induced_data_holds (MOD_of_supercuspidalCorrespondenceExists S) Fin0.modelNonempty_holds dic.sp WeilDeligneDictionary.Fin1.parameterTemperedCompat_holds lp_third_statement localPotDiagonalizable₂ lpa lpb
end LocalCorrespondence
end
