import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.CuspidalCohomology
import Gln.Functoriality.SmallRank.AutomorphicForms.IsotypicRepresentations.PureVectors
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.SphericalLine
set_option autoImplicit false
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (IsIsotypicVector pullLev)
open LocallySymmetricDeRham.LevelFixedVectors (fin_vec eqv_alg inv_alg inherit iso_congr mem_of_phi tensor line sub_alg split_of alg_eqv alg_eqv')
open ArtinGalois.ArchimedeanStandardDatum (LatticeDatumChoices₃ GeneralLinearDatum₂ GiN ForallGeneralLinearData VectorStatementTotallyComplex loI)
open scoped ArtinGalois.ArchimedeanStandardDatum
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.HarmonicModuleConstituents
section placeInclusion
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem e0_placeInclusion (w : Pl E) (a) : e0 E (n + 1) (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.placeInclusion (n := n) w a) = (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2 :=
  ContinuousMulEquiv.apply_symm_apply _ _
theorem prw_placeInclusion (w : Pl E) (a) : UnitaryTraceFormula.MatrixAlgebraLatticeDatum.standardPlaceComponent w (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.placeInclusion (n := n) w a) = a := by
  show SimpleTraceFormula.cp w (e0 E (n + 1) (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.placeInclusion w a)) = a
  rw [e0_placeInclusion]; exact AutomorphicRepresentationsGL.Loc.cp_jF_snd w a
theorem cp_placeInclusion {w u : Pl E} (h : u ≠ w) (a) : SimpleTraceFormula.cp u (e0 E (n + 1) (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.placeInclusion (n := n) w a)) = 1 := by
  rw [e0_placeInclusion]; exact AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h a
theorem cont_placeInclusion (w : Pl E) : Continuous (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.placeInclusion (n := n) w) :=
  (e0 E (n + 1)).symm.continuous.comp (continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w))
end placeInclusion
theorem groupCondition_finiteAdelicMatrixGroup {E : Type} [Field E] [NumberField E] {n : ℕ} : HasCompactOpenSubgroupBasis (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := fun U hU => by
  have hc : Continuous (e0 E (n + 1)).symm := (e0 E (n + 1)).symm.continuous
  have h1 : ((e0 E (n + 1)).symm ⁻¹' U) ∈ 𝓝 (1 : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨J, Jo, Jc, JU⟩ := LocalHarmonicAnalysis.NumberFieldFlath.locallyProfinite_GL_finiteAdeles _ h1
  refine ⟨J.comap (e0 E (n + 1)).toMulEquiv.toMonoidHom, Jo.preimage (e0 E (n + 1)).continuous, ?_, fun x hx => ?_⟩
  · have : ((J.comap (e0 E (n + 1)).toMulEquiv.toMonoidHom : Subgroup _) : Set (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) = (e0 E (n + 1)).symm '' (J : Set _) := by
      ext x
      constructor
      · intro hx
        exact ⟨(e0 E (n + 1)) x, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩
        show (e0 E (n + 1)) ((e0 E (n + 1)).symm y) ∈ J
        simpa using hy
    rw [this]
    exact Jc.image hc
  · have := JU (show (e0 E (n + 1)) x ∈ (J : Set _) from hx)
    simpa using this
theorem spl' {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ} (d : LatticeDatumChoices₃ E n) (w : Pl E) :
    LocA.Spl (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.placeInclusion (n := n) w) (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.standardPlaceComponent w) where
  c1 := cont_placeInclusion w
  cp := (d.hS.continuousLocalComponent w).comp (e0 E (n + 1)).continuous
  pj := prw_placeInclusion w
  comm a b hb := (e0 E (n + 1)).injective (AutomorphicRepresentationsGL.Loc.gl_ext fun u => by
    have hb' : SimpleTraceFormula.cp w (e0 E (n + 1) b) = 1 := hb
    simp only [map_mul]
    by_cases e : u = w
    · subst e; rw [show AutomorphicRepresentationsGL.Loc.cp u (e0 E (n + 1) b) = 1 from hb', mul_one, one_mul]
    · rw [show AutomorphicRepresentationsGL.Loc.cp u (e0 E (n + 1) (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.placeInclusion w a)) = 1 from cp_placeInclusion e a, mul_one, one_mul])
  lg := groupCondition_finiteAdelicMatrixGroup
attribute [local instance] loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem inv_part (u : GeneralLinearDatum₂ l) {Z} (hZ : u.d.g.π.IrrSub Z) : IsInvariantSubmodule u.M (part u.d.g u.i Z) := fun x y hy p _ => by
  rw [u.harm.eqv]; exact hZ.1.2 _ _ (hy p trivial)
theorem semisimple_harmonicModule (u : GeneralLinearDatum₂ l) : IsSemisimpleRepresentation₂ u.M := ss u.groupStructure₃ u.harm.hm
def IrreducibleConstituents (u : GeneralLinearDatum₂ l) : Set (Submodule ℂ u.M.Y) := {N | IsIrreducibleSubrepresentation u.M N ∧ ∃ Z, u.d.g.π.IrrSub Z ∧ N ≤ part u.d.g u.i Z}
theorem top_A (u : GeneralLinearDatum₂ l) : sSup (IrreducibleConstituents u) = ⊤ := top_unique (by
  rw [← u.harm.span]
  refine iSup₂_le fun Z hZ => ?_
  refine ((semisimple_harmonicModule u).span (inv_part u hZ)).trans (iSup_le fun N => le_sSup ⟨N.2.1, Z, hZ, N.2.2⟩))
theorem emb_of (u : GeneralLinearDatum₂ l) {N₁ N₂ : Submodule ℂ u.M.Y} {Z} {f : Module.End ℂ u.M.Y} (a : Eqv u.M f)
    (inj : ∀ y ∈ N₁, f y = 0 → y = 0) (sj : N₂ ≤ N₁.map f) (i1 : IsInvariantSubmodule u.M N₁) (h : ArtinGalois.ArchimedeanStandardDatum.EmbedsInCochains₄ u.d.g u.M u.i N₁ Z) :
    ArtinGalois.ArchimedeanStandardDatum.EmbedsInCochains₄ u.d.g u.M u.i N₂ Z := by
  obtain ⟨e, he⟩ := h
  let f' : N₁ →ₗ[ℂ] u.M.Y := f ∘ₗ N₁.subtype
  have hk : LinearMap.ker f' = ⊥ := (Submodule.eq_bot_iff _).2 fun y hy => Subtype.ext (inj y.1 y.2 hy)
  obtain ⟨s, hs⟩ := f'.exists_leftInverse_of_injective hk
  have sf : ∀ m (hm : m ∈ N₁), (s (f m)).1 = m := fun m hm =>
    congrArg Subtype.val (LinearMap.congr_fun hs ⟨m, hm⟩)
  refine ⟨e ∘ₗ N₁.subtype ∘ₗ s, fun y hy => ?_⟩
  obtain ⟨m, h1, rfl⟩ := sj hy
  obtain ⟨p1, p2, p3⟩ := he m h1
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  rw [sf m h1]
  refine ⟨p1, fun z => by rw [p2 z, map_zero], fun x => ?_⟩
  rw [← a x m, sf _ (i1 x m h1)]
  exact p3 x
theorem iso_part (u : GeneralLinearDatum₂ l) {N : Submodule ℂ u.M.Y} {Z} (hN : IsIrreducibleSubrepresentation u.M N) (hZ : u.d.g.π.IrrSub Z)
    (hE : ArtinGalois.ArchimedeanStandardDatum.EmbedsInCochains₄ u.d.g u.M u.i N Z) : N ≤ part u.d.g u.i Z := by
  obtain ⟨p, a, b, c⟩ := (semisimple_harmonicModule u).1 _ (inv_part u hZ)
  by_contra hc
  have nz : N.map (1 - p) ≠ ⊥ := fun e => hc fun y hy => by
    have h1 : (1 - p) y ∈ N.map (1 - p) := ⟨y, hy, rfl⟩
    rw [e, Submodule.mem_bot] at h1
    have h2 : y = p y := by simpa [sub_eq_zero] using h1
    rw [h2]; exact b y
  have inj := irr_inj hN a.equivariant_one_sub nz
  have irr2 := irr_map hN a.equivariant_one_sub nz
  obtain ⟨q, qa, qb, qc⟩ := (semisimple_harmonicModule u).1 _ irr2.2.1
  have fa : Eqv u.M (q * (1 - p)) := qa.mul a.equivariant_one_sub
  have fN : ∀ m ∈ N.map (1 - p), (q * (1 - p)) m = m := by
    rintro _ ⟨y, hy, rfl⟩
    have : (1 - p) ((1 - p) y) = (1 - p) y := by
      simp [c (p y) (b y)]
    rw [Module.End.mul_apply, this]
    exact qc _ ⟨y, hy, rfl⟩
  have fB : ∀ m ∈ part u.d.g u.i Z, (q * (1 - p)) m = 0 := fun m hm => by
    simp [c m hm]
  have ex : ∃ N₁ ∈ IrreducibleConstituents u, N₁.map (q * (1 - p)) ≠ ⊥ := by
    by_contra hh
    push Not at hh
    have hk : (⊤ : Submodule ℂ u.M.Y) ≤ LinearMap.ker (q * (1 - p)) := by
      rw [← top_A u]
      refine sSup_le fun N₁ h y hy => ?_
      have : (q * (1 - p)) y ∈ N₁.map (q * (1 - p)) := ⟨y, hy, rfl⟩
      rw [hh N₁ h, Submodule.mem_bot] at this
      exact this
    obtain ⟨m, hm, m0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    exact m0 ((fN m hm).symm.trans (hk trivial))
  obtain ⟨N₁, ⟨h1, Z₁, hZ₁, le₁⟩, nz₁⟩ := ex
  have inj₁ := irr_inj h1 fa nz₁
  have lem : N₁.map (q * (1 - p)) ≤ N.map (1 - p) := by
    rintro _ ⟨y, _, rfl⟩
    exact qb _
  have eq₁ : N₁.map (q * (1 - p)) = N.map (1 - p) := by
    rcases irr2.2.2 _ lem (IsInvariantSubmodule.map h1.2.1 fa) with e | e
    · exact (nz₁ e).elim
    · exact e
  have e1 : ArtinGalois.ArchimedeanStandardDatum.EmbedsInCochains₄ u.d.g u.M u.i (N.map (1 - p)) Z₁ :=
    emb_of u fa inj₁ eq₁.ge h1.2.1 ⟨1, fun y hy => ⟨le₁ hy, fun h => h, fun x => rfl⟩⟩
  have e2 : ArtinGalois.ArchimedeanStandardDatum.EmbedsInCochains₄ u.d.g u.M u.i (N.map (1 - p)) Z :=
    emb_of u a.equivariant_one_sub inj le_rfl hN.2.1 hE
  have hz : Z₁ = Z := u.spectralCorrespondence₂.smo Z₁ Z hZ₁ hZ _ irr2 e1 e2
  subst hz
  apply nz₁
  refine (Submodule.eq_bot_iff _).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  exact fB y (le₁ hy)
def orb (M : Rp (GfN E n)) (y : M.Y) : Submodule ℂ M.Y := Submodule.span ℂ (Set.range fun x => M.π x y)
theorem inv_orb (M : Rp (GfN E n)) (y : M.Y) : IsInvariantSubmodule M (orb M y) := fun g v hv => by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, rfl⟩ := hv
    exact Submodule.subset_span ⟨g * x, by simp⟩
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul c p _ hp => rw [map_smul]; exact (orb M y).smul_mem c hp
theorem mem_orb (M : Rp (GfN E n)) (y : M.Y) : y ∈ orb M y := Submodule.subset_span ⟨1, by simp⟩
theorem apply_eq_zero_of_mem_span_orbit₂ {G : Type} [Group G] {M : Rp G} {P Y : Type} [AddCommGroup Y] [Module ℂ Y] (i : M.Y →ₗ[ℂ] (P → Y)) (T : G → Y → Y)
    (T0 : ∀ g, T g 0 = 0) (h : ∀ x y p, i (M.π x y) p = T x (i y p)) {y m : M.Y}
    (hm : m ∈ Submodule.span ℂ (Set.range fun x => M.π x y)) (p : P) (hp : i y p = 0) : i m p = 0 := by
  induction hm using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, rfl⟩ := hv
    rw [h, hp, T0]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]
theorem orb_zero (u : GeneralLinearDatum₂ l) {y m : u.M.Y} (hm : m ∈ orb u.M y) (p) (h : u.i y p = 0) : u.i m p = 0 :=
  apply_eq_zero_of_mem_span_orbit₂ u.i (fun x => u.d.g.π.ρ (u.d.g.j2 x)) (fun g => map_zero _) u.harm.eqv hm p h
theorem ex_N (u : GeneralLinearDatum₂ l) {y : u.M.Y} (y0 : y ≠ 0) : ∃ Z, u.d.g.π.IrrSub Z ∧ ∃ N, IsIrreducibleSubrepresentation u.M N ∧ N ≤ part u.d.g u.i Z ∧ N ≤ orb u.M y ∧
    ∃ e : Module.End ℂ u.M.Y, Eqv u.M e ∧ ∃ y' ∈ N, y' ≠ 0 ∧ e y' = e y ∧ ∀ v ∈ N, e v = 0 → v = 0 := by
  obtain ⟨P, a, b, c⟩ := (semisimple_harmonicModule u).1 _ (inv_orb u.M y)
  let A : Set (Submodule ℂ u.M.Y) := {N | IsIrreducibleSubrepresentation u.M N ∧ N ≤ orb u.M y ∧ ∃ Z, u.d.g.π.IrrSub Z ∧ N ≤ part u.d.g u.i Z}
  have hle : (⊤ : Submodule ℂ u.M.Y) ≤ (sSup A).comap P := by
    rw [← top_A u]
    refine sSup_le fun N h m hm => ?_
    obtain ⟨hN, Z, hZ, hNZ⟩ := h
    show P m ∈ sSup A
    by_cases nz : N.map P = ⊥
    · have : P m ∈ N.map P := ⟨m, hm, rfl⟩
      rw [nz, Submodule.mem_bot] at this
      rw [this]; exact zero_mem _
    · have i2 := irr_map hN a nz
      have inj := irr_inj hN a nz
      have e2 : ArtinGalois.ArchimedeanStandardDatum.EmbedsInCochains₄ u.d.g u.M u.i (N.map P) Z :=
        emb_of u a inj le_rfl hN.2.1 ⟨1, fun y hy => ⟨hNZ hy, fun h => h, fun x => rfl⟩⟩
      have hA : N.map P ∈ A := ⟨i2, by
        rintro _ ⟨v, _, rfl⟩
        exact b v, Z, hZ, iso_part u i2 hZ e2⟩
      exact (le_sSup hA) ⟨m, hm, rfl⟩
  have hy : y ∈ sSup A := by
    have : P y ∈ sSup A := hle trivial
    rwa [c y (mem_orb _ _)] at this
  obtain ⟨F, hF, hyF⟩ := Submodule.mem_sSup_iff_exists_finset.1 hy
  obtain ⟨N, hN, r⟩ := fin_vec (semisimple_harmonicModule u) F (fun N h => (hF h).1) y hyF y0
  obtain ⟨h1, h2, Z, hZ, h3⟩ := hF hN
  exact ⟨Z, hZ, N, h1, h3, h2, r⟩
end ArtinGaloisProofs.HarmonicModuleConstituents
