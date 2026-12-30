import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CMTypesWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.BiquadraticDescent

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice AutomorphyLifting.LiftingInductionStage AutomorphyLifting.E.CMTypeTargetWeight WeightSpreadDescent

theorem anyWeightLifting_of_tower (hW : E.JacobiSumWeightsMetabelianRigidity) (hH : HsW) (hD : E.TowerDescentEveryRank) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : AutomorphyLifting.T.BfF)
    (hT : AutomorphyLifting.T.Tow) (hAt : E.At) (hWt : WtEx) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hK : PolarisedDeformation.K.Kill)
    (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) : LiftW := by
  intro l n _ K _ ι π r R h n1 hln fK cπ ra att lf hI hl
  have lp : l.Prime := Fact.out
  have n0 : 0 < n := by omega
  have uπ : π.Unitary := cπ.1
  have fdK : FiniteDimensional ℚ K := fK.1.fd
  have weightsAdmissible : IsConjugateSymmetricWeights K (n - 1 : ℕ) h := hWt l n K R h n0 fK.1 lf.rep (GaloisAscentSplitSquares.irreducible_of_lf lf).1 lf.pol fun P m z => (hl P m z).2.1
  obtain ⟨Bs, hBs⟩ := spread_ex ι weightsAdmissible
  obtain ⟨t, lt, bt⟩ := step_ex (l := l) Bs
  obtain ⟨Nb, hNb⟩ : ∃ Nb, Nb = n * max n (2 * t + 1) := ⟨_, rfl⟩
  have nn : n * n ≤ Nb := hNb ▸ Nat.mul_le_mul_left n (le_max_left _ _)
  have ns : n * (2 * t + 1) ≤ Nb := hNb ▸ Nat.mul_le_mul_left n (le_max_right _ _)
  have n_le : n ≤ Nb := (Nat.le_mul_of_pos_right n n0).trans nn
  obtain ⟨K₁, t1, bf1, big1⟩ := stage Nb hB hIm fK lf.rep lf.big
  obtain ⟨B₀, hB₀⟩ := (hLo n K π ⊥ n0 fK uπ).2.2.1
  obtain ⟨B₁, hB₁⟩ := lf.ae
  obtain ⟨N₁, f1, hN₁⟩ := hIw n K π n0 fK uπ
  obtain ⟨N, fN, nN, KN, XN, hUn, hCr⟩ := field_ex (n := n) (l := l) hFl fdK
    (fd_sup f1 (fd_cyc (pow_pos lp.pos n))) lf.rep (insert l (B₀ ∪ B₁)) (by simp) hI fun P m z => (hl P m z).1
  generalize hBdef : insert l (B₀ ∪ B₁) = B at hUn
  have lB : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B P := fun P z o => o l (by simp [← hBdef]) lp z
  have oB : ∀ {P : Ideal Zb}, Off B P → Off B₀ P ∧ Off B₁ P := fun o => off_of (hBdef ▸ o)
  obtain ⟨K₂, t2, f2, tb, -, bg2, -⟩ := hT l n K₁ N R B ∅ bf1.fd
    (lf.rep.mono (Gal_anti (le_of_fieldTower₃ t1))) fN (Finset.disjoint_empty_right _)
  have big2 := bg2 big1
  have t12 : FieldTower₃ K K₂ := t1.trans t2
  have : FiniteDimensional ℚ K₂ := f2.1.fd
  have : FiniteDimensional ℚ N := fN
  have : NumberField K₂ := { to_charZero := inferInstance, to_finiteDimensional := f2.1.fd }
  have irr2 : Irr (Gal K₂) (red r) :=
    (Irr.mono big2.1 inf_le_left).iso (lf.iso.mono (Gal_anti (le_of_fieldTower₃ t12)))
  have A₁ := (hAt l n K ι π (hf n) r).2 n0 uπ att
  obtain ⟨π₂, u2, bc2⟩ := A₁.2.2.2.2.2.2 K₂ t12 (TensorProductLifting.irr_gen irr2)
  have att2 : IsAttachedHalfExponent π₂ ι (hf n) r := (A₁.1 K₂ π₂ (le_of_fieldTower₃ t12)).1 bc2
  have up2 := hUp n K K₂ π π₂ fK t12 uπ u2 bc2
  have sph2 : ∀ P : Ideal Zb, Off B P → P.IsMaximal → Sph π₂ P := fun P o m =>
    (up2.2.2.2.2.2.2 P).2.1 (hB₀ P m (oB o).1)
  have rg : E.Rg π₂ := ⟨n1, f2, up2.2.1 cπ, regularAlgebraic_baseChange_of_tower hUp fK t12 uπ u2 bc2 ra, fun P m => by
    by_cases o : Off B P
    · exact .inr (sph2 P o m)
    · exact .inl (tb P m o).1⟩
  have bf2 : IsDefiniteUnitaryBaseField l Nb K₂ := (hB l Nb K₁ lp).1 K₂ bf1 t2
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P}
  have dv : IsSplitPlaceSetAwayFromEll l K₂ U := ⟨fun _ z => z.1, fun P z => (tb P z.1 z.2.1).1, fun P z => z.2.2,
    ⟨B, fun P z => z.2.1⟩, fun P z g _ => ⟨max_smul z.1 g, by rw [off_smul]; exact z.2.1,
      by rw [nat_smul_mem]; exact z.2.2⟩⟩
  obtain ⟨π₃, r₃, c3, w3, at3, iso3, loc3⟩ := hW l n K₂ ι π₂ r U (wc K₂ n t) rg
    ((hB l Nb K₂ lp).2.1 n n_le bf2) (wtOk_wc t) att2 irr2 dv
    (fun P z => ⟨hN₁ K₂ π₂ t12 u2 bc2 P z.1 (((tb P z.1 z.2.1).2).trans (Gal_anti (le_sup_left.trans XN))),
      ((tb P z.1 z.2.1).2).trans (Gal_anti (le_sup_right.trans XN))⟩)
    (fun P m z => by
      have := m
      exact (hCr P m z).2.trans (qq_le_of_local_galois_fixes (tb P m (lB P z)).2))
    (fun P m hU z => sph2 P (by
      by_contra o
      exact hU ⟨m, o, z⟩) m)
  have sm : ∀ P : Ideal Zb, Off B P → (l : Zb) ∉ P := fun P o z => lB P z o
  obtain ⟨N₃, f3, -, hk⟩ := hK n K₂ π₃ {P | P.IsMaximal ∧ ¬ Off B P} B f2 c3.1 fun P z => z.2
  obtain ⟨K₃, t3, f3', tb3, -, bg3, -⟩ := hT l n K₂ N₃ R B ∅ f2
    (lf.rep.mono (Gal_anti (le_of_fieldTower₃ t12))) f3 (Finset.disjoint_empty_right _)
  have big3 := bg3 big2
  have t13 : FieldTower₃ K K₃ := t12.trans t3
  have : FiniteDimensional ℚ K₃ := f3'.1.fd
  have : NumberField K₃ := { to_charZero := inferInstance, to_finiteDimensional := f3'.1.fd }
  have le23 : K₂ ≤ K₃ := le_of_fieldTower₃ t3
  have le13 : K ≤ K₃ := le_of_fieldTower₃ t13
  have isoR : AutomorphyLiftingStatement.Iso (Gal K₃) (red R) (red r₃) :=
    (lf.iso.mono (Gal_anti le13)).trans (iso3.mono (Gal_anti le23)).symm
  have A₃ := (hAt l n K₂ ι π₃ (hf n) r₃).2 n0 c3.1 at3
  obtain ⟨π₄, u4, bc4⟩ := A₃.2.2.2.2.2.2 K₃ t3 (TensorProductLifting.irr_gen ((Irr.mono big3.1 inf_le_left).iso isoR))
  have at4 : IsAttachedHalfExponent π₄ ι (hf n) r₃ := (A₃.1 K₃ π₄ le23).1 bc4
  have up4 := hUp n K₂ K₃ π₃ π₄ f2 t3 c3.1 u4 bc4
  have sph4 : ∀ P : Ideal Zb, P.IsMaximal → Sph π₄ P := fun P m => by
    by_cases o : Off B P
    · exact (up4.2.2.2.2.2.2 P).2.1 ((loc3 P m).2 (fun z => z.2.1 o) (sm P o))
    · refine (hk K₃ π₄ t3 u4 bc4 P ⟨m, o⟩ (tb3 P m o).2).1 ((loc3 P m).1 ?_)
      by_cases z : (l : Zb) ∈ P
      · exact .inr z
      · exact .inl ⟨m, o, z⟩
  have bf3 : IsDefiniteUnitaryBaseField l Nb K₃ := (hB l Nb K₂ lp).1 K₃ bf2 t3
  have pol3 : Pol (kp K₃) K₃ (eps l) (gen R) := fun s hs hn g hg => lf.pol s (Gal_anti (maximalReal_mono le13) hs) (not_gal fK.1 f3'.1 le13 hs hn) g (Gal_anti le13 hg)
  have tg : Tgt K₃ R r₃ ∅ := ⟨lf.rep.mono (Gal_anti le13), pol3, isoR, fun P m _ z g hg => by
    by_cases o : Off B P
    · exact hB₁ P m (oB o).2 g ⟨hg.1, Gal_anti le13 hg.2⟩
    · exact hUn P m o z g ⟨⟨hg.1, Gal_anti le13 hg.2⟩,
        (tb P m o).2 ⟨Ine_le_Dec P hg.1, Gal_anti le23 hg.2⟩⟩⟩
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  have cr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K₃ P R ∧ PadicHodge.D.dR n l K₃ P R h ∧ Regular n P h :=
    fun P m z => by
      have r3 : IsRep (loc K₃ P) R := lf.rep.mono (loc_le.trans (Gal_anti le13))
      refine ⟨(Lw.res n l N K₃ P R R ⟨fN, m, z⟩ ⟨f3'.1.fd, m, z⟩
        (fun x hx => ⟨hx.1, (tb P m (lB P z)).2 (loc_mono le23 hx)⟩)
        (lf.rep.mono (loc_le.trans (Gal_anti KN))) r3 (.refl _ _)).1 (hCr P m z).1, ?_, (hl P m z).2.2⟩
      exact (Lw.res n l K K₃ P R R ⟨fdK, m, z⟩ ⟨f3'.1.fd, m, z⟩ (loc_mono le13)
        (lf.rep.mono loc_le) r3 (.refl _ _)).2 _ (hl P m z).2.1
  have sw : Sw K₃ ι (2 * t + 1) h π₄ r₃ R ∅ :=
    { nd := hln
      odd := ⟨t, rfl⟩
      ns := lt
      bf := (hB l Nb K₃ lp).2.1 _ nn bf3
      bs := (hB l Nb K₃ lp).2.1 _ ns bf3
      rg := ⟨n1, f3', up4.2.1 c3, regularAlgebraic_baseChange_of_tower hUp f2 t3 c3.1 u4 bc4 ⟨_, w3⟩, fun P m => .inr (sph4 P m)⟩
      ap := (up4.2.2.2.2.2.1 _).1 (arithmeticProgression_of_wt_wc w3)
      att := at4
      sph := fun P m _ => sph4 P m
      dv := ⟨fun P z => (Set.notMem_empty P z).elim, fun P z => (Set.notMem_empty P z).elim,
        fun P z => (Set.notMem_empty P z).elim, ⟨∅, fun P z => (Set.notMem_empty P z).elim⟩,
        fun P z => (Set.notMem_empty P z).elim⟩
      tgt := tg
      big := big3
      ht := cr
      weightSubLt := fun τ x hx y hy => lt_of_lt_of_le (hBs τ x hx y hy) (by exact_mod_cast bt) }
  obtain ⟨M, _, A, t4, irrM, cA, raA, iA, attA⟩ := hH l n (2 * t + 1) K₃ ι h π₄ r₃ R sw
  have t14 : FieldTower₃ K M := t13.trans t4
  obtain ⟨π', cs, raπ, bc', at', -⟩ := hD l n K M ι A R n1 fK t14 cA raA
    lf.rep lf.ae lf.pol (TensorProductLifting.irr_gen irrM) attA
  exact ⟨π', cs, raπ, fun φ => ((hUp n K M π' A fK t14 cs.1 cA.1 bc').2.2.1 φ).symm.trans (iA φ), at'⟩

theorem liftWF_of (hW : LiftW) (hU : E.T.UpF) (dn : TotallyRealFunctoriality.Down) (ga : E.GaloisRepresentationExistsEveryRank) (hAt : E.At) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (wops : BaseChangeAndInduction.WeakLiftFormalProperties)
    (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) : LiftWF := by
  intro l n _ K _ _ ι π r R h one nd c ra att L fi hp'
  obtain ⟨B, hB⟩ := hU l n K ι π r R one c ra att L
  refine exists_conjSelfDual_descent_infinityType dn ga hAt smo wops bcw gl ex ibc pl sf l n K ι R h B one L.rep L.pol fun Q hQ => ?_
  obtain ⟨fd, le, L', sp, π', c', ra', a', -, -⟩ := hB Q hQ
  obtain ⟨π₁, x, y, z, w⟩ := hW l n Q.k ι π' r R h one nd fd c' ra' a' L' (DworkFamily.F.QuadraticStepLemmas.finI_of_le le fi) fun P hP m =>
    ⟨DworkFamily.F.QuadraticStepLemmas.pcr_of_local_le_gal (L1 := Q.k) inferInstance (sp P hP m) (hp' P hP m).1,
      DworkFamily.GaloisDataAscent.deRham_of_loc_eq (L1 := Q.k) inferInstance (DworkFamily.GaloisDataAscent.loc_eq le (sp P hP m)) (hp' P hP m).2.1, (hp' P hP m).2.2⟩
  exact ⟨π₁, (GaloisAscentSplitSquares.irreducible_of_lf L').1, x, y, z, w⟩

theorem liftMF_of (hM : LiftM) (hU : E.T.UpF) (dn : TotallyRealFunctoriality.Down) (ga : E.GaloisRepresentationExistsEveryRank) (hAt : E.At) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (wops : BaseChangeAndInduction.WeakLiftFormalProperties)
    (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) : LiftMF := by
  intro n
  obtain ⟨C, hC⟩ := hM n
  refine ⟨C, fun l _ K _ _ ι π r R h lC one ix c ra att L hp' => ?_⟩
  obtain ⟨B, hB⟩ := hU l n K ι π r R one c ra att L
  obtain ⟨B', hB'⟩ := idx_up (l := l) (F := K)
  refine exists_conjSelfDual_descent_infinityType dn ga hAt smo wops bcw gl ex ibc pl sf l n K ι R h (B ∪ B') one L.rep L.pol fun Q hQ => ?_
  obtain ⟨fd, le, L', sp, π', c', ra', a', -, -⟩ := hB Q fun v m => hQ v (Finset.mem_union_left _ m)
  have idx := hB' Q.k le fun P hP m => DworkFamily.InitialDataFieldChoice.sq_loc Q hQ hP (Finset.mem_union_right _ m)
  obtain ⟨π₁, x, y, z, w⟩ := hC l Q.k ι π' r R h lC one fd (idx ▸ ix) c' ra' a' L' fun P hP m =>
    ⟨DworkFamily.F.QuadraticStepLemmas.pcr_of_local_le_gal (L1 := Q.k) inferInstance (sp P hP m) (hp' P hP m).1,
      DworkFamily.GaloisDataAscent.deRham_of_loc_eq (L1 := Q.k) inferInstance (DworkFamily.GaloisDataAscent.loc_eq le (sp P hP m)) (hp' P hP m).2.1, (hp' P hP m).2.2⟩
  exact ⟨π₁, (GaloisAscentSplitSquares.irreducible_of_lf L').1, x, y, z, w⟩
end AutomorphyLifting.X
