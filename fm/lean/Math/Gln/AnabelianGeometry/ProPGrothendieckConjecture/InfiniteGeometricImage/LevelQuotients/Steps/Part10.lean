import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ArithmeticStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.Level

noncomputable section
namespace ProPGrothendieck.SO
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR
theorem pa_of_l0_pk_bh_if_lp (l0 : A.L0) (pk : GeometricOrbitsForPrimeSet) (bh : IR.LevelsDetermineUnderLargerGroup) (iff : IR.IrreducibleLayersCriterion) (lp : SO.CurveIffNoFiniteOrbit) : M.ArithmeticImageStatement := by
  rintro p hp' K _ _ hp pt P hP Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur 𝓘 rf kp
  replace pt := pt.elim id (SingleIrreducibleLayer.closureStatement_holds K).1
  have sK := SingleIrreducibleLayer.subPadic_of_finiteOverPurelyTranscendental p pt
  refine ⟨fun lv => ⟨?_, (lv ⊤).imp fun _ b => b.2.1⟩, fun c U => ((pk p P K hp hP sK Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur 𝓘 rf kp).2 c U).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have : j.range.Normal := hk ▸ inferInstance
  let φ := MonoidHom.ofInjective ij
  obtain ⟨κ, hκ⟩ : ∃ κ : E →* MulAut Q, ∀ e q, j (κ e q) = e * j q * e⁻¹ :=
    ⟨(MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))⟩
  have ex : TowerLevels₃.IsGaloisExtensionBy j π κ := ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩
  have kq : IsStableUnderAction κ (⋃₀ 𝓘) := fun e x hx => by
    obtain ⟨y, a, b⟩ := kp e x hx
    exact ij (b.trans (hκ e x).symm) ▸ a
  have kc := continuous_action_of_isGaloisExtensionBy ex
  have sF : IsSubPadic p (adjoin K (A : Set Ω)) := OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K _ sK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩))
  have ι := (emb p Ω _ sF).1
  have key : ∀ l : ProPLevel p (⋃₀ 𝓘), IR.HasInfiniteOuterImageOnLevel j π l → M.NoFiniteCyclicOrbitOnLevel j l → ∃ T : BranchedGaloisCover Ω l.Y.Q, l.ActsOnLevelTowerNearOne π κ T := fun l iv f => by
    have cr := iv.1
    have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
    obtain ⟨α, a⟩ := exists_action_on_level₂ l kc kq ko
    have ad : ∀ e c, IR.InducesOnLevel j l e c ↔ c = α e := fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a e).2 d)
    obtain ⟨Ω₀, _, _, _, M, C, h, mc⟩ := rf
    obtain ⟨-, _, _, _, _, T₀, -, ty, -⟩ := exists_tower_placeStabilizers_eq (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp hP ⟨.id _⟩ ⟨Ω₀, _, _, ‹_›, M, C, Algebra.ofId _ _, h, mc, fun _ _ _ _ => False.elim⟩
    obtain ⟨R, E₁, _, _, _, _, _, m, j1, π1, κ1, mc, ms, ex1, hm, ce⟩ := exists_marked_extension_of_level l ex (tg_top_and_center_trivial_of_ty ty).1 (tg_top_and_center_trivial_of_ty ty).2 kq ko
    have km : ∀ e, κ1 (m e) = α e := fun e => DFunLike.coe_injective ((ad _ _).1 ((inducesOnLevel_iff ij hκ _ _).2 (hm e).2))
    let G := ((Ge _).comap π).map α
    let G' := ((Ge _).comap π1).map κ1
    have ix : G'.relIndex G ≠ 0 := fun z => by
      rw [← Subgroup.relIndex_comap] at z
      have := Subgroup.finiteIndex_of_finite_quotient (H := R.toSubgroup)
      have z' := Subgroup.relIndex_eq_zero_of_le_left (H := R.toSubgroup ⊓ (Ge _).comap π) (K := G'.comap α) (fun e a => ⟨m ⟨e, a.1⟩, show π1 _ ∈ Ge _ from (hm _).1 ▸ a.2, km _⟩) z
      rw [Subgroup.inf_relIndex_right] at z'
      exact Subgroup.FiniteIndex.index_ne_zero z'
    have mm : ∀ e x S, m e * j1 x * (m e)⁻¹ ∈ Subgroup.map j1 S ↔ α e x ∈ S := fun e x S => by rw [← ex1.2.2.2.2.2, km, Subgroup.mem_map_iff_mem ex1.2.1]
    have c1 : TowerLevels₃.Ce π1 κ1 {s | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ n} := (by
      rintro s ⟨n, a', b⟩ -
      obtain ⟨e, c, d⟩ := ur n a' s b
      have o : κ e = 1 := MulEquiv.ext fun q => ij (by rw [hκ, d, mul_inv_cancel_right]; rfl)
      exact ⟨m ⟨e, ce e o⟩, (hm _).1.trans c, (km _).trans (MulEquiv.ext (l.sur.forall.2 fun u => (((a e).2 _).2 rfl u u (by rw [o]; rfl)).symm))⟩)
    have i : MulAut.conj.range.relIndex G' = 0 := by_contra fun z => Subgroup.relIndex_ne_zero_trans z ix ((hasInfiniteOuterImageOnLevel_iff π ad).1 iv).2
    have nf : SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j1 := (fun x o V => by
        obtain ⟨_, ⟨e, he, rfl⟩, c, u, v⟩ := f x o ⟨(V.toSubgroup.comap m).map R.toSubgroup.subtype, R.isOpen.isOpenMap_subtype_val _ (V.isOpen.preimage mc)⟩
        exact ⟨_, he, fun q w => v q ((ad _ _).1 u ▸ (mm _ _ _).1 w)⟩)
    have hx := hx_of_relIndex_eq_zero_of_nf l0 pt A l.Y ex1 c1 G' rfl i nf
    obtain ⟨-, T, t1, t2⟩ := (irreducibleOnCofinalLayers_of_relIndex_eq_zero iff sK A ι l.Y ex1 c1 hx G' rfl).1 ((infiniteImageCriterion_if iff lp sK A l.Y ex1 c1 hx G' rfl).2 ⟨i, nf⟩)
    refine ⟨T, t1, fun B => (t2 B).elim fun V w => ⟨⟨(V.toSubgroup.comap m).map R.toSubgroup.subtype, R.isOpen.isOpenMap_subtype_val _ (V.isOpen.preimage mc)⟩, ?_⟩⟩
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨τ, o⟩ := w _ he
    rw [(hm e).1] at o
    exact ⟨τ, _, o, (hm e).2⟩
  obtain ⟨T, Φ, ty, rfl, sl, e⟩ := bh p Ω Q hp ι _ E j π κ P 𝓘 sF cj ij cπ ex.2.2.2.1 hk.ge hκ hP rf kq fun U => (lv U).imp fun l ⟨a, b, c⟩ => ⟨a, fun e => b.1.2 _ (kc e), key l b c⟩
  exact Gm_of_fixed_field hp ι j π cj ij hk sπ P T Φ ty sl.1 sl.2 e
end ProPGrothendieck.SO
