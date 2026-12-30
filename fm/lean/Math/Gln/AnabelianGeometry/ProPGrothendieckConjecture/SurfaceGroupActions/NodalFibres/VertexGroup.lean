import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCoreStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
theorem vg_of_b1_ac_vc_cb_ko : TowerLevels₃.B1 → ActionOnGraph → GraphVertexFieldExists → MarkedChangeOfConstants → NodalOpenImage → GraphVertexAtPlaceStatement := by
  intro b1 ac vc cb ko p _ Y Z W K _ _ _ _ _ F D π cv cπ sπ pe hP V hV S n G v ar gd mt sb
  obtain ⟨c1, c2, c3, c4⟩ := (ac p Y Z n G gd sb).2.2 v
  obtain ⟨k, hk, C⟩ := vc p Y Z _ (weightCriterion_lo_holds p Y Z W V hV).1 S n G v ar gd mt
  have : CharZero W.X.Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] W.X.Ω).injective
  obtain ⟨sF, law⟩ := b1 p K W.X.Ω F D V cv ((hP V).1 hV)
  have := cv.2.2.2.1
  have jN : ∀ q, Z.j q ∈ ImageNormalizer Z (G.D v) ↔ q ∈ G.D v := fun q => SetLike.ext_iff.1 c2 q
  have : CompactSpace (ImageNormalizer Z (G.D v)) := isCompact_iff_compactSpace.1 c1.isCompact
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by rw [← c2]; exact c1.preimage Z.con.1))
  have pk : ∀ e, π e = 1 ↔ e ∈ Z.j.range := fun e => by
    rw [← W.rng.2.1, MonoidHom.mem_ker, AlgEquiv.ext_iff, AlgEquiv.ext_iff]
    exact forall_congr' fun z => by rw [pe]; rfl
  let i : G.D v →* ImageNormalizer Z (G.D v) := (Z.j.comp (G.D v).subtype).codRestrict _ fun d => (jN _).2 d.2
  have ii : Function.Injective i := fun a b h => Subtype.ext (Z.con.2.1 (congrArg Subtype.val h))
  let π' := π.comp (ImageNormalizer Z (G.D v)).subtype
  have kr : π'.ker = i.range := Subgroup.ext fun e => (pk e.1).trans
    ⟨fun ⟨q, a⟩ => ⟨⟨q, (jN q).1 (a ▸ e.2)⟩, Subtype.ext a⟩, fun ⟨d, a⟩ => ⟨d, congrArg Subtype.val a⟩⟩
  have : i.range.Normal := kr ▸ inferInstance
  let φ := MonoidHom.ofInjective ii
  obtain ⟨κ, hκ⟩ : ∃ κ : ImageNormalizer Z (G.D v) →* MulAut (G.D v), ∀ e q, i (κ e q) = e * i q * e⁻¹ :=
    ⟨(MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))⟩
  have kk : ∀ e d, (κ e d).1 = Z.κ e d := fun e d => Z.con.2.1 ((congrArg Subtype.val (hκ e d)).trans (Z.inn _ _).1.symm)
  have cπ' : Continuous π' := cπ.comp continuous_subtype_val
  have op : IsOpen (π'.range : Set (W.X.Ω ≃ₐ[F] W.X.Ω)) := by
    have := Subgroup.quotient_finite_of_isOpen _ c3
    have : π'.range.FiniteIndex := ⟨by
      rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.index_map, MonoidHom.range_eq_top.2 sπ, Subgroup.index_top, mul_one, show π.ker = Z.j.range from SetLike.ext pk]
      exact Subgroup.index_ne_zero_of_finite⟩
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isCompact_range cπ').isClosed
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨L, ρ, a1, a2, a3⟩ := ko p W.X.Ω (G.D v) Y.odd (emb p W.X.Ω F sF).1 F _ i π' κ sF ⟨(Z.con.1.comp continuous_subtype_val).subtype_mk _, ii, cπ', op, kr, hκ⟩ {p} (SurfaceActionLimitTower.EdgeGroupConjugates G v) K _ _ _ rfl
    ⟨K, _, _, IntermediateField.fg_of_noetherian ⊤, ⟨RingHom.id K⟩⟩ law (by
      rintro s ⟨U, hU, hs⟩ -
      obtain ⟨e₀, rfl⟩ := sπ s
      have u := (hP U).2 hU
      have pl := ((W.plc U).1.1 u).1
      obtain ⟨e, a, b⟩ := W.unr U u (W.π e₀) (mem_Fx_iff_forall_apply_eq.2 (by
        rintro x (h | ⟨c, rfl⟩)
        · exact mem_Fx_iff_forall_apply_eq.1 (W.rng.1.le ⟨e₀, rfl⟩) x h
        · have := hs _ (c_mem_valuationSubring pl c)
          rwa [pe, ← c_res_eq_apply_c, ← map_sub, valuation_c_lt_one_iff pl, sub_eq_zero, ← W.X.c.injective.eq_iff, c_res_eq_apply_c] at this)) (smul_valuationSubring_eq_iff₂.2 fun y => pe e₀ y ▸ map_mem_iff_of_valuation_sub_lt_one U _ hs y)
      have m : e ∈ ImageNormalizer Z (G.D v) := Subgroup.centralizer_le_normalizer _ (by
        rintro _ ⟨q, -, rfl⟩
        have := (Z.inn e q).1
        rw [b] at this
        exact eq_mul_inv_iff_mul_eq.1 this)
      exact ⟨⟨e, m⟩, AlgEquiv.ext fun z => (pe e z).trans (a ▸ (pe e₀ z).symm), MulEquiv.ext fun d => Subtype.ext ((kk _ d).trans (by rw [b]; rfl))⟩)
    (fun e x hx => c4 e e.2 x _ (kk e x) hx) (by
      let c := constantsRingEquiv W.X K
      obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[p] k
      have hc : ∀ a : k, c a ∈ K⟮c α⟯ := fun a => by
        have : ℚ_[p]⟮α⟯ ≤ (K⟮c α⟯.toSubfield.comap (c.toRingHom.comp (algebraMap k _))).toIntermediateField fun r => by
            have : c (algebraMap ℚ_[p] k r) = algebraMap K _ (algebraMap ℚ_[p] K r) := Subtype.ext
              ((IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) W.X.Ω r).symm.trans (IsScalarTower.algebraMap_apply ℚ_[p] K W.X.Ω r))
            show c (algebraMap ℚ_[p] k r) ∈ K⟮c α⟯
            rw [this]
            exact IntermediateField.algebraMap_mem _ _ := adjoin_simple_le_iff.2 (mem_adjoin_simple_self K _)
        exact this (hα ▸ mem_top)
      have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
      have : IsAlgClosure k (Qb p) := ⟨inferInstance, inferInstance⟩
      refine ⟨K⟮c α⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _),
        cb p {p} _ k _ K⟮c α⟯ _ _ ((c.toRingHom.comp (algebraMap k _)).codRestrict _ hc) c _ _ (fun _ => rfl) ?_ C⟩
      rintro σ σ' d h ⟨e, ⟨a1, a2⟩, rfl⟩
      refine ⟨e, (mem_de_iff_forall_mem_iff W).2 fun y => pe e y ▸ a1 y, funext fun y => W.X.c.injective ?_, kk e⟩
      rw [pr_eq_res_pi W, c_res_eq_apply_c, ← pe, ← constantsRingEquiv_coe W.X K, ← constantsRingEquiv_coe W.X K]
      exact (congrArg _ (h y)).trans (a2 _))
  exact ⟨L, i, ρ, a1, fun _ => rfl, a2, a3⟩
end ProPGrothendieck.NodalFibres
