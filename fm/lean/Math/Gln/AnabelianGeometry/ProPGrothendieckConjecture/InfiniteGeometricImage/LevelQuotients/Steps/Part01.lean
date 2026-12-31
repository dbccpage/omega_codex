import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.ImageOfPlace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.ActionOnCharacters

noncomputable section
namespace ProPGrothendieck.SO.M
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR Cardinal
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem levelQuotientPoint_pt {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] (A : Finset Ω) (h : SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K) : SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ (adjoin K (A : Set Ω)) := by
  obtain ⟨c, T, i, f⟩ := h
  refine ⟨(cardinalMk_adjoin_le K _).trans (max_le (max_le c (mk_le_aleph0.trans aleph0_le_continuum)) aleph0_le_continuum), ?_⟩
  have : Algebra.EssFiniteType K (adjoin K (A : Set Ω)) := essFiniteType_iff.2 ⟨A, rfl⟩
  generalize adjoin K (A : Set Ω) = L at *
  obtain ⟨S, le, b⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := algebraMap K L '' T) ((algebraicIndependent_image (algebraMap K L).injective.injOn).1 (i.map' (f := IsScalarTower.toAlgHom ℚ K L) (algebraMap K L).injective))
  let _ := ((algebraMap (adjoin ℚ T) L).codRestrict (adjoin ℚ S) fun x => adjoin.mono _ _ _ le ((adjoin_map ℚ T (IsScalarTower.toAlgHom ℚ K L)).le ⟨x, x.2, rfl⟩)).toAlgebra
  have : IsScalarTower (adjoin ℚ T) (adjoin ℚ S) L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType (adjoin ℚ T) L := .comp _ K _
  have : Algebra.EssFiniteType (adjoin ℚ S) L := .of_comp (adjoin ℚ T) _ _
  have a := b.isAlgebraic_field
  rw [Subtype.range_coe] at a
  exact ⟨S, b.1, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
theorem ex_of (lv : ExistsDeepLevels₂) (hx : MarkExponentIsMultiplier) : OneExponentOnOpenPart := by
  intro p hp M E _ _ _ _ κ cκ kq
  have kc : ∀ e, Continuous (κ e) := fun e => cκ.comp (.prodMk_right e)
  obtain ⟨h1, -, h3⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.cusp_main_of p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) M.Y.odd M.Q _ _ _ _ _ M.pro M.mk'
  have tr : ∀ e {y z w : M.Q} q r, q⁻¹ * y * q ∈ Cyc z → r⁻¹ * κ e z * r ∈ Cyc w → (κ e q * r)⁻¹ * κ e y * (κ e q * r) ∈ Cyc w := fun e _ _ _ q r a b => by
    simpa [mul_assoc] using mem_cyc_conj_iff₅.1 (mk_mp (κ e).toMonoidHom (kc e) (mem_cyc_conj_iff₅.2 b) a)
  choose d q hd using fun e c => show ∃ d q, q⁻¹ * κ e (M.x c) * q ∈ Cyc (M.x d) by
    obtain ⟨_, rfl | ⟨d, q, rfl⟩, m⟩ := kq e (M.x c) ⟨_, .inr ⟨c, 1, rfl⟩, by simpa using self_mem_cyc₆ (M.x c)⟩
    exacts [((h1 c).1 ((map_eq_one_iff _ (κ e).injective).1 m)).elim, ⟨d, q, mem_cyc_conj_iff₅.1 m⟩]
  choose H c h using fun c => mk_H cκ (M.x c) (O := ⊤) isClosed_univ fun _ _ _ => trivial
  have fi : ∀ c, (H c).FiniteIndex := fun c => by
    have : Finite (E ⧸ H c) := .of_injective (fun s => d s.out c) fun s s' w => by
      rw [← s.out_eq', ← s'.out_eq']
      have a := tr s.out⁻¹ _ _ (hd s.out c) (hd s.out⁻¹ _)
      have b := tr s.out⁻¹ _ _ (hd s'.out c) (hd s.out⁻¹ _)
      rw [← show d s.out c = d s'.out c from w, ← (h3 c (d s.out⁻¹ (d s.out c)) (κ s.out⁻¹ (q s.out c) * q s.out⁻¹ (d s.out c))⁻¹ _ (h1 c).1 (self_mem_cyc₆ _) (by simpa using a)).1] at b
      exact QuotientGroup.eq.2 ((h c _).2 ⟨_, trivial, by rwa [map_mul]⟩)
    exact (H c).finiteIndex_of_finite_quotient
  have bY : ∀ e ∈ iInf H, ∃ v τ, M.RaisesMarksToPower (κ e) v τ := fun e m => MarkedSurfaceGroups.exists_actsOnSecondHomologyBy_of_preserves_marks M _ (kc e) fun c => by
    obtain ⟨r, -, a⟩ := (h c e).1 (Subgroup.mem_iInf.1 m c)
    obtain ⟨s, -, b⟩ := (h c e⁻¹).1 (inv_mem (Subgroup.mem_iInf.1 m c))
    refine ⟨r, fun z => ⟨fun o => by simpa using tr e 1 r (by simpa using o) a, fun o => ?_⟩⟩
    have t := (h3 c c (κ e⁻¹ r * s)⁻¹ _ (h1 c).1 (self_mem_cyc₆ _) (by simpa using tr e⁻¹ r s a b)).2
    simpa [mul_assoc] using mul_mem (mul_mem (inv_mem t) (tr e⁻¹ r s o b)) t
  obtain ⟨-, N, lv⟩ := lv p M
  obtain ⟨O, le, cr⟩ := exists_characteristic_level_le M.mk' M.pro N
  obtain ⟨l, rfl⟩ := lv O le
  have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
  obtain ⟨α, ha⟩ := exists_action_on_level₂ l kc kq ko
  obtain ⟨I, hI⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist l.Y
  choose w hw using fun e => U.exists_hasMultiplier_of_continuous hI (ha e).1
  obtain ⟨v, rfl⟩ : ∃ v : E →* ℤ_[p]ˣ, ⇑v = w := ⟨.mk' w fun e f => hm_unique (hw _) (map_mul α e f ▸ C.multiplier_Hm_mul (hw e) (hw f)), rfl⟩
  have ev : ∀ e u τ, M.RaisesMarksToPower (κ e) u τ → v e = u := fun e u τ b => hm_unique (hw e) ⟨(ha e).1, hx p M l _ _ _ _ b (fun y => ⟨fun m => by simpa using ko e⁻¹ _ m, ko e y⟩) (((ha e).2 _).2 rfl)⟩
  have cα : ∀ y, Continuous (α · y) := l.sur.forall.2 fun s => (l.con.comp ((cκ.comp (.prodMk_left s.1)).subtype_mk fun e => ko e _ s.2)).congr fun e => ((ha e).2 _).2 rfl s _ rfl
  have c1 : Continuous fun e => (v e : ℤ_[p]) := by
    obtain ⟨f, g, a, b, o⟩ := FinitelyGeneratedFields.et_ex_one l.Y.sf
    refine .congr ?_ fun e => ((hw e).2 f g a b).trans (by rw [o, mul_one])
    have a := fun y => continuous_toAdd.comp (a.comp (cα y))
    have b := fun y => continuous_toAdd.comp (b.comp (cα y))
    exact continuous_finsetSum _ fun i _ => ((a _).mul (b _)).sub ((a _).mul (b _))
  have cv : Continuous v := Units.continuous_iff.2 ⟨c1, (c1.comp continuous_inv).congr fun e => by simp⟩
  have := Subgroup.finiteIndex_iInf fi
  let Z := ((Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp v).ker
  have mZ : ∀ e, e ∈ Z ↔ ‖(v e : ℤ_[p]) - 1‖ < 1 := fun e => Units.ext_iff.trans (sub_eq_zero.symm.trans (by
    rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one]; rfl))
  refine ⟨⟨⟨(iInf H).normalCore ⊓ Z, .inter (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ ((Subgroup.coe_iInf (S := H)).symm ▸ isClosed_iInter c)))
    (show IsOpen {e | e ∈ Z} by simp only [mZ]; exact isOpen_lt (by fun_prop) continuous_const)⟩, inferInstance⟩, v, cv, fun e ⟨y, m⟩ => ?_, fun e m => ⟨?_, fun o => by_contra fun n => ?_⟩⟩
  · have := ev e 1 (fun _ => y) ⟨kc e, fun c => by simp [← m, (M.lop c).2]⟩
    exact ⟨⟨fun b => Subgroup.mem_iInf.2 fun c => (h c _).2 ⟨κ b y, trivial, by simpa [← m, mul_assoc] using self_mem_cyc₆ (M.x c)⟩, (mZ e).2 (by simp [this])⟩, this⟩
  · obtain ⟨u, τ, b⟩ := bY e (Subgroup.normalCore_le _ m.1)
    exact ⟨τ, ev e u τ b ▸ b⟩
  have a := mul_geom_sum (v e : ℤ_[p]) (p - 1)
  rw [← Units.val_pow_eq_pow_val, pow_sub_one_eq_one_of_isOfFinOrder M.Y.odd o, Units.val_one, sub_self, mul_eq_zero, sub_eq_zero, Units.val_eq_one, or_iff_right n] at a
  simpa [show PadicInt.toZMod (v e : ℤ_[p]) = 1 from Units.ext_iff.1 m.2, Nat.cast_pred hp.out.pos] using congrArg PadicInt.toZMod a
end ProPGrothendieck.SO.M
