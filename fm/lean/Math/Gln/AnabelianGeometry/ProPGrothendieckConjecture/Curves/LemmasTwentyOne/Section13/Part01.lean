import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open ProPGrothendieck.CurveTowers.U.M ProPGrothendieck.CurveTowers.U.W Multiplicative ProPGrothendieck.MeasureValuedCocycles
open ProPGrothendieck.CurveTowers.A.P (Su cu)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q)
theorem ab_cl {H : Subgroup Y.Q} (c : IsClosed (H : Set Y.Q)) {i q} (m : cu S i q ∈ H) (x) : q * S.c i x * q⁻¹ ∈ H :=
  PadicInt.denseRange_natCast.induction_on (p := fun s : ℤ_[p] => q * S.c i (ofAdd s) * q⁻¹ ∈ H) x.toAdd
    (c.preimage ((continuous_const.mul ((S.c i).continuous.comp continuous_ofAdd)).mul continuous_const)) fun n => by
      convert pow_mem m n using 1
      rw [cu, conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one]
theorem ab_mem (i q) : cu S i q ∈ (Subgroup.normalClosure (Set.range fun i => cu S i 1)).topologicalClosure :=
  Subgroup.le_topologicalClosure _ (by simpa [cu] using Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure (Set.mem_range_self (f := fun i => cu S i 1) i)) q)
theorem ab_tt : ∃ t t' : Y.Q →* Multiplicative ℤ_[p], Continuous t ∧ Continuous t' ∧ Function.Surjective (t.prod t') ∧ t.ker ⊓ t'.ker = (Subgroup.normalClosure (Set.range fun i => cu S i 1)).topologicalClosure := by
  have : Pf Y.Q := {}
  obtain ⟨_, pp, zp⟩ := CuspidalExtension.padicPowersInProPGroups_holds p
  obtain ⟨t, ⟨a1, a2, a3⟩, -⟩ := CuspidalExtension.surfaceUniversalProperty_holds p _ _ _ S _ pp (fun _ => ofAdd 1) 1 1 (by simp [CuspidalExtension.rel])
  obtain ⟨t', ⟨b1, b2, b3⟩, -⟩ := CuspidalExtension.surfaceUniversalProperty_holds p _ _ _ S _ pp 1 (fun _ => ofAdd 1) 1 (by simp [CuspidalExtension.rel])
  obtain ⟨α, ha, -⟩ := zp _ S.pro (S.a 0)
  obtain ⟨β, hb, -⟩ := zp _ S.pro (S.b 0)
  obtain ⟨E, _, _, _, u, -, uk⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq _ (Subgroup.is_normal_topologicalClosure (Subgroup.normalClosure (Set.range fun i => cu S i 1))) (Subgroup.isClosed_topologicalClosure _)
  have uc : ∀ i, u (S.c i (ofAdd 1)) = 1 := fun i => uk.ge (by simpa [cu] using ab_mem S i 1)
  have k : ∀ (γ : Multiplicative ℤ_[p] →ₜ* Y.Q) z, Commute z (u (γ (ofAdd 1))) → ∀ x, Commute (u (γ x)) z := fun γ z h x => (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun (continuous_hom_padicInt_ext_one
    ((MulAut.conj z).toMonoidHom.comp (u.comp γ).toMonoidHom) (u.comp γ).toMonoidHom ((continuous_const.mul (u.comp γ).continuous).mul continuous_const) (u.comp γ).continuous (mul_inv_eq_iff_eq_mul.2 h)) x)).symm
  have cm : ∀ x y, Commute (u (α x)) (u (β y)) := fun x y => k α _ (k β _ (by
    have := (CuspidalExtension.map_rel _ _ _ u.toMonoidHom).symm.trans ((congrArg u S.one).trans (map_one u))
    rw [ha, hb, ← commutatorElement_eq_one_iff_commute]
    simpa [CuspidalExtension.rel, uc, commutatorElement_def] using this) y) x
  have e := continuous_hom_ext_of_topological_generators S.dense (((u.comp α).toMonoidHom.noncommCoprod (u.comp β).toMonoidHom cm).comp (t.toMonoidHom.prod t'.toMonoidHom)) u.toMonoidHom
    (((u.comp α).comp t).continuous.mul ((u.comp β).comp t').continuous) u.continuous (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) <;> change u (α (t _)) * u (β (t' _)) = u _
      · simp [a1, b1, ha, Subsingleton.elim i 0]
      · simp [a2, b2, hb, Subsingleton.elim i 0]
      · simp [a3, b3, uc])
  have j : ∀ (l : Y.Q →ₜ* Multiplicative ℤ_[p]) (γ : Multiplicative ℤ_[p] →ₜ* Y.Q) x, (l (γ (ofAdd 1)) = ofAdd 1 → l (γ x) = x) ∧ (l (γ (ofAdd 1)) = 1 → l (γ x) = 1) := fun l γ x =>
    ⟨fun h => DFunLike.congr_fun (continuous_hom_padicInt_ext_one (l.comp γ).toMonoidHom (.id _) (l.comp γ).continuous continuous_id h) x, fun h => DFunLike.congr_fun (continuous_hom_padicInt_ext_one (l.comp γ).toMonoidHom 1 (l.comp γ).continuous continuous_const h) x⟩
  refine ⟨t.toMonoidHom, t'.toMonoidHom, t.continuous, t'.continuous, fun x => ⟨α x.1 * β x.2, Prod.ext (show t _ = _ from ?_) (show t' _ = _ from ?_)⟩, le_antisymm (fun d m => uk.le ?_)
    (Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_) ((isClosed_singleton.preimage t.continuous).inter (isClosed_singleton.preimage t'.continuous)))⟩
  · rw [map_mul, (j t α _).1 (ha ▸ a1 0), (j t β _).2 (hb ▸ a2 0), mul_one]
  · rw [map_mul, (j t' α _).2 (ha ▸ b1 0), (j t' β _).1 (hb ▸ b2 0), one_mul]
  · rw [← e]
    change u (α (t _)) * u (β (t' _)) = 1
    simp [show t d = 1 from m.1, show t' d = 1 from m.2]
  · rintro _ ⟨i, rfl⟩
    exact ⟨show t _ = 1 by simp [cu, a3], show t' _ = 1 by simp [cu, b3]⟩
theorem place_action_eq_iff {d} {V W : ValuationSubring T.KK} : mv T d V = W ↔ ∀ a, T.af d a ∈ W ↔ a ∈ V :=
  ⟨fun h _ => h ▸ w2_mv, fun h => SetLike.ext ((T.af d).surjective.forall.2 fun a => w2_mv.trans (h a).symm)⟩
theorem character_eq_one_on_cusp_group {U : OpenSubgroup Y.Q} {e : U.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous e) {i q} (m : cu S i q ∈ U) (h : e ⟨_, m⟩ = 1) (x) (d : U.toSubgroup) (o : d = q * S.c i x * q⁻¹) : e d = 1 := by
  obtain ⟨z, a, b⟩ := ab_cl S (H := e.ker.map U.toSubgroup.subtype) (U.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage c)) ⟨_, h, rfl⟩ x
  exact Subtype.ext (b.trans o.symm) ▸ a
variable {S} {V : Fin (r + 1) → ValuationSubring T.KK} (cu' : M.EllipticCuspCondition T S V)
include cu'
theorem ab_st {d q i} : mv T d (mv T q (V i)) = mv T q (V i) ↔ ∃ x, d = q * S.c i x * q⁻¹ := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (((cu'.1 i).2 (q⁻¹ * d * q)).trans (exists_congr fun x => ⟨fun h => by rw [h]; group, fun h => by rw [h]; group⟩))
  · rw [translate_mul_eq_translate_translate, translate_mul_eq_translate_translate, h, ← translate_mul_eq_translate_translate, inv_mul_cancel, w2_m1]
  · conv_rhs => rw [← h]
    rw [← translate_mul_eq_translate_translate, ← translate_mul_eq_translate_translate]; congr 1; group
theorem ab_eq : (Subgroup.closure {d | ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ mv T d V = V}).topologicalClosure = (Subgroup.normalClosure (Set.range fun i => cu S i 1)).topologicalClosure := by
  refine le_antisymm (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun d ⟨W, a, b⟩ => ?_) (Subgroup.isClosed_topologicalClosure _)) (Subgroup.topologicalClosure_mono (Subgroup.closure_mono fun d m => ?_))
  · obtain rfl | n := eq_or_ne d 1
    · exact one_mem _
    obtain ⟨i, q, rfl⟩ := cu'.2 W d a n b
    obtain ⟨x, rfl⟩ := (ab_st cu').1 b
    exact ab_cl S (Subgroup.isClosed_topologicalClosure _) (ab_mem S i q) x
  · obtain ⟨_, ⟨i, rfl⟩, h⟩ := Group.mem_conjugatesOfSet_iff.1 m
    obtain ⟨q, rfl⟩ := isConj_iff.1 h
    exact ⟨_, translate_isPlace (cu'.1 i).1 q, (ab_st cu').2 ⟨ofAdd 1, by simp [cu]⟩⟩
variable {t t' : Y.Q →* Multiplicative ℤ_[p]} (ab : W.IsUnramifiedClassBasis T t t') (rc : A.P.ClassesWithTwoPoles)
include ab
theorem ab_in (i q) : cu S i q ∈ t.ker ⊓ t'.ker := (ab.2.2.2.2.trans (ab_eq cu')).ge (ab_mem S i q)
include rc
theorem index_eq_of_place_action_eq {i j g} (h : mv T g (V j) = V i) : i = j := by
  by_contra n
  obtain ⟨o, ho⟩ := ab.2.2.2.1 (ofAdd 1, 1)
  let U : OpenSubgroup Y.Q := ⟨(Ideal.span {(p : ℤ_[p]) ^ 1}).toAddSubgroup.toSubgroup.comap t, by
    convert isOpen_setOf_pow_dvd₂ (continuous_toAdd.comp ab.2.1) 1 using 1
    exact Set.ext fun _ => Ideal.mem_span_singleton⟩
  have m : ∀ i q, cu S i q ∈ U := fun i q => show t _ ∈ (Ideal.span {(p : ℤ_[p]) ^ 1}).toAddSubgroup.toSubgroup by rw [show t _ = 1 from (ab_in cu' ab i q).1]; exact one_mem _
  obtain ⟨e, c, he⟩ := ((rc p Y r S U).2 m).2 i 1 i o⁻¹ fun a => PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one (by
    simpa [show t o = _ from congrArg Prod.fst ho] using Ideal.mem_span_singleton.1 (show (t _).toAdd ∈ Ideal.span {(p : ℤ_[p]) ^ 1} from a.2)))
  obtain ⟨x, hx⟩ := (ab_st cu' (d := cu S i 1) (q := g) (i := j)).1 (h ▸ ((cu'.1 i).2 _).2 ⟨ofAdd 1, by simp [cu]⟩)
  have := ((he i 1 ⟨_, m i 1⟩ rfl).1 ⟨rfl, by simp⟩).symm.trans (character_eq_one_on_cusp_group S c (m j g) ((he j g _ rfl).2 (fun a => n a.1.symm) fun a => n a.1.symm) x _ hx)
  simp at this
theorem conjugatePlaces_iff_conjugate_cusps {U} (le : t.ker ⊓ t'.ker ≤ U) (i q j o) : PlaceRelationOverLayer T U (mv T o (V j)) (mv T q (V i)) ↔ CurveTowers.T.B.CuspRelationOverLayer U (i, q) (j, o) := by
  have e : mv T (q * o⁻¹) (mv T o (V j)) = mv T q (V j) := by rw [← translate_mul_eq_translate_translate, inv_mul_cancel_right]
  refine ⟨fun h => ?_, by rintro ⟨rfl, h⟩; exact ⟨_, h, e⟩⟩
  obtain rfl : i = j := h.elim fun d a => index_eq_of_place_action_eq cu' ab rc (g := q⁻¹ * (d * o)) (by rw [translate_mul_eq_translate_translate, translate_mul_eq_translate_translate, a.2, ← translate_mul_eq_translate_translate, inv_mul_cancel, w2_m1])
  exact ⟨rfl, (w2_st ab le (translate_isPlace (cu'.1 i).1 o)).1 (e ▸ h)⟩
theorem ab_rc : M.HasTwoBranchPointRoots T (t.ker ⊓ t'.ker) {W | ∃ i q, W = mv T q (V i)} := by
  rintro U le _ ⟨i, q, rfl⟩ _ ⟨j, o, rfl⟩ d n
  rw [← translate_mul_eq_translate_translate] at n ⊢
  generalize d * o = o at n
  have m : ∀ i q, cu S i q ∈ U := fun i q => le (ab_in cu' ab i q)
  obtain ⟨e, c, he⟩ := ((rc p Y r S U).2 m).2 i q j o fun a => n (conjugatePlaces_symm ((conjugatePlaces_iff_conjugate_cusps cu' ab rc le i q j o).2 a))
  have : NeZero p := ⟨hp.1.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have z : ζ ^ p ^ 1 = 1 := by rw [pow_one, hζ.pow_eq_one]
  obtain ⟨y, y0, hy⟩ : ∃ y ≠ 0, ∀ d : U.toSubgroup, T.af d y = ζ ^ (e d).toAdd.appr 1 • y := F.exists_ne_zero_resolvent_act_eq_smul T U ⟨⟨fun d => ζ ^ (e d).toAdd.appr 1, by rw [map_one, F.pow_appr_eq_pow_of_toZModPow_eq (a := 0) z (by simp), pow_zero]⟩, fun a b => by
    rw [← pow_add]; exact F.pow_appr_eq_pow_of_toZModPow_eq z (by rw [map_mul, toAdd_mul, map_add, Nat.cast_add]; rfl)⟩ (by
      convert (((isLocallyConstant_toZModPow₉ 1).comp_continuous (continuous_toAdd.comp c)).comp fun a => ζ ^ a.val).isOpen_fiber 1 using 1
      exact Set.ext fun d => Eq.congr_left (F.pow_appr_eq_pow_of_toZModPow_eq z (ZMod.natCast_zmod_val _).symm))
  refine ⟨y, ⟨y0, tower_mem_fixedField_iff₂.2 fun u a => by rw [map_pow, hy ⟨u, a⟩, smul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_smul], fun W pl => or_iff_not_imp_right.2 fun h u a => ?_⟩, fun h => ?_⟩
  · obtain rfl | u1 := eq_or_ne u 1
    · exact tower_action_one y
    obtain ⟨k, s, rfl⟩ := cu'.2 W u pl u1 a
    obtain ⟨x, rfl⟩ := (ab_st cu').1 a
    refine (hy ⟨_, ab_cl S U.isClosed (m k s) x⟩).trans ?_
    rw [character_eq_one_on_cusp_group S c (m k s) ((he k s _ rfl).2 (fun b => h ⟨_, .inl rfl, (conjugatePlaces_iff_conjugate_cusps cu' ab rc le k s i q).2 b⟩) fun b => h ⟨_, .inr rfl, (conjugatePlaces_iff_conjugate_cusps cu' ab rc le k s j o).2 b⟩) x _ rfl, F.pow_appr_eq_pow_of_toZModPow_eq (a := 0) z (by simp), pow_zero, one_smul]
  · have := (hy ⟨_, m i q⟩).symm.trans (h _ ((ab_st cu').2 ⟨_, rfl⟩))
    rw [(he i q _ rfl).1 ⟨rfl, by simp⟩, F.pow_appr_eq_pow_of_toZModPow_eq (a := 1) z (by simp), pow_one] at this
    exact hζ.ne_one hp.1.one_lt (smul_left_injective _ y0 (this.trans (one_smul _ _).symm))
omit cu' ab hp
theorem ab_of : M.LimitCurveAuxiliaryStatement := by
  rintro p _ Y T N - r S ⟨g, V, v1, v2⟩
  refine ⟨?_, fun t t' V ab c => ⟨ab.2.2.2.2.trans (ab_eq c), ab_rc c ab rc, fun U le => conjugatePlaces_iff_conjugate_cusps c ab rc le⟩⟩
  have c : M.EllipticCuspCondition T S V := ⟨fun i => ⟨(v1 i).1, fun d => place_action_eq_iff.trans ((v1 i).2 d)⟩, fun W d a b c => (v2 W d a b (place_action_eq_iff.1 c)).imp fun i h => h.imp fun q => place_action_eq_iff.2⟩
  obtain ⟨t, t', a, b, d, e⟩ := ab_tt S
  exact ⟨t, t', V, ⟨g, a, b, d, e.trans (ab_eq c).symm⟩, c⟩
end ProPGrothendieck.CurveTowers.U
