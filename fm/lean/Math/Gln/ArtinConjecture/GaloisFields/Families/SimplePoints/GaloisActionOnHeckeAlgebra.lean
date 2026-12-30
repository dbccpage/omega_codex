import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.GroupAction
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GaloisAction
set_option autoImplicit false
open scoped Classical Pointwise
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.HeckeGaloisActionFinite
open ArtinGalois.Fam ArtinGaloisProofs.f7_71
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem mul_mem_gal_iff {g g' : AbsGaloisRat} : g * g' ∈ DworkFamily.St.Gal B.E ↔ (g ∈ DworkFamily.St.Gal B.E ↔ g' ∈ DworkFamily.St.Gal B.E) :=
  Subgroup.mul_mem_iff_of_index_two ((IntermediateField.finrank_eq_fixingSubgroup_index Qb B.E).symm.trans B.dE)

theorem coe_gO_symm {g : AbsGaloisRat} (h : GalK D g) (x : 𝓞 D.K) :
    ((((gO h).symm x : 𝓞 D.K) : D.K) : Qb) = g⁻¹ ((x : D.K) : Qb) := rfl

theorem mvF_mvF {g g' : AbsGaloisRat} (h : GalK D g) (h' : GalK D g') (w : RamanujanSelberg.Pl D.K) :
    mvF g (mvF g' w) = mvF (g * g') w := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [mv_iff h (mvF_spec h _), mv_iff h' (mvF_spec h' w), mv_iff (galK_mul h h') (mvF_spec (galK_mul h h') w)]
  have e : (gO h').symm ((gO h).symm x) = (gO (galK_mul h h')).symm x :=
    RingOfIntegers.ext (Subtype.ext (by rw [coe_gO_symm, coe_gO_symm, coe_gO_symm, mul_inv_rev]; rfl))
  rw [e]

theorem mvF_congr {g g₀ : AbsGaloisRat} (h : GalK D g) (h₀ : GalK D g₀) (he : ∀ x ∈ D.K, g x = g₀ x) (w : RamanujanSelberg.Pl D.K) :
    mvF g w = mvF g₀ w := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [mv_iff h (mvF_spec h w), mv_iff h₀ (mvF_spec h₀ w)]
  have e : (gO h).symm x = (gO h₀).symm x := by
    refine (gO h).injective ?_
    rw [RingEquiv.apply_symm_apply]
    have e0 : ∀ y : 𝓞 D.K, gO h y = gO h₀ y := fun y =>
      RingOfIntegers.ext (Subtype.ext (he _ (y : D.K).2))
    rw [e0, RingEquiv.apply_symm_apply]
  rw [e]

theorem mem_gal_congr {g g₀ : AbsGaloisRat} (he : ∀ x ∈ B.E, g x = g₀ x) : g ∈ DworkFamily.St.Gal B.E ↔ g₀ ∈ DworkFamily.St.Gal B.E := by
  simp only [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
  exact forall_congr' fun x => ⟨fun hx hm => (he x hm) ▸ hx hm, fun hx hm => (he x hm).symm ▸ hx hm⟩

theorem act_iff {g : AbsGaloisRat} (h : GalK D g) (t t' : bT D c) :
    ActRel g t t' ↔ ∀ n, t'.at n = heckeGaloisAction n h (t.at n) := by
  refine ⟨fun ht n => eq_heckeGaloisAction_of_actRel h ht n, fun ht => ?_⟩
  have e : t' = (show bT D c from fun n => heckeGaloisAction n h (t.at n)) := funext fun n => ht n
  rw [e]
  exact actRel_heckeGaloisAction h t

theorem T_zero {n : ℕ} (w : PlaceOutsideLevel D n) : T D c n w 0 = 1 := by
  unfold T
  rw [dif_neg (by omega), if_pos rfl]

theorem T_top {n : ℕ} (w : PlaceOutsideLevel D n) : T D c n w D.N * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
  rw [← mk_XT_eq, XT_top_degree]
  show Ideal.Quotient.mk (heckeRelationIdeal D c n) _ * Ideal.Quotient.mk (heckeRelationIdeal D c n) _ = 1
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (heckeRelationIdeal D c n)), Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨w, rfl⟩

theorem T_unit {n : ℕ} (w : PlaceOutsideLevel D n) : IsUnit (T D c n w D.N) := IsUnit.of_mul_eq_one _ (T_top w)

theorem act_in {n : ℕ} {g : AbsGaloisRat} (h : GalK D g) (hg : g ∈ DworkFamily.St.Gal B.E) (w : PlaceOutsideLevel D n) (i : ℕ) (hN : i ≤ D.N) :
    heckeGaloisAction n h (T D c n w i) = T D c n ⟨_, not_in_badPlaces_mvF h w⟩ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [T_zero, T_zero, map_one]
  · exact (heckeGaloisAction_heckeOperator h w hi hN).1 hg

theorem act_out {n : ℕ} {g : AbsGaloisRat} (h : GalK D g) (hg : g ∉ DworkFamily.St.Gal B.E) (w : PlaceOutsideLevel D n) (i : ℕ) (hN : i ≤ D.N) :
    heckeGaloisAction n h (T D c n w i) * T D c n ⟨_, not_in_badPlaces_mvF h w⟩ D.N = T D c n ⟨_, not_in_badPlaces_mvF h w⟩ (D.N - i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [T_zero, map_one, one_mul, Nat.sub_zero]
  · exact (heckeGaloisAction_heckeOperator h w hi hN).2 hg

theorem comp_T {n : ℕ} {g g' : AbsGaloisRat} (h : GalK D g) (h' : GalK D g') (w : PlaceOutsideLevel D n) (i : ℕ) (hN : i ≤ D.N) :
    heckeGaloisAction n h (heckeGaloisAction n h' (T D c n w i)) = heckeGaloisAction n (galK_mul h h') (T D c n w i) := by
  have hv : (⟨_, not_in_badPlaces_mvF (galK_mul h h') w⟩ : PlaceOutsideLevel D n) = ⟨_, not_in_badPlaces_mvF h ⟨_, not_in_badPlaces_mvF h' w⟩⟩ :=
    Subtype.ext (mvF_mvF h h' w.1).symm
  by_cases hg : g ∈ DworkFamily.St.Gal B.E <;> by_cases hg' : g' ∈ DworkFamily.St.Gal B.E
  · rw [act_in _ (mul_mem_gal_iff.2 (iff_of_true hg hg')) w i hN, act_in h' hg' w i hN, act_in h hg _ i hN, hv]
  · have hm : g * g' ∉ DworkFamily.St.Gal B.E := fun e => hg' ((mul_mem_gal_iff.1 e).1 hg)
    have e1 := congrArg (heckeGaloisAction n h) (act_out (c := c) h' hg' w i hN)
    rw [map_mul, act_in h hg _ D.N le_rfl, act_in h hg _ (D.N - i) (Nat.sub_le _ _)] at e1
    have e2 := act_out (c := c) (galK_mul h h') hm w i hN
    rw [hv] at e2
    exact (T_unit _).mul_right_cancel (e1.trans e2.symm)
  · have hm : g * g' ∉ DworkFamily.St.Gal B.E := fun e => hg ((mul_mem_gal_iff.1 e).2 hg')
    have e2 := act_out (c := c) (galK_mul h h') hm w i hN
    rw [hv] at e2
    rw [act_in h' hg' w i hN]
    exact (T_unit _).mul_right_cancel ((act_out h hg _ i hN).trans e2.symm)
  · rw [act_in _ (mul_mem_gal_iff.2 (iff_of_false hg hg')) w i hN, hv]
    have e1 := congrArg (heckeGaloisAction n h) (act_out (c := c) h' hg' w i hN)
    rw [map_mul] at e1
    have eN := act_out (c := c) h hg ⟨_, not_in_badPlaces_mvF h' w⟩ D.N le_rfl
    rw [Nat.sub_self, T_zero] at eN
    have ei := act_out (c := c) h hg ⟨_, not_in_badPlaces_mvF h' w⟩ (D.N - i) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hN, ← e1, mul_assoc, eN, mul_one] at ei
    exact ei

theorem heckeGaloisAction_comp (n : ℕ) {g g' : AbsGaloisRat} (h : GalK D g) (h' : GalK D g') (x : AbstractLevelHeckeAlgebra D c n) :
    heckeGaloisAction n h (heckeGaloisAction n h' x) = heckeGaloisAction n (galK_mul h h') x := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective (I := heckeRelationIdeal D c n) x
  have e : ((heckeGaloisAction n h).comp (heckeGaloisAction n h')).comp (Ideal.Quotient.mk (heckeRelationIdeal D c n)) =
      (heckeGaloisAction n (galK_mul h h')).comp (Ideal.Quotient.mk (heckeRelationIdeal D c n)) := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun z => ?_)
    · show heckeGaloisAction n h (heckeGaloisAction n h' (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)) =
        heckeGaloisAction n (galK_mul h h') (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)
      rw [heckeGaloisAction_algebraMap, heckeGaloisAction_algebraMap, heckeGaloisAction_algebraMap]
    · show heckeGaloisAction n h (heckeGaloisAction n h' (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X z))) =
        heckeGaloisAction n (galK_mul h h') (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X z))
      rcases z with ⟨w, i⟩ | w
      · have hi : 0 < i.val + 1 ∧ i.val + 1 ≤ D.N := ⟨Nat.succ_pos _, i.isLt⟩
        have eT : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, i))) = T D c n w (i.val + 1) := by
          unfold T
          rw [dif_pos hi]
          rfl
        rw [eT]
        exact comp_T h h' w _ hi.2
      · have eN := comp_T (c := c) h h' w D.N le_rfl
        refine ((T_unit w).map (heckeGaloisAction n (galK_mul h h'))).mul_left_cancel ?_
        rw [← map_mul, T_top, map_one, ← eN, ← map_mul, ← map_mul, T_top, map_one, map_one]
  exact RingHom.congr_fun e P

theorem actP_congr {g g₀ : AbsGaloisRat} (h : GalK D g) (h₀ : GalK D g₀) (hK : ∀ x ∈ D.K, g x = g₀ x)
    (hE : ∀ x ∈ B.E, g x = g₀ x) (n : ℕ) : galoisActionFreeHeckeAlgebra (c := c) (D := D) n g = galoisActionFreeHeckeAlgebra n g₀ := by
  have e : ∀ w, mvF (D := D) g w = mvF g₀ w := mvF_congr h h₀ hK
  simp only [galoisActionFreeHeckeAlgebra, e, mem_gal_congr hE]

theorem reps (L : Fld) [NumberField L] : ∃ G0 : Finset AbsGaloisRat, (∀ g ∈ G0, GalK D g) ∧
    ∀ g, GalK D g → ∃ g0 ∈ G0, ∀ x ∈ L, g x = g0 x := by
  let r : {g : AbsGaloisRat // GalK D g} → (L →ₐ[ℚ] Qb) := fun g => (g.1 : Qb →ₐ[ℚ] Qb).comp L.val
  have : Finite (Set.range r) := inferInstance
  choose s hs using fun y : Set.range r => y.2
  refine ⟨(Set.finite_range fun y => (s y).1).toFinset, fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨y, rfl⟩ := (Set.Finite.mem_toFinset _).1 hg
    exact (s y).2
  · refine ⟨(s ⟨_, ⟨g, hg⟩, rfl⟩).1, (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, fun x hx => ?_⟩
    exact (DFunLike.congr_fun (hs ⟨_, ⟨g, hg⟩, rfl⟩) ⟨x, hx⟩).symm

end ArtinGaloisProofs.HeckeGaloisActionFinite

open ArtinGalois.Fam ArtinGaloisProofs.f7_71 ArtinGaloisProofs.HeckeGaloisActionFinite in
theorem ArtinGalois.Fam.galoisActsOnHeckeAlgebra_holds : ArtinGalois.Fam.GaloisActsOnHeckeAlgebra := by
  unfold ArtinGalois.Fam.GaloisActsOnHeckeAlgebra
  intro B D c
  refine ⟨fun g g' h h' t t'' => ?_, fun g t h => ⟨_, actRel_heckeGaloisAction h t⟩, ?_⟩
  · rw [act_iff (galK_mul h h')]
    constructor
    · intro e
      refine ⟨_, actRel_heckeGaloisAction h' t, (act_iff h _ _).2 fun n => ?_⟩
      rw [e n]
      exact (heckeGaloisAction_comp n h h' (t.at n)).symm
    · rintro ⟨t', h1, h2⟩ n
      rw [(act_iff h _ _).1 h2 n, (act_iff h' _ _).1 h1 n]
      exact heckeGaloisAction_comp n h h' (t.at n)
  · have := D.nK
    obtain ⟨G0, h0, hg⟩ := reps (D := D) D.K
    refine ⟨G0, h0, fun g h => ?_⟩
    obtain ⟨g0, hm, he⟩ := hg g h
    refine ⟨g0, hm, fun t t' => ?_⟩
    unfold ActRel
    simp only [actP_congr h (h0 g0 hm) he (fun x hx => he x (D.hEK hx))]
