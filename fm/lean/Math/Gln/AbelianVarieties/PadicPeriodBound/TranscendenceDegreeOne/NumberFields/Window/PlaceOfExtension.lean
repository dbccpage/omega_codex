import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.NumberFields.Window.AtOneLevel

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PP ValLat PeriodBoundConeSystems.Gw JetModuleSystems.Ww
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
open MumfordTateTateForms.LU (Fr Red)
open scoped ENNReal
open PeriodBoundGradedLattices.Gr PeriodBoundJetGap.Gq
namespace LowDistanceReduction
variable {A : Arith} {K O ι κ : Type} [Field K] [NumberField K] [CommRing O] [Fintype ι] [Fintype κ] {P : Nat.Primes} {d : ℕ}
  {M : FiniteLengthSystem.{0} O} {α : FiniteLengthSystem.Act (GG Name) M} (Z : WindowAtLevel A P d α) (mo : StableSubobjectModule A.toLeveledPartitionPartyModel (FieldMatrixRepresentation.nf K)) (ρ : 𝓞 K →+* O)
abbrev dif (ι : Type) : Matrix ι (ι ⊕ ι) ℤ := fromCols 1 (-1)
def rK (ι : Type) [Fintype ι] : mo.M.Sub ι →o M.Sub ι :=
  ⟨fun x => (Z.z _ (mo.ε ι x)).map (eL ρ ι), fun _ _ l => Sub.map_mono _ ((Z.z _).monotone (OrderHomClass.mono (mo.ε ι) l))⟩
variable {mo}
theorem rK_eq (x) : rK Z mo ρ ι x = (Z.z _ (mo.ε ι x)).map (eL ρ ι) := rfl
theorem placeReduction_map_eq (θ : Matrix κ ι (𝓞 K)) (x) : (rK Z mo ρ ι x).map (θ.map ρ) = ((Z.z _ (mo.ε ι x)).map (intCastMatrix₂ O (zM θ))).map (eL ρ κ) := by
  rw [rK_eq, Sub.map_map, Sub.map_map, evalMatrix_mul_castMatrix]
theorem placeReduction_map_le (θ : Matrix κ ι (𝓞 K)) (x) : (rK Z mo ρ ι x).map (θ.map ρ) ≤ rK Z mo ρ κ (x.map (up θ)) := by
  rw [placeReduction_map_eq, rK_eq, ε_up]; exact Sub.map_mono _ (Z.z_map _ _)
theorem placeReduction_action (g x) : rK Z mo ρ ι ((mo.a.hom g).app ι x) = (α.hom g).app ι (rK Z mo ρ ι x) := by
  rw [rK_eq, rK_eq, mo.ε_act, Z.z_act, Hom.app_map]
theorem placeReduction_map_proj_le (E : ι → Prop) (x) : (rK Z mo ρ ι x).map (pjR O E) ≤ rK Z mo ρ ι (x.map (pjR K E)) := by
  have := placeReduction_map_le Z ρ (pjR _ E) x
  rwa [PeriodBoundConeSystems.up, coordinateProjection_map, coordinateProjection_map] at this
theorem placeReduction_index : Idx mo ρ (rK Z mo ρ) := ⟨Z.fin, placeReduction_map_le Z ρ, fun a u x o h => by
  rw [rK_eq, Sub.map_map]
  refine Z.ker u _ _ o fun y e => ((h y).2 fun k => Eq.trans (Finset.sum_congr rfl fun z _ => ?_) (congrFun e k)).imp fun _ => Eq.symm
  simp [mul_apply, eL, mul_comm]⟩
variable {ρ} (f : Fr (P.1 ^ d) ρ)
include f
theorem length_placeReduction (x) : lg (rK Z mo ρ ι x) = lg x :=
  mul_left_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero) ((Z.plc ρ _ f (stable_embedding mo x)).trans (mo.length_eq_card_mul_length _ x))
theorem placeReduction_bot : rK Z mo ρ ι ⊥ = ⊥ := RkLat.eq_bot_of_val (show lg _ ≤ 0 by rw [length_placeReduction Z f, length_bot₂])
theorem placeReduction_top : rK Z mo ρ ι ⊤ = ⊤ := RkLat.eq_top_of_val (show lg ⊤ ≤ lg _ by rw [length_placeReduction Z f, length_top_eq, length_top_eq, Z.mass, mo.mass])
theorem placeReduction_pow (U) : rK Z mo ρ ι (Sub.pow ι U) = (rK Z mo ρ _ U).pow ι := eq_of_le_of_val_le (fun x hx => Sub.mem_pow.2 fun i => by
  have := placeReduction_map_le Z ρ (sel _ fun _ : Unit => i) (Sub.pow ι U)
  rw [PeriodBoundConeSystems.up, selectionMatrix_map₄, selectionMatrix_map₄] at this
  exact (this.trans ((rK Z mo ρ _).monotone ((Sub.map_pow_le _ _).trans (Sub.pow_unit _).le))) (Sub.mem_map_selection_iff.2 ⟨x, hx, rfl⟩))
  (show lg _ ≤ lg _ by rw [length_placeReduction Z f, length_pow₃, length_pow₃, length_placeReduction Z f])
theorem placeReduction_up (U) : rK Z mo ρ _ (mo.up U) = Z.z _ U := eq_of_le_of_val_le (by
  rw [rK_eq, mo.ε_up, z_pow]; exact (Sub.map_pow_le _ _).trans (Sub.pow_unit _).le) (show lg _ ≤ lg _ by
  have := mo.length_eq_card_mul_length _ (mo.up U)
  rw [mo.ε_up, length_pow₃, card_prod, card_unit, one_mul, mul_right_inj' (Nat.cast_ne_zero.2 card_ne_zero)] at this
  rw [length_placeReduction Z f, Z.length_z, this])
theorem length_map_sub_placeReduction_le_tauAt (θ : Matrix κ ι (𝓞 K)) {x} (o : A.Word (mo.ε ι x)) :
    d * (lg (x.map (up θ) : mo.M.Sub κ) - lg ((rK Z mo ρ ι x).map (θ.map ρ) : M.Sub κ)) ≤ A.tauAt P (zM θ) (mo.ε ι x) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (Z.d_map _ _ o)
  rw [← length_placeReduction Z f, placeReduction_map_eq, rK_eq, ε_up, ← Z.length_z _ (Arith.img _ _)]
  exact length_map_sub_le₂ (Z.z_map _ _) _
theorem length_sup_sub_placeReduction_le_tauAt {x y} (o : A.Word (mo.ε ι x)) (o' : A.Word (mo.ε ι y)) : d * (lg (x ⊔ y) - lg (rK Z mo ρ ι x ⊔ rK Z mo ρ ι y)) ≤
    A.tauAt P (dif _) (Arith.subDirectSum (mo.ε ι x) (mo.ε ι y)) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (z_sup Z.toW0 o o')
  rw [← length_placeReduction Z f, rK_eq, rK_eq, rK_eq, ← Sub.map_sup, SupHomClass.map_sup, ← Z.length_z _ (_ ⊔ _)]
  exact length_map_sub_le₂ ((Z.z _).monotone.le_map_sup _ _) _
theorem length_graded_sub_placeReduction_le {e : ι → ℕ} {s : ι → GG Name} (h : ∀ a a', e a = e a' → s a = s a') : ∀ k (x : mo.M.Sub ι), GradedSubobjectCondition e k x → A.Word (mo.ε ι x) →
    d * d1 (gradedTranslateSubmodule α e s (rK Z mo ρ ι x)) (rK Z mo ρ ι (gradedTranslateSubmodule mo.a e s x)) ≤ 2 * tc P (PeriodBoundGradedLattices.Gr.ev e _) k (mo.ε ι x)
  | 0, x, i, _ => by
    rw [eq_of_le_of_val_le (a := gradedTranslateSubmodule α e s (rK Z mo ρ ι x)) (b := rK Z mo ρ ι (gradedTranslateSubmodule mo.a e s x)) (iSup_le fun a => (Hom.mono _
      ((Sub.map_mono _ inf_le_left).trans ((placeReduction_map_proj_le Z ρ _ x).trans ((rK Z mo ρ ι).monotone (le_gradedPiece (by simpa using i (e a)) (by
        rintro _ ⟨y, -, rfl⟩; exact mem_vanishingOnSubmodule.2 fun c n => (act_pjR _ _ _).trans (if_neg n))))))).trans
      ((placeReduction_action Z ρ _ _).ge.trans ((rK Z mo ρ ι).monotone (le_grR a)))) (show lg _ ≤ lg _ by rw [length_placeReduction Z f, length_graded_over_ring h, length_graded_over_ring h, length_placeReduction Z f]), d1_self]
    simp [tc]
  | k + 1, x, i, o => by
    have ih := length_graded_sub_placeReduction_le h k _ i.ct (by rw [underlying_cut]; exact cut_word o)
    have i' : GradedSubobjectCondition e (k + 1) (rK Z mo ρ ι x) := fun c => (placeReduction_map_proj_le Z ρ _ x).trans ((rK Z mo ρ ι).monotone (i c))
    let E := fun a => e a / 2 ^ k % 2 = 0
    have z : rK Z mo ρ ι (x ⊓ vanishingOnSubmodule _ E) ≤ vanishingOnSubmodule _ E :=
      Sub.map_le_iff.1 ((placeReduction_map_proj_le Z ρ E _).trans (((rK Z mo ρ ι).monotone (Sub.map_le_iff.2 inf_le_right)).trans (placeReduction_bot Z f).le))
    have t := (d1_map_le (f := gradedTranslateSubmodule α e s) (fun _ _ => gradedTranslateSubmodule_mono) (fun _ => length_graded_over_ring h) _ _).trans (latticeDist_le_val_add_val_sub (L := M.Sub ι) (a := ctR E (rK Z mo ρ ι x))
      (b := rK Z mo ρ ι (ctR E x)) (sup_le_sup_right (le_inf ((rK Z mo ρ ι).monotone inf_le_left) z) _)
      ((sup_le_sup_left (placeReduction_map_proj_le Z ρ E x) _).trans ((rK Z mo ρ ι).monotone.le_map_sup _ _)))
    have q := length_map_sub_placeReduction_le_tauAt Z f (pjR _ E) o
    have l := congrArg ((d : ℝ) * ·) (length_eq_map_add_ker (pjR K E) x)
    simp only [val_eq_length] at t
    rw [length_sup_map_coordProjection z, length_cut_eq, length_placeReduction Z f, length_placeReduction Z f, length_placeReduction Z f, length_cut_eq, vanishingOnSubmodule] at t
    rw [PeriodBoundConeSystems.up, coordinateProjection_map, coordinateProjection_map, integerMatrix_coordinateProjection] at q
    rw [underlying_cut] at ih
    rw [i'.gr _ h, i.gr _ h, tc, mul_add]
    refine (mul_le_mul_of_nonneg_left ((d1_triangle _ _ _).trans (add_le_add t le_rfl)) (Nat.cast_nonneg _)).trans ((mul_add _ _ _).trans_le
      (add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left q two_pos.le)) ih))
    linarith
omit f
theorem one_tau (dg : Degree A) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Word S) {x : ℝ} (l : d * x ≤ A.tauAt P t S) : d * Real.log P.1 * x ≤ A.tau t S := by
  have := le_tau dg {P} t h
  rw [Finset.sum_singleton] at this
  rw [mul_comm (d : ℝ), mul_assoc]
  exact (mul_le_mul_of_nonneg_left l (Real.log_natCast_nonneg _)).trans this
include f in
theorem height_gradedTranslateSubmodule_le {dg : Degree A} {C} (T : TauLaws dg) (H : HtLaws dg C) {e : ι → ℕ} {s : ι → GG Name} {x} (h : ∀ a a', e a = e a' → s a = s a') (o : A.Word (mo.ε ι x)) :
    d * Real.log P.1 * d1 (gradedTranslateSubmodule α e s (rK Z mo ρ ι x)) (rK Z mo ρ ι (gradedTranslateSubmodule mo.a e s x)) + 2 * HeightForForm dg (mo.ε ι (gradedTranslateSubmodule mo.a e 1 x)) (EmbeddingNormSqForm K ι) ≤
      2 * HeightForForm dg (mo.ε ι x) (EmbeddingNormSqForm K ι) + 4 * (Nat.log 2 (card ι) + 1 : ℕ) * (C * mu (2 * card (ι × B K))) := by
  obtain ⟨e', lt, c, g⟩ := @cutGoal A _ _ e
  have t := height_cutTorsion_bound T H (Q := EmbeddingNormSqForm K ι) (chartLaws_holds.pos _) (E := PeriodBoundGradedLattices.Gr.ev e' _) numberFieldForm_coordProj_le {P} (Nat.log 2 (card ι) + 1) _ o
  have k := mul_le_mul_of_nonneg_left (length_graded_sub_placeReduction_le Z f (e := e') (s := s) (fun a a' l => h a a' (le_antisymm ((c _ _).1 l.le) ((c _ _).1 l.ge))) _ x
    (heightTerm_top_of_lt_two_pow fun a => (lt a).trans (Nat.lt_pow_succ_log_self one_lt_two _)) o) (Real.log_natCast_nonneg P.1)
  rw [grR_congr c, grR_congr c] at k
  rw [Finset.sum_singleton, ← g] at t
  rw [show mo.ε ι (gradedTranslateSubmodule mo.a e 1 x) = grS (W := A.toLeveledPartitionPartyModel) (fun p => e p.1) 1 (mo.ε ι x) from mo.ε_gr _ _ _]
  linarith
theorem card_mul_length_placeReduction_map_le {L ν : Type} [Field L] [NumberField L] [Algebra K L] [Fintype ν] (ψ : L →ₐ[K] Matrix ν ν K) {ρ' : 𝓞 L →+* O} (f : Fr (P.1 ^ d) ρ')
    (h : ∀ x, ρ' (algebraMap _ _ x) = ρ x) (g : ν → 𝓞 L) (c : O) (e : ∀ x a, ∑ a', ψ x a' a • (g a' : L) = x * g a) (n : card ν = Module.finrank K L)
    {U : mo.M.Sub (ι × ν)} (s : ∀ x, U.map ((1 : Matrix ι ι K) ⊗ₖ ψ x) ≤ U) :
    card ν * lg ((rK Z mo ρ _ U).map (fun i y => if i = y.1 then c * ρ' (g y.2) else 0 : Matrix ι (ι × ν) O) : M.Sub ι) ≤ lg U := by
  let T : Matrix (ι × B L) ((ι × ν) × B K) ℤ := fun p q =>
    if p.1 = q.1.1 then (RingOfIntegers.basis L).repr (algebraMap _ _ (RingOfIntegers.basis K q.2) * g q.1.2) p.2 else 0
  have t : ∀ p q, intCastMatrix₂ ℚ T p q = if p.1 = q.1.1 then (integralBasis L).repr (integralBasis K q.2 • (g q.1.2 : L)) p.2 else 0 := fun p q => by
    rw [intCastMatrix₂, Matrix.map_apply, apply_ite Int.cast, Int.cast_zero, ← eq_intCast (algebraMap ℤ ℚ), ← integralBasis_repr_apply, integralBasis_apply,
      Algebra.smul_def]; rfl
  have st : Stable (Arith.img T (mo.ε _ U)) := fun x => by
    refine (Sub.map_map _ _ _).trans_le ((congrArg (Sub.map · (mo.ε _ U)) ((?_ : ratM (diagonal fun _ : ι => x) * intCastMatrix₂ ℚ T =
      intCastMatrix₂ ℚ T * ratM ((1 : Matrix ι ι K) ⊗ₖ ψ x)).trans (congrArg _ (FieldMatrixRepresentation.nf_m _).symm))).trans_le
      ((Sub.map_map _ _ _).ge.trans (Sub.map_mono _ ((mo.ε_map _ _).ge.trans (OrderHomClass.mono (mo.ε _) (s x))))))
    ext ⟨i, y⟩ ⟨⟨i', a⟩, z⟩
    rw [mul_apply, mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_eq_single i (fun j _ n => by simp [ratM, n.symm]) (by simp), Finset.sum_eq_single i (fun j _ n => by
        simp only [t, if_neg n.symm, zero_mul, Finset.sum_const_zero]) (by simp)]
    by_cases q : i = i'
    · have k : ∀ (v : K) (w : L), ∑ z', (integralBasis L).repr (integralBasis K z' • w) y * (integralBasis K).repr v z' = (integralBasis L).repr (v • w) y :=
        fun v w => by
          conv_rhs => rw [← (integralBasis K).sum_repr v, Finset.sum_smul, map_sum, Finsupp.finset_sum_apply]
          exact Finset.sum_congr rfl fun _ _ => Eq.symm (by rw [smul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm])
      simp only [t, q, if_true, ratM, diagonal_apply_eq, kroneckerMap_apply, one_apply_eq, one_mul, k, ← Algebra.leftMulMatrix_eq_repr_mul (integralBasis L)]
      refine (congrFun (Algebra.leftMulMatrix_mulVec_repr (integralBasis L) x _) y).trans ?_
      rw [mul_smul_comm, ← e, Finset.smul_sum, map_sum, Finsupp.finset_sum_apply]
      simp only [smul_smul, mul_comm]
    · simp only [t, if_neg q]; simp [ratM, q]
  have a := (Z.plc ρ' _ f st).trans_le ((length_map_le₆ _ _).trans_eq (mo.length_eq_card_mul_length _ U))
  rw [show card (B L) = card (B K) * card ν by
    rw [n, ← Module.finrank_eq_card_basis (integralBasis L), ← Module.finrank_eq_card_basis (integralBasis K), Module.finrank_mul_finrank], Nat.cast_mul,
    mul_assoc] at a
  refine (mul_le_mul_of_nonneg_left (sub_length_mono ?_) (Nat.cast_nonneg _)).trans (le_of_mul_le_mul_left a (Nat.cast_pos.2 card_pos))
  refine (Sub.map_map _ (eL ρ (ι × ν)) (Z.z _ (mo.ε _ U))).trans_le ((congrArg (Sub.map · (Z.z _ (mo.ε _ U))) (?_ : _ = c • (eL ρ' ι * intCastMatrix₂ O T))).trans_le
    ((sub_map_smul_le _ _ _).trans ((Sub.map_map _ _ _).ge.trans (Sub.map_mono _ (Z.z_map _ _)))))
  ext i q
  change ∑ j : ι × ν, (if i = j.1 then c * ρ' (g j.2) else 0) * eL ρ (ι × ν) j q = _
  rw [Finset.sum_eq_single q.1 (fun j _ n => by simp [eL, n.symm]) (by simp), Matrix.smul_apply,
    show (eL ρ' ι * intCastMatrix₂ O T) i q = _ from basisMatrix_mulVec_intCast ρ' (T · q) i, eL, if_pos rfl, el]
  by_cases l : i = q.1.1
  · simp only [T, if_pos l, Module.Basis.sum_repr, map_mul, h, smul_eq_mul]; ring
  · simp [T, l]
end LowDistanceReduction

end TranscendenceDegreeOne.E
