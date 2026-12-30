import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ColengthAdditivity
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ColengthOfJoin
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.DyadicBlockProjections

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP ValLat
open PeriodBoundJetGap (Fld)
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
namespace Gw
open Classical PeriodBoundGradedLattices.Gr PeriodBoundJetGap.Gq
variable {L : Type} [Field L] [NumberField L] {A : Arith} {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {v : Plc L} (D : ResidueQuotientAtPlace v) {S S' : A.M.Sub (ι × B L)}
theorem reductionAtPrime_rename (g) : reductionAtPrime D (rn (W := A.toLeveledPartitionPartyModel) g S) = rn g (reductionAtPrime D S) :=
  (congrArg (Sub.map _) (A.red_act _ g _ S)).trans (Hom.app_map _ _ _).symm
theorem reductionAtPrime_productSub (S : ν → A.M.Sub (ι × B L)) : reductionAtPrime D (piS (W := A.toLeveledPartitionPartyModel) S) ≤ piS fun q => reductionAtPrime D (S q) := map_le_productSub fun q => by
  refine ((congrArg (Sub.map · _) (blockMatrix_submatrix D.q q)).trans (Sub.map_map _ _ _).symm).trans_le (Sub.map_mono _ (red_le _ ?_))
  rw [show intCastMatrix₂ ℚ _ = _ from selectionMatrix_map₄ (Int.castRingHom ℚ) _]
  rintro _ ⟨x, hx, rfl⟩
  rw [act_sel_apply_eq_comp]
  exact mem_piS.1 hx q
theorem reduction_directSum₂ (z : ι → A.M.Sub Unit) : reductionAtPrime D (HarderNarasimhan.directSumSub fun p : ι × B L => z p.1) ≤ HarderNarasimhan.directSumSub fun p => A.red v.p (z p.1) := by
  rw [reductionAtPrime, Arith.red_tensorDirectSum]
  exact directSum_map_le fun a' a h => (congrArg (fun i => A.red v.p (z i)) (by_contra fun n => h (if_neg n))).ge
theorem reductionAtPrime_map_le (θ : Matrix κ ι (𝓞 L)) : (reductionAtPrime D S).map (D.rp.m (θ.map v.ρ)) ≤ reductionAtPrime D (S.map ((FieldMatrixRepresentation.nf L).m (up θ))) :=
  (mm (Q_int D θ) _).ge.trans (Sub.map_mono _ (red_le _ (by rw [cast_integralMatrix_eq_rationalMatrix, FieldMatrixRepresentation.nf_m])))
theorem reductionAtPrime_map_projection_le (E : ι → Prop) : (reductionAtPrime D S).map (pj _ fun x => E x.1) ≤ reductionAtPrime D (S.map (pj ℚ fun x => E x.1)) :=
  (mm (blockMatrix_mul_projection D.q E) _).ge.trans (Sub.map_mono _ (cast_integer_projection (K := Kbar v.p) _ ▸ red_le _ (by rw [cast_integer_projection])))
theorem reductionAtPrime_bot : reductionAtPrime D (⊥ : A.M.Sub (ι × B L)) = ⊥ := by rw [reductionAtPrime, Arith.red_bot, Sub.map_bot]
theorem stable_iff_for_grading : (FieldMatrixRepresentation.nf L).Stb (W := A.toLeveledPartitionPartyModel) S ↔ Stable S := forall_congr' fun α => by rw [FieldMatrixRepresentation.nf_m]
variable (dg : Degree A)
include dg
theorem length_reductionAtPrime_eq_of_length_eq {S' : A.M.Sub (κ × B L)} (s : Stable S) (w : A.Word S) (s' : Stable S') (w' : A.Word S') (e : lg S = lg S') :
    lg (reductionAtPrime D S) = lg (reductionAtPrime D S') := mul_right_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero) (by rw [length_reductionAtPrime_mul_card D dg s w, length_reductionAtPrime_mul_card D dg s' w', e])
include D in
theorem rank_le (θ : Matrix κ ι (𝓞 L)) : (θ.map v.ρ).rank ≤ (up θ).rank := by
  have t : Stable (⊤ : A.M.Sub (ι × B L)) := fun _ => le_top
  have w : A.Word (⊤ : A.M.Sub (ι × B L)) := Word.top _
  have a := D.rp.subobject_length_le_map_add_corank (θ.map v.ρ) (reductionAtPrime D (⊤ : A.M.Sub _))
  have b := subobject_length_mono (reductionAtPrime_map_le D (S := (⊤ : A.M.Sub _)) θ)
  have c := length_reductionAtPrime_mul_card D dg (stable_iff_for_grading.1 ((stable_iff_for_grading.2 t).map (up θ))) (Arith.word_map _ w)
  have d := (FieldMatrixRepresentation.nf L).length_map_le_rank_mul (W := A.toLeveledPartitionPartyModel) (up θ) ⊤
  have e := length_reductionAtPrime_mul_card D dg t w
  rw [length_top_eq, A.mass, mul_one, card_prod, Nat.cast_mul, ← mul_assoc, mul_left_inj' (Nat.cast_ne_zero.2 card_ne_zero)] at e
  have f : (0 : ℝ) < card D.rp.B := Nat.cast_pos.2 card_pos
  have g : (0 : ℝ) < card (B L) := Nat.cast_pos.2 card_pos
  have h := le_of_mul_le_mul_right (c.trans_le ((mul_le_mul_of_nonneg_left d f.le).trans_eq (mul_assoc _ _ _).symm)) g
  exact Nat.cast_le.1 (le_of_mul_le_mul_left (by linarith : (card D.rp.B : ℝ) * _ ≤ card D.rp.B * _) f)
omit dg in
theorem wt_eq : v.wt * (card (ι × D.rp.B) : ℝ)⁻¹ = (card (ι × B L) : ℝ)⁻¹ * Real.log v.p.1 := by
  have f : (card D.rp.B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  rw [Plc.wt, D.card, Module.finrank_eq_card_basis (integralBasis L), card_prod, card_prod]
  push_cast
  rw [Real.log_pow, mul_inv, mul_inv, div_eq_mul_inv]
  linear_combination (Real.log v.p.1 * (card (B L) : ℝ)⁻¹ * (card ι : ℝ)⁻¹) * mul_inv_cancel₀ f
def csS (S S' : A.M.Sub (ι × B L)) : ℝ := lg (reductionAtPrime D (S ⊔ S')) - lg (reductionAtPrime D S ⊔ reductionAtPrime D S')
theorem sum_sup {C} (T : TauLaws dg) (H : HtLaws dg C) (Ps : Finset Nat.Primes) {S S' : A.M.Sub κ} {Q : Form κ} (w : A.Word S)
    (w' : A.Word S') (hQ : Q.PosDef) : ∑ P ∈ Ps, Real.log P.1 * (lg (A.red P (S ⊔ S')) - lg (A.red P S ⊔ A.red P S')) +
      HeightForForm dg (S ⊔ S') Q + HeightForForm dg (S ⊓ S') Q ≤ HeightForForm dg S Q + HeightForForm dg S' Q + 40 * C * mu (card κ) := by
  have o := Arith.word_osum_of_word w w'
  refine le_trans (add_le_add (add_le_add ?_ le_rfl) le_rfl) (tau_dif T H w w' hQ)
  refine (Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)).trans
    ((Arith.summable_tau (dg.summable _ _ o)).sum_le_tsum _ fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (tauAt_nonneg _ _ _))
  have r := red_lo dg P (fromCols (1 : Matrix κ κ ℤ) (-1 : Matrix κ κ ℤ)) o
  rw [Arith.img, cast_dif, map_dif, A.red_oplus] at r
  rw [A.reduction_length]
  exact sub_le_iff_le_add'.2 (r.trans (add_le_add (subobject_length_mono (map_dif' _ _)) le_rfl))
theorem sum_cs {C} (T : TauLaws dg) (H : HtLaws dg C) (D : ∀ v : Plc L, ResidueQuotientAtPlace v) (Q : Finset (Plc L)) (s : Stable S) (w : A.Word S)
    (s' : Stable S') (w' : A.Word S') : ∑ v ∈ Q, Real.log v.p.1 * csS (D v) S S' + HeightForForm dg (S ⊔ S') (EmbeddingNormSqForm L ι) + HeightForForm dg (S ⊓ S') (EmbeddingNormSqForm L ι) ≤
      HeightForForm dg S (EmbeddingNormSqForm L ι) + HeightForForm dg S' (EmbeddingNormSqForm L ι) + 40 * C * mu (card (ι × B L)) := by
  refine le_trans (add_le_add (add_le_add ?_ le_rfl) le_rfl) (sum_sup dg T H (Q.image (·.p)) w w' (chartLaws_holds.pos _))
  have k := sum_def D (Q.image (·.p)) Q (fun _ => Finset.mem_image_of_mem _) (fun P => A.red P (S ⊔ S')) (fun P => A.red P S ⊔ A.red P S')
    fun P => ⟨integrallyStable_reduction P fun α => (Sub.map_sup _ _ _).trans_le (sup_le_sup (s α) (s' α)), (integrallyStable_reduction P s).sup (integrallyStable_reduction P s'),
      (A.red P).monotone.le_map_sup _ _⟩
  simp only [Sub.map_sup] at k
  exact k
variable (d : ι → ℕ)
omit dg
def xc (P : Nat.Primes) (k : ℕ) (S : A.M.Sub (ι × B L)) : (A.res P).M.Sub (ι × B L) :=
  A.red P (kerQ (prj (ev d _ k)) S) ⊔ (A.red P S).map (pj _ fun x => d x.1 / 2 ^ k % 2 = 0)
theorem rationalProjection_eq_projection (E : κ → Prop) : prj E = pj ℚ E := cast_integer_projection E
theorem reduction_map_projection_le (P) (E : κ → Prop) (S : A.M.Sub κ) : (A.red P S).map (pj _ E) ≤ A.red P (S.map (prj E)) :=
  cast_integer_projection (K := Kbar P) E ▸ red_le P le_rfl
theorem reduction_ker_le_vanishingSub (P) (E : κ → Prop) (S : A.M.Sub κ) : A.red P (kerQ (prj E) S) ≤ zr (A.res P) E := Sub.map_le_iff.1
  ((reduction_map_projection_le P E _).trans (((A.red P).monotone (Sub.map_le_iff.2 inf_le_right)).trans (Arith.red_bot P).le))
theorem cut_of_reduction_le_reduction_of_cut (P k) : xc d P k S ≤ A.red P (cut (ev d _ k) S) :=
  (sup_le_sup_left (reduction_map_projection_le P _ S) _).trans ((A.red P).monotone.le_map_sup _ _)
def dc : ℕ → A.M.Sub (ι × B L) → ℝ
  | 0, _ => 0
  | k + 1, S => lg (reductionAtPrime D (cut (ev d _ k) S)) - lg (M := (A.res v.p).M) ((xc d v.p k S).map (D.Q ι)) + dc k (cut (ev d _ k) S)
theorem levelDefect_nonneg : ∀ k (S : A.M.Sub (ι × B L)), 0 ≤ dc D d k S
  | 0, _ => le_rfl
  | k + 1, _ => add_nonneg (sub_nonneg.2 (subobject_length_mono (Sub.map_mono _ (cut_of_reduction_le_reduction_of_cut d _ k)))) (levelDefect_nonneg k _)
theorem stable_ker (s : Stable S) (k) : Stable (kerQ (prj (ev d _ k)) S) := fun α => le_inf ((Sub.map_mono _ inf_le_left).trans (s α)) (by
  have e : ratM (diagonal fun _ : ι => α) = bk (fun b' b => (integralBasis L).repr (α * integralBasis L b) b') ι := by
    ext x y; by_cases e : x.1 = y.1 <;> simp [ratM, bk, e, -integralBasis_apply]
  rw [e, rationalProjection_eq_projection]
  exact Sub.map_le_iff.1 ((mm (blockMatrix_mul_projection _ fun a => d a / 2 ^ k % 2 = 0) _).ge.trans
    ((Sub.map_mono _ (Sub.map_le_iff.2 inf_le_right)).trans (Sub.map_bot _).le)))
include dg
theorem red_cut (P) (E : κ → Prop) {S : A.M.Sub κ} (w : A.Word S) : lg (A.red P (cut E S)) -
    lg (A.red P (kerQ (prj E) S) ⊔ (A.red P S).map (pj _ E) : (A.res P).M.Sub κ) ≤ A.tauAt P (pz E) S := by
  have r := (red_lo dg P (pz E) w).trans (add_le_add
    (congrArg (fun t => lg (M := (A.res P).M) ((A.red P S).map t)) (cast_integer_projection (K := Kbar P) E)).le le_rfl)
  have b : lg S = lg (Arith.img (pz E) S) + lg (kerQ (prj E) S) := length_eq_map_add_ker _ S
  refine sub_le_iff_le_add'.2 (le_trans ?_ (add_le_add (length_sup_map_projection (reduction_ker_le_vanishingSub P E S)).ge le_rfl))
  rw [A.reduction_length, A.reduction_length, length_cut₂, b, add_comm, add_assoc]
  exact add_le_add le_rfl r
theorem cut_st (s : Stable S) (k) : Stable (cut (ev d _ k) S) :=
  let ⟨_, ⟨_, _, Fl⟩, _⟩ := HeightLimitLattices.head.2.2.2 A dg; stable_cut (Fl L) k S s
theorem sum_colength_defect_le (D : ∀ v : Plc L, ResidueQuotientAtPlace v) (Q : Finset (Plc L)) : ∀ k (S : A.M.Sub (ι × B L)), Stable S → A.Word S →
    ∑ v ∈ Q, Real.log v.p.1 * dc (D v) d k S ≤ ∑ P ∈ Q.image (·.p), Real.log P.1 * tc P (ev d _) k S
  | 0, _, _, _ => by simp [dc, tc]
  | k + 1, S, s, w => by
    simp only [dc, tc, mul_add, Finset.sum_add_distrib]
    refine add_le_add ((sum_def D _ Q (fun _ => Finset.mem_image_of_mem _) (fun P => A.red P (cut (ev d _ k) S)) (fun P => xc d P k S)
      fun P => ⟨integrallyStable_reduction P (cut_st dg d s k), (integrallyStable_reduction P (stable_ker d s k)).sup ((integrallyStable_reduction P s).pj fun a => d a / 2 ^ k % 2 = 0),
        cut_of_reduction_le_reduction_of_cut d P k⟩).trans (Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)))
      (sum_colength_defect_le D Q k _ (cut_st dg d s k) (cut_word w))
    exact red_cut dg P _ w
variable {ρ : ι → GG Name} (f : ∀ a a', d a = d a' → ρ a = ρ a')
include f
theorem grading_reduction_of_stable_of_word : ∀ k (S : A.M.Sub (ι × B L)), Stable S → A.Word S → IsDyadicBlockInvariant (W := A.toLeveledPartitionPartyModel) (fun x => d x.1) k S →
    d1 (grS (fun x => d x.1) (fun x => ρ x.1) (reductionAtPrime D S)) (grS (fun x => d x.1) (fun x => ρ x.1) (reductionAtPrime D (cuts (ev d _) k S))) ≤ 2 * dc D d k S
  | 0, _, _, _, _ => (d1_self _).le.trans (by simp [dc])
  | k + 1, S, s, w, i => by
    have lgG : ∀ Y : (A.res v.p).M.Sub (ι × D.rp.B), lg (grS (fun x => d x.1) (fun x => ρ x.1) Y) = lg Y := fun Y => length_gradedSubobject fun _ _ => f _ _
    have ih := grading_reduction_of_stable_of_word k _ (cut_st dg d s k) (cut_word w) (by rw [PeriodBoundGradedLattices.Gr.cut, rationalProjection_eq_projection]; exact i.ct)
    have i' : IsDyadicBlockInvariant (fun x => d x.1) (k + 1) (reductionAtPrime D S) := fun c => (reductionAtPrime_map_projection_le D fun a => d a / 2 ^ (k + 1) = c).trans (reductionAtPrime_mono D (i c))
    have l : lg (ct (fun x => d x.1 / 2 ^ k % 2 = 0) (reductionAtPrime D S)) = lg (reductionAtPrime D S) :=
      (length_sup_map_projection inf_le_right).trans ((add_comm _ _).trans (length_eq_map_add_ker _ _).symm)
    have e : grS (fun x => d x.1) (fun x => ρ x.1) (reductionAtPrime D S) = grS (fun x => d x.1) (fun x => ρ x.1) (ct _ (reductionAtPrime D S)) :=
      eq_of_le_of_val_le (iSup_mono fun _ => Hom.mono _ (i'.pc _)) ((lgG _).trans (l.trans (lgG _).symm)).le
    have z : (xc d v.p k S).map (D.Q ι) ≤ ct (fun x => d x.1 / 2 ^ k % 2 = 0) (reductionAtPrime D S) := (Sub.map_sup _ _ _).trans_le (sup_le_sup
      (le_inf (reductionAtPrime_mono D inf_le_left) (Sub.map_le_iff.1 ((reductionAtPrime_map_projection_le D fun a => d a / 2 ^ k % 2 = 0).trans
        ((reductionAtPrime_mono D (Sub.map_le_iff.2 (inf_le_right.trans_eq (by rw [rationalProjection_eq_projection]; rfl)))).trans (reductionAtPrime_bot D).le))))
      (mm (blockMatrix_mul_projection D.q fun a => d a / 2 ^ k % 2 = 0) _).le)
    have t := (d1_map_le (fun _ _ => graded_mono₂) lgG _ _).trans
      (latticeDist_le_val_add_val_sub (L := (A.res v.p).M.Sub _) (b := reductionAtPrime D (cut (ev d _ k) S)) z (Sub.map_mono _ (cut_of_reduction_le_reduction_of_cut d _ k)))
    have q := length_reductionAtPrime_eq_of_length_eq D dg (cut_st dg d s k) (cut_word w) s w length_cut₂
    simp only [val_eq_length] at t
    rw [e, dc]
    exact (d1_triangle _ _ _).trans ((add_le_add t ih).trans (by linarith))
omit dg f in
theorem graded_class_eq : grS (fun x => d x.1) (fun x => ρ x.1) (reductionAtPrime D (grS (W := A.toLeveledPartitionPartyModel) (fun x => d x.1) 1 S)) ≤
    reductionAtPrime D (grS (W := A.toLeveledPartitionPartyModel) (fun x => d x.1) (fun x => ρ x.1) S) := iSup_le fun a =>
  (Hom.mono _ ((Sub.map_mono _ inf_le_left).trans ((reductionAtPrime_map_projection_le D fun i => d i = d a.1).trans (reductionAtPrime_mono D (graded_map_projection_le _))))).trans
    ((reductionAtPrime_rename D _).ge.trans (reductionAtPrime_mono D (le_grS (W := A.toLeveledPartitionPartyModel) (d := fun x => d x.1) (ρ := fun x => ρ x.1) (a.1, Classical.arbitrary _))))

end Gw
end PeriodBoundConeSystems
