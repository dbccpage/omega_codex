import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.FamilySystems

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open WF ValLat FiniteLengthSystem PP PP.Sub
namespace Gr

section
variable {F : Type} [Field F] {W : LeveledPartitionPartyModel F} {G : Type} [Fintype G]
theorem mem_subobjectDirectSum_iff {U : G → W.M.Sub Unit} {x} : x ∈ (HarderNarasimhan.directSumSub U : W.M.Sub G).1 ↔ ∀ g, (fun _ : Unit => x g) ∈ (U g).1 := by
  have e : (HarderNarasimhan.directSumSub U : W.M.Sub G) = Finset.univ.inf fun j => (U j).comap (sel F fun _ => j) :=
    (Finset.inf_univ_eq_iInf _).symm
  rw [e, coe_finsetInf, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  exact forall_congr' fun g => mem_comap_selection_iff
theorem directSum_eq_comap_pi (U : G → W.M.Sub Unit) :
    (HarderNarasimhan.directSumSub U : W.M.Sub G) = (Sub.pi U).comap (sel F (Prod.snd : Unit × G → G)) :=
  Sub.ext fun x => by rw [mem_subobjectDirectSum_iff, mem_comap_selection_iff, Sub.mem_pi]; rfl
theorem subobjectDirectSum_eq_pi_map (U : G → W.M.Sub Unit) :
    (HarderNarasimhan.directSumSub U : W.M.Sub G) = (Sub.pi U).map (sel F fun g : G => ((), g)) := by
  classical
  rw [directSum_eq_comap_pi]
  exact (map_eq_comap (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) _).symm
theorem length_subobjectDirectSum (U : G → W.M.Sub Unit) : lg (HarderNarasimhan.directSumSub U : W.M.Sub G) = ∑ g, lg (U g) := by
  classical
  rw [← length_pi₂, subobjectDirectSum_eq_pi_map]
  refine le_antisymm (length_map_le₆ _ _) ?_
  have := length_map_le₆ (sel F (Prod.snd : Unit × G → G)) ((Sub.pi U).map (sel F fun g : G => ((), g)) : W.M.Sub G)
  rw [Sub.map_map, sel_mul_sel_eq_sel_comp] at this
  have e : sel F ((fun g : G => ((), g)) ∘ (Prod.snd : Unit × G → G)) = 1 := sel_id_eq_one
  rwa [e, Sub.map_one] at this
theorem subobjectDirectSum_top : (HarderNarasimhan.directSumSub (fun _ => ⊤) : W.M.Sub G) = ⊤ := by
  rw [directSum_eq_comap_pi]; exact (congrArg _ pi_top).trans (Sub.comap_top _)
theorem subobjectDirectSum_mono {x y : G → W.M.Sub Unit} (h : ∀ s, x s ≤ y s) : (HarderNarasimhan.directSumSub x : W.M.Sub G) ≤ HarderNarasimhan.directSumSub y := by
  rw [directSum_eq_comap_pi, directSum_eq_comap_pi]; exact Sub.comap_mono _ (pi_mono h)
theorem subobjectDirectSum_inf (x y : G → W.M.Sub Unit) : (HarderNarasimhan.directSumSub fun s => x s ⊓ y s : W.M.Sub G) = HarderNarasimhan.directSumSub x ⊓ HarderNarasimhan.directSumSub y := by
  rw [directSum_eq_comap_pi, directSum_eq_comap_pi, directSum_eq_comap_pi]
  exact (congrArg _ (pi_inf _ _)).trans (Sub.comap_inf _ _ _)
theorem valuedActionMap_apply [Nonempty G] [DecidableEq G] (g) (t : Matrix G G F) (x : Tm W G) (u) :
    (mvV W g t).f x u = ((W.act.hom g).app G (x ())).map (un t) := rfl
end

theorem rational_lattice_laws : ConeLatticeAuxiliaryStatement := fun F _ W σ _ _ _ =>
  { inf := fun g t x y => funext fun _ => by
      obtain ⟨u, hu⟩ := isUnit_invertibleReplacement t
      change ((W.act.hom g).app σ (x () ⊓ y ())).map (un t) =
        ((W.act.hom g).app σ (x ())).map (un t) ⊓ ((W.act.hom g).app σ (y ())).map (un t)
      have e : ∀ S : W.M.Sub σ, S.map u.1 = S.comap u⁻¹.1 := map_eq_comap (by simp) (by simp)
      rw [← hu, e, e, e, Hom.app_inf, Sub.comap_inf]
    one := fun x => funext fun _ => by rw [valuedActionMap_apply, invertibleReplacement_eq_of_isUnit isUnit_one, Sub.map_one, W.act.one]
    mul := fun g g' t t' h h' x => funext fun _ => by
      rw [valuedActionMap_apply, valuedActionMap_apply, valuedActionMap_apply, invertibleReplacement_eq_of_isUnit h, invertibleReplacement_eq_of_isUnit h', invertibleReplacement_eq_of_isUnit (h.mul h'), W.act.mul, Hom.app_map, Sub.map_map]
    ds := ⟨⟨⟨fun x _ => HarderNarasimhan.directSumSub x, fun x y h _ => subobjectDirectSum_mono h⟩,
        fun x => (val_eq_inv_card_mul_length _).trans (congrArg _ (length_subobjectDirectSum x)), funext fun _ => subobjectDirectSum_top⟩,
      fun x y => funext fun _ => subobjectDirectSum_inf x y, fun _ => rfl⟩
    ren := fun g x => by rw [subobjectDirectSum_eq_pi_map, subobjectDirectSum_eq_pi_map, Hom.app_map, Hom.app_pi] }

variable {A : Arith} {dg : Degree A} {σ : Type} [Fintype σ] [DecidableEq σ] {C c a H : ℝ}
theorem deg_map (Ta : TauLaws dg) (HL : HtLaws dg C) (h1 : 1 ≤ H) (hc : Real.log (2 * card σ + 2) ≤ c * H) (ha : 0 ≤ a)
    (t : Matrix σ σ ℤ) (hd : t.det ≠ 0) (ht : ∀ i k, |(t i k : ℝ)| ≤ Real.exp (a * H)) (g) {S : A.M.Sub σ} (hS : A.Word S) :
    IsUnit (intCastMatrix₂ ℚ t) ∧ -dg.deg (((A.act.hom g).app σ S).map (intCastMatrix₂ ℚ t) : A.M.Sub σ) ≤
      -dg.deg S + (c + a + 2 + 60 * C * c) * (H * card σ) ∧
    -dg.deg S ≤ -dg.deg (((A.act.hom g).app σ S).map (intCastMatrix₂ ℚ t) : A.M.Sub σ) + (c + a + 2 + 60 * C * c) * (H * card σ) := by
  have hC : 0 ≤ C := zero_le_one.trans HL.one_le
  have u : IsUnit (intCastMatrix₂ ℚ t) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have := (Int.castRingHom ℚ).map_det t
    exact fun e => hd (by simpa using this.trans e)
  obtain ⟨p, hp⟩ := u.exists_left_inv
  have n0 : (0 : ℝ) ≤ card σ := Nat.cast_nonneg _
  have cH : 0 ≤ c * H := (log_nonneg' _).trans hc
  have aH : 0 ≤ a * H := by positivity
  have lo : ∀ S : A.M.Sub σ, A.Word S → -0 ≤ HeightForForm dg S (euc σ) := fun S h => by
    linarith [(HL.plain S h).1, dg.nonpos _ h]
  have bd : ∀ x, euc σ (re (intCastMatrix₂ ℚ t) *ᵥ x) ≤ Real.exp (2 * (c * H + a * H)) * euc σ x := fun x => by
    refine (euclideanForm_mulVec_le _ (δ := Real.exp (a * H)) (fun k i => by simpa [re, intCastMatrix₂] using ht k i) x).trans
      (mul_le_mul_of_nonneg_right ?_ (euclideanForm_nonneg x))
    have := (Real.log_le_iff_le_exp (by positivity)).1 hc
    have l : (card σ : ℝ) ≤ Real.exp (c * H) := by linarith
    rw [mul_add, Real.exp_add, two_mul (c * H), two_mul (a * H), Real.exp_add, Real.exp_add, ← mul_assoc, _root_.sq]
    gcongr
  have w := Arith.word_act g hS
  have w' : A.Word (((A.act.hom g).app σ S).map (intCastMatrix₂ ℚ t) : A.M.Sub σ) := Arith.word_map _ w
  have a1 := Wa.ht_map Ta HL euclideanForm_posDef (add_nonneg cH aH) lo t bd w
  have a2 := Wa.ht_back Ta HL euclideanForm_posDef (add_nonneg cH aH) lo t p hp bd w
  rw [HL.act g S _ hS] at a1 a2
  have m1 : mu (card σ) ≤ c * (H * card σ) := by
    have := mul_le_mul_of_nonneg_left hc n0
    unfold mu; linarith
  have m4 : ∀ n, n ≤ 4 * card σ → C * mu n ≤ C * (16 * (c * (H * card σ))) := fun n h => mul_le_mul_of_nonneg_left (by
    linarith [mu_mono (show n ≤ 2 * (2 * card σ) by omega), mu_two_mul (2 * card σ), mu_two_mul (card σ)]) hC
  have m1' := mul_le_mul_of_nonneg_left m1 hC
  have t1 : -(card σ : ℝ) ≤ dg.deg (⊤ : A.M.Sub σ) := by
    rw [← subobjectDirectSum_top, Ta.deg_dsum _ fun _ => Arith.word_top]
    have : ∑ _g : σ, (-1 : ℝ) ≤ ∑ _g : σ, dg.deg (⊤ : A.M.Sub Unit) := Finset.sum_le_sum fun g _ =>
      le_trans (by linarith [Real.log_two_lt_d9]) (Ta.deg_step _ A.top_mem_steps)
    simpa using this
  have n1 : (card σ : ℝ) ≤ H * card σ := le_mul_of_one_le_left n0 h1
  have z : 0 ≤ C * (c * (H * card σ)) := (mul_nonneg hC (mu_nonneg _)).trans m1'
  have p1 := HL.plain S hS
  have p2 := HL.plain _ w'
  have p3 := (HL.plain (⊤ : A.M.Sub σ) Arith.word_top).2
  have := m4 (card σ + card σ) (by omega)
  have := m4 (3 * card σ) (by omega)
  exact ⟨u, by linarith [p1.2, p2.1], by linarith [p1.1, p2.2]⟩

theorem log_σ (R : Reg) : ∃ c, ∀ᶠ j in (R.U : Filter ℕ), Real.log (2 * card (R.σ j) + 2) ≤ c * R.H₀ j :=
  R.small.imp fun c h => h.mono fun j a => le_trans (Real.log_le_log (by positivity) (by
    have : card (R.σ j) ≤ card ((R.G j × R.σ j) × B (R.L j)) := by
      rw [card_prod, card_prod]
      exact (Nat.le_mul_of_pos_left _ card_pos).trans (Nat.le_mul_of_pos_right _ Wa.card_B_pos)
    have : (card (R.σ j) : ℝ) ≤ card ((R.G j × R.σ j) × B (R.L j)) := by exact_mod_cast this
    linarith)) a.2

theorem exists_lat0 (h : Head) (dg : Degree A) (R : Reg) : Nonempty (Lat0 dg R) := by
  obtain ⟨Ta, ⟨C, HL, -⟩, -⟩ := h.2.2.2 A dg
  have hC : 0 ≤ C := zero_le_one.trans HL.one_le
  obtain ⟨c, hc⟩ := log_σ R
  have M := fun j => rational_lattice_laws ℚ A.toLeveledPartitionPartyModel (R.σ j)
  choose ds _ hds using fun j => (M j).ds
  obtain ⟨N, _, ⟨U⟩⟩ := RkLat.exists_ultra R.U (T0 A R) 1 fun j => by
    rw [AbcFoundations.mass, val_eq_inv_card_mul_length]
    exact (inv_mul_le_one₀ (Nat.cast_pos.2 card_pos)).2 (Wa.subobject_length_le_card₂ _)
  have st : ∀ j (x : R.σ j → A.M.Sub Unit), (∀ s, x s ∈ A.steps) → A.Word (HarderNarasimhan.directSumSub x : A.M.Sub (R.σ j)) ∧
      -dg.deg (HarderNarasimhan.directSumSub x : A.M.Sub (R.σ j)) ≤ 1 * (R.H₀ j * card (R.σ j)) := fun j x hx => by
    refine ⟨Arith.word_tensorDirectSum fun s => Arith.word_step (hx s), ?_⟩
    rw [Ta.deg_dsum _ fun s => Arith.word_step (hx s)]
    have : ∑ _g : R.σ j, (-1 : ℝ) ≤ ∑ s, dg.deg (x s) := Finset.sum_le_sum fun g _ =>
      le_trans (by linarith [Real.log_two_lt_d9]) (Ta.deg_step _ (hx g))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith [le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (card (R.σ j))) (R.H₀_ge j)]
  let g : Grad R.U (T0 A R) :=
    { Low := fun C j => {x | A.Word (x ()) ∧ -dg.deg (x ()) ≤ C * (R.H₀ j * card (R.σ j))}
      ends := ⟨1, .of_forall fun j => ⟨by
        have := st j (fun _ => ⊤) fun _ => A.top_mem_steps
        rwa [subobjectDirectSum_top] at this, Arith.word_bot, by
        have := R.H₀_ge j
        change -dg.deg (⊥ : A.M.Sub _) ≤ _
        rw [Ta.deg_bot, neg_zero]; positivity⟩⟩
      lat := fun a b => ⟨a + b + 3 * C * c, hc.mono fun j hj x hx y hy => by
        have w₁ := Arith.word_sup hx.1 hy.1
        have w₂ := Arith.word_inf hx.1 hy.1
        have := HL.sup_inf _ _ _ hx.1 hy.1 euclideanForm_posDef
        have := (HL.plain _ hx.1).2
        have := (HL.plain _ hy.1).2
        have := (HL.plain _ w₁).1
        have := (HL.plain _ w₂).1
        have := dg.nonpos _ w₁
        have := dg.nonpos _ w₂
        have m1 : mu (card (R.σ j)) ≤ c * (R.H₀ j * card (R.σ j)) := by
          have := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) (card (R.σ j)))
          unfold mu; linarith
        have := mul_le_mul_of_nonneg_left m1 hC
        exact ⟨⟨w₁, show -dg.deg (x () ⊔ y ()) ≤ _ by linarith [hx.2, hy.2]⟩,
          w₂, show -dg.deg (x () ⊓ y ()) ≤ _ by linarith [hx.2, hy.2]⟩⟩ }
  have ui : ∀ z, Reg.Par z → Fil.UniformlySquareIntegrable R.U fun j => (ds j).fil (FamT.toFil _ (z j)) := fun z ⟨b, hb⟩ => by
    refine Fil.UniformlySquareIntegrable.of_law (L := fun j => FamT (weightAux (R.σ j)) (R.σ j) (A.M.Sub Unit)) (x := fun j => FamT.toFil _ (z j))
      (fun ε hε => ?_) (.of_forall fun j => Fil.law_mapVal _ _ _ _)
    obtain ⟨a, ha⟩ := dist_truncation_le_of_partition A b hε
    refine ⟨a, hb.mono fun j hj => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
    rw [← toFiltration_clip, FamT.dist_toFil]
    have := Finset.sum_le_sum (s := Finset.univ) fun s _ => pow_le_pow_left₀ dist_nonneg (ha _ (hj s).1 (hj s).2) 2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact (inv_mul_le_iff₀ (Nat.cast_pos.2 card_pos)).2 this
  have both : ∀ {P : ℕ → Type} (t : ∀ j, P j → Matrix (R.σ j) (R.σ j) ℤ), Reg.IsInvertibleOfBoundedSize t → ∀ b, ∃ b', ∀ᶠ j in (R.U : Filter ℕ), ∀ p,
      IsUnit (intCastMatrix₂ ℚ (t j p)) ∧ ∀ k, ∀ x : T0 A R j, A.Word (x ()) →
        (x ∈ g.Low b j → (mvV A.toLeveledPartitionPartyModel k (intCastMatrix₂ ℚ (t j p))).f x ∈ g.Low b' j) ∧
        ((mvV A.toLeveledPartitionPartyModel k (intCastMatrix₂ ℚ (t j p))).f x ∈ g.Low b j → x ∈ g.Low b' j) := by
    rintro P t ⟨a, ha⟩ b
    refine ⟨b + (c + |a| + 2 + 60 * C * c), (ha.and hc).mono fun j ⟨h₁, h₂⟩ p => ?_⟩
    have k := fun k S hS => deg_map Ta HL (R.H₀_ge j) h₂ (abs_nonneg a) (t j p) (h₁ p).1 (fun i k => ((h₁ p).2 i k).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self a) (zero_le_one.trans (R.H₀_ge j))))) k (S := S) hS
    have u := (k 1 ⊤ Arith.word_top).1
    refine ⟨u, fun k' x w => ⟨fun l => ⟨Arith.word_map _ (Arith.word_act _ w), ?_⟩, fun l => ⟨w, ?_⟩⟩⟩
    · rw [valuedActionMap_apply, invertibleReplacement_eq_of_isUnit u]; linarith [(k k' _ w).2.1, l.2]
    · have := l.2
      rw [valuedActionMap_apply, invertibleReplacement_eq_of_isUnit u] at this; linarith [(k k' _ w).2.2]
  have one : ∀ (k : ℕ → GG Name) (t : ∀ j, Matrix (R.σ j) (R.σ j) ℚ), (∀ᶠ j in (R.U : Filter ℕ), k j = 1 ∧ t j = 1) → ∀ x,
      (um U U fun j => mvV A.toLeveledPartitionPartyModel (k j) (t j)).fil x = x := fun k t e x => Fil.ext (funext fun a => by
    obtain ⟨s, hs⟩ := U.surj (x.step a)
    rw [LengthPreservingMonotoneMap.fil_step, ← hs, ultraproductMap_class]
    exact U.cls_congr (e.mono fun j e => by rw [e.1, e.2, (M j).one]))
  have mul : ∀ (k k' : ℕ → GG Name) (t t' : ∀ j, Matrix (R.σ j) (R.σ j) ℚ), Reg.RationalMatrixSequenceCondition t → Reg.RationalMatrixSequenceCondition t' → ∀ x,
      (um U U fun j => mvV A.toLeveledPartitionPartyModel ((k * k') j) ((t * t') j)).fil x =
      (um U U fun j => mvV A.toLeveledPartitionPartyModel (k j) (t j)).fil ((um U U fun j => mvV A.toLeveledPartitionPartyModel (k' j) (t' j)).fil x) :=
    fun k k' t t' u u' x => Fil.ext (funext fun a => by
      obtain ⟨s, hs⟩ := U.surj (x.step a)
      rw [LengthPreservingMonotoneMap.fil_step, LengthPreservingMonotoneMap.fil_step, LengthPreservingMonotoneMap.fil_step, ← hs, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class]
      exact U.cls_congr ((Eventually.and u u').mono fun j e => (M j).mul _ _ _ _ e.1 e.2 _))
  refine ⟨{ N := N, U := U, g := g, low := fun _ _ _ => Iff.rfl, ds := ds, ds_eq := hds, partition_uniformIntegrable := ui
            par_mem := fun z hz a => ?_
            mv_low := fun t ht b => (both t ht b).imp fun _ h => h.mono fun j h p =>
              ⟨(h p).1, fun k x l => ((h p).2 k x l.1).1 l⟩
            mv_iso := fun j => (M j).inf, mv_one := one, mv_mul := mul, mv_mem := fun k t ht x => ⟨fun hx => ?_, fun hx => ?_⟩ }⟩
  · rw [U.lim_step (ui z hz)]
    obtain ⟨b, hb⟩ := hz
    refine biInf_mem (g.top U) fun b => subset_cl _ ⟨_, 1, rfl, hb.mono fun j hj => ?_⟩
    change A.Word ((ds j).f _ ()) ∧ -dg.deg ((ds j).f _ ()) ≤ _
    rw [hds]
    exact st j _ fun s => par_step (hj s).1 b
  · have u : Reg.RationalMatrixSequenceCondition fun j => intCastMatrix₂ ℚ (t j) := let ⟨_, h⟩ := both _ ht 0; h.mono fun j a => (a ()).1
    have u' : Reg.RationalMatrixSequenceCondition fun j => Ring.inverse (intCastMatrix₂ ℚ (t j)) := Eventually.mono u fun j a => a.ringInverse
    rw [← one (k⁻¹ * k) ((fun j => Ring.inverse (intCastMatrix₂ ℚ (t j))) * fun j => intCastMatrix₂ ℚ (t j))
      (Eventually.mono u fun j a => ⟨by simp, Ring.inverse_mul_cancel _ a⟩) x, mul _ _ _ _ u' u]
    refine St_map _ ?_ hx
    rintro _ ⟨z, b, rfl, hz⟩
    obtain ⟨b', h⟩ := both _ ht b
    refine ⟨_, b', (ultraproductMap_class _ _ _ _).symm, (hz.and h).mono fun j a =>
      (((a.2 ()).2 (k j) _ (Arith.word_map _ (Arith.word_act _ a.1.1))).2 ?_)⟩
    rw [← (M j).mul _ _ _ _ (a.2 ()).1 (a.2 ()).1.ringInverse, Ring.mul_inverse_cancel _ (a.2 ()).1, Pi.inv_apply,
      mul_inv_cancel, (M j).one]
    exact a.1
  · refine St_map _ ?_ hx
    rintro _ ⟨z, b, rfl, hz⟩
    obtain ⟨b', h⟩ := both _ ht b
    exact ⟨_, b', (ultraproductMap_class _ _ _ _).symm, (hz.and h).mono fun j a => ((a.2 ()).2 _ _ a.1.1).1 a.1⟩

end Gr
end HeightLimitLattices
