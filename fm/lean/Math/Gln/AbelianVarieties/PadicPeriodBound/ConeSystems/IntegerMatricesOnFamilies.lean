import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.LatticesAtPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems.Ga
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (n2 Rel Up Lo mx)
open PeriodBoundConeSystems.Sight PP ValLat
open Scale (Adm)
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {S : Sight b F} {C : ℝ} {ι κ μ : ExponentialSizeIndexSets b} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b Rat}
variable {V : LV W W₀ S} (FL : ∀ (L : Type) [Field L] [NumberField L], FieldLaws dg C L) (LL : ∀ s, LimLaws dg s) (E : PlaceLatticeLaws V)
theorem mp_lip {j} (l : (card (ι.ι j) : ℝ) ≤ 2 * card (κ.ι j)) (θ : Matrix (κ.ι j) (ι.ι j) (F.L j)) {x y : W.L.T ι j} (h : y ≤ x) :
    val (W.L.mp θ x) - val (W.L.mp θ y) ≤ 2 * (val x - val y) := by
  have m : W.L.e y ≤ W.L.e x := OrderHomClass.mono _ h
  have d := d1_map ((FieldMatrixRepresentation.nf (F.L j)).m θ) (W.L.e y) (W.L.e x)
  have m' := Sub.map_mono ((FieldMatrixRepresentation.nf (F.L j)).m θ) m
  rw [d1_of_le (L := A.M.Sub _) m', d1_of_le (L := A.M.Sub _) m] at d
  simp only [W.L.val_e, W.L.e_mp, ← mul_sub]
  rw [← mul_assoc]
  refine mul_le_mul ?_ d (sub_nonneg.2 (subobject_length_mono (W := A.toLeveledPartitionPartyModel) m')) (by positivity)
  have := cpos ι j
  have := cpos κ j
  have : (0 : ℝ) < card (B (F.L j)) := Nat.cast_pos.2 card_pos
  simp only [card_prod]; push_cast; field_simp; linarith
theorem exists_co {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι] (θ : Matrix κ ι k) : ∃ u : Matrix κ ι k,
    u.rank + θ.rank ≤ card κ ∧ (card κ ≤ θ.rank + card ι → ∃ g h : Matrix ι κ k, θ * g + u * h = (1 : Matrix κ κ k)) := by
  classical
  obtain ⟨g, -, r⟩ := ginv θᵀ
  rw [rank_transpose, ← rank_transpose, transpose_sub, transpose_one, transpose_mul, transpose_transpose] at r
  obtain ⟨n, a, c, e, r⟩ : ∃ (n : ℕ) (a : Matrix κ (Fin n) k) (c : Matrix (Fin n) κ k), 1 - θ * gᵀ = a * c ∧ n + θ.rank ≤ card κ :=
    let ⟨a, c, e⟩ := rank_fac (1 - θ * gᵀ); ⟨_, a, c, e, r⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin n → ι, card κ ≤ θ.rank + card ι → Function.Injective i := by
    by_cases k : card κ ≤ θ.rank + card ι
    · exact (Function.Embedding.nonempty_of_card_le (β := ι) (by rw [card_fin]; omega)).elim fun i => ⟨i, fun _ => i.2⟩
    · exact ⟨fun _ => Classical.arbitrary _, fun x => absurd x k⟩
  refine ⟨a * sel _ i, (Nat.add_le_add_right ((rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (card_fin _).le)) _).trans r,
    fun l => ⟨gᵀ, mx k i * c, ?_⟩⟩
  have : sel k i * mx k i = 1 := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (i x) (fun _ _ n => by simp [sel, n]) (by simp)]
    rcases eq_or_ne x y with rfl | n
    · simp [sel, mx]
    · simp [sel, mx, (hi l).eq_iff, n]
  rw [Matrix.mul_assoc a, ← Matrix.mul_assoc _ _ c, this, Matrix.one_mul]
  exact (congrArg _ e.symm).trans (add_sub_cancel _ _)
theorem exists_good_map_near_integer_matrix {j} (θ : Matrix (κ.ι j) (ι.ι j) (F.L j)) : ∃ f : W.L.T ι j →o W.L.T κ j, (∀ x, W.L.mp θ x ≤ f x) ∧
    ((card (ι.ι j) : ℝ) ≤ 2 * card (κ.ι j) → card (κ.ι j) ≤ θ.rank + card (ι.ι j) → Gd 4 f) ∧
    ∀ x, rel (f x) (W.L.mp θ x) ≤ (card (κ.ι j) - θ.rank) / card (κ.ι j) := by
  classical
  obtain ⟨u, r, hu⟩ := exists_co θ
  have bt : ∀ u : Matrix (κ.ι j) (ι.ι j) (F.L j), W.L.mp u ⊥ = ⊥ := fun u => RkLat.eq_bot_of_val (by
    rw [W.L.val_e, W.L.e_mp, BotHomClass.map_bot, Sub.map_bot, length_bot₂, mul_zero])
  refine ⟨W.L.mp θ ⊔ W.L.mp u, fun _ => le_sup_left, fun l l' => ⟨fun x y k => ?_, RkLat.eq_top_of_val ?_,
    show W.L.mp _ ⊥ ⊔ W.L.mp _ ⊥ = ⊥ by rw [bt, bt, bot_sup_eq]⟩, fun x => ?_⟩
  · change val (W.L.mp _ x ⊔ W.L.mp _ x) - val (W.L.mp _ y ⊔ W.L.mp _ y) ≤ _
    have u' := mp_lip l θ k
    have v := mp_lip l u k
    have m := (W.L.mp θ).monotone k
    have m' := (W.L.mp u).monotone k
    linarith [modular (W.L.mp θ x) (W.L.mp u x), modular (W.L.mp θ y) (W.L.mp u y), val_mono (inf_le_inf m m')]
  · change val ⊤ ≤ val (W.L.mp _ ⊤ ⊔ W.L.mp _ ⊤)
    rw [W.L.val_e, W.L.val_e, SupHomClass.map_sup, W.L.e_mp, W.L.e_mp, TopHomClass.map_top, TopHomClass.map_top]
    refine mul_le_mul_of_nonneg_left (subobject_length_mono (W := A.toLeveledPartitionPartyModel) ?_) (by positivity)
    obtain ⟨g, h, e⟩ := hu l'
    have := map_add_le (W := A.toLeveledPartitionPartyModel) ((FieldMatrixRepresentation.nf (F.L j)).m (θ * g)) ((FieldMatrixRepresentation.nf (F.L j)).m (u * h)) ⊤
    rw [← FieldMatrixRepresentation.m_add, e, FieldMatrixRepresentation.map_one, ← FieldMatrixRepresentation.map_map, ← FieldMatrixRepresentation.map_map] at this
    exact this.trans (sup_le_sup (Sub.map_mono _ le_top) (Sub.map_mono _ le_top))
  · change rel (W.L.mp _ x ⊔ W.L.mp _ x) _ ≤ _
    refine (rel_sup_left_le _ _ _).trans ?_
    rw [rel_of_le le_rfl, zero_add]
    refine (sub_le_self _ (RkLat.val_nonneg _)).trans ?_
    have u' := (FieldMatrixRepresentation.nf (F.L j)).length_map_le_rank_mul (W := A.toLeveledPartitionPartyModel) u (W.L.e x)
    have v : (u.rank : ℝ) ≤ card (κ.ι j) - θ.rank := le_sub_iff_add_le.2 (by exact_mod_cast r)
    have := cpos κ j
    have q : (0 : ℝ) < card (B (F.L j)) := Nat.cast_pos.2 card_pos
    rw [W.L.val_e, W.L.e_mp]
    refine (mul_le_mul_of_nonneg_left (u'.trans (mul_le_mul_of_nonneg_right v q.le)) (by positivity)).trans_eq ?_
    simp only [card_prod]; push_cast; field_simp
include FL LL E
theorem act_fam (l : W₀.Laws) (t : PeriodBoundConeSystems.Mat (fun _ => ℤ) κ ι) (y) (h : Tame (S := S) fun j _ => intCastMatrix₂ ℂ (t j))
    (k : Sight.Bd (S := S) fun j _ => intCastMatrix₂ ℂ (t j)) (i : (V.φ ι).In y) : (V.φ κ).In (fun p => W₀.S.op (fun j => intCastMatrix₂ ℚ (t j)) (y p)) ∧
      V.act (fun j _ => intCastMatrix₂ ℂ (t j)) ((V.φ ι).fam y) = (V.φ κ).fam fun p => W₀.S.op (fun j => intCastMatrix₂ ℚ (t j)) (y p) := by
  have c₁ : ∀ j, intCastMatrix₂ ℂ (t j) = (intCastMatrix₂ ℚ (t j)).map (Rat.castHom ℂ) := fun j => by ext; simp [intCastMatrix₂]
  have c₂ : (fun j => up (intCastMatrix₂ (𝓞 ℚ) (t j))) = fun j => intCastMatrix₂ ℚ (t j) := by ext; simp [intCastMatrix₂]
  have q : IsQuasiIsomorphism₂ (k := Rat.L) fun j => intCastMatrix₂ ℚ (t j) := quasiIso_of_tame_of_rank_le h fun j _ => c₁ j ▸ rank_map_le _ _
  have s := (tame_iff.1 h).1
  obtain ⟨c, k⟩ := k
  have lw := l.low_map₂ S.et ι κ (fun j => intCastMatrix₂ _ (t j)) c S.bud (c₂ ▸ q) (k.mono fun j k a' a σ => by
    have u := (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a')).trans (all_rel (k (Classical.arbitrary _)) (Pi.single a 1))
    have : n2 (Pi.single a (1 : ℂ)) = 1 := by simp [n2, Pi.single_apply, apply_ite]
    rw [one_mulVec, this, mul_one, two_mul, Real.exp_add, ← pow_two] at u
    simpa [intCastMatrix₂] using (abs_le_of_sq_le_sq' u (Real.exp_pos _).le).2)
  choose f f₁ f₂ f₃ using fun j => exists_good_map_near_integer_matrix (W := W₀) (κ := κ) (ι := ι) (intCastMatrix₂ ℚ (t j))
  have sm : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), (card (κ.ι j) : ℝ) - (intCastMatrix₂ ℚ (t j)).rank ≤ ε * card (ι.ι j) := fun ε e =>
    (Tendsto.eventually_le_const e q).mono fun j a => by
      have : ((intCastMatrix₂ ℚ (t j)).rank : ℝ) ≤ card (ι.ι j) := by exact_mod_cast rank_le_card_width _
      have a := (div_le_iff₀ (cpos ι j)).1 a
      linarith
  obtain ⟨G, e, g⟩ := fam_map (W₀.L.U ι) (W₀.L.U κ) (V.UF ι) (V.UF κ) (W₀.g S.et ι) (W₀.g S.et κ) (fun j _ => W₀.L.mp (intCastMatrix₂ ℚ (t j)))
    (fun j _ => f j) (C := 4) ((s.symm.le.and (sm 1 one_pos)).mono fun j a _ => f₂ j a.1 (Nat.cast_le (α := ℝ).1 (by push_cast; linarith [a.2])))
    (fun j _ => f₁ j) (fun ε e => (s.symm.le.and (sm _ (half_pos e))).mono fun j a _ x => (f₃ j x).trans
      ((div_le_iff₀ (cpos κ j)).2 (by nlinarith [a.1, a.2]))) (fun _ => W₀.L.opV _ q) (fun _ => W₀.L.op_cls _ q)
    fun c => (lw c).imp fun _ a => a.mono fun j a _ => congrFun c₂ j ▸ a ()
  obtain ⟨g₁, g₂⟩ := g y ((V.in_iff ι y).1 i)
  rw [op_eq W₀ q, act_eq h, V.fam_eq, V.fam_eq]
  refine ⟨(V.in_iff κ _).2 g₁, Eq.trans ?_ (congrArg _ g₂.symm)⟩
  refine fil_ext ((V.ac _ h).comp (V.fr ι)) ((V.fr κ).comp G) (fun z => ?_) _
  obtain ⟨x, rfl, w⟩ := rep_d (V.UF ι) b.le (fun j => FamT.dense (W₀.dense ι j)) z
  refine (ac_le FL LL E h (y := fun j p => W₀.L.mp (intCastMatrix₂ ℚ (t j)) (x j p)) (.of_forall w) (.of_forall fun j p => by
    rw [W₀.L.e_mp]; exact Arith.word_map _ (w j p)) (fun _ => Unit) (fun j _ _ => intCastMatrix₂ ℚ (t j)) (fun _ _ _ => 1)
    (fun j _ => by simpa using c₁ j) fun j p _ => ?_).trans_eq (congrArg _ (e x).symm)
  rw [W₀.L.e_mp]; exact (rationalDescent_map _ _).le

end PeriodBoundConeSystems.Ga
