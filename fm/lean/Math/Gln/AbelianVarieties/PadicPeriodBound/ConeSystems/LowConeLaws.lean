import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.BoundedHeightWords

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open Classical
namespace GK
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} (W : BoundedHeightWordSystem dg b F) {ι κ : ExponentialSizeIndexSets b} {H : ℕ → ℝ}
theorem hs_abs {L ι κ : Type} [Field L] {C H : ℝ} {θ : Matrix κ ι (𝓞 L)} (h : HasEntriesOfHouseLe (C * H) θ) (p : 0 ≤ H) : HasEntriesOfHouseLe (|C| * H) θ :=
  fun a a' σ => (h a a' σ).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) p))
theorem H_le (h : Bud b H) (j) : b.H₀ j ≤ H j ∧ 0 ≤ H j :=
  have := (le_self_pow₀ (b.ge j) two_ne_zero).trans (h j); ⟨this, (zero_le_one.trans (b.ge j)).trans this⟩
theorem low (h : Bud b H) {C j} {x : W.L.T ι j} : x ∈ (W.g H ι).Low C j ↔ A.Word (W.L.e x) ∧
    HeightForForm dg (W.L.e x) (EmbeddingNormSqForm (F.L j) (ι.ι j)) ≤ C * (H j * card (ι.ι j × B (F.L j))) := by rw [W.low, max_eq_left (h j)]
theorem two {ι κ X : Type} [Fintype ι] [Fintype κ] [Fintype X] {u v : ℝ} (h : u * card ι ≤ v * card κ) :
    u * card (ι × X) ≤ v * card (κ × X) := by
  simp only [card_prod, Nat.cast_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
def cm {j} (θ : Matrix (κ.ι j) (ι.ι j) (F.L j)) (y : W.L.T κ j) : W.L.T ι j := (W.L.lift ((W.L.lattice_member_stable y).comap θ)).choose
theorem e_cm {j} (θ : Matrix (κ.ι j) (ι.ι j) (F.L j)) (y) : W.L.e (cm W θ y) = (W.L.e y).comap ((FieldMatrixRepresentation.nf _).m θ) :=
  (W.L.lift ((W.L.lattice_member_stable y).comap θ)).choose_spec
theorem lowCone_map_and_comap (θ : Mat (fun j => 𝓞 (F.L j)) κ ι) (C₀ : ℝ) (h : Bud b H) (q : ι.Sim κ) (s : ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C₀ * H j) (θ j)) :
    W.Lw H (fun j (_ : Unit) => W.L.mp (up (θ j))) ∧ W.Lw H fun j (_ : Unit) => cm W (up (θ j)) := by
  obtain ⟨T, ⟨C, H', Fl⟩, -⟩ := head.2.2.2 A dg
  obtain ⟨c, ⟨hc, hc'⟩, c0⟩ := (((eventually_size_bound_atTop W.small ι).and (eventually_size_bound_atTop W.small κ)).and (eventually_ge_atTop 0)).exists
  have D := mul_nonneg (zero_le_one.trans H'.one_le) c0
  have k := abs_nonneg C₀
  refine ⟨fun a => ⟨2 * |a| + |C₀| + 57 * C * c, ?_⟩, fun a => ⟨2 * |a| + 2 * |C₀| + 3 * (51 * C * c + 1), ?_⟩⟩ <;>
    filter_upwards [hc, hc', s, q.le] with j u u' s n _ x hx <;> rw [low W h] at hx ⊢ <;> obtain ⟨p, p'⟩ := H_le h j
  · rw [e_mp]
    have l := mapL T H' (Fl _) (head.2.2.1 _) (heightBound_mono u le_rfl p) (heightBound_mono u' le_rfl p) (hs_abs s p') hx.1
    have m := mul_le_mul_of_nonneg_left (Wa.subobject_length_le_card₂ ((W.L.e x).map (ratM (up (θ j))) : A.M.Sub _)) (mul_nonneg k p')
    have t := mul_le_mul_of_nonneg_left (two (X := B (F.L j)) ((one_mul _).trans_le n.2)) p'
    have r := mul_le_mul (le_abs_self a) t (by positivity) (abs_nonneg a)
    exact ⟨Arith.word_map _ hx.1, by linarith [hx.2, mul_le_mul_of_nonneg_left t D]⟩
  · rw [e_cm, FieldMatrixRepresentation.nf_m]
    have l := height_comap_le₂ T H' (Fl _) (head.2.2.1 _) (heightBound_mono u le_rfl p) (heightBound_mono u' le_rfl p) (hs_abs s p') (mul_nonneg k p') hx.1
    have t := mul_le_mul_of_nonneg_left (two (X := B (F.L j)) ((one_mul _).trans_le n.1)) p'
    have r := mul_le_mul (le_abs_self a) t (by positivity) (abs_nonneg a)
    exact ⟨Arith.word_comap _ hx.1, by linarith [hx.2, mul_le_mul_of_nonneg_left t D, mul_le_mul_of_nonneg_left t k]⟩
theorem lowCone_map_comap_map (c : IntegralTripleSystem F κ ι) (h : Bud b H) (q : ι.Sim κ) (s : c.HasBoundedTripleSizeCost H) :
    W.Lw H fun j (_ : Unit) x => W.L.mp (up (c.P j)) (cm W (up (c.T j)) (W.L.mp (up (c.Q j)) x)) := fun a => by
  obtain ⟨T, ⟨C, H', Fl⟩, -⟩ := head.2.2.2 A dg
  obtain ⟨e, ⟨hc, hc'⟩, hβ, c0⟩ := (((eventually_size_bound_atTop W.small ι).and (eventually_size_bound_atTop W.small κ)).and ((eventually_size_bound_atTop W.small c.β).and (eventually_ge_atTop 0))).exists
  obtain ⟨C₀, g, s⟩ := s
  have D := mul_nonneg (zero_le_one.trans H'.one_le) c0
  have k := abs_nonneg C₀
  refine ⟨2 * |a| + 9 * |C₀| + C * e * (57 + 280 * |C₀|), ?_⟩
  filter_upwards [hc, hc', hβ, s, q.le] with j u u' uβ ⟨sP, sQ, sT, g₀, g₁⟩ n _ x hx
  rw [low W h] at hx ⊢
  obtain ⟨p, p'⟩ := H_le h j
  rw [e_mp, e_cm, e_mp, FieldMatrixRepresentation.nf_m]
  have w₁ := Arith.word_map (ratM (up (c.Q j))) hx.1
  have w₂ := Arith.word_comap (ratM (up (c.T j))) w₁
  have l₁ := mapL T H' (Fl _) (head.2.2.1 _) u uβ (hs_abs sQ p') hx.1
  have l₂ := height_comap_le₂ T H' (Fl _) (head.2.2.1 _) uβ uβ sT ((zero_le_one.trans (b.ge j)).trans g₀) w₁
  have l₃ := mapL T H' (Fl _) (head.2.2.1 _) uβ u' (hs_abs sP p') w₂
  have m₁ := mul_le_mul_of_nonneg_left ((length_map_le₆ (ratM (up (c.Q j))) _).trans (Wa.subobject_length_le_card₂ (A := A) (W.L.e x))) (mul_nonneg k p')
  have m₃ := mul_le_mul_of_nonneg_left (Wa.subobject_length_le_card₂ ((((W.L.e x).map (ratM (up (c.Q j)))).comap (ratM (up (c.T j)))).map
    (ratM (up (c.P j))) : A.M.Sub _)) (mul_nonneg k p')
  have t := mul_le_mul_of_nonneg_left (two (X := B (F.L j)) ((one_mul _).trans_le n.2)) p'
  have r := mul_le_mul (le_abs_self a) t (by positivity) (abs_nonneg a)
  have r' := mul_le_mul (le_abs_self C₀) t (by positivity) k
  have t₁ := two (X := B (F.L j)) g₁
  have t₂ := mul_le_mul_of_nonneg_right g₀ (Nat.cast_nonneg (card (c.β.ι j × B (F.L j))))
  have t₃ := mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (card (ι.ι j × B (F.L j))))
  have t₄ := mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (card (κ.ι j × B (F.L j))))
  exact ⟨Arith.word_map _ w₂, by
    linarith [hx.2, mul_le_mul_of_nonneg_left t D, mul_le_mul_of_nonneg_left t k, mul_le_mul_of_nonneg_left r' D, mul_le_mul_of_nonneg_left t₁ D,
      mul_le_mul_of_nonneg_left t₂ D, mul_le_mul_of_nonneg_left t₃ D, mul_le_mul_of_nonneg_left t₄ D]⟩
section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)} (L : StableSubobjectLattices W rp b)
theorem cls_rel {x y : ∀ j, L.T κ j} (s : ι.Sim κ) (h : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ),
    ValLat.rel (L.e (x j)) (L.e (y j)) ≤ ε * card (ι.ι j) * card (rp j).B) : (L.U κ).cls x ≤ (L.U κ).cls y :=
  ValLat.le_of_rel (le_of_forall_pos_le_add fun ε p => le_of_tendsto ((L.U κ).tendsto_rel _ _)
    (((h _ (half_pos p)).and s.le).mono fun j a => by
      rw [ValLat.rel, L.val_e, L.val_e, L.e_inf, ← mul_sub, zero_add, inv_mul_le_iff₀ (Nat.cast_pos.2 card_pos), card_prod, Nat.cast_mul]
      refine a.1.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left a.2.2 (mul_nonneg p.le (Nat.cast_nonneg (card (rp j).B)))]))
end
theorem sol_rel {F k ι κ β : Type} [Field F] [Field k] [Fintype ι] [Fintype κ] [Fintype β] {W : LeveledPartitionPartyModel F} (ρ : FieldMatrixRepresentation F k) {E : ℝ}
    {P : Matrix κ β k} {T : Matrix β β k} {Q : Matrix β ι k} {θ : Matrix κ ι k} (h : Sol E P T Q θ) (S : W.M.Sub (ι × ρ.B))
    (Y : W.M.Sub (κ × ρ.B)) (e : Y = ((S.map (ρ.m Q)).comap (ρ.m T)).map (ρ.m P)) :
    ValLat.rel (S.map (ρ.m θ) : W.M.Sub _) Y ≤ 2 * E * card ρ.B ∧ ValLat.rel Y (S.map (ρ.m θ)) ≤ (3 * E + (card ι - θ.rank)) * card ρ.B := by
  obtain ⟨r, V, r₁, r₂⟩ := h
  have n : (0 : ℝ) ≤ card ρ.B := Nat.cast_nonneg _
  have a₁ := ρ.subobject_length_map_sup_le_add_rank_sub θ (P * V) S
  have a₂ := ρ.subobject_length_map_sup_le_add_rank_sub (T * V) Q S
  have l : (S.map (ρ.m (P * V)) : W.M.Sub _) ≤ ((S.map (ρ.m (T * V)) ⊔ S.map (ρ.m Q)).comap (ρ.m T)).map (ρ.m P) := by
    rw [← ρ.map_map]; exact Sub.map_mono _ (Sub.map_le_iff.1 ((ρ.map_map _ _ _).trans_le le_sup_left))
  have d := (d1_map (M := W.M) (ρ.m P) _ _).trans (d1_comap (M := W.M) (ρ.m T) (S.map (ρ.m Q)) (S.map (ρ.m (T * V)) ⊔ S.map (ρ.m Q)))
  rw [← e, ValLat.d1_of_le (le_sup_right (a := (S.map (ρ.m (T * V)) : W.M.Sub _))), ValLat.d1_eq] at d
  have c := ValLat.rel_triangle (S.map (ρ.m θ) : W.M.Sub _) (S.map (ρ.m (P * V))) Y
  rw [ValLat.rel_eq_sup _ (S.map (ρ.m (P * V)) : W.M.Sub _)] at c
  have f : ValLat.rel (S.map (ρ.m θ) : W.M.Sub _) Y ≤ 2 * E * card ρ.B := by
    have := ValLat.rel_mono_left l Y
    have := ValLat.rel_nonneg Y (((S.map (ρ.m (T * V)) ⊔ S.map (ρ.m Q)).comap (ρ.m T)).map (ρ.m P))
    simp only [val_eq_length] at c d
    linarith [mul_le_mul_of_nonneg_right r₁ n, mul_le_mul_of_nonneg_right r₂ n]
  have v := ValLat.val_sub_val Y (S.map (ρ.m θ))
  have y₁ : lg Y ≤ _ := e ▸ length_map_le₆ _ _
  have y₂ := ρ.subobject_length_le_map_add_corank (W := W) T ((S.map (ρ.m Q)).comap (ρ.m T))
  have y₃ := (subobject_length_mono (Sub.map_le_iff.2 (le_refl ((S.map (ρ.m Q)).comap (ρ.m T))))).trans (length_map_le₆ _ _)
  simp only [val_eq_length] at v
  exact ⟨f, by linarith [ρ.subobject_length_le_map_add_corank θ S, mul_le_mul_of_nonneg_right r n]⟩
theorem tight {z : ∀ j, ι.ι j → A.M.F} (h : Par b z) : Tight (fun _ => A.toLeveledPartitionPartyModel) z := fun _ e =>
  let ⟨C, h⟩ := h; (dist_truncation_le_of_partition A C e).imp fun _ k => h.mono fun _ a s => k _ (a s).1 (a s).2
theorem laws (hB : BlkGoal) (hC : CutGoal) : W.Laws where
  low_rename _ _ := low_rename W
  low_copy₂ _ _ := low_copy₂ W hB
  low_fibre₂ _ _ := low_fibre₂ W hB hC
  low_map₂ _ _ _ θ C h q s := (lowCone_map_and_comap W θ C h q.sim s).1
  low_directSum₂ _ _ := low_directSum₂ W
  mono H H' ι C h h' l x hx := St_map (identityValuationMap _) (by
    rintro _ ⟨x, c, rfl, k⟩
    refine ⟨x, |c| * C, rfl, (k.and l).mono fun j a => (low W h').2 (((low W h).1 a.1).imp_right fun e => e.trans ?_)⟩
    have := (H_le h j).2
    exact (mul_le_mul (le_abs_self c) (mul_le_mul_of_nonneg_right a.2 (Nat.cast_nonneg _)) (by positivity) (abs_nonneg c)).trans_eq (by ring)) hx
  par_mem H ι z _ hz a := by
    obtain ⟨c, hc⟩ := low_directSum₂ W (H := H) (ι := ι)
    refine (W.L.U ι).lim_step (W.L.ui (tight hz)) a ▸ biInf_mem ((W.g H ι).top _) fun s => ValLat.subset_cl _ ⟨_, c, rfl, ?_⟩
    exact (hc.and hz.choose_spec).mono fun j h => h.1 _ fun i => par_step (h.2 i).1 s
  rename_mem₂ _ _ g := mem_of W (lowCone_apply_section W (low_rename W) g) (ultraproductMap_class _ _ _)
  cp_mem _ _ ν ρ _ := mem_of W (lowCone_apply_section W (low_copy₂ W hB ν) ρ) (ultraproductMap_class _ _ _)
  gr_mem _ _ d ρ _ f := mem_of W (low_fibre₂ W hB hC d ρ f) (ultraproductMap_class _ _ _)
  int_mem H ι κ θ C h q s x := by
    obtain ⟨l, l'⟩ := lowCone_map_and_comap W θ C h q.sim s
    change W.L.op _ x ∈ _ ↔ _
    rw [W.L.op_eq q]
    refine ⟨fun k a ε p => ?_, mem_of W l (W.L.op_cls _ q) x⟩
    obtain ⟨_, ⟨y, c, rfl, hy⟩, d⟩ := k a ε p
    obtain ⟨c', h'⟩ := l' c
    refine ⟨_, ⟨_, c', rfl, (hy.and h').mono fun j a => a.2 () _ a.1⟩, ?_⟩
    have e : (W.L.opV _ q).f ((W.L.U ι).cls fun j => cm W (up (θ j)) (y j)) = (W.L.U κ).cls y := by
      rw [W.L.op_cls]
      refine le_antisymm (W.L.cls_le (.of_forall fun j => by rw [W.L.e_mp, e_cm]; exact Sub.map_le_iff.2 le_rfl))
        (cls_rel W.L q.sim fun ε p => (ExponentialSizeIndexSets.Lil.iff.1 q ε p).mono fun j a => ?_)
      rw [W.L.e_mp, e_cm, Sub.map_comap]
      have u := ValLat.rel_inf_le (⊤ : A.M.Sub _) (Sub.map ((FieldMatrixRepresentation.nf _).m (up (θ j))) ⊤) (W.L.e (y j))
      have v := (FieldMatrixRepresentation.nf _).subobject_length_le_map_add_corank (W := A.toLeveledPartitionPartyModel) (up (θ j)) ⊤
      rw [top_inf_eq, ValLat.rel.eq_1 ⊤, top_inf_eq, val_eq_length, val_eq_length] at u
      rw [length_top_eq, A.mass, card_prod, Nat.cast_mul] at u v
      have r : ((up (θ j)).rank : ℝ) ≤ card (ι.ι j) := Nat.cast_le.2 (rank_le_card_width _)
      nlinarith [(abs_le.1 a).2, (Nat.cast_nonneg (card (B (F.L j))) : (0 : ℝ) ≤ _)]
    rwa [← e, LengthPreservingMonotoneMap.fil_step, ValLat.d1, ← W.L.op_inf _ q, ← PeriodBoundGradedLattices.Gd.sup_of_inf (W.L.op_inf _ q), LengthPreservingMonotoneMap.hv, LengthPreservingMonotoneMap.hv] at d
  op_mem H ι κ c θ h s o q := by
    change ∀ x ∈ _, W.L.op _ x ∈ _
    rw [W.L.op_eq q]
    refine mem_of W (lowCone_map_comap_map W c h q.sim s) fun x => (W.L.op_cls _ q x).trans (le_antisymm
      (cls_rel W.L q.sim fun ε p => (o _ (half_pos p)).mono fun j a => ?_)
      (cls_rel W.L q.sim fun ε p => ((o (ε / 4) (by positivity)).and (ExponentialSizeIndexSets.Lil.iff.1 (IsQuasiIsomorphism₂.iff.1 q).2 (ε / 4) (by positivity))).mono fun j a => ?_))
    all_goals rw [W.L.e_mp, W.L.e_mp, e_cm, W.L.e_mp]
    · exact (sol_rel (W := A.toLeveledPartitionPartyModel) (FieldMatrixRepresentation.nf _) a _ _ rfl).1.trans_eq (by ring)
    · exact (sol_rel (W := A.toLeveledPartitionPartyModel) (FieldMatrixRepresentation.nf _) a.1 _ _ rfl).2.trans (mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 a.2).2]) (Nat.cast_nonneg _))
end GK
theorem kGoal (hS : SysGoal) (hB : BlkGoal) (hC : CutGoal) : KGoal := fun dg _ _ s =>
  let ⟨W⟩ := GK.nonempty_boundedHeightWords hS dg s; ⟨W, GK.laws W hB hC⟩
theorem smallField_rat (b : Base) : SmallF b Rat := ⟨0, .of_forall fun j => by
  haveI : Unique (B ℚ) := (Fintype.card_eq_one_iff_nonempty_unique.1 (by
    rw [← Module.finrank_eq_card_basis (integralBasis ℚ), Module.finrank_self])).some
  exact ⟨⟨fun _ => 1, by simp [linearIndependent_unique_iff], fun _ σ => by simp⟩, by simp⟩⟩

end PeriodBoundConeSystems
