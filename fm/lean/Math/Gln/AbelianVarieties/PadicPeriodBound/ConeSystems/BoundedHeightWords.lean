import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.HeightImagePreimage
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLaws
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open Classical
namespace GK
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld}
theorem heightBound_mono {L G : Type} [Field L] [NumberField L] [Fintype G] {c c' H H' : ℝ} (h : Wa.Bud L G c H) (l : c ≤ c') (l' : H ≤ H') :
    Wa.Bud L G c' H' :=
  have e : c * H ≤ c' * H' := mul_le_mul l l' (zero_le_one.trans h.one)
    ((nonneg_of_mul_nonneg_left h.cH (one_pos.trans_le h.one)).trans l)
  ⟨h.one.trans l', h.small.mono e, h.log.trans e⟩
theorem eventually_size_bound_atTop (s : SmallF b F) (ι : ExponentialSizeIndexSets b) : ∀ᶠ c in atTop, ∀ᶠ j in (b.U : Filter ℕ), Wa.Bud (F.L j) (ι.ι j) c (b.H₀ j) := by
  obtain ⟨c, h⟩ := s
  obtain ⟨c', h'⟩ := ι.small
  refine (eventually_ge_atTop (3 + c + c')).mono fun e l => (h.and h').mono fun j a => heightBound_mono ?_ l le_rfl
  have n : (1 : ℝ) ≤ card (ι.ι j) := Nat.one_le_cast.2 card_pos
  have n' : (1 : ℝ) ≤ card (B (F.L j)) := Nat.one_le_cast.2 card_pos
  have p := b.ge j
  have q := Real.log_nonneg n
  rw [Module.finrank_eq_card_basis (integralBasis (F.L j))] at a
  refine ⟨p, a.1.1.mono (by linarith [a.2]), (Real.log_le_log (by positivity) (y := 4 * (card (ι.ι j) * card (B (F.L j)))) ?_).trans ?_⟩
  · rw [card_prod, Nat.cast_mul]; nlinarith
  · rw [Real.log_mul four_ne_zero (by positivity), Real.log_mul (by positivity) (by positivity)]
    linarith [a.1.2, a.2, Real.log_le_sub_one_of_pos four_pos]
theorem le_max (H : ℕ → ℝ) (j) : b.H₀ j ≤ max (H j) (b.H₀ j ^ 2) := le_max_of_le_right (le_self_pow₀ (b.ge j) two_ne_zero)
theorem numberField_stable_iff {L ι : Type} [Field L] [NumberField L] [Fintype ι] {S : A.M.Sub (ι × B L)} :
    (FieldMatrixRepresentation.nf L).Stb (W := A.toLeveledPartitionPartyModel) S ↔ Stable S := forall_congr' fun α => by rw [FieldMatrixRepresentation.nf_m]
theorem nonempty_boundedHeightWords (hS : SysGoal) (dg : Degree A) (s : SmallF b F) : Nonempty (BoundedHeightWordSystem dg b F) := by
  obtain ⟨-, -, K, h⟩ := head
  obtain ⟨T, ⟨C, H', Fl⟩, -⟩ := h A dg
  obtain ⟨L, hL⟩ := hS (fun _ => A.toLeveledPartitionPartyModel) (fun j => FieldMatrixRepresentation.nf (F.L j)) b
  refine ⟨{ small := s, L := L, h := hL, dense := fun ι j => Set.eq_univ_of_forall fun x ε e => ?_
            g := fun H ι => ⟨fun C j => {x | A.Word (L.e x) ∧
              HeightForForm dg (L.e x) (EmbeddingNormSqForm (F.L j) (ι.ι j)) ≤ C * (max (H j) (b.H₀ j ^ 2) * card (ι.ι j × B (F.L j)))}, ?_, fun a a' => ?_⟩
            low := fun _ _ _ _ _ => Iff.rfl }⟩
  · obtain ⟨T', _, e', v, r, d⟩ := (Fl (F.L j)).lat (ι.ι j) _ (weightAux (ι.ι j × B (F.L j))).2
    obtain ⟨x', hx⟩ := r.ge (numberField_stable_iff.1 (L.lattice_member_stable x))
    obtain ⟨y', w, l⟩ := d.ge (Set.mem_univ x') ε e
    obtain ⟨y, hy⟩ := L.lift (ι := ι) (j := j) (numberField_stable_iff.2 (r.le ⟨y', rfl⟩))
    refine ⟨y, (hy ▸ w : A.Word (L.e y)), ?_⟩
    rw [ValLat.d1, v, v, SupHomClass.map_sup, InfHomClass.map_inf, hx, ← hy] at l
    rw [ValLat.d1, L.val_e, L.val_e, L.e_sup, L.e_inf]; exact l
  · obtain ⟨c, hc⟩ := (eventually_size_bound_atTop s ι).exists
    refine ⟨1 + C * (2 * c), hc.mono fun j a => ⟨?_, ?_⟩⟩
    · have := height_restriction_le T H' (Fl _) (heightBound_mono a le_rfl (le_max H j)) fun _ => A.top_mem_steps
      rw [subobjectDirectSum_top (W := A.toLeveledPartitionPartyModel)] at this
      rwa [Set.mem_setOf_eq, show L.e ⊤ = ⊤ from L.e.map_top']
    · have := height_restriction_le T H' (Fl _) (heightBound_mono a le_rfl (le_max H j)) fun _ => A.bot_mem_steps
      rw [subobjectDirectSum_eq_pi_map (W := A.toLeveledPartitionPartyModel), Sub.pi_bot, Sub.map_bot] at this
      rwa [Set.mem_setOf_eq, show L.e ⊥ = ⊥ from L.e.map_bot']
  · obtain ⟨c, hc⟩ := (eventually_size_bound_atTop s ι).exists
    refine ⟨a + a' + 3 * C * c, hc.mono fun j d x hx y hy => ?_⟩
    have := (heightBound_mono d le_rfl (le_max H j)).sup_inf H' (Fl _) (K _) hx.1 hy.1 hx.2 hy.2
    simp only [Set.mem_setOf_eq, L.e_sup, L.e_inf]
    exact ⟨⟨Arith.word_sup hx.1 hy.1, this.1⟩, Arith.word_inf hx.1 hy.1, this.2⟩

section
variable {L ι ν : Type} [Field L] [NumberField L] [Fintype ι] [Fintype ν]
theorem form_eq_proj_add_proj (E : ι → Prop) (x) :
    EmbeddingNormSqForm L ι x = EmbeddingNormSqForm L ι (PeriodBoundGradedLattices.Gr.pv (fun p => E p.1) x) + EmbeddingNormSqForm L ι (PeriodBoundGradedLattices.Gr.pv (fun p => ¬E p.1) x) := by
  simp only [QL_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun g _ => ?_
  by_cases h : E g <;> simp [ev, PeriodBoundGradedLattices.Gr.pv, h]
theorem exists_form_height_productSub {C} (T : TauLaws dg) (H' : HtLaws dg C) (K : ChartLaws L) {S : ν → A.M.Sub (ι × B L)} (w : ∀ q, A.Word (S q)) :
    ∃ Q', (∀ x, Q' x = ∑ q, EmbeddingNormSqForm L ι fun i => x (i, q)) ∧ HeightForForm dg (piS (W := A.toLeveledPartitionPartyModel) S) (EmbeddingNormSqForm L (ι × ν)) ≤
      HeightForForm dg (Sub.pi S : A.M.Sub _) Q' + C * mu (card ((ι × B L) × ν) + card ((ι × ν) × B L)) := by
  let f : (ι × ν) × B L → (ι × B L) × ν := fun x => ((x.1.1, x.2), x.1.2)
  have c : intCastMatrix₂ ℚ (sel ℤ f) = sel ℚ f := selectionMatrix_map₄ (Int.castRingHom ℚ) f
  have e : piS (W := A.toLeveledPartitionPartyModel) S = (Sub.pi S).map (sel ℚ f) :=
    (Sub.map_eq_comap (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) _).symm
  have i := H'.inj (sel ℚ f) _ _ (Arith.word_pi w) (K.pos (ι × ν)) fun x y h => funext fun p =>
    congrFun ((act_sel_apply_eq_comp (R := ℚ) f x).symm.trans (h.trans (act_sel_apply_eq_comp (R := ℚ) f y))) ((p.1.1, p.2), p.1.2)
  have t := T.int (sel ℤ f) _ (Arith.word_pi w)
  rw [c] at t
  refine ⟨pull (re (sel ℚ f)) (EmbeddingNormSqForm L (ι × ν)), fun x => ?_, by rw [e]; linarith [(abs_le.1 i).1, t.1, t.2]⟩
  rw [pull_apply, show re (sel ℚ f) = sel ℝ f from selectionMatrix_map₄ (Rat.castHom ℝ) f, show sel ℝ f *ᵥ x = x ∘ f from act_sel_apply_eq_comp (R := ℝ) f x]
  simp only [QL_apply, Fintype.sum_prod_type_right]
  exact Finset.sum_comm
end
variable (W : BoundedHeightWordSystem dg b F) {ι κ : ExponentialSizeIndexSets b} {H : ℕ → ℝ}
theorem e_mp {j} (θ : Matrix (κ.ι j) (ι.ι j) (F.L j)) (x) : W.L.e (W.L.mp θ x) = (W.L.e x).map (ratM θ) := by rw [W.L.e_mp, FieldMatrixRepresentation.nf_m]
theorem low_rename : W.Lw H fun j g => (W.L.rnV ι j g).f := fun C => ⟨C, .of_forall fun j g x h => by
  obtain ⟨-, ⟨_, H', -⟩, -⟩ := head.2.2.2 A dg
  rw [W.low] at h ⊢
  rw [W.L.e_rn]
  exact ⟨Arith.word_act _ h.1, (H'.act _ _ _ h.1).trans_le h.2⟩⟩
theorem low_copy₂ (hB : BlkGoal) (ν : ExponentialSizeIndexSets b) : W.Lw H fun j ρ => (W.L.cpV ι ν j ρ).f := fun a => by
  obtain ⟨T, ⟨C, H', -⟩, -⟩ := head.2.2.2 A dg
  obtain ⟨D, D0, hD, -⟩ := hB dg
  obtain ⟨c, hc⟩ := (eventually_size_bound_atTop W.small (ι.mul ν)).exists
  refine ⟨a + (C + D) * (16 * c), hc.mono fun j d ρ x h => ?_⟩
  replace d := heightBound_mono d le_rfl (le_max H j)
  rw [W.low] at h ⊢
  rw [W.L.copies_apply_eq_pi]
  have w := fun q => Arith.word_act (ρ q) h.1
  obtain ⟨Q', e, l⟩ := exists_form_height_productSub T H' (head.2.2.1 _) w
  have l' := (abs_le.1 (hD _ _ Q' w ((head.2.2.1 _).pos _) e)).2
  have n : card ((ι.ι j × B (F.L j)) × ν.ι j) = card ((ι.ι j × ν.ι j) × B (F.L j)) := by simp only [card_prod]; ring
  have s := Finset.sum_le_sum (s := Finset.univ) fun q _ => (H'.act (ρ q) _ _ h.1).trans_le h.2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
  have n' : (card ((ι.ι j × ν.ι j) × B (F.L j)) : ℝ) = card (ι.ι j × B (F.L j)) * card (ν.ι j) := by rw [← n, card_prod, Nat.cast_mul]
  rw [n] at l l'
  have m := mul_le_mul_of_nonneg_left (d.mu_le' (n := card ((ι.ι j × ν.ι j) × B (F.L j)) + card ((ι.ι j × ν.ι j) × B (F.L j)))
    (by dsimp only; omega)) (zero_le_one.trans H'.one_le)
  have m' := mul_le_mul_of_nonneg_left (d.mu_le' (Nat.le_mul_of_pos_left _ four_pos)) D0
  refine ⟨Arith.word_comap _ (Arith.word_pi w), l.trans ?_⟩
  rw [n'] at m m' ⊢
  linarith
theorem word_graded₂ {ι : Type} [Fintype ι] (d : ι → ℕ) (ρ) {S : A.M.Sub ι} (h : A.Word S) : A.Word (grS (W := A.toLeveledPartitionPartyModel) d ρ S) := by
  rw [grS, ← Finset.sup_univ_eq_iSup]
  exact Word.finsetSup _ fun a _ => Arith.word_act _ (Arith.word_map _ (Arith.word_inf h (Arith.word_comap _ Arith.word_bot)))
theorem low_fibre₂ (hB : BlkGoal) (hC : CutGoal) (d) (ρ : RenamingFamily ι) (f : Fib d ρ) :
    W.Lw H fun j (_ : Unit) => (W.L.grV ι j (d j) (ρ j)).f := fun a => by
  obtain ⟨T, ⟨C, H', -⟩, -⟩ := head.2.2.2 A dg
  obtain ⟨D, D0, -, hD⟩ := hB dg
  obtain ⟨c, hc⟩ := (eventually_size_bound_atTop W.small ι).exists
  have C0 := zero_le_one.trans H'.one_le
  refine ⟨a + (8 * c + 6) * (C * (64 * c)) + D * c, hc.mono fun j u _ x h => ?_⟩
  rw [W.low] at h ⊢
  rw [W.L.e_gr _ _ _ (f j)]
  obtain ⟨d', -, -, e⟩ := hC (A := A) (d j)
  have l := (abs_le.1 (hD (fun p => d j p.1) (fun p => ρ j p.1) _ _ h.1 ((head.2.2.1 (F.L j)).pos _) (fun _ _ => f j _ _)
    fun c => form_eq_proj_add_proj (d j · = c))).2
  rw [e] at l
  have := PeriodBoundGradedLattices.Gr.ht_cuts (E := PeriodBoundGradedLattices.Gr.ev d' _) (Q := fun _ => EmbeddingNormSqForm (F.L j) (ι.ι j)) T H' (fun _ => (head.2.2.1 _).pos _) PeriodBoundGradedLattices.Gr.numberFieldForm_coordProj_le
    (fun _ _ _ => le_rfl) (Nat.log 2 (card (ι.ι j)) + 1) _ h.1
  have m := PeriodBoundGradedLattices.Gr.marg u (le_max_right (H j) _) C0 (Nat.le_mul_of_pos_left _ four_pos)
  have := mul_nonneg C0 (mu_nonneg (2 * card (ι.ι j × B (F.L j))))
  have m' := mul_le_mul_of_nonneg_left (heightBound_mono u le_rfl (le_max H j)).mu_le D0
  exact ⟨word_graded₂ _ _ h.1, by linarith [h.2]⟩
theorem low_directSum₂ : ∃ C, ∀ᶠ j in (b.U : Filter ℕ), ∀ x, (∀ a, x a ∈ A.steps) → (W.L.dsV ι j).f x ∈ (W.g H ι).Low C j := by
  obtain ⟨T, ⟨C, H', Fl⟩, -⟩ := head.2.2.2 A dg
  obtain ⟨c, hc⟩ := (eventually_size_bound_atTop W.small ι).exists
  exact ⟨_, hc.mono fun j u x s => (W.low _ _ _ _ _).2 (W.L.e_directSum x ▸ height_restriction_le T H' (Fl _) (heightBound_mono u le_rfl (le_max H j)) s)⟩
theorem mem_of {f : LengthPreservingMonotoneMap (W.L.N ι) (W.L.N κ)} {g : ∀ j, W.L.T ι j → W.L.T κ j} (l : W.Lw H fun j (_ : Unit) => g j)
    (e : ∀ x, f.f ((W.L.U ι).cls x) = (W.L.U κ).cls fun j => g j (x j)) : ∀ x ∈ W.K H ι, f.fil x ∈ W.K H κ := fun _ => St_map _ (by
  rintro _ ⟨x, c, rfl, h⟩
  obtain ⟨c', h'⟩ := l c
  exact ⟨_, c', (e x).symm, (h.and h').mono fun j a => a.2 () _ a.1⟩)
theorem lowCone_apply_section {P : ℕ → Type} {f : ∀ j, P j → W.L.T ι j → W.L.T κ j} (l : W.Lw H f) (p : ∀ j, P j) :
    W.Lw H fun j (_ : Unit) => f j (p j) := fun c => (l c).imp fun _ h => h.mono fun j a _ => a (p j)
end GK

end PeriodBoundConeSystems
