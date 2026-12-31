import Gln.GaussianModel.FiniteCovers.ApproximateModules.LimitModule

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Set Equiv

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {J : Type} [Fintype J] {A E' E Z : α}

theorem exists_piece {P : α → Prop} {h : α → ℝ} {u : J → α → α → ℝ} {C γ δ : ℝ} (bot : P ⊥) (top : P A) (ne : A ≠ ⊥) (g0 : 0 < γ) (d0 : 0 < δ)
    (lip : ∀ X Y, X ≤ Y → h Y - h X ≤ C * (rk Y - rk X)) (mem : ∀ i X Y, X ≤ Y → u i X Y ∈ Icc 0 (rk Y - rk X))
    (cut : ∀ i X Y Z, P X → P Y → P Z → X ≤ Y → Y ≤ Z → u i X Z ≤ u i X Y + u i Y Z) (big : 2 * γ * rk A ≤ h A - h ⊥) :
    ∃ (E' E : α) (ℓ : J → ℝ), P E' ∧ P E ∧ E' < E ∧ E ≤ A ∧ γ * (rk E - rk E') ≤ h E - h E' ∧ ∀ i, u i E' E = ℓ i * (rk E - rk E') ∧
      ∀ Z ∈ Icc E' E, P Z → |u i E' Z - ℓ i * (rk Z - rk E')| ≤ δ * (rk E - rk E') ∧ |u i Z E - ℓ i * (rk E - rk Z)| ≤ δ * (rk E - rk E') := by
  obtain ⟨κ, k0, small⟩ := exists_pos_mul_lt g0 (Fintype.card J + δ ^ 2)
  let Φ (X Y) := h Y - h X + κ * ∑ i, u i X Y ^ 2 / (rk Y - rk X)
  have pos {X Y : α} (l : X < Y) : 0 < rk Y - rk X := sub_pos.2 (rk_strictMono l)
  have up {X Y} (l : X < Y) : Φ X Y ≤ h Y - h X + κ * (Fintype.card J * (rk Y - rk X)) := by
    simp only [Φ]; gcongr
    refine (Finset.sum_le_card_nsmul _ _ (rk Y - rk X) fun i _ => ?_).trans (by simp [mul_sub])
    rw [div_le_iff₀ (pos l), ← sq]; gcongr; exacts [(mem i X Y l.le).1, (mem i X Y l.le).2]
  let S := {r | ∃ X Y, P X ∧ P Y ∧ X < Y ∧ Y ≤ A ∧ r * (rk Y - rk X) ≤ Φ X Y}
  have bd : BddAbove S := ⟨C + κ * Fintype.card J, fun r ⟨X, Y, _, _, l, _, k⟩ => le_of_mul_le_mul_right (by linarith [up l, lip X Y l.le]) (pos l)⟩
  have m : 2 * γ ∈ S := ⟨⊥, A, bot, top, ne.bot_lt, le_rfl, by
    simp only [Φ, rk_bot, sub_zero]; have := rk_nonneg A; exact le_add_of_le_of_nonneg big (by positivity)⟩
  have all {X Y} (x : P X) (y : P Y) (l : X ≤ Y) (a : Y ≤ A) : Φ X Y ≤ sSup S * (rk Y - rk X) := by
    rcases l.eq_or_lt with rfl | l
    · simp [Φ]
    exact (div_le_iff₀ (pos l)).1 (le_csSup bd ⟨X, Y, x, y, l, a, (div_mul_cancel₀ _ (pos l).ne').le⟩)
  obtain ⟨r, ⟨E', E, e', e, l, a, k⟩, near⟩ := exists_lt_of_lt_csSup ⟨_, m⟩ (sub_lt_self (sSup S) (show 0 < κ * δ ^ 2 by positivity))
  have z := pos l
  grw [← near] at k
  refine ⟨E', E, fun i => u i E' E / (rk E - rk E'), e', e, l, a, ?_, fun i => ⟨by field_simp, fun Z ⟨lo, hi⟩ p => ?_⟩⟩
  · grw [← le_csSup bd m] at k; nlinarith [up l]
  have sq {X Y} (i) (l : X ≤ Y) (s : rk Y - rk X ≤ rk E - rk E') (ℓ : ℝ) :
      (u i X Y - ℓ * (rk Y - rk X)) ^ 2 / (rk E - rk E') + (2 * ℓ * u i X Y - ℓ ^ 2 * (rk Y - rk X)) ≤ u i X Y ^ 2 / (rk Y - rk X) := by
    rcases l.eq_or_lt with rfl | l
    · simp [show u i X X = 0 by simpa using mem i X X l]
    have := pos l
    grw [← s]; apply le_of_eq; field_simp; ring
  let v (i) := ((u i E' Z - u i E' E / (rk E - rk E') * (rk Z - rk E')) ^ 2 + (u i Z E - u i E' E / (rk E - rk E') * (rk E - rk Z)) ^ 2) / (rk E - rk E')
  have sum : ∑ i, (v i + u i E' E ^ 2 / (rk E - rk E')) ≤ ∑ i, (u i E' Z ^ 2 / (rk Z - rk E') + u i Z E ^ 2 / (rk E - rk Z)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have a := sq i lo (by grw [hi]) (u i E' E / (rk E - rk E')); have b := sq i hi (by grw [lo]) (u i E' E / (rk E - rk E'))
    have c := mul_le_mul_of_nonneg_left (cut i _ _ _ e' p e lo hi) (div_nonneg (mem i _ _ l.le).1 z.le)
    have d : (u i E' E / (rk E - rk E')) ^ 2 * (rk E - rk E') = u i E' E ^ 2 / (rk E - rk E') := by field_simp
    simp only [v]; linear_combination a + b + 2 * c + d
  have : v i ≤ δ ^ 2 * (rk E - rk E') := by
    refine (Finset.single_le_sum (f := v) (fun _ _ => by positivity) (Finset.mem_univ i)).trans (le_of_mul_le_mul_left ?_ k0)
    have x := all e' p lo (hi.trans a); have y := all p e hi a
    simp only [Φ, Finset.sum_add_distrib] at x y k sum
    linear_combination x + y + k + κ * sum
  rw [div_le_iff₀ z] at this
  constructor <;> refine abs_le_of_sq_le_sq (le_trans ?_ (this.trans_eq (by ring))) (by positivity) <;> simp [sq_nonneg]

def on (E' E X : α) : α := X ⊓ E ⊔ E'

omit [BoundedOrder α] [RankLattice α] in
theorem on_mem (l : E' ≤ E) (X) : on E' E X ∈ Icc E' E := ⟨le_sup_right, sup_le inf_le_right l⟩

omit [BoundedOrder α] [RankLattice α] in
theorem on_mono (l : A ≤ Z) : on E' E A ≤ on E' E Z := by unfold on; gcongr

theorem rk_on (l : E' ≤ E) (X) : rk (on E' E X) = rk E' + (rk (X ⊓ E) - rk (X ⊓ E')) := by
  have := rk_sup_add_inf (X ⊓ E) E'; rw [inf_assoc, inf_eq_right.2 l] at this; unfold on; linarith

theorem on_inf (m : Z ∈ Icc E' E) (X) : on E' E X ⊓ Z = on E' Z X := by
  have := RankLattice.isModular (α := α)
  rw [on, sup_comm, sup_inf_assoc_of_le _ m.1, inf_assoc, inf_eq_right.2 m.2, sup_comm, on]

omit [BoundedOrder α] [RankLattice α] in
theorem on_sup (l : E' ≤ Z) (X) : on E' E X ⊔ Z = on Z E X := by rw [on, sup_assoc, sup_eq_right.2 l, on]

theorem rk_inf_sub_mem (l : E' ≤ E) (X : α) : rk (X ⊓ E) - rk (X ⊓ E') ∈ Icc 0 (rk E - rk E') := by
  constructor <;> linarith [rk_on l X, rk_mono (on_mem l X).1, rk_mono (on_mem l X).2]

theorem rk_inf_add_le (X Y Z : α) : rk (X ⊓ Z) + rk (Y ⊓ Z) ≤ rk (X ⊓ Y ⊓ Z) + rk ((X ⊔ Y) ⊓ Z) := by
  simpa [inf_comm Z, add_comm] using Shadow.meanOn_add_le (Flag.ind Z) X Y

def meet (a b E' E : α) : ℝ := rk (on E' E a ⊓ on E' E b) - rk E'

theorem meet_left (m : Z ∈ Icc E' E) (a b) : rk (on E' E a ⊓ on E' E b ⊓ Z) - rk E' = meet a b E' Z := by
  rw [inf_inf_distrib_right, on_inf m, on_inf m, meet]

theorem meet_right (m : Z ∈ Icc E' E) (a b) :
    rk ((on E' E a ⊔ on E' E b) ⊓ Z) + rk E' = rk (on E' Z a) + rk (on E' Z b) - meet a b E' E + meet a b Z E := by
  have := rk_sup_add_inf (on E' E a ⊔ on E' E b) Z
  rw [sup_sup_distrib_right, on_sup m.1, on_sup m.1] at this
  have x := rk_sup_add_inf (on E' E a) (on E' E b); have y := rk_sup_add_inf (on Z E a) (on Z E b)
  simp only [meet, rk_on m.1, rk_on m.2, rk_on (m.1.trans m.2)] at *; linarith

theorem meet_le_add (m : Z ∈ Icc E' E) (a b) : meet a b E' E ≤ meet a b E' Z + meet a b Z E := by
  have := rk_inf_add_le (on E' E a) (on E' E b) Z
  rw [on_inf m, on_inf m] at this; linarith [meet_left m a b, meet_right m a b]
end

variable {K F : Lin} [Tensor K] [Tensor F] [Complete K] [Complete F] {κ J : Type} [Fintype κ] [Fintype J] {R T : Set Site} {j : SitedFieldEmbedding K F}
  {M : κ → F.Sub Unit} {t c η : ℝ}

omit [Complete F] in
theorem on_layer {E' E X' X M : F.Sub Unit} (i : Indep X' M) (k : Indep E M) : on E' E ((M ⊔ X') ⊓ X) ≤ (M ⊔ on E' E X') ⊓ on E' E X := by
  have := inf_sup_pow i k
  simp only [Lin.Sub.pow_unit] at this; unfold on; order

omit [Complete K] [Fintype J] in
theorem Members.rk_on {Y : J → K.Sub Unit} (h : Members R T Y) {E' E} (e' : Submod T Y E') (e : Submod T Y E) (l : E' ≤ E) (a) :
    rk (on E' E (Y a)) = rk E' + rk (Y a) * (rk E - rk E') := by rw [ApproximateModules.rk_on l, h.rk_inf e, h.rk_inf e', mul_sub]

theorem Members.polarise {I : Type} {W : I → K.Sub Unit} {Y : J × Bool → K.Sub Unit} (h : Members R T W) (sub : ∀ p, ∃ a, W a = Y p) (oM : ∀ k, On T (M k)) {r : J → ℝ} (rank : ∀ p, rk (Y p) = r p.1) {A}
    (sA : Submod T W A) (e0 : 0 ≤ η)
    (far : ∀ E' E, Submod T W E' → Submod T W E → E' ≤ E → E ≤ A → ∑ i, meet (Y (i, true)) (Y (i, false)) E' E ≤ (∑ i, (r i - η)) * (rk E - rk E'))
    {X' X} (le : X' ≤ X) (hi : X ≤ j A) (x' : Submod T (fun a => j (W a)) X') (x : Submod T (fun a => j (W a)) X)
    (w : ∑ a, (c + t * rk (Y a)) * (rk X - rk X') < ∑ a, gain M (j (Y a)) X' X) :
    ∃ γ > 0, ∀ δ > 0, ∃ ρ ∈ {ρ : J × Bool → ℝ | 2 * ∑ i, (r i ^ 2 + η ^ 2) ≤ ∑ p, ρ p ^ 2}, ∃ R E' E Y X' X, Nearly T j M t c γ δ ρ R E' E Y X' X := by
  let H (Z : K.Sub Unit) := ∑ a, ∑ k, (rk (j (Y a) ⊓ ((M k ⊔ X') ⊓ X) ⊓ j Z) - rk (Y a) * rk (X' ⊓ j Z)) -
    (∑ a, (c + t * rk (Y a))) * (rk (X ⊓ j Z) - rk (X' ⊓ j Z))
  have H0 : H ⊥ = 0 := by simp [H, rk_bot]
  have HA : 0 < H A := by
    simpa only [H, inf_assoc, inf_eq_left.2 hi, inf_eq_left.2 (le.trans hi), sub_pos, Finset.sum_mul, gain, j.rk_eq] using w
  have diff (E' E) : H E - H E' = ∑ a, ∑ k, ((rk (j (Y a) ⊓ ((M k ⊔ X') ⊓ X) ⊓ j E) - rk (j (Y a) ⊓ ((M k ⊔ X') ⊓ X) ⊓ j E')) -
      rk (Y a) * (rk (X' ⊓ j E) - rk (X' ⊓ j E'))) + (∑ a, (c + t * rk (Y a))) * ((rk (X' ⊓ j E) - rk (X' ⊓ j E')) - (rk (X ⊓ j E) - rk (X ⊓ j E'))) := by
    simp only [H, mul_sub, Finset.sum_sub_distrib]; ring
  refine ⟨H A / 2, by positivity, fun δ d0 => ?_⟩
  obtain ⟨E', E, ℓ, e', e, lt, a, big, hom⟩ := exists_piece (P := Submod T W) (h := H) (u := fun i => meet (Y (i, true)) (Y (i, false)))
    (C := ∑ _ : J × Bool, ∑ _ : κ, 1 + |∑ a, (c + t * rk (Y a))|) h.isLat.bot sA (by rintro rfl; linarith) (half_pos HA) d0
    (fun E' E l => by
      have m (Z) := rk_inf_sub_mem (j.mono l) Z
      simp only [j.rk_eq] at m
      rw [diff, add_mul]; refine add_le_add ?_ ((le_abs_self _).trans ?_)
      · simp only [Finset.sum_mul, one_mul]
        exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => (sub_le_self _ (mul_nonneg (rk_nonneg _) (m _).1)).trans (m _).2
      · rw [abs_mul]; gcongr; exact abs_sub_le_of_nonneg_of_le (m _).1 (m _).2 (m _).1 (m _).2)
    (fun i X Z l => ⟨sub_nonneg.2 (rk_mono (le_inf (on_mem l _).1 (on_mem l _).1)), sub_le_sub_right (rk_mono (inf_le_of_left_le (on_mem l _).2)) _⟩)
    (fun i _ _ _ _ _ _ l k => meet_le_add ⟨l, k⟩ _ _) (by nlinarith [rk_le_one A])
  have l := lt.le; have z := sub_pos.2 (rk_strictMono lt); have jl : j E' ≤ j E := j.mono l
  obtain ⟨S, sT, cS, oS⟩ := On.exists_countable_family (X := ![j E', j E, X', X]) (S := Tᶜ) (by simp [Fin.forall_fin_succ, j.on_iff, e.1, e'.1, x.1, x'.1])
  have ends : On (R ∪ S) E' ∧ On (R ∪ S) E ∧ On (R ∪ S) X' ∧ On (R ∪ S) X :=
    ⟨j.on_iff.1 (On.inr (oS 0)), j.on_iff.1 (On.inr (oS 1)), On.inr (oS 2), On.inr (oS 3)⟩
  replace h := h.mono subset_union_left (h.space.union cS) (h.disjoint.union_left (subset_compl_iff_disjoint_right.1 sT))
  have hF := h.image j
  choose f eq using sub
  have ron {E} (e : Submod T W E) (l p) := eq p ▸ h.rk_on e' e l (f p)
  let ρ (p : J × Bool) := cond p.2 (ℓ p.1) (2 * r p.1 - ℓ p.1)
  let V (p : J × Bool) := cond p.2 (on E' E (Y (p.1, true)) ⊓ on E' E (Y (p.1, false))) (on E' E (Y (p.1, true)) ⊔ on E' E (Y (p.1, false)))
  have sum : ∑ p, ρ p = ∑ p, rk (Y p) := by simp [Fintype.sum_prod_type, ρ, rank, two_mul]
  have sort (W) : ∑ p, rk (on (j E') (j E) (j (Y p)) ⊓ W) ≤ ∑ p, rk (j (V p) ⊓ W) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    exact Finset.sum_le_sum fun i _ => (rk_inf_add_le ..).trans_eq (by simp [V, on])
  have expr (p) : IsExpr (R ∪ S) T W (V p) := by
    have k (q) : IsExpr (R ∪ S) T W (on E' E (Y q)) := h.isLat_expr.sup (h.isLat_expr.inf (eq q ▸ h.expr_member (f q)) (e.expr ends.2.1)) (e'.expr ends.1)
    obtain ⟨i, _ | _⟩ := p; exacts [h.isLat_expr.sup (k _) (k _), h.isLat_expr.inf (k _) (k _)]
  have mem (p) : V p ∈ Icc E' E := by
    obtain ⟨i, _ | _⟩ := p
    exacts [⟨le_sup_of_le_left (on_mem l _).1, sup_le (on_mem l _).2 (on_mem l _).2⟩, ⟨le_inf (on_mem l _).1 (on_mem l _).1, inf_le_of_left_le (on_mem l _).2⟩]
  have rV (p) : rk (V p) - rk E' = ρ p * (rk E - rk E') := by
    obtain ⟨i, _ | _⟩ := p
    · have a := rk_sup_add_inf (on E' E (Y (i, true))) (on E' E (Y (i, false))); have b := (hom i).1
      simp only [ron e l, rank, meet] at a b; simp only [V, ρ, Bool.cond_false]; linarith
    · exact (hom i).1
  have loose (p) {Z} (m : Z ∈ Icc E' E) (s : Submod T W Z) : |rk (V p ⊓ Z) - rk E' - ρ p * (rk Z - rk E')| ≤ δ * (rk E - rk E') := by
    obtain ⟨i, _ | _⟩ := p
    · have a := meet_right m (Y (i, true)) (Y (i, false))
      simp only [ron s m.1, rank, (hom i).1] at a
      convert ((hom i).2 Z m s).2 using 2; simp only [V, ρ, Bool.cond_false]; linarith
    · simpa only [V, ρ, Bool.cond_true, meet_left m] using ((hom i).2 Z m s).1
  refine ⟨ρ, ?_, R ∪ S, E', E, V, on (j E') (j E) X', on (j E') (j E) X, h.space, h.disjoint, lt, ⟨ends.1, ends.2.1, ?_, ?_⟩,
    ⟨(on_mem jl _).1, on_mono le, (on_mem jl _).2⟩, fun p => (expr p).1, mem, fun p => by nlinarith [rV p], fun p Z o _ => ?_,
    fun p q g f d => ?_, fun Z eZ => ?_, ?_⟩
  · have := far E' E e' e l a
    simp only [(hom _).1, ← Finset.sum_mul, mul_le_mul_iff_left₀ z] at this
    have k : ∑ i, 2 * (r i ^ 2 + η ^ 2) + 4 * η * (∑ i, (r i - η) - ∑ i, ℓ i) ≤ ∑ p, ρ p ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun i _ => by simp only [Fintype.sum_bool, ρ, Bool.cond_true, Bool.cond_false]; nlinarith [sq_nonneg (r i - η - ℓ i)]
    rw [← Finset.mul_sum] at k
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.2 this))).trans k
  · exact Class.sup _ (Class.inf _ ends.2.2.1 (j.on ends.2.1)) (j.on ends.1)
  · exact Class.sup _ (Class.inf _ ends.2.2.2 (j.on ends.2.1)) (j.on ends.1)
  · obtain ⟨U, sU, cU, oU⟩ := On.exists_countable o
    have := h.bound (κ := Unit) (c := ρ p) (b := (1 - ρ p) * rk E' + δ * (rk E - rk E')) (fun _ => expr p) (h.space.union cU) subset_union_left
      (h.disjoint.union_left (subset_compl_iff_disjoint_right.1 sU)) (On.inr oU) fun Z s _ => by
        have k := (abs_le.1 (loose p (on_mem l Z) (h.isLat.sup (h.isLat.inf s e) e'))).2
        rw [inf_comm, on_inf (mem p), ApproximateModules.rk_on l, ApproximateModules.rk_on (mem p).1] at k
        have a : 0 ≤ ρ p := nonneg_of_mul_nonneg_left (by linarith [rV p, rk_mono (mem p).1]) z
        have b : ρ p ≤ 1 := le_of_mul_le_mul_right (by linarith [rV p, rk_mono (mem p).2]) z
        rw [Fintype.sum_unique, inf_comm]
        nlinarith [rk_mono (inf_le_left : Z ⊓ E ≤ Z), rk_mono (inf_le_right : Z ⊓ E' ≤ E')]
    rw [Fintype.sum_unique] at this; linarith
  · have := (abs_le.1 (loose p (Z := perm g (V q)) (by rw [← On.fixed ends.1 f, ← On.fixed ends.2.1 f]; simpa using mem q) ((expr q).copy f d))).1
    rw [Emb.rk_eq, rV q] at this; linarith
  · obtain ⟨s, m⟩ : Submod T (fun a => j (W a)) Z ∧ Z ∈ Icc (j E') (j E) := by
      rcases eZ with rfl | rfl <;> exact ⟨hF.isLat.sup (hF.isLat.inf ‹_› ((submod_image j).2 e)) ((submod_image j).2 e'), on_mem jl _⟩
    have ron (p) := eq p ▸ hF.rk_on ((submod_image j).2 e') s m.1 (f p)
    have := sort Z
    simp only [on_inf m, ron, j.rk_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sum] at this ⊢
    linarith [mul_pos d0 z]
  · have k : ∑ p, ∑ k, rk (on (j E') (j E) (j (Y p) ⊓ ((M k ⊔ X') ⊓ X))) ≤ ∑ p, ∑ k, rk (j (V p) ⊓ ((M k ⊔ on (j E') (j E) X') ⊓ on (j E') (j E) X)) := by
      rw [Finset.sum_comm, Finset.sum_comm (γ := J × Bool)]
      refine Finset.sum_le_sum fun k _ => le_trans (Finset.sum_le_sum fun p _ => rk_mono ?_) (sort _)
      exact le_inf (on_mono inf_le_left) ((on_mono inf_le_right).trans
        (on_layer (On.indep ends.2.2.1 (oM k) h.disjoint) (On.indep (j.on ends.2.1) (oM k) h.disjoint)))
    rw [diff] at big
    simp only [ApproximateModules.rk_on jl, j.rk_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      sum] at big k ⊢
    linarith

end FiniteCoverTheory.ApproximateModules
