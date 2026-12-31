import Gln.GaussianModel.AllRanks.Twisted.DiagonalBoxes

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {S : Set Site} {e δ W r : ℝ}

section
variable {D V V' X : Ω.Sub Unit}

structure Tied (D V V' : Ω.Sub Unit) (e : ℝ) : Prop where
  left : V ⊓ D = ⊥
  right : V' ⊓ D = ⊥
  rk_eq : rk V = rk V'
  exc_le : exc V (V' ⊔ D) ≤ e * rk V

def induced (c : Cancel S ⊥ V') (V D X : Ω.Sub Unit) : Ω.Sub Unit := c.down (V ⊓ X ⊔ D)

namespace Tied
variable (h : Tied D V V' e)
include h

theorem symm : Tied D V' V e := by
  refine ⟨h.right, h.left, h.rk_eq.symm, ?_⟩
  have a := rk_sup_add_inf V D; have b := rk_sup_add_inf V' D; have c := h.exc_le
  rw [h.left] at a; rw [h.right] at b; rw [exc, sup_left_comm] at c; rw [exc, ← h.rk_eq]; linarith [h.rk_eq]

theorem map (σ : SitedFieldEmbedding Ω Ω') : Tied (σ D) (σ V) (σ V') e :=
  ⟨by simpa using congrArg (σ ·) h.left, by simpa using congrArg (σ ·) h.right, by simpa using h.rk_eq, by rw [← σ.map_sup, σ.excess_hom_eq, σ.rk_eq]; exact h.exc_le⟩

theorem excess_le_mul_rk (l : X ≤ V) : exc X ((X ⊔ D) ⊓ V' ⊔ D) ≤ e * rk V := by
  grw [inf_sup_assoc_of_le _ le_sup_right, excess_inf_le₂, excess_eq_zero₂.2 le_sup_left, zero_add, l, h.exc_le]

theorem rk_induced (c : Cancel S ⊥ V') (i : Indep V X) (o : On c.newᶜ (V ⊓ X ⊔ D)) : rk (induced c V D X) ∈ Set.Icc (rk X - e) (rk X) := by
  have p := c.pos; have a := h.excess_le_mul_rk (inf_le_left : V ⊓ X ≤ V)
  rw [induced, c.rk_down o, Set.mem_Icc, le_div_iff₀ p, div_le_iff₀ p]
  simp only [pow_unit, excess_bot₂, rk_bot, sub_zero, ← h.rk_eq]
  have b := rk_sup_add_inf ((V ⊓ X ⊔ D) ⊓ V') D; have d := rk_sup_add_inf (V ⊓ X) D
  rw [inf_assoc, h.right, inf_bot_eq, rk_bot] at b; rw [inf_right_comm, h.left, bot_inf_eq, rk_bot, i.rk_inf] at d
  rw [exc, show V ⊓ X ⊔ ((V ⊓ X ⊔ D) ⊓ V' ⊔ D) = V ⊓ X ⊔ D by order] at a
  exact ⟨by linarith, by linarith [rk_mono (sup_le inf_le_left le_sup_right : (V ⊓ X ⊔ D) ⊓ V' ⊔ D ≤ V ⊓ X ⊔ D)]⟩

end Tied
end

variable {G : HaarGroup} [Points G G] {J : Type} [Fintype J] {V : Set G} {α E : Profile G} {A : J → Profile G}

structure Parts (α : Profile G) (δ : ℝ) (A : J → Profile G) : Prop where
  le (j) : A j ≤ α
  disjoint : Pairwise (Disjoint on A)
  mass : (1 - δ) * α.mass ≤ ∑ j, (A j).mass

structure Transport (V : Set G) (W δ : ℝ) (α E : Profile G) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 2
  narrow : Narrow V α
  light : α.mass ≤ δ ^ 2 * W
  slides : Slides α (δ ^ 2 * W) E E
  mass : E.mass + α.mass = W

theorem Transport.sq_le (h : Transport V W δ α E) : δ ^ 2 * W ≤ δ * W :=
  mul_le_mul_of_nonneg_right (by nlinarith [h.pos, h.le]) (h.mass ▸ add_nonneg E.mass_nonneg α.mass_nonneg)

theorem Slides.mass_le {X X' : Profile G} (s : Slides α r X X') (n : α ≠ 0) : X'.mass ≤ X.mass + r := by
  obtain ⟨v, p⟩ : ∃ v, 0 < α v := (DFunLike.ne_iff.1 n).imp fun _ => Divisor.apply_pos.2
  obtain ⟨h, B, a, b, c⟩ := s
  have := mass_le_of_bound (A := X') (A' := v⁻¹ • X) (p.le.trans (c v p).1) fun x z => ⟨by simpa using (abs_le.1 ((c v p).2 x)).1, b x (.inr z)⟩
  rw [Divisor.mass_translate] at this; linarith

namespace Parts
variable (h : Parts α δ A)
include h

theorem sup_eq (s : Finset J) : s.sup A = ∑ j ∈ s, A j := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons j s n e => rw [Finset.sup_cons, Finset.sum_cons, e, Divisor.sup_eq_add (Divisor.disjoint_sum_right.2 fun i m => h.disjoint (ne_of_mem_of_not_mem m n).symm)]

theorem sum_le : ∑ j, (A j).mass ≤ α.mass := by rw [← Divisor.mass_sum, ← h.sup_eq]; exact Divisor.mass_mono (Finset.sup_le fun j _ => h.le j)

theorem smul (p : 0 ≤ r) : Parts (r • α) δ (r • A ·) := ⟨fun j x => mul_le_mul_of_nonneg_left (h.le j x) (by simp),
  fun i j n => disjoint_smul (h.disjoint n) r r, by simp only [Divisor.mass_smul, max_eq_left p, ← Finset.mul_sum]; linear_combination r * h.mass⟩

variable [Complete Ω] {C : Curve Ω G G} {T U : Frame Ω G G} (t : Whole C W T) (u : Whole C α.mass U) (d : Disjoint T.sites U.sites)
include t u d

theorem rk_inf_le [IsRich Ω] : rk (Finset.univ.inf fun j => T.D U (A j)) ≤ δ := by
  have e (s : Finset J) : (s.inf fun j => T.D U (A j)) = T.D U (s.sup A) := by
    induction s using Finset.cons_induction with
    | empty => simp [t.top, u.top]
    | cons j s n e => rw [Finset.inf_cons, Finset.sup_cons, e, (Curve.D_sup t.mem u.mem d _ _).2 inferInstance]
  have := u.pos
  grw [e, t.rk_D_le u d (Divisor.mass_mono (Finset.sup_le fun j _ => h.le j)), h.sup_eq, Divisor.mass_sum, ← h.mass]; simp [this.ne']

theorem sum_excess_le₂ (pl : Plain V C) (s : α.mass ≤ δ * W) {X : J → Profile G} {c : ℝ} (z : 0 ≤ c) (l : ∀ j, A j ≠ 0 → rk (T.K (X j)) ≤ c) :
    ∑ j, exc (T.K (X j)) (T.D U (A j)) ≤ c + δ := by
  have := u.pos; have s := (div_le_iff₀ t.pos).2 s; have := (div_pos u.pos t.pos).trans_le s
  refine (Finset.sum_le_sum (g := fun j => (A j).mass / α.mass * (c + δ)) fun j _ => (pl.excess_kernel_diagonal_le t u d _ _).trans ?_).trans ?_
  · obtain n | n := eq_or_ne (A j) 0; · simp [n]
    have := (A j).mass_nonneg; grw [l j n, s]
  · grw [← Finset.sum_mul, ← Finset.sum_div, h.sum_le, div_self u.pos.ne', one_mul]

theorem split_le (pl : Plain V C) (s : α.mass ≤ δ * W) (X) : split (fun j => T.D U (A j)) (T.K X) ≤ δ :=
  sub_le_iff_le_add'.2 (h.sum_excess_le₂ t u d pl s (rk_nonneg _) fun _ _ => le_rfl)

end Parts

namespace Transport
variable [Complete Ω] {C : Curve Ω G G} {T T' U : Frame Ω G G} (h : Transport V W δ α E) (pl : Plain V C) (t : Whole C W T) (t' : Whole C W T')
  (d : Disjoint T.sites T'.sites)
include h

omit [Complete Ω] in
include t in
theorem rk_K : rk (T.K E) = α.mass / W := by rw [T.rk_K, t.unit, t.width, ← eq_sub_of_add_eq' h.mass]; simp [inv_mul_eq_div]

include pl t t' d

theorem slide {β X X' : Profile G} (l : β ≤ α) (s : Slides β (δ ^ 2 * W) X X') (m : X.mass + α.mass ≤ W) :
    exc (T.K E ⊓ T'.K X') (T.K X ⊓ T'.K E ⊔ T.D T' β) ≤ 28 * δ * (β.mass / W) := by
  have k := Divisor.mass_mono l; have := t.pos
  obtain ⟨r, B, a, b, c⟩ := h.slides
  refine (pl.slide t.mem t'.mem d t.width t'.width h.pos h.le (fun u v a b => h.narrow u v (a.trans_le (l u)) (b.trans_le (l v))) (k.trans h.light) s
    ⟨r, B, a, b, fun v z => (c v (z.trans_le (l v))).imp_left (l v).trans⟩ ⟨β.mass_nonneg, le_rfl⟩ (by linarith) (by linarith [h.mass])).trans (le_of_eq ?_)
  rw [t.unit, t'.unit]; field_simp; ring

theorem tied : Tied (T.D T' α) (T.K E) (T'.K E) (28 * δ) := by
  refine ⟨?_, ?_, (h.rk_K t).trans (h.rk_K t').symm, ?_⟩
  · rw [inf_comm, ← Frame.D_symm]; exact T'.D_inf_K d.symm (by simp [t.width, h.mass])
  · rw [inf_comm]; exact T.D_inf_K d (by simp [t'.width, h.mass])
  · simpa [t.top, t'.top, h.rk_K t] using h.slide pl t t' d le_rfl h.slides.zero (by simp [← h.mass])

theorem dist_induced [IsRich Ω] (p : Parts α δ A) {N} (c : Cancel S ⊥ N) (e : T'.K E = N) (o : Disjoint T.sites (S ∪ c.new)) (o' : Disjoint c.new T'.sites)
    (u : Whole C α.mass U) (dU : Disjoint T.sites U.sites) (k : ∀ B, U.K B = c.down (T'.K (E + B))) {X : J → Profile G} {X' : Profile G}
    (s : ∀ j, Slides (A j) (δ ^ 2 * W) (X j) X') (m : ∀ j, (X j).mass + α.mass ≤ W) :
    dist (induced c (T.K E) (T.D T' α) (T'.K X')) (glue (fun j => T.D U (A j)) (T.K <| X ·)) ≤ 87 * δ := by
  subst e
  have := t.pos; have := u.pos; have := h.pos
  have oT (B) : On (S ∪ c.new)ᶜ (T.K B) := On.compl (T.on_K B) o.symm
  have oT₁ (B) : On c.newᶜ (T.K B) := On.mono (oT B) (by simp)
  have oT' (B) : On c.newᶜ (T'.K B) := On.compl (T'.on_K B) o'
  have oD (β) : On c.newᶜ (T.D T' β) := by sites [T.on_D T' β]
  have dn {Y} (y : On c.newᶜ Y) (B) : c.down (T.K B ⊓ T'.K E ⊔ Y) = T.K B ⊔ c.down Y := by
    rw [c.down_sup (Class.inf _ (oT₁ B) (oT' E)) y (by simp)]; congr 1; simpa [c.down_off (oT B)] using c.down_inf_source (T.K B)
  have le (β) : c.down (T.D T' β) ≤ T.D U β := (T.le_D U).2 fun B B' b => by
    have := (Curve.D_sub t.mem t'.mem d 0 E β).ge.trans (Frame.D_le_box _ _ b)
    simp only [Frame.sub_zero, Frame.box, Frame.sub_K, t.top, u.top, top_inf_eq, inf_top_eq, add_zero] at this ⊢
    grw [← c.down_inf_source, pow_unit, this, dn (oT' _), k]
  have x (j) : exc (induced c (T.K E) (T.D T' α) (T'.K X')) (T.K (X j) ⊔ T.D U (A j)) ≤ 28 * δ / α.mass * (A j).mass := by
    grw [← le, ← dn (oD _), induced, c.excess_down_le (Class.sup _ (Class.inf _ (oT₁ _) (oT' _)) (oD _)) (Class.sup _ (Class.inf _ (oT₁ _) (oT' _)) (oD _)),
      rk_bot, sub_zero, h.rk_K t', excess_sup_le₂, h.slide pl t t' d (p.le j) (s j) (m j), excess_eq_zero₂.2 (le_sup_of_le_right (T.D_anti T' (p.le j)))]
    exact le_of_eq (by field_simp; ring)
  have a : exc (induced c (T.K E) (T.D T' α) (T'.K X')) (glue (fun j => T.D U (A j)) (T.K <| X ·)) ≤ 28 * δ := by
    grw [glue, excess_finsetInf_le₂, Finset.sum_le_sum fun j _ => x j, ← Finset.mul_sum, p.sum_le, div_mul_cancel₀ _ u.pos.ne']
  have b := p.sum_excess_le₂ t u dU pl (h.light.trans h.sq_le) (X := X) (c := rk (T'.K X') + δ) (add_nonneg (rk_nonneg _) h.pos.le) fun j n => by
    have : X'.mass / W ≤ (X j).mass / W + δ := by grw [(s j).mass_le n, h.sq_le]; exact le_of_eq (by field_simp)
    rw [t.rk_K, t'.rk_K, ← max_add_add_right]; exact max_le_max (by linarith) (by linarith)
  have r := ((h.tied pl t t' d).rk_induced c (On.indep (T.on_K E) (T'.on_K X') d) (Class.sup _ (Class.inf _ (oT₁ _) (oT' _)) (oD _))).1
  rw [dist_eq_two_mul_excess]; linarith [rk_glue_le (fun j => T.D U (A j)) (T.K <| X ·), p.rk_inf_le t u dU]

end Transport
end Grand.Twisted
