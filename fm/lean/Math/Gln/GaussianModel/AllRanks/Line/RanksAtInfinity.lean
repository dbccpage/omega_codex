import Gln.GaussianModel.AllRanks.Line.GenusZeroCurves

noncomputable section
namespace Grand.Line
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Copying Filter Topology

variable {k k' : Lin} [Tensor k] [Tensor k'] {G : HaarGroup} {P J : Type} [MulAction G P] [Points G P]

variable (k G P) in
@[ext] structure Flagged extends Frame k G P where
  I : ℝ → k.Sub Unit
  anti : Antitone I
  I_le (e) : I e ≤ K 0
  on_I (e) : On sites (I e)
  rk_I {e} : 0 ≤ e → rk (I e) = unit * max (width - e) 0

theorem sup_inf_eq {S : Set Site} {X N X' N' : k.Sub Unit} (x : On S X) (n : On S N) (x' : On Sᶜ X') (n' : On Sᶜ N') :
    (X ⊔ X') ⊓ (N ⊓ N') = X ⊓ N ⊓ N' ⊔ N ⊓ (X' ⊓ N') := by
  have h {S : Set Site} {X N Y : k.Sub Unit} (x : On S X) (n : On S N) (y : On Sᶜ Y) : (X ⊔ Y) ⊓ N = X ⊓ N ⊔ Y ⊓ N := by
    have := inf_sup_pow (On.indep_compl x y) (On.indep_compl n y)
    rw [pow_unit] at this
    rw [← sup_inf_assoc_of_le _ inf_le_right, this, inf_assoc, inf_of_le_right (le_sup_left (a := N))]
  have a := h n' x' (Y := X ⊓ N) (by sites)
  rw [← inf_assoc, h x n x', ← sup_inf_assoc_of_le _ inf_le_right, inf_right_comm, sup_comm, h x' n' (Y := X ⊓ N) (by sites), sup_comm,
    sup_inf_assoc_of_le _ (inf_le_of_left_le inf_le_right), inf_comm (X' ⊓ N')]

theorem exists_latPoly {x y : J → k.Sub Unit} {p} (m : p ∈ latticeClosure (Set.range fun a => (x a, y a))) : ∃ f, LatPoly f ∧ p = (f x, f y) := by
  induction m using latticeClosure_sup_inf_induction with
  | mem p m => obtain ⟨a, rfl⟩ := m; exact ⟨_, .var a, rfl⟩
  | sup _ _ _ _ a b => obtain ⟨f, a, rfl⟩ := a; obtain ⟨g, b, rfl⟩ := b; exact ⟨_, a.sup b, rfl⟩
  | inf _ _ _ _ a b => obtain ⟨f, a, rfl⟩ := a; obtain ⟨g, b, rfl⟩ := b; exact ⟨_, a.inf b, rfl⟩

theorem rk_poly [Complete k] {T U : Frame k G P} {X Y Z : J → k.Sub Unit} {R : Set Site} {f} (p : LatPoly f) (z : 0 < T.width) (w : U.width = T.width)
    (l : ∀ a, X a ≤ T.K 0) (x : ∀ a, On T.sites (X a)) (y : ∀ a, On U.sites (Y a)) (c : R.Countable) (o : ∀ a, On R (Z a)) (d : Disjoint T.sites R)
    (d' : Disjoint U.sites R) (h : ∀ s : Finset J, ∀ δ > 0, NearIso ⊤ δ (T.K 0) (fun a : s => X a) (U.K 0) (Y ·)) :
    rk (f fun a => Y a ⊓ Z a) / U.unit = rk (f fun a => X a ⊓ Z a) / T.unit := by
  obtain ⟨s, C, near⟩ := p.abs_rk_sub
  have key (δ) (q : 0 < δ) : |rk (f fun a => X a ⊓ Z a) - rk (f fun a => Y a ⊓ Z a) / U.unit * T.unit| ≤ C * (T.unit * T.width) * δ := by
    have n := T.countable.union U.countable
    obtain ⟨A, -, i, a⟩ := exists_infinite (n.union c)
    obtain ⟨Q, Q', Θ, _, _, _, W⟩ := (h s δ q).exists_witness n ⟨On.inl (T.on_K _), fun _ => On.inl (x _)⟩ ⟨On.inr (U.on_K _), fun _ => On.inr (y _)⟩ i (by sites)
    have := near X Y Z W.iso l (fun a => by sites [x a, o a]) (Q' := Q') (fun a => by sites [y a, o a]) (fun a => by sites [o a]) fun a m => W.near ⟨a, m⟩
    have e := W.rk_eq
    rw [Indep.rk_inf (show Indep (T.K 0) Q by sites [T.on_K 0]), rk_whole T z.le] at e this
    rw [Indep.rk_inf (by sites [U.on_K 0]), rk_whole U (w ▸ z.le), w] at e
    have u : rk Q' = T.unit * rk Q / U.unit := eq_div_of_mul_eq U.unit_pos.ne' (mul_right_cancel₀ z.ne' (by linarith))
    refine le_of_mul_le_mul_right ?_ (rk_pos.2 W.ne.1)
    nth_rw 1 [← abs_of_nonneg (rk_nonneg Q)]
    rw [← abs_mul]; rw [u] at this; convert this using 1 <;> ring_nf
  have t := ((continuous_const_mul (C * (T.unit * T.width))).tendsto' 0 0 (mul_zero _)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))
  exact eq_div_of_mul_eq T.unit_pos.ne' (eq_of_abs_sub_nonpos (ge_of_tendsto t (eventually_nhdsWithin_of_forall key))).symm

namespace Flagged
variable (T T' : Flagged k G P) (U U' : Flagged k' G P)

@[simps toFrame I] def move (g : Equiv.Perm Site) : Flagged k G P := ⟨T.toFrame.move g, fun e => perm g (T.I e), fun _ _ l => (perm g).mono (T.anti l),
  fun e => (perm g).mono (T.I_le e), fun e => On.image (T.on_I e) g, fun p => by simp [T.rk_I p]⟩

@[simp] theorem move_one : T.move 1 = T := by apply Flagged.ext <;> simp [funext_iff]
theorem move_move (g h) : (T.move g).move h = T.move (h * g) := by apply Flagged.ext <;> simp [funext_iff, Set.image_image, perm_mul]

theorem I_of_nonpos {e} (l : e ≤ 0) : T.I e = T.K 0 :=
  (T.I_le e).antisymm ((eq_of_le_of_rk_le (T.I_le 0) (by simp [T.rk_I, T.rk_K])).ge.trans (T.anti l))

@[fun_prop] theorem continuous_I : Continuous T.I := (LipschitzWith.of_dist_le' (K := T.unit) fun a b => by
  wlog l : b ≤ a generalizing a b
  · rw [dist_comm, dist_comm a]; exact this b a (le_of_not_ge l)
  have r (e) : rk (T.I e) = T.unit * max (T.width - max e 0) 0 := by obtain z | z := le_total e 0 <;> simp [T.I_of_nonpos, T.rk_I, T.rk_K, z]
  rw [dist_of_le (T.anti l), r, r, ← mul_sub, mul_le_mul_iff_right₀ T.unit_pos, Real.dist_eq]; grind).continuous

def ker : Divisor G P ⊕ ℝ → k.Sub Unit := Sum.elim T.K T.I

@[simp] theorem ker_move (g) : ∀ a, (T.move g).ker a = perm g (T.ker a) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
theorem on_ker : ∀ a, On T.sites (T.ker a) := Sum.forall.2 ⟨T.on_K, T.on_I⟩
theorem ker_le : ∀ a, T.ker a ≤ T.K 0 := Sum.forall.2 ⟨T.K_le, T.I_le⟩

structure Matches : Prop where
  disjoint : Disjoint T.sites T'.sites
  disjoint' : Disjoint U.sites U'.sites
  width : U.width = T.width
  width' : U'.width = T'.width
  rk_eq : ∀ p ∈ latticeClosure (Set.range fun a : _ × _ => (T.ker a.1 ⊓ T'.ker a.2, U.ker a.1 ⊓ U'.ker a.2)), rk p.2 / (U.unit * U'.unit) = rk p.1 / (T.unit * T'.unit)

variable [Complete k] [Complete k']

structure Cross : Prop where
  rk_D (ψ : Profile G) : rk (T.D T'.toFrame ψ) = T.unit * T'.unit * (max (T.width - ψ.mass) 0 * max (T'.width - ψ.mass) 0)
  box {ψ : Profile G} {a b} : 0 ≤ a → 0 ≤ b → a + b ≤ ψ.mass → T.D T'.toFrame ψ ≤ T.I a ⊔ T'.I b

def Bezout : Prop := ∀ ⦃ψ φ : Profile G⦄, (ψ ⊔ φ).mass ≤ T.width → T.D T'.toFrame (ψ ⊓ φ) ⊓ T'.I (2 * T.width) ≤ T.D T'.toFrame ψ ⊔ T.D T'.toFrame φ

variable {T T' U U'}

theorem Matches.exists_rel (h : Matches T T' U U') : ∃ M : k.Sub Unit → k'.Sub Unit → Prop, (∀ {X Y}, M X Y → rk Y / (U.unit * U'.unit) = rk X / (T.unit * T'.unit)) ∧
    (∀ {X Y X' Y'}, M X Y → M X' Y' → M (X ⊔ X') (Y ⊔ Y')) ∧ (∀ {X Y X' Y'}, M X Y → M X' Y' → M (X ⊓ X') (Y ⊓ Y')) ∧
    (∀ a b, M (T.ker a ⊓ T'.ker b) (U.ker a ⊓ U'.ker b)) ∧ ∀ ψ, M (T.D T'.toFrame ψ) (U.D U'.toFrame ψ) := by
  classical
  set L := latticeClosure (Set.range fun a : _ × _ => (T.ker a.1 ⊓ T'.ker a.2, U.ker a.1 ⊓ U'.ker a.2))
  let M (X Y) := (X, Y) ∈ closure L
  have rank {X Y} (m : M X Y) : rk Y / (U.unit * U'.unit) = rk X / (T.unit * T'.unit) :=
    closure_minimal (s := L) (t := {p : k.Sub Unit × k'.Sub Unit | rk p.2 / (U.unit * U'.unit) = rk p.1 / (T.unit * T'.unit)}) h.rk_eq (isClosed_eq (by fun_prop) (by fun_prop)) m
  have sup {X Y X' Y'} (m : M X Y) (m' : M X' Y') : M (X ⊔ X') (Y ⊔ Y') :=
    map_mem_closure₂ (f := fun a b : k.Sub Unit × k'.Sub Unit => (a.1 ⊔ b.1, a.2 ⊔ b.2)) (x := (X, Y)) (y := (X', Y')) (by fun_prop) m m' 
      fun x a y b => (isSublattice_latticeClosure.1 a b : x ⊔ y ∈ L)
  have inf {X Y X' Y'} (m : M X Y) (m' : M X' Y') : M (X ⊓ X') (Y ⊓ Y') :=
    map_mem_closure₂ (f := fun a b : k.Sub Unit × k'.Sub Unit => (a.1 ⊓ b.1, a.2 ⊓ b.2)) (x := (X, Y)) (y := (X', Y')) (by fun_prop) m m' 
      fun x a y b => (isSublattice_latticeClosure.2 a b : x ⊓ y ∈ L)
  have gen (a b) : M (T.ker a ⊓ T'.ker b) (U.ker a ⊓ U'.ker b) := subset_closure (subset_latticeClosure ⟨(a, b), rfl⟩)
  have D (ψ) : M (T.D T'.toFrame ψ) (U.D U'.toFrame ψ) := by
    refine isClosed_closure.closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
    obtain ⟨s, a, n⟩ := T.exists_boxes T'.toFrame ψ (half_pos e)
    obtain ⟨t, a', n'⟩ := U.exists_boxes U'.toFrame ψ (half_pos e)
    have all := Finset.forall_mem_union.2 ⟨a, a'⟩
    refine ⟨(boxes T.toFrame T'.toFrame (s ∪ t), boxes U.toFrame U'.toFrame (s ∪ t)), ?_, (max_le ?_ ?_).trans_lt (half_lt_self e)⟩
    · induction s ∪ t using Finset.induction with
      | empty => simpa [boxes, ker] using gen (.inl 0) (.inl 0)
      | insert a s _ ih =>
        simp only [boxes, Finset.inf_insert, inf_left_comm _ (Frame.box ..)]
        exact inf (sup (gen (.inl a.1) (.inl 0)) (gen (.inl 0) (.inl a.2))) ih
    · grw [dist_eq_excess_add_excess, excess_eq_zero₂.2 (D_le_boxes all), zero_add, ← n]; exact excess_mono₃ (inf_le_inf_left _ (Finset.inf_mono Finset.subset_union_left)) le_rfl
    · grw [dist_eq_excess_add_excess, excess_eq_zero₂.2 (D_le_boxes all), zero_add, ← n']; exact excess_mono₃ (inf_le_inf_left _ (Finset.inf_mono Finset.subset_union_right)) le_rfl
  exact ⟨M, rank, sup, inf, gen, D⟩

theorem Matches.meet (h : Matches T T' U U') {E E'} (m : Meet (T.sub E) (T'.sub E')) : Meet (U.sub E) (U'.sub E') := by
  obtain ⟨M, rank, sup, inf, gen, -⟩ := h.exists_rel
  replace gen (A B) : M ((T.sub E).K A ⊓ (T'.sub E').K B) ((U.sub E).K A ⊓ (U'.sub E').K B) := gen (.inl (E + A)) (.inl (E' + B))
  refine m.of_boxes h.disjoint' (by simp [h.width]) (by simp [h.width']) fun s => (rank ?_).ge
  induction s using Finset.cons_induction with
  | empty => simpa only [boxes, Finset.inf_empty, inf_top_eq] using gen 0 0
  | cons a s _ ih => simp only [boxes, Finset.inf_cons, inf_left_comm _ (Frame.box ..)]; exact inf (sup (gen ..) (gen ..)) ih

theorem Matches.transfer (h : Matches T T' U U') (c : Cross T T') (b : Bezout T T') : Cross U U' ∧ Bezout U U' := by
  have p := mul_pos T.unit_pos T'.unit_pos; have q := mul_pos U.unit_pos U'.unit_pos
  obtain ⟨M, rank, sup, inf, gen, D⟩ := h.exists_rel
  have le {X Y X' Y'} (m : M X Y) (m' : M X' Y') (l : X ≤ X') : Y ≤ Y' := inf_eq_left.1 <| eq_of_le_of_rk_le inf_le_left <|
    (div_le_div_iff_of_pos_right q).1 (by rw [rank (inf m m'), rank m, inf_of_le_left l])
  refine ⟨⟨fun ψ => ?_, fun {ψ a b} x y l => ?_⟩, fun ψ φ l => ?_⟩
  · rw [(div_eq_iff q.ne').1 (rank (D ψ)), c.rk_D, mul_div_cancel_left₀ _ p.ne', h.width, h.width', mul_comm]
  · refine (le (D ψ) (sup (gen (.inr a) (.inl 0)) (gen (.inl 0) (.inr b))) ((le_inf (c.box x y l) (T.D_le ..)).trans ?_)).trans (sup_le_sup inf_le_left inf_le_right)
    rw [sup_inf_eq (T.on_I a) (T.on_K 0) (On.compl (T'.on_I b) h.disjoint) (On.compl (T'.on_K 0) h.disjoint), inf_of_le_left (T.I_le a), inf_of_le_left (T'.I_le b)]; rfl
  · rw [h.width] at l ⊢
    exact le_trans (le_inf inf_le_left (inf_le_inf_right _ ((U.D_le ..).trans inf_le_left)))
      (le (inf (D _) (gen (.inl 0) (.inr (2 * T.width)))) (sup (D ψ) (D φ)) ((inf_le_inf_left _ inf_le_right).trans (b l)))

end Flagged
end Grand.Line
