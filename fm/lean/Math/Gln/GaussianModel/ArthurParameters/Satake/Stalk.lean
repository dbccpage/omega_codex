import Gln.GaussianModel.ArthurParameters.Satake.Cellular

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open Classical
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype I] [DecidableEq I] {M : Obj C I} {deg : I → ℤ} {d : ℤ} {y : C.AffWeyl} {s : C.Node}
  {u w : List C.Node}

def birkhoff : Half C where
  S b := b.Pos
  neg := by simp
  h x := x.length
  lt {x b} p q := by simpa [bruhat, mul_assoc] using bruhat.lt (x := x * b.refl) (b := -b) (by simpa [bruhat]) (by simpa [mul_smul])

def cell (y : C.AffWeyl) : Frac ι := ∏ᶠ a ∈ y⁻¹.inversions, root a

theorem cell_mem (y : C.AffWeyl) : cell y ∈ forms ι y.length ∧ cell y ≠ 0 := by
  rw [cell, finprod_mem_eq_finite_toFinset_prod _ y⁻¹.finite_inversions, ← y.length_inv, AffWeyl.length, Set.ncard_eq_toFinset_card _ y⁻¹.finite_inversions]
  exact ⟨by simpa using SetLike.prod_mem_graded (forms ι) (fun _ => 1) root (F := y⁻¹.finite_inversions.toFinset) fun a _ => root_mem a, by simp [Finset.prod_eq_zero_iff]⟩

theorem cell_one : cell (1 : C.AffWeyl) = 1 := by simp [cell, AffWeyl.inversions]

theorem cell_up (p : birkhoff.Low s y) : cell (s.refl * y) = root s.aff * s.refl • cell y ∧ (s.refl * y).length = y.length + 1 := by
  refine ⟨?_, by rw [← AffWeyl.length_inv]; simpa using AffWeyl.length_up p⟩
  rw [cell, _root_.mul_inv_rev, AffRoot.refl_inv, AffWeyl.inversions_up p, finprod_mem_insert _ (by simp [AffWeyl.inversions])
    (y⁻¹.finite_inversions.preimage (MulAction.injective _).injOn), cell]
  refine congrArg _ (.trans ?_ ((MulDistribMulAction.toMonoidHom _ s.refl).map_finprod_mem _ y⁻¹.finite_inversions).symm)
  exact finprod_mem_eq_of_bijOn _ (MulAction.bijective s.refl).bijOn_preimage (by simp)

theorem cell_inv (y : C.AffWeyl) : y • cell y⁻¹ = (-1 : ℂ) ^ y.length • cell y := by
  simp only [cell, inv_inv, finprod_mem_eq_finite_toFinset_prod _ (AffWeyl.finite_inversions _), Finset.smul_prod', AffWeyl.length,
    Set.ncard_eq_toFinset_card _ y.finite_inversions]
  rw [← Finset.prod_equiv ((MulAction.toPerm y).trans (.neg _)) (s := y.finite_inversions.toFinset) (t := y⁻¹.finite_inversions.toFinset)
    (by simp [AffWeyl.inversions, and_comm]) fun _ _ => rfl]
  simp [Finset.prod_neg, Algebra.smul_def, ← mul_assoc, ← mul_pow]

theorem Obj.swap_mem {a v} (m : v ∈ (M.cons a).L d) : (fun x => a.refl • v (!x.1, x.2)) ∈ (M.cons a).L d := by
  obtain ⟨v, p, z, q, rfl⟩ := exists_up m
  exact Obj.congr (i := d) (sub_mem (up_mem a p) (left _ (root_mem a) (up_mem a q))) (by simp [sub_eq_add_neg])

theorem HasTriangularCoords.cell_mem (f : HasTriangularCoords M deg bruhat) {v} (m : v ∈ M.L d) (le : ∀ i, v i ≠ 0 → bruhat.ReflectionOrder y (M.ep i)) :
    (fun i => if M.ep i = y then cell y * v i else 0) ∈ M.L (d + y.length) := by
  obtain ⟨x, rfl⟩ := inv_surjective y
  induction x using AffWeyl.induction generalizing I d with
  | one => exact Obj.congr m (fun i => by by_cases z : v i = 0; simp [z]; simp [← (le i z).lt.resolve_right (by simp [bruhat]), cell_one]) (by simp)
  | step x s pos ih =>
    rw [_root_.mul_inv_rev, AffRoot.refl_inv] at le ⊢
    obtain ⟨z, m, p, q⟩ := f.exists_lower (bruhat.low_mul.2 (by simpa [Half.Low, bruhat])) m le
    rw [refl_mul_refl] at p q
    have up := cell_up (s := s) (y := x⁻¹) (by simpa [Half.Low, birkhoff])
    refine Obj.congr (neg_mem ((Obj.mem_cons M).1 (Obj.swap_mem (ih (f.cons s) m p))).1) (fun i => ?_) (by rw [up.2]; omega)
    by_cases e : M.ep i = s.refl * x⁻¹
    · simp [e, q (true, i) (by simp [e]), up.1]; ring
    · simp [e]; exact fun z => (e (by simp [← z])).elim

theorem cell_coord {deg V} (c : Coords (H w) deg V) (t : ∀ k i, V k i ≠ 0 → birkhoff.ReflectionOrder ((H w).ep i) ((H w).ep k)) (k) {v} (m : v ∈ (H w).L d) :
    (∑ i, if (H w).ep i = (H w).ep k then cell ((H w).ep k) * (H w).ep k • V k i * v i else 0) ∈ forms ι (d + ((H w).ep k).length - deg k) := by
  let z (x : Sub w.reverse) := euler w.reverse x.1 * V k (Sub.reverse.symm x)
  have mz : z ∈ (H w.reverse).L (w.length - deg k) := mem_of_integral fun j => mirror.surjective.forall.2 fun v m => by
    convert c.mem.1 (mirror_mem.1 m) k using 2
    · simp; ring
    exact (Fintype.sum_equiv Sub.reverse _ _ (by simp [z, Obj.rv, wordOf_endpoint, mul_assoc])).symm
  obtain ⟨z', mz, p, q⟩ := (triangularCoordinates_word bruhat _).exists_lead (y := ((H w).ep k)⁻¹) mz <| Sub.reverse.surjective.forall.2 fun i ne le => by
    have p := (t k i (by simpa [z] using ne)).lt; have q := le.lt
    simp [wordOf_endpoint, bruhat, birkhoff] at p q ⊢; grind
  convert Submodule.smul_mem _ ((-1 : ℂ) ^ ((H w).ep k).length) (smul_mem_forms ((H w).ep k)
    (integral_mem (mul_mem_word ((triangularCoordinates_word bruhat _).cell_mem mz p) (mirror_mem.2 m) rfl))) using 2
  · simp; ring
  simp only [integral_apply, Finset.smul_sum]
  refine Fintype.sum_equiv Sub.reverse _ _ fun i => ?_
  have r : (H w.reverse).ep i.reverse = ((H w).ep i)⁻¹ := by simp [wordOf_endpoint]
  split_ifs with e <;> simp only [Pi.mul_apply, r, _root_.inv_inj, e, ite_true, ite_false, zero_mul, zero_div, smul_zero]
  rw [q _ (by rw [r, e]), mul_comm (cell _⁻¹)]
  simp [z, mul_assoc, cell_inv, smul_smul, ← mul_pow, ← e, wordOf_endpoint]; ring

theorem exists_cell_mul (y) {v} (m : v ∈ (H w).L d) :
    ∃ z ∈ (H w).L (d + y.length), (∀ i, z i ≠ 0 → birkhoff.ReflectionOrder y ((H w).ep i)) ∧ ∀ i, (H w).ep i = y → z i = cell y * v i := by
  obtain ⟨V, c, t⟩ := triangularCoordinates_word birkhoff w
  obtain ⟨U, tu, vu, uv⟩ := c.exists_inv (p := fun k i => birkhoff.ReflectionOrder ((H w).ep i) ((H w).ep k)) (fun _ => .refl) (fun p q => q.trans p) t
  refine ⟨_, sum_mem (t := {k | (H w).ep k = y}) fun k e => Obj.left _ (cell_coord c t k m) (c.basis vu k) (by simp_all), fun i ne => ?_, fun i e => ?_⟩
  · obtain ⟨k, e, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Finset.sum_apply (M := fun _ => Frac ι) .. ▸ ne)
    exact (Finset.mem_filter.1 e).2 ▸ tu i k (right_ne_zero_of_smul (right_ne_zero_of_mul ne))
  trans ∑ j, (if (H w).ep j = y then cell y * v j else 0) * y • (U * V) i j
  · simp only [Finset.sum_apply, mul_apply, Finset.smul_sum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; simp only [Finset.sum_filter]; congr! 2 with j _ k
    by_cases a : (H w).ep k = y <;> by_cases b : (H w).ep j = y <;> simp [a, b, e, smul_eq_zero_iff_eq]
    · ring
    by_contra! n; exact a ((e ▸ tu i k n.2.1).antisymm (b ▸ t k j n.2.2))
  · simp [uv, one_apply, e]

theorem exists_div_cell {z} (m : z ∈ (H w).L d) (le : ∀ i, z i ≠ 0 → birkhoff.ReflectionOrder ((H w).ep i) y → (H w).ep i = y) :
    ∃ v ∈ (H w).L (d - y.length), ∀ i, (H w).ep i = y → z i = cell y * v i := by
  induction w generalizing y d with
  | nil => obtain rfl | ne := eq_or_ne 1 y; exacts [⟨z, by simpa, by simp [cell_one]⟩, ⟨0, zero_mem _, fun _ e => (ne e).elim⟩]
  | cons s w ih =>
  have S := Same.word Node.aff s w
  have supp {y} {z : Bool × Sub w → Frac ι} (l : birkhoff.Low s y) (le : ∀ i, z i ≠ 0 → birkhoff.ReflectionOrder y (((H w).cons s.aff).ep i)) {i} (n : ¬birkhoff.ReflectionOrder y ((H w).ep i)) (b) :
    z (b, i) = (0 : Frac ι) := by_contra fun ne => n ((l.le_step b).1 (le _ ne))
  have low {y d z} (l : birkhoff.Low s y) (m : z ∈ ((H w).cons s.aff).L d) (le : ∀ i, z i ≠ 0 → birkhoff.ReflectionOrder y (((H w).cons s.aff).ep i)) :
      ∃ v ∈ ((H w).cons s.aff).L (d - y.length), ∀ i, ((H w).cons s.aff).ep i = y → z i = cell y * v i := by
    obtain ⟨v, mv, ev⟩ := ih ((Obj.mem_cons _).1 m).1 fun i ne p => p.antisymm ((l.le_step false).1 (le _ ne))
    obtain ⟨z', mz, p, q⟩ := exists_cell_mul y (S.symm.mem.1 (Obj.up_mem s.aff mv))
    simp only [Sub.cons.surjective.forall, S.ep, Equiv.symm_apply_apply] at p q
    obtain ⟨a, b⟩ := (Obj.mem_cons _).1 (sub_mem m (S.mem.1 (sub_add_cancel d _ ▸ mz)))
    have b := Submodule.smul_mem _ (2⁻¹ : ℂ) b
    obtain ⟨v', mv', ev'⟩ := ih (y := s.refl * y) (add_mem a (sub_mem (Obj.right _ (root_mem (y⁻¹ • s.aff)) b) (Obj.left _ (root_mem s.aff) b))) fun i ne k => by
      have p : birkhoff.ReflectionOrder y ((H w).ep i) := by_contra fun n => ne (by simp [supp l le n, supp l p n])
      have q : (H w).ep i ≠ y := fun e => ne (by simp [e, q (false, i) (by simpa), ev i e])
      obtain e | e | e := k.coset s
      exacts [e, (q (mul_left_cancel e.2).symm).elim, by have := p.coset s; rw [refl_mul_refl] at e; grind only]
    rw [(cell_up l).1] at ev'; rw [(cell_up l).2] at mv'
    refine ⟨Obj.up s.aff v + fun x => bif x.1 then root s.aff * s.refl • -v' x.2 else 0, add_mem (Obj.up_mem _ mv) ((Obj.mem_cons _).2 ⟨zero_mem _,
      Obj.congr (neg_mem mv') (by simp [neg_div])⟩), ?_⟩
    rintro ⟨_ | _, i⟩ e
    · simpa using ev i (by simpa using e)
    have k : (H w).ep i = s.refl * y := by simp [← e]
    have := congr(s.refl • $(ev' i k))
    simp [k, mul_smul, smul_sub, q _ e, mul_div_cancel₀, Algebra.smul_def (R := ℂ), -map_sub, -map_inv₀, div_neg] at this ⊢
    rw [map_inv₀, map_ofNat, mul_left_comm, mul_div_cancel₀ _ (root_ne_zero _)] at this; linear_combination this
  obtain ⟨z', m, le, eq⟩ := (triangularCoordinates_word birkhoff _).exists_lead m le
  simp only [Sub.cons.surjective.forall, S.ep] at le eq ⊢
  have m := S.mem.1 m
  by_cases l : birkhoff.Low s y
  · obtain ⟨v, m, e⟩ := low l m le; exact ⟨_, S.symm.mem.1 m, fun i k => (eq i k).symm.trans (e i k)⟩
  obtain ⟨y, rfl⟩ := mul_left_surjective s.refl y
  rw [Half.low_mul, not_not] at l
  obtain ⟨v, mv, e⟩ := low l (Obj.up_mem _ ((Obj.mem_cons _).1 m).2) fun i ne => (l.le_step _).2 <| by_contra fun n => ne (by
    simp [supp l (fun i ne => l.le.trans (le i ne)) n])
  refine ⟨_, S.symm.mem.1 (Obj.congr (Obj.swap_mem mv) (fun _ => rfl) (by rw [(cell_up l).2]; omega)), fun ⟨b, i⟩ k => ?_⟩
  have o : ((H w).cons s.aff).ep (!b, i) = y := mul_left_cancel (a := s.refl) (by cases b <;> simpa using k)
  have z : z' (.cons (!b, i)) = 0 := by_contra fun ne => birkhoff.low_mul.1 (l.le.antisymm (o ▸ le _ ne :) ▸ l) l
  rw [← eq _ k, (cell_up l).1, Equiv.symm_apply_apply, mul_assoc, ← smul_mul', ← e _ o]
  cases b <;> simp at z <;> simp [z, mul_div_cancel₀]

def excess (x : Sub w) : ℤ := birkhoff.codim w x.1 - (walk w x.1).length

variable (w) in
structure Stalks where
  (P c : Sub w → Sub w → Frac ι)
  P_mem (j) : P j ∈ (H w).L (excess j)
  c_mem (j) : c j ∈ (H w).L (w.length - excess j)
  supp (j x) : c j x ≠ 0 → walk w x.1 = walk w j.1
  sum (x x' : Sub w) : ∑ j : Sub w with walk w j.1 = walk w x.1, P j x * c j x' = if x = x' then euler w x.1 else 0
  dual (j k : Sub w) : walk w j.1 = walk w k.1 → integral w (c j * P k) = if j = k then 1 else 0

theorem nonempty_stalks (w : List C.Node) : Nonempty (Stalks w) := by
  obtain ⟨V, c, t⟩ := triangularCoordinates_word birkhoff w
  obtain ⟨U, tu, vu, uv⟩ := c.exists_inv (p := fun k i => birkhoff.ReflectionOrder ((H w).ep i) ((H w).ep k)) (fun _ => .refl) (fun p q => q.trans p) t
  choose P m e using fun j => exists_div_cell (c.basis vu j) fun i ne p => p.antisymm (tu i j (right_ne_zero_of_smul ne))
  have coord := @cell_coord _ _ _ _ (c := c) (t := t)
  simp only [wordOf_endpoint] at t tu m e coord
  refine ⟨P, fun j x => if walk w x.1 = walk w j.1 then euler w x.1 * (cell (walk w j.1) * walk w j.1 • V j x) else 0, m,
    fun j => mem_of_integral fun d v m => ?_, fun _ _ ne => (ite_ne_right_iff.1 ne).1, fun x x' => ?_, fun j k h => ?_⟩
  · convert coord _ j m using 2
    exacts [by simp [excess]; ring, Finset.sum_congr rfl fun x _ => by simp [ite_div, mul_assoc]]
  · trans if walk w x'.1 = walk w x.1 then euler w x'.1 * walk w x.1 • (U * V) x x' else 0
    swap; · by_cases h : x = x' <;> simp [uv, h, one_apply]
    split_ifs with h
    swap; · exact Finset.sum_eq_zero (by simp +contextual [h])
    simp only [Finset.sum_filter, mul_apply, Finset.smul_sum, Finset.mul_sum, h]; congr! 1 with j
    by_cases a : walk w j.1 = walk w x.1 <;> simp [a, smul_eq_zero_iff_eq]
    · rw [e j x a.symm, ← a]; ring
    by_contra! n; exact a ((tu x j n.1).antisymm ((congrArg (birkhoff.ReflectionOrder · _) h).mp (t j x' n.2)))
  · trans walk w j.1 • (V * U) j k
    swap; · simp [vu, one_apply]
    simp only [integral_apply, mul_apply, Finset.smul_sum]; congr! 1 with x
    by_cases a : walk w x.1 = walk w j.1 <;> simp [a, smul_eq_zero_iff_eq, mul_assoc]
    · have := e k x (a.trans h); simp only [walk] at a h; rw [a, ← h] at this; rw [this]; ring
    by_contra! n; exact a ((t j x n.1).antisymm ((congrArg (birkhoff.ReflectionOrder · _) h).mpr (tu x k n.2)))

def stalks (w : List C.Node) : Stalks w := (nonempty_stalks w).some

theorem Stalks.expand (S : Stalks w) (v : Sub w → Frac ι) (x) : v x = ∑ j : Sub w with walk w j.1 = walk w x.1, integral w (S.c j * v) * S.P j x := by
  simp only [integral_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  trans ∑ x', (∑ j : Sub w with walk w j.1 = walk w x.1, S.P j x * S.c j x') * (v x' / euler w x'.1)
  · simp [S.sum, mul_div_cancel₀]
  simp only [Finset.sum_mul, Pi.mul_apply]; congr! 2; ring

def ch (q : ℕ) (y : C.AffWeyl) (u : List C.Node) (_ : ℤ) (a : Mat u u) : ℂ :=
  ∑ j : Sub u with walk u j.1 = y, (q : ℂ) ^ excess j * origin (integral u ((stalks u).c j * a *ᵥ (stalks u).P j))

theorem isCyclic_character {q : ℕ} (ne : q ≠ 0) (y : C.AffWeyl) : IsCyclic q (ch q y) := by
  have mem {u w : List C.Node} {d a} (h : IsHom (H u) (H w) d a) (j k) := integral_mem (mul_mem_word ((stalks w).c_mem j) (h.maps ((stalks u).P_mem k)) rfl)
  have key {u w : List C.Node} {i j d a b} (p : IsHom (H u) (H w) i a) (h : IsHom (H w) (H u) j b) : ch q y w d (a * b) = ∑ j : Sub w with walk w j.1 = y,
      ∑ k : Sub u with walk u k.1 = y, (q : ℂ) ^ excess j * (origin (integral u ((stalks u).c k * b *ᵥ (stalks w).P j)) * origin (integral w ((stalks w).c j * a *ᵥ (stalks u).P k))) := by
    refine Finset.sum_congr rfl fun j e => ?_
    simp only [← origin_mul (mem h ..) (mem p ..), ← Finset.mul_sum, ← map_sum, ← mulVec_mulVec, ← smul_eq_mul (integral u _), ← map_smul]
    congr 3; ext x
    by_cases z : (stalks w).c j x = 0
    · simp [z]
    generalize b *ᵥ _ = v
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, mulVec, dotProduct, Finset.mul_sum, smul_eq_mul]; rw [Finset.sum_comm]; congr! 1 with x'
    by_cases z' : a x x' = 0
    · simp [z']
    rw [(stalks u).expand v x', show walk u x'.1 = y by rw [← (Finset.mem_filter.1 e).2, ← (stalks w).supp j x z]; simpa [wordOf_endpoint] using (p.ep x x' z').symm]
    simp only [Finset.mul_sum]; congr! 1; ring
  refine ⟨fun c _ _ => by simp [ch, add_mulVec, smul_mulVec, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm c], fun {u w i j a b} p h => ?_⟩
  rw [key p h, key h p, Finset.sum_comm]; simp only [Finset.smul_sum]; congr! 2 with k _ j
  by_cases e : excess j = i + excess k
  · rw [e, zpow_add₀ (by simpa), smul_eq_mul]; ring
  · simp [origin_eq_zero (mem p j k) (by omega)]

theorem character_one₃ (q : ℕ) : ch q y u d 1 = ∑ j : Sub u with walk u j.1 = y, (q : ℂ) ^ excess j := by simp [ch, Stalks.dual]

theorem stalkCharacter_nil (q : ℕ) : ch q y [] d 1 = if y = 1 then 1 else 0 := by rw [character_one₃, Finset.sum_filter]; simp [excess, Half.codim, eq_comm]

theorem stalkCharacter_cons {q : ℕ} (ne : q ≠ 0) : ch q y (s :: u) d 1 =
    if (y⁻¹ • s.aff).Pos then ch q y u d 1 + q * ch q (s.refl * y) u d 1 else q * ch q y u d 1 + ch q (s.refl * y) u d 1 := by
  have ne : (q : ℂ) ≠ 0 := by simpa
  have e (x : C.AffWeyl) : s.aff.refl * x = y ↔ x = s.aff.refl * y := by rw [← eq_inv_mul_iff_mul_eq, AffRoot.refl_inv]
  simp only [character_one₃, Finset.sum_filter, Sub.sum_cons, Finset.mul_sum]
  split_ifs with l
  · have l : birkhoff.Low s y := l
    simp +contextual [excess, Half.codim, e, l, (cell_up l).2, ← sub_sub, zpow_sub_one₀ ne, mul_left_comm (q : ℂ), ne]
  · have l : ¬birkhoff.Low s y := l
    have := (cell_up (birkhoff.low_mul.2 l)).2; rw [refl_mul_refl] at this
    simp +contextual [excess, Half.codim, e, l, this]
    simp [← sub_sub, zpow_sub_one₀ ne, mul_left_comm (q : ℂ), ne]

theorem IsPrimitive.flip {x : Mat u u} (h : IsPrimitive x) : IsPrimitive (flip x) where
  hom := h.hom.flip.cast
  idem := by rw [← flip_mul, h.idem]
  scalar p := (h.scalar p.flip.cast).imp fun c e => by simpa [flip_mul, flip_smul, mul_assoc] using congr(Satake.flip $e)
  negative p lt := by simpa [flip_mul, mul_assoc, show Satake.flip (0 : Mat u u) = 0 by ext; simp [Satake.flip]] using congr(Satake.flip $(h.negative p.flip (by omega)))

theorem IsPrimitive.dual {x : Mat u u} (h : IsPrimitive x) : IsPrimitive (dual x) := by
  have k := h.hom.keeps
  have key {d ψ} (p : IsHom (H u) (H u) d ψ) : Satake.dual x * Satake.dual ψ * Satake.dual x = Satake.dual (x * ψ * x) := by
    rw [dual_mul (k.mul p.keeps) k, dual_mul k p.keeps, mul_assoc]
  refine ⟨h.hom.dual.cast, by rw [← dual_mul k k, h.idem], fun q => ?_, fun q lt => ?_⟩ <;> obtain ⟨ψ, p, rfl⟩ := q.exists_dual <;> rw [key p]
  exacts [(h.scalar p.cast).imp fun c e => by rw [e, dual_smul], by rw [h.negative p (by omega)]; ext; simp [Satake.dual, Satake.flip]]

end ArthurParameters.Satake
