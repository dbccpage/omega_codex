import Gln.GaussianModel.ArthurParameters.Satake.Defs
import Gln.GaussianModel.ArthurParameters.Satake.DivisorDuality
import Gln.GaussianModel.ArthurParameters.Satake.TriangularCoordinates

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
variable {ι I J X : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [AddCommGroup X] [Module ℂ X]
  {M : Obj C I} {N : Obj C J} {deg : I → ℤ} {deg' : J → ℤ} {O : Half C} {d : ℤ} {x y : C.AffWeyl} {s : C.Node}

theorem Half.ReflectionOrder.antisymm (p : O.ReflectionOrder x y) (q : O.ReflectionOrder y x) : x = y := by have := p.lt; have := q.lt; grind

theorem exists_ne_of_mulVec {A : Matrix J I (Frac ι)} {v j} (h : (A *ᵥ v) j ≠ 0) : ∃ i, A j i ≠ 0 ∧ v i ≠ 0 := by
  simpa using Finset.exists_ne_zero_of_sum_ne_zero h

theorem HasTriangularCoords.exists_lead (f : HasTriangularCoords M deg O) {v} (m : v ∈ M.L d) (min : ∀ i, v i ≠ 0 → O.ReflectionOrder (M.ep i) y → M.ep i = y) :
    ∃ v' ∈ M.L d, (∀ i, v' i ≠ 0 → O.ReflectionOrder y (M.ep i)) ∧ ∀ i, M.ep i = y → v' i = v i := by
  classical
  obtain ⟨V, c, t⟩ := f
  obtain ⟨U, u, vu, uv⟩ := c.exists_inv (p := fun k i => O.ReflectionOrder (M.ep i) (M.ep k)) (fun _ => .refl) (fun p q => q.trans p) t
  refine ⟨fun i => M.ep i • (U *ᵥ fun k => if M.ep k = y then (V *ᵥ M.rv v) k else 0) i, c.mem.2 fun k => ?_, fun i ne => ?_, fun i e => ?_⟩
  · have (z : I → Frac ι) : M.rv (fun i => M.ep i • z i) = z := by ext; simp [Obj.rv]
    rw [this, mulVec_mulVec, vu, one_mulVec]; split_ifs
    exacts [c.mem.1 m k, zero_mem _]
  · obtain ⟨k, p, q⟩ := exists_ne_of_mulVec (right_ne_zero_of_smul ne)
    exact (ite_ne_right_iff.1 q).1 ▸ u i k p
  · refine (smul_eq_iff_eq_inv_smul _).2 (.trans ?_ (show (U *ᵥ V *ᵥ M.rv v) i = M.rv v i by simp [uv]))
    refine Finset.sum_congr rfl fun k _ => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun p => ite_eq_left_iff.2 fun ne => by_contra fun q => ne ?_)
    obtain ⟨j, q, z⟩ := exists_ne_of_mulVec (Ne.symm q)
    have p := e ▸ u i k p
    exact p.antisymm (min j (right_ne_zero_of_smul z) ((t k j q).trans p) ▸ t k j q)

theorem Half.Low.le_step (l : O.Low s x) (b) : O.ReflectionOrder x (step s.aff b * y) ↔ O.ReflectionOrder x y := by
  cases b
  exacts [by simp, ⟨fun h => by simpa using h.mul l, (·.mul l)⟩]

theorem HasTriangularCoords.exists_lower (f : HasTriangularCoords M deg O) (l : O.Low s x) {b} (m : b ∈ M.L d) (h : ∀ i, b i ≠ 0 → O.ReflectionOrder x (M.ep i)) :
    ∃ v ∈ (M.cons s.aff).L (d + 1), (∀ i, v i ≠ 0 → O.ReflectionOrder (s.refl * x) ((M.cons s.aff).ep i)) ∧
      ∀ i, (M.cons s.aff).ep i = s.refl * x → v i = root s.aff * Obj.up s.aff b i := by
  have m := Submodule.smul_mem _ (2⁻¹ : ℂ) (Obj.up_mem s.aff m)
  obtain ⟨v, m, p, q⟩ := (f.cons s).exists_lead (y := s.refl * x) (d := d + 1) (sub_mem (Obj.left _ (root_mem s.aff) m) (Obj.right _ (root_mem (x⁻¹ • s.aff)) m))
    fun i ne le => by
      have p : O.ReflectionOrder x ((M.cons s.aff).ep i) := (l.le_step _).2 (h _ fun z => ne (by simp [z]))
      have q : (M.cons s.aff).ep i ≠ x := fun z => ne (by simp [-Obj.cons_ep, z])
      generalize (M.cons s.aff).ep i = y at p q le
      obtain e | e | e := le.coset s
      · exact e
      · exact (q (mul_left_cancel e.2).symm).elim
      · have := p.coset s; rw [refl_mul_refl] at e; grind
  exact ⟨v, m, p, fun i e => by simp [-Obj.cons_ep, q i e, e, mul_smul]; module⟩

variable (O M N) in
def Onto (π : Matrix J I (Frac ι)) : Prop := ∀ y d, ∀ v' ∈ N.L d, (∀ j, v' j ≠ 0 → O.ReflectionOrder y (N.ep j)) →
  ∃ v ∈ M.L d, (∀ i, v i ≠ 0 → O.ReflectionOrder y (M.ep i)) ∧ ∀ j, N.ep j = y → (π *ᵥ v) j = v' j

variable {π : Matrix J I (Frac ι)}

theorem Onto.exact (o : Onto M N O π) (h : IsHom M N 0 π) (f : HasTriangularCoords N deg' O) {v'} (m : v' ∈ N.L d) (le : ∀ j, v' j ≠ 0 → O.ReflectionOrder x (N.ep j)) :
    ∃ v ∈ M.L d, (∀ i, v i ≠ 0 → O.ReflectionOrder x (M.ep i)) ∧ π *ᵥ v = v' := by
  induction e : {j | ∃ i, v' i ≠ 0 ∧ O.ReflectionOrder (N.ep i) (N.ep j)} using WellFoundedLT.induction generalizing v' with | _ S ih
  subst e
  by_cases! z : ∀ j, v' j = 0
  · exact ⟨0, zero_mem _, by simp, by simp [funext_iff, z]⟩
  obtain ⟨k, ne, min⟩ := Set.exists_min_image {j | v' j ≠ 0} (fun j => O.h (N.ep j)) (Set.toFinite _) z
  have min (j) (p : v' j ≠ 0) (q : O.ReflectionOrder (N.ep j) (N.ep k)) := q.lt.resolve_right (min j p).not_gt
  obtain ⟨z, mz, pz, qz⟩ := f.exists_lead m min
  obtain ⟨v, mv, p, q⟩ := o _ _ z mz pz
  have supp (j) (n : (v' - π *ᵥ v) j ≠ 0) : ∃ i, v' i ≠ 0 ∧ O.ReflectionOrder (N.ep i) (N.ep j) := by
    by_cases z : v' j = 0
    · obtain ⟨i, a, b⟩ := exists_ne_of_mulVec (show (π *ᵥ v) j ≠ 0 by simpa [z] using n)
      exact ⟨k, ne, h.ep j i a ▸ p i b⟩
    · exact ⟨j, z, .refl⟩
  obtain ⟨w, mw, a, b⟩ := ih {j | ∃ i, (v' - π *ᵥ v) i ≠ 0 ∧ O.ReflectionOrder (N.ep i) (N.ep j)} ⟨fun j ⟨i, n, l⟩ => let ⟨i', a, b⟩ := supp i n; ⟨i', a, b.trans l⟩, fun sub => by
      obtain ⟨j, n, l⟩ := sub ⟨k, ne, .refl⟩
      obtain ⟨i, a, b⟩ := supp j n
      have e := l.antisymm (min i a (b.trans l) ▸ b)
      simp [q j e, qz j e] at n⟩ (sub_mem m (h.mem mv)) (fun j n => let ⟨i, a, b⟩ := supp j n; (le i a).trans b) rfl
  exact ⟨w + v, add_mem mw mv, fun i n => by by_cases z : w i = 0; exacts [(le k ne).trans (p i (by simpa [z] using n)), a i z], by simp [mulVec_add, b]⟩

theorem Onto.cons (o : Onto M N O π) (h : IsHom M N 0 π) (f : HasTriangularCoords M deg O) (f' : HasTriangularCoords N deg' O) (s : C.Node) :
    Onto (M.cons s.aff) (N.cons s.aff) O (whisker s.aff π) := fun y d v' m le => by
  obtain ⟨p, q⟩ := (Obj.mem_cons N).1 m
  have diff {x} (l : O.Low s x) (k : O.ReflectionOrder x y) := o.exact h f' q fun j ne => by
    obtain ⟨b, ne⟩ : ∃ b, v' (b, j) ≠ 0 := by by_contra! z; simp [z] at ne
    exact (l.le_step b).1 (k.trans (le _ ne))
  by_cases l : O.Low s y
  · obtain ⟨a, ma, pa, ea⟩ := o.exact h f' p fun j ne => (l.le_step false).1 (le _ ne)
    obtain ⟨b, mb, pb, eb⟩ := diff l .refl
    refine ⟨fun i => Obj.up s.aff (bif i.1 then a - root s.aff • b else a) i, (Obj.mem_cons M).2 ⟨Obj.congr ma (by simp), Obj.congr mb (by simp [smul_sub])⟩,
      fun ⟨c, i⟩ ne => (l.le_step c).2 (by_contra fun n => ne (by cases c <;> simp [of_not_not (mt (pa i) n), of_not_not (mt (pb i) n)])), fun ⟨c, j⟩ _ => ?_⟩
    have := congrFun (whisker_up s.aff π (bif c then a - root s.aff • b else a)) (c, j)
    rw [whisker_mulVec] at this ⊢
    refine this.trans ?_
    cases c <;> simp [mulVec_sub, mulVec_smul, ea, eb, -smul_mul', -smul_div, mul_div_cancel₀, -map_sub]
  · have l := O.low_mul.2 l
    have k : O.ReflectionOrder (s.refl * y) y := by simpa using l.le
    obtain ⟨b, mb, pb, eb⟩ := diff l k
    obtain ⟨v, m, p, q⟩ := f.exists_lower l mb pb
    rw [refl_mul_refl] at p q
    refine ⟨v, by simpa using m, p, fun j e => .trans (b := (whisker s.aff π *ᵥ (root s.aff • Obj.up s.aff b)) j) (Finset.sum_congr rfl fun i _ => ?_) ?_⟩
    · exact mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => q i (((h.whisker _).ep j i ne).symm.trans e))
    have z : v' (!j.1, j.2) = 0 := by_contra fun ne => by
      have := k.antisymm (by convert le _ ne using 1; obtain ⟨_ | _, j⟩ := j <;> simp [← e])
      exact O.low_mul.1 l (this ▸ l)
    rw [mulVec_smul, whisker_up, eb]
    obtain ⟨_ | _, j⟩ := j <;> simp at z <;> simp [z, mul_div_cancel₀]

def bruhat : Half C where
  S b := ¬b.Pos
  neg := by simp
  h x := -x.length
  lt {x b} n p := by
    obtain ⟨l, rfl, e⟩ := x.exists_reduced
    obtain ⟨l₁, j, l₂, rfl, k⟩ := exchange (s := Node.refl) Node.smul_pos (AffRoot.neg_pos.2 n) (l := l) (by simpa)
    have le (l : List C.Node) : (l.map Node.refl).prod.length ≤ l.length := by
      induction l with
      | nil => simp
      | cons s l ih => have := s.refl.length_mul_le (l.map Node.refl).prod; simp at this ⊢; omega
    have : ((l₁ ++ j :: l₂).map Node.refl).prod * b.refl = ((l₁ ++ l₂).map Node.refl).prod := by
      have : j.refl = _ := congr(AffRoot.refl $k).symm
      simp [this, AffRoot.refl_smul, mul_assoc]
    rw [this, ← e]; have := le (l₁ ++ l₂); simp at this ⊢; omega

theorem Onto.exists_lift (o : Onto M N bruhat π) (h : IsHom M N 0 π) (f : HasTriangularCoords M deg bruhat) (f' : HasTriangularCoords N deg' bruhat) {u φ}
    (k : IsHom (H u) N d φ) : ∃ ψ, IsHom (H u) M d ψ ∧ π * ψ = φ := by
  induction u generalizing I J d with
  | nil =>
    obtain ⟨v, m, p, e⟩ := o.exact (x := 1) h f' (k.maps (const_mem_word one_mem_forms [])) fun j ne =>
      let ⟨i, n, _⟩ := exists_ne_of_mulVec ne; k.ep j i n ▸ .refl
    refine ⟨.of fun i _ => v i, ⟨fun i _ ne => ((p i ne).lt.resolve_right (by simp [bruhat])).symm,
      fun a => Obj.congr (M.left' (word_forms a default) m) (by simp [mulVec, dotProduct, mul_comm])⟩, ?_⟩
    ext j i; simpa [mulVec, dotProduct, mul_apply, Unique.eq_default i] using congrFun e j
  | cons s u ih =>
    obtain ⟨ψ, p, e⟩ := ih (o.cons h f f' s) (h.whisker _) (f.cons s) (f'.cons s) (isHom_adjoint.2 (k.submatrix (.word ..) (.refl _)))
    obtain ⟨ψ, rfl⟩ := (adjoint s.aff).surjective ψ
    rw [← adjoint_mul, (adjoint _).injective.eq_iff] at e
    exact ⟨_, (isHom_adjoint.1 p).submatrix (Same.word ..).symm (.refl _), by ext j i; simpa [mul_apply] using congr($e j (Sub.cons.symm i))⟩

theorem exists_reduced (x : C.AffWeyl) : ∃ (w : List C.Node) (top : Sub w), (∀ ε, bruhat.ReflectionOrder x ((H w).ep ε)) ∧ (∀ ε, (H w).ep ε = x ↔ ε = top) ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] {M : Obj C I} {deg d v}, HasTriangularCoords M deg bruhat → v ∈ M.L d → (∀ i, v i ≠ 0 → bruhat.ReflectionOrder x (M.ep i)) →
      ∃ α, IsHom (H w) M d α ∧ ∀ i, M.ep i = x → α i top = v i := by
  obtain ⟨x, rfl⟩ := inv_surjective x
  induction x using AffWeyl.induction with
  | one =>
    rw [inv_one]
    exact ⟨[], default, fun _ => .refl, fun _ => iff_of_true rfl (Subsingleton.elim ..), fun {I _ _ M _ _ v} _ m p => ⟨.of fun i _ => v i,
      ⟨fun i _ ne => ((p i ne).lt.resolve_right (by simp [bruhat])).symm,
        fun a => Obj.congr (M.left' (word_forms a default) m) (by simp [mulVec, dotProduct, mul_comm])⟩, fun _ _ => rfl⟩⟩
  | step x s pos ih =>
    obtain ⟨w, top, le, uniq, ih⟩ := ih
    rw [_root_.mul_inv_rev, AffRoot.refl_inv]
    have l : bruhat.Low s (s.refl * x⁻¹) := bruhat.low_mul.2 (by simpa [Half.Low, bruhat])
    have k : bruhat.ReflectionOrder (s.refl * x⁻¹) x⁻¹ := by simpa using l.le
    refine ⟨s :: w, .cons (true, top), Sub.cons.surjective.forall.2 fun ε => (l.le_step _).2 (k.trans (le _)), Sub.cons.surjective.forall.2 ?_, fun f m p => ?_⟩
    · rintro ⟨_ | _, ε⟩ <;> simp [(Same.word ..).ep, uniq]
      exact fun e => bruhat.low_mul.1 l (k.antisymm (e ▸ le ε) ▸ l)
    obtain ⟨v, m, p, q⟩ := f.exists_lower l m p
    rw [refl_mul_refl] at p q
    obtain ⟨α, h, e⟩ := ih (f.cons s) m p
    obtain ⟨α, rfl⟩ := (adjoint s.aff).surjective α
    exact ⟨_, (isHom_adjoint.1 h).submatrix (Same.word ..).symm (.refl _), fun i z => by
      simpa using (e (true, i) (by simp [z])).trans (q _ (by simp [z]))⟩

theorem exists_factor (f : HasTriangularCoords M deg bruhat) {i j v u} (m : v ∈ M.L i) (le : ∀ k, v k ≠ 0 → bruhat.ReflectionOrder x (M.ep k)) {ℓ : Sub u → Frac ι}
    (supp : ∀ ε, ℓ ε ≠ 0 → (H u).ep ε = x) (int : ∀ d, ∀ z ∈ (H u).L d, ℓ ⬝ᵥ z ∈ forms ι (d + j)) :
    ∃ (w : List C.Node) (top α β : _), IsHom (H w) M i α ∧ IsHom (H u) (H w) j β ∧ (∀ ε ≠ top, ((H w).ep ε).length < x.length) ∧
      ∀ k ε, x.length ≤ (M.ep k).length → (α * β) k ε = v k * ℓ ε := by
  obtain ⟨w, top, sub, uniq, ex⟩ := exists_reduced x
  obtain ⟨α, p, e⟩ := ex f m le
  have lt {y} (h : bruhat.ReflectionOrder x y) : y = x ∨ y.length < x.length := h.lt.imp .symm (by simp [bruhat])
  obtain ⟨β, q, e'⟩ := Onto.exists_lift (M := H w) (N := .free (fun _ : Unit => x) 0) (π := .of fun _ => Pi.single top 1) (φ := .of fun _ => ℓ) (d := j)
    (fun y d z m h => ⟨fun _ => z (), const_mem_word (by simpa using Obj.mem_free.1 m ()) w, fun ε ne => (h () ne).trans (sub ε), by simp [mulVec]⟩)
    ⟨by simp +contextual [Pi.single_apply, (uniq top).2], fun m => Obj.mem_free.2 (by simpa [mulVec] using word_forms m top)⟩ (triangularCoordinates_word ..) (triangularCoordinates_free _)
    ⟨fun _ ε ne => (supp ε ne).symm, fun m => Obj.mem_free.2 (by simpa [mulVec] using int _ _ m)⟩
  refine ⟨w, top, α, β, p, q, fun ε ne => (lt (sub ε)).resolve_left (mt (uniq ε).1 ne), fun k ε long => ?_⟩
  have a (z) (ne : α k z ≠ 0) : M.ep k = x ∧ z = top := by have := p.ep k z ne; have := lt (sub z); grind
  by_cases z : M.ep k = x
  · rw [mul_apply, Fintype.sum_eq_single top (by grind), e k z, show β top ε = ℓ ε by simpa [mul_apply, Pi.single_apply] using congr($e' () ε)]
  · rw [mul_apply, Finset.sum_eq_zero (by grind), of_not_not fun ne => (lt (le k ne)).elim z long.not_gt, zero_mul]

namespace IsCyclic
variable {q : ℕ} {t : ∀ u : List C.Node, ℤ → Mat u u → X} (h : IsCyclic q t) {u : List C.Node} {a b : Mat u u}
include h

theorem add (p : IsHom (H u) (H u) d a) (q : IsHom (H u) (H u) d b) : t u d (a + b) = t u d a + t u d b := by simpa using h.linear 1 p q

theorem zero : t u d 0 = 0 := by simpa using h.add (u := u) (d := d) .zero .zero

theorem sum {S : Finset I} {a : I → Mat u u} (p : ∀ i, IsHom (H u) (H u) d (a i)) : t u d (∑ i ∈ S, a i) = ∑ i ∈ S, t u d (a i) := by
  induction S using Finset.cons_induction with
  | empty => exact h.zero
  | cons i S _ ih => simp only [Finset.sum_cons, h.add (p i) (.sum fun i _ => p i), ih]

theorem eq_zero (big : 1 < q) (one : ∀ u, t u 0 1 = 0) (p : IsHom (H u) (H u) d a) : t u d a = 0 := by
  classical
  have scalar (u) {r} (m : r ∈ forms ι d) : t u d (r • 1) = 0 := by
    obtain rfl | ne := eq_or_ne d 0
    · obtain ⟨c, rfl⟩ := forms_zero m; simpa [one, h.zero] using h.linear (u := u) c .one .zero
    have := h.cyclic (u := u) (IsHom.one.left (d := d) m) .one
    rw [add_zero, mul_one, one_mul] at this
    by_contra z
    have := congr(‖$(smul_left_injective ℂ z ((one_smul ℂ _).trans this))‖).symm
    simp [zpow_eq_one_iff_right₀ q.cast_nonneg (Nat.cast_ne_one (R := ℝ).2 big.ne'), ne] at this
  obtain ⟨n, lt⟩ : ∃ n, ∀ k ε, n ≤ ((H u).ep k).length → a k ε = 0 :=
    let ⟨n, le⟩ := Finite.exists_le fun k => ((H u).ep k).length
    ⟨n + 1, fun k _ l => by have := le k; omega⟩
  induction n generalizing u with
  | zero => rw [show a = 0 from ext (by simpa using lt), h.zero]
  | succ n ih =>
  have f := triangularCoordinates_word bruhat u
  obtain ⟨V, c, tri⟩ := id f
  obtain ⟨U, tu, vu, uv⟩ := c.exists_inv (p := fun k i => bruhat.ReflectionOrder ((H u).ep i) ((H u).ep k)) (fun _ => .refl) (fun p q => q.trans p) tri
  have short {x y : C.AffWeyl} (h : bruhat.ReflectionOrder x y) : y = x ∨ y.length < x.length := h.lt.imp .symm (by simp [bruhat])
  have key (k) : ∃ b, IsHom (H u) (H u) d b ∧ t u d b = 0 ∧ ∀ i ε, n ≤ ((H u).ep i).length → b i ε = ∑ j, (H u).ep i • (U i k * V k j) * a j ε := by
    have near {j ε} (v : V k j ≠ 0) (z : a j ε ≠ 0) := And.intro (short (tri k j v)) (mt (lt j ε) z)
    by_cases! e : ((H u).ep k).length ≠ n
    · refine ⟨0, .zero, h.zero, fun i ε l => (Finset.sum_eq_zero fun j _ => ?_).symm⟩
      simp only [mul_eq_zero, smul_eq_zero_iff_eq]
      by_contra! z
      have := near z.1.2 z.2; have := short (tu i k z.1.1); grind only
    have near {j ε} (v : V k j ≠ 0) (z : a j ε ≠ 0) : (H u).ep j = (H u).ep k := by have := near v z; grind only
    obtain ⟨w, top, α, β, hα, hβ, low, eq⟩ := exists_factor (x := (H u).ep k) (j := d - bruhat.codim u k.1) f (c.basis vu k) (fun i ne => tu i k (right_ne_zero_of_smul ne))
      (ℓ := (fun j => (H u).ep k • V k j) ᵥ* a) (fun ε ne => by
        obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
        rw [← p.ep j ε (right_ne_zero_of_mul z), near (right_ne_zero_of_smul (left_ne_zero_of_mul z)) (right_ne_zero_of_mul z)]) fun i z m => by
        convert smul_mem_forms ((H u).ep k) (c.mem.1 (p.maps m) k) using 2
        · ring
        rw [← dotProduct_mulVec]
        refine (Finset.sum_congr rfl fun j _ => ?_).trans Finset.smul_sum.symm
        by_cases! v : V k j = 0 ∨ (a *ᵥ z) j = 0
        · obtain v | v := v <;> simp [v, Obj.rv]
        obtain ⟨ε, ne, -⟩ := exists_ne_of_mulVec v.2
        simp [Obj.rv, near v.1 ne]
    refine ⟨α * β, hα.mul hβ, ?_, fun i ε l => ?_⟩
    · have cyc := h.cyclic hα hβ
      have k : IsHom _ _ d _ := hβ.mul hα
      have m := word_forms (k.mem (j := d) (const_mem_word one_mem_forms w)) top
      have s : IsHom (H w) _ d _ := IsHom.one.left m
      have := h.add (k.sub s) s
      rw [sub_add_cancel, scalar w m, ih (k.sub s) fun i ε l => ?_] at this
      · simpa [this] using cyc
      obtain rfl : i = top := by by_contra ne; have := low i ne; omega
      have z (ε) (ne : ε ≠ i) : (β * α) i ε = 0 := by by_contra z; have := low ε ne; rw [← k.ep i ε z] at this; omega
      rw [mulVec, dotProduct, Fintype.sum_eq_single i (by simpa using z)]
      obtain rfl | ne := eq_or_ne ε i
      exacts [by simp, by simp [z ε ne, ne.symm]]
    · rw [eq i ε (by omega)]
      by_cases z : U i k = 0
      · simp [z]
      simp [(short (tu i k z)).resolve_right (by omega), vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  choose b hom z eq using key
  have s : IsHom (H u) (H u) d (∑ k, b k) := .sum fun k _ => hom k
  have := h.add (p.sub s) s
  rw [ih (p.sub s) fun i ε l => ?_] at this
  · simpa [h.sum hom, z] using this
  simp only [Matrix.sub_apply, Matrix.sum_apply, eq _ i ε l]
  rw [Finset.sum_comm]; simp only [← Finset.sum_mul, ← Finset.smul_sum, ← mul_apply, uv]; simp [one_apply]

end IsCyclic

theorem exists_combination {q : ℕ} (big : 1 < q) {u : List C.Node} {a} (p : IsHom (H u) (H u) d a) : ∃ c : List C.Node →₀ ℂ,
    ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (t), IsCyclic (M := X) q t → t u d a = c.sum fun u r => r • t u 0 1 := by
  let T (u : List C.Node) (d a) (t : {t // IsCyclic (C := C) (M := ℂ) q t}) := t.1 u d a
  have map {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] (f : X →ₗ[ℂ] Y) {t} (h : IsCyclic (C := C) q t) :
    IsCyclic q fun u d a => f (t u d a) := ⟨fun c p q => by simp [h.linear c p q], fun p q => by simp [h.cyclic p q]⟩
  let S := Submodule.span ℂ (.range fun u => T u 0 1)
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 <| (Submodule.Quotient.mk_eq_zero S).1 <|
    (map S.mkQ (t := T) ⟨fun c p q => funext fun t => t.2.linear c p q, fun p q => funext fun t => t.2.cyclic p q⟩).eq_zero big
      (fun u => (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨u, rfl⟩)) p
  refine ⟨c, fun X _ _ t h => Module.eval_apply_injective ℂ (LinearMap.ext fun f => ?_)⟩
  simpa [T, Finsupp.sum] using (congrFun e ⟨_, map f h⟩).symm

end ArthurParameters.Satake
