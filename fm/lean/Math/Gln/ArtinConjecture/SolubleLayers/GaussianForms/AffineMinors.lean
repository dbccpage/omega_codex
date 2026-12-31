import Gln.ArtinConjecture.SolubleLayers.GaussianForms.Hessian
namespace ArtinSoluble.Lin
open Function
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {ι m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {r : m → ι} {c : n → ι}

theorem hess_det [Infinite K] (a : K) (G : Matrix n m K) (w x₁ x₂ y₁ y₂) : let g := fun w : Matrix m n K => a * (1 + w * G).det
    g w * der x₁ y₂ (der x₂ y₁ g) w - der x₁ y₂ g w * der x₂ y₁ g w = -(der x₁ y₁ g w * der x₂ y₂ g w) := by
  rcases eq_or_ne a 0 with rfl | ne
  · simp [der]
  intro g
  have g0 : g 0 ≠ 0 := by simpa [g]
  have h : HessEq g := hessEq_det a G
  choose P e using fun v => (show IsForm g from .det a G).line v w
  clear_value g
  let d := fun x y => P (.vecMulVec x y) - P 0
  have := poly_eq (f := P 0) (P := P 0 * (P (.vecMulVec x₁ y₂ + .vecMulVec x₂ y₁) - P (.vecMulVec x₁ y₂) - d x₂ y₁) - d x₁ y₂ * d x₂ y₁) (Q := -(d x₁ y₁ * d x₂ y₂))
    (fun z => g0 (by simpa [z] using (e 0 0).symm)) fun t n => by
      simpa [d, e, der, add_comm _ (t • w), add_assoc (t • w)] using h (t • w) (by simpa [e] using n) x₁ x₂ y₁ y₂
  simpa [d, e, der, add_comm _ w, add_assoc w] using congrArg (Polynomial.eval 1) this

namespace Affine
variable [CharZero K] {g f : (m → n → K) → K} {S : Finset (m ⊕ n)} {w : m → n → K} {u v : n → K} {i l : m}

variable (r c g) in
def Aff : Prop := ∀ a (x : m → K) (y : n → K), (∀ i, r i ≠ a → x i = 0) → (∀ j, c j ≠ a → y j = 0) →
  ∀ p : K → m → n → K, (∀ t i j, p t i j = p 0 i j + t * (x i * y j)) → ∀ t, g (p t) = g (p 0) + t * (g (p 1) - g (p 0))

theorem aff_of {g : Matrix m n K → K} (h : ∀ a (x : m → K) (y : n → K), (∀ i, r i ≠ a → x i = 0) → (∀ j, c j ≠ a → y j = 0) →
    ∀ w (t : K), g (w + t • Matrix.vecMulVec x y) = g w + t * (g (w + .vecMulVec x y) - g w)) : Aff r c fun w => g (.of w) := fun a x y hx hy p e t => by
  have e : ∀ t, Matrix.of (p t) = .of (p 0) + t • Matrix.vecMulVec x y := fun t => Matrix.ext (e t)
  beta_reduce; rw [e t, e 1, one_smul, h a x y hx hy]

theorem Aff.sub (h : Aff r c g) {F} (k : IsForm F) : Aff r c fun w => g w - F (.of w) := fun a x y hx hy p e t => by
  linear_combination h a x y hx hy p e t - aff_of (fun _ x y _ _ w => k.affine w x y) a x y hx hy p e t

variable (K r c S) in
def Row (i : m) : Submodule K (n → K) := .pi {j | ¬ (r i = c j ∧ .inl i ∈ S ∧ .inr j ∈ S)} ⊥
theorem row_ne (h : v ∈ Row K r c S i) {j} (ne : v j ≠ 0) : r i = c j ∧ .inl i ∈ S ∧ .inr j ∈ S := by_contra fun k => ne (h j k)
theorem single_mem (h : v ∈ Row K r c S i) {j} (ne : v j ≠ 0) : Pi.single j 1 ∈ Row K r c S i := fun l k =>
  by simp [show l ≠ j from fun e => k (e ▸ row_ne h ne)]
variable (r c S w) in
def ForallMemRow : Prop := ∀ i, w i ∈ Row K r c S i
theorem ForallMemRow.upd (h : ForallMemRow r c S w) (k : v ∈ Row K r c S i) : ForallMemRow r c S (update w i v) := (forall_update_iff w fun i v => v ∈ Row K r c S i).2 ⟨k, fun i _ => h i⟩

def IsZeroLine (w : m → n → K) (x : m ⊕ n) : Prop := x.elim (fun i => ∀ j, w i j = 0) fun j => ∀ i, w i j = 0

variable (r c S g) in
structure Min : Prop where
  aff : Aff r c g
  zero : ∀ w, ForallMemRow r c S w → ∀ x ∈ S, IsZeroLine w x → g w = 0

namespace Min
variable (h : Min r c g S)
include h

theorem row (w u) (hv : v ∈ Row K r c S i) (t : K) : g (update w i (u + t • v)) = g (update w i u) + t * (g (update w i (u + v)) - g (update w i u)) := by
  simpa using h.aff (r i) (Pi.single i 1) v (fun _ n => Pi.single_eq_of_ne (ne_of_apply_ne r n) _) (fun j n => hv j fun k => n k.1.symm)
    (fun t => update w i (u + t • v)) (fun t l j => by by_cases e : l = i <;> simp [e]) t

variable (o : ForallMemRow r c S w)
include o

theorem smul (hi : .inl i ∈ S) (hv : v ∈ Row K r c S i) (t : K) : g (update w i (t • v)) = t * g (update w i v) := by
  simpa [h.zero (update w i 0) (o.upd (zero_mem _)) _ hi (by simp [IsZeroLine])] using h.row w 0 hv t

theorem add (hi : .inl i ∈ S) (hu : u ∈ Row K r c S i) (hv : v ∈ Row K r c S i) : g (update w i (u + v)) = g (update w i u) + g (update w i v) := by
  have := h.row w ((2 : K) • u) (sub_mem hv hu) 2
  rw [← smul_add, add_sub_cancel, show (2 : K) • u + (v - u) = u + v by module, h.smul o hi hu, h.smul o hi hv] at this
  linear_combination -this / 2

theorem swap (hi : .inl i ∈ S) (hl : .inl l ∈ S) (ne : i ≠ l) (e : r i = r l) :
    ForallMemRow r c S (update (update w i (w l)) l (w i)) ∧ g (update (update w i (w l)) l (w i)) = -g w := by
  have R : Row K r c S i = Row K r c S l := by simp only [Row, e, hi, hl]
  have alt : ∀ v ∈ Row K r c S i, g (update (update w i v) l v) = 0 := fun v k => by
    have := h.aff (r i) (Pi.single i 1 + Pi.single l 1) v (fun a n => by simp [ne_of_apply_ne r n, ne_of_apply_ne r (n.trans_eq e)]) (fun j n => k j fun k => n k.1.symm)
      (fun t => update (update w i (t • v)) l (t • v)) (fun t a j => by
        by_cases x : a = i; · simp [x, ne]
        by_cases y : a = l <;> simp [x, y, ne.symm]) 2
    have q : ∀ t : K, g (update (update w i (t • v)) l (t • v)) = t * (t * g (update (update w i v) l v)) := fun t => by
      rw [h.smul (o.upd (Submodule.smul_mem _ t k)) hl (R.le k), update_comm ne, h.smul (o.upd (R.le k)) hi k, update_comm ne]
    simp only [q] at this; linear_combination this / 2
  have a := o i
  have b := R.ge (o l)
  have := alt _ (add_mem a b)
  rw [h.add (o.upd (add_mem a b)) hl (R.le a) (o l), update_comm ne, update_comm ne, h.add (o.upd (R.le a)) hi a b, h.add (o.upd (o l)) hi a b] at this
  simp only [← update_comm ne, alt _ a, alt _ b] at this
  exact ⟨(o.upd b).upd (R.le a), eq_neg_of_add_eq_zero_left (by simpa using this)⟩

theorem monomial (ne : g w ≠ 0) : ∃ v, ForallMemRow r c S v ∧ g v ≠ 0 ∧ ∀ i, .inl i ∈ S → ∃ j, w i j ≠ 0 ∧ v i = Pi.single j 1 := by
  suffices ∀ I : Finset {i // Sum.inl i ∈ S}, ∃ v, ForallMemRow r c S v ∧ g v ≠ 0 ∧ (∀ i ∉ I, v i = w i) ∧ ∀ i ∈ I, ∃ j, w i j ≠ 0 ∧ v i = Pi.single j 1 from
    (this .univ).imp fun v k => ⟨k.1, k.2.1, fun i m => k.2.2.2 ⟨i, m⟩ (Finset.mem_univ _)⟩
  intro I
  induction I using Finset.induction with
  | empty => exact ⟨w, o, ne, by simp⟩
  | insert i I ni ih =>
    obtain ⟨v, o, ne, same, k⟩ := ih
    obtain ⟨j, a, b⟩ : ∃ j, v i j ≠ 0 ∧ g (update v i (Pi.single j 1)) ≠ 0 := by
      contrapose! ne
      have z : (0 : n → K) ∈ Row K r c S i ∧ g (update v i 0) = 0 := by simpa using h.smul o i.2 (o i) 0
      have := (Finset.sum_induction (s := .univ) (fun j => v i j • Pi.single j (1 : K)) (fun u => u ∈ Row K r c S i ∧ g (update v i u) = 0)
        (fun _ _ a b => ⟨add_mem a.1 b.1, by rw [h.add o i.2 a.1 b.1, a.2, b.2, add_zero]⟩) z fun j _ => (em (v i j = 0)).elim (fun e => by rwa [e, zero_smul])
          fun e => ⟨Submodule.smul_mem _ _ (single_mem (o i) e), by rw [h.smul o i.2 (single_mem (o i) e), ne j e, mul_zero]⟩).2
      rwa [← pi_eq_sum_univ', update_eq_self] at this
    refine ⟨_, o.upd (single_mem (o i) a), b, fun l n => ?_, (Finset.forall_mem_insert _ _ _).2 ⟨⟨j, same i ni ▸ a, by simp⟩, fun l m => ?_⟩⟩
    · rw [Finset.mem_insert, not_or] at n; rw [update_of_ne (Subtype.coe_ne_coe.2 n.1), same l n.2]
    · rw [update_of_ne (Subtype.coe_ne_coe.2 (ne_of_mem_of_not_mem m ni))]; exact k l m

omit o in
theorem minor : ∃ F, IsForm F ∧ (∀ w : m → n → K, ∀ x ∈ S, IsZeroLine w x → F (.of w) = 0) ∧ ∀ w, ForallMemRow r c S w → g w = F (.of w) := by
  by_cases! z : ∀ w, ForallMemRow r c S w → g w = 0
  · exact ⟨_, isForm_const 0, fun _ _ _ _ => rfl, z⟩
  obtain ⟨w₀, o₀, n₀⟩ := z
  obtain ⟨E, oE, nE, k⟩ := h.monomial o₀ n₀
  choose a _ ea using fun i : {i // Sum.inl i ∈ S} => k i i.2
  have ha := fun i : {i // Sum.inl i ∈ S} => row_ne (oE i) (j := a i) (by simp [ea])
  have inj : Injective a := fun i l e => Subtype.ext <| by_contra fun ne => nE (by
    have eq : E l = E i := by rw [ea, ea, e]
    have := (h.swap oE i.2 l.2 ne (by rw [(ha i).1, (ha l).1, e])).2
    rw [eq, update_eq_self, ← eq, update_eq_self] at this; linear_combination this / 2)
  have sg : ∀ {j l : n}, Pi.single (M := fun _ => K) j 1 l ≠ 0 → l = j := by simp [Pi.single_apply]
  obtain ⟨F, hF, z, FE⟩ : ∃ F, IsForm F ∧ (∀ w : m → n → K, ∀ x ∈ S, IsZeroLine w x → F (.of w) = 0) ∧ g E = F (.of E) := by
    refine ⟨_, (isForm_minor Subtype.val a).smul (g E), fun w x m z => mul_eq_zero_of_right _ ?_, ?_⟩
    · rcases x with i | j
      · exact Matrix.det_eq_zero_of_row_eq_zero ⟨i, m⟩ fun _ => z _
      obtain ⟨i, ne⟩ := not_forall.1 (mt (h.zero E oE _ m) nE)
      have hi := (row_ne (oE i) ne).2.1
      rw [ea ⟨i, hi⟩] at ne
      obtain rfl := sg ne
      exact Matrix.det_eq_zero_of_column_eq_zero ⟨i, hi⟩ fun _ => z _
    · simp [show (Matrix.of E).submatrix (Subtype.val : {i // Sum.inl i ∈ S} → m) a = 1 by ext; simp [ea, Pi.single_apply, Matrix.one_apply, inj.eq_iff, eq_comm]]
  refine ⟨F, hF, z, fun w o => sub_eq_zero.1 (by_contra fun ne => ?_)⟩
  have k : Min r c (fun w => g w - F (.of w)) S := ⟨h.aff.sub hF, fun w o x m e => by rw [h.zero w o x m e, z w x m e, sub_self]⟩
  suffices ∀ I : Finset {i // Sum.inl i ∈ S}, ∃ v, ForallMemRow r c S v ∧ g v - F (.of v) ≠ 0 ∧ ∀ i ∈ I, v i = Pi.single (a i) 1 by
    obtain ⟨v, o, ne, e⟩ := this .univ
    obtain rfl : v = E := funext fun i => (em (Sum.inl i ∈ S)).elim (fun m => (e ⟨i, m⟩ (Finset.mem_univ _)).trans (ea _).symm)
      fun n => funext fun j => Eq.trans (o i j fun k => n k.2.1) (Eq.symm (oE i j fun k => n k.2.1))
    exact ne (sub_eq_zero.2 FE)
  intro I
  induction I using Finset.induction with
  | empty => exact ⟨w, o, ne, by simp⟩
  | insert i I ni ih =>
    obtain ⟨u, ou, nu, eu⟩ := ih
    obtain ⟨v, ov, nv, mv⟩ := k.monomial ou nu
    have ev : ∀ i ∈ I, v i = Pi.single (a i) 1 := fun i m => by obtain ⟨j, n, e⟩ := mv i i.2; rw [eu i m] at n; rw [e, sg n]
    obtain ⟨l, nl⟩ := not_forall.1 (mt (k.zero v ov _ (ha i).2.2) nv)
    obtain ⟨rl, hl, -⟩ := row_ne (ov l) nl
    have el : v l = Pi.single (a i) 1 := by obtain ⟨j, -, e⟩ := mv l hl; rw [e] at nl; rw [e, sg nl]
    simp only [Finset.forall_mem_insert]
    rcases eq_or_ne i.1 l with rfl | d
    · exact ⟨v, ov, nv, el, ev⟩
    obtain ⟨o', e⟩ := k.swap ov i.2 hl d ((ha i).1.trans rl.symm)
    refine ⟨_, o', e.trans_ne (neg_ne_zero.2 nv), by simp [d, el], fun b m => ?_⟩
    rw [update_of_ne, update_of_ne (Subtype.coe_ne_coe.2 (ne_of_mem_of_not_mem m ni)), ev b m]
    rintro rfl
    rw [ev b m] at nl; exact ni (inj (sg nl) ▸ m)
end Min
end Affine

open Affine in
theorem exists_isForm [CharZero K] {g : Matrix m n K → K} (h : ∀ a (x : m → K) (y : n → K), (∀ i, r i ≠ a → x i = 0) → (∀ j, c j ≠ a → y j = 0) →
    ∀ w (t : K), g (w + t • Matrix.vecMulVec x y) = g w + t * (g (w + .vecMulVec x y) - g w)) : ∃ F, IsForm F ∧ ∀ w, Blk r c w → g w = F w := by
  suffices ∀ N, ∃ F, IsForm F ∧ ∀ S : Finset (m ⊕ n), S.card < N → ∀ w, ForallMemRow r c S w → g (.of w) = F (.of w) from
    (this _).imp fun F k => ⟨k.1, fun w b => k.2 .univ (Nat.lt_succ_self _) w fun i j n => b i j (by simpa using n)⟩
  intro N
  induction N with
  | zero => exact ⟨_, isForm_const 0, nofun⟩
  | succ N ih =>
    obtain ⟨F, hF, e⟩ := ih
    choose G hG z eq using fun S : {S : Finset (m ⊕ n) // S.card = N} => Affine.Min.minor (S := S.1) ⟨(aff_of h).sub hF, fun w o x m z =>
      sub_eq_zero.2 (e (S.1.erase x) ((Finset.card_erase_lt_of_mem m).trans_eq S.2) w fun i j k => by_contra fun (ne : w i j ≠ 0) => k <|
        (row_ne (o i) ne).imp id (And.imp (Finset.mem_erase_of_ne_of_mem (by rintro rfl; exact ne (z j))) (Finset.mem_erase_of_ne_of_mem (by rintro rfl; exact ne (z i)))))⟩
    refine ⟨_, hF.add (isForm_sum .univ fun S _ => hG S), fun S lt w o => ?_⟩
    have off : ∀ T, T.1 ≠ S → G T (.of w) = 0 := fun T ne => by
      obtain ⟨x, a, b⟩ := Finset.not_subset.1 fun s => ne (Finset.eq_of_subset_of_card_le s (by rw [T.2]; omega))
      exact z T w x a (by rcases x with i | j; exacts [fun j => o i j fun k => b k.2.1, fun i => o i j fun k => b k.2.2])
    beta_reduce
    by_cases k : S.card = N
    · rw [Fintype.sum_eq_single ⟨S, k⟩ fun T n => off T (Subtype.coe_ne_coe.2 n), ← eq _ w o, add_sub_cancel]
    · rw [Fintype.sum_eq_zero _ fun T => off T fun e => k (e ▸ T.2), add_zero, e S (by omega) w o]

end ArtinSoluble.Lin
