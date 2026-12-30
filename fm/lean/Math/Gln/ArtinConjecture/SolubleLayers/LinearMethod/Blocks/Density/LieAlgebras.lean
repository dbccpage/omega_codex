import Mathlib
open Matrix
namespace ArtinSoluble.L.Blk.Dens
variable {ι n F : Type} [Field F] [CharZero F] [Fintype n] [DecidableEq n] (g : Submodule F (ι → Matrix n n F))

structure Tor : Prop where
  br : ∀ Z ∈ g, ∀ Y ∈ g, Z * Y - Y * Z ∈ g
  proj : ∀ a, (fun _ => diagonal (Pi.single a 1)) ∈ g

def Root (a b : n) (v : ι → F) : Prop := (fun i => single a b (v i)) ∈ g
def Onto (i : ι) : Prop := ∀ Y, ∃ Z ∈ g, Z i = Y
def Sep (i j : ι) : Prop := ∃ Z ∈ g, Z j = 0 ∧ ∃ Y, Z i * Y ≠ Y * Z i

def Maps (A : Matrix n n F) (S T : Set n) : Prop := ∀ a ∉ T, ∀ b ∈ S, A a b = 0

omit [CharZero F] [DecidableEq n] in
theorem Maps.mul {A B : Matrix n n F} {S T U} (h : Maps A T U) (k : Maps B S T) : Maps (A * B) S U := fun a ha b hb =>
  Finset.sum_eq_zero fun c _ => by by_cases e : c ∈ T <;> simp [h a ha c, fun e => k c e b hb, e]

namespace Tor
variable {g} (h : Tor g) {a b c : n} {u v w : ι → F} {i j : ι} {Z : ι → Matrix n n F}
include h

theorem root (hZ : Z ∈ g) (ne : a ≠ b) : Root g a b fun i => Z i a b := by
  have W := h.br _ (h.proj b) _ (h.br _ (h.proj a) _ hZ)
  rw [Root, ← g.smul_mem_iff (show (-2 : F) ≠ 0 by simp)]
  convert add_mem W (h.br _ (h.proj a) _ W) using 1
  ext i x y
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    diagonal_mul, mul_diagonal, Pi.single_apply, Matrix.single_apply, smul_eq_mul]
  grind

omit [CharZero F] in
theorem mul (x : Root g a b u) (y : Root g b c v) (ne : a ≠ c) : Root g a c (u * v) := by
  rw [Root]; convert h.br _ x _ y using 1; funext i; simp [ne.symm]

theorem triple (x : Root g a b u) (y : Root g b a v) (z : Root g a b w) (ne : a ≠ b) : Root g a b (u * v * w) := by
  rw [Root, ← g.smul_mem_iff (show (2 : F) ≠ 0 by simp)]
  convert h.br _ (h.br _ x _ y) _ z using 1; funext i
  simp [sub_mul, mul_sub, ne.symm, ← single_add]; congr 1; ring

theorem root_one (o : Onto g i) (ne : a ≠ b) : ∃ v, Root g a b v ∧ v i = 1 := by
  obtain ⟨Z, hZ, e⟩ := o (single a b 1)
  exact ⟨_, h.root hZ ne, by simp [e]⟩

theorem reducible (o : ¬ Onto g i) : ∃ S : Set n, (∃ a, a ∈ S) ∧ (∃ a, a ∉ S) ∧ ∀ Z ∈ g, Maps (Z i) S S := by
  obtain ⟨a, b, ne, k⟩ : ∃ a b, a ≠ b ∧ ∀ v, Root g a b v → v i = 0 := by
    contrapose! o
    intro Y
    show Y ∈ g.map (LinearMap.proj i)
    rw [matrix_eq_sum_single Y]
    refine sum_mem fun a _ => sum_mem fun b _ => ?_
    obtain rfl | ne := eq_or_ne a b
    · exact ⟨_, g.smul_mem (Y a a) (h.proj a), by simp [diagonal_single]⟩
    obtain ⟨v, r, z⟩ := o a b ne
    exact ⟨_, g.smul_mem (Y a b / v i) r, by simp [z]⟩
  refine ⟨{c | c = b ∨ ∃ v, Root g c b v ∧ v i ≠ 0}, ⟨b, .inl rfl⟩, ⟨a, by simpa [ne] using k⟩, fun Z hZ x hx y hy => ?_⟩
  by_contra z
  have r := h.root hZ (show x ≠ y from fun e => hx (e ▸ hy))
  obtain rfl | ⟨v, s, t⟩ := hy
  · exact hx (.inr ⟨_, r, z⟩)
  · exact hx (.inr ⟨_, h.mul r s fun e => hx (.inl e), mul_ne_zero z t⟩)

theorem link (oi : Onto g i) (oj : Onto g j) (s : ¬ Sep g i j) :
    ∃ l : n → n → F, (∀ a, l a a = 1) ∧ (∀ a b, l a b * l b a = 1) ∧ ∀ Z ∈ g, ∀ a b, a ≠ b → Z i a b = l a b * Z j a b := by
  choose! v r e using fun a b ne => h.root_one (a := a) (b := b) oj ne
  have key {a b u} (ne : a ≠ b) (x : Root g a b u) : u i = v a b i * u j := by
    by_contra k
    refine s ⟨_, sub_mem x (g.smul_mem (u j) (r a b ne)), by simp [e a b ne], single b b 1, fun q => k ?_⟩
    simpa [ne, sub_eq_zero, mul_comm] using congr($q a b)
  refine ⟨fun a b => if a = b then 1 else v a b i, by simp, fun a b => ?_, fun Z hZ a b ne => by simpa [ne] using key ne (h.root hZ ne)⟩
  obtain rfl | ne := eq_or_ne a b
  · simp
  obtain ⟨u, x, y⟩ := h.root_one oi ne
  refine mul_right_cancel₀ (left_ne_zero_of_mul_eq_one ((key ne x).symm.trans y)) ?_
  simpa [ne, ne.symm, e] using key ne (h.triple (r a b ne) (r b a ne.symm) (r a b ne) ne)

theorem root_sep (o : Onto g i) (s : Sep g i j) (ne : a ≠ b) : ∃ v, Root g a b v ∧ v j = 0 ∧ v i ≠ 0 := by
  let Q a b := ∃ v, Root g a b v ∧ v j = 0 ∧ v i ≠ 0
  obtain ⟨c, d, cd, q⟩ : ∃ c d, c ≠ d ∧ Q c d := by
    obtain ⟨Z, hZ, z, Y, hY⟩ := s
    by_contra! k
    have off {Z} (hZ : Z ∈ g) (z : Z j = 0) {c d} (ne : c ≠ d) : Z i c d = 0 :=
      by_contra fun q => k c d ne ⟨_, h.root hZ ne, by simp [z], q⟩
    suffices Z i = Z i a a • 1 from hY (by rw [this]; simp)
    ext c d
    obtain rfl | cd := eq_or_ne c d
    · obtain rfl | ca := eq_or_ne c a
      · simp
      obtain ⟨v, r, e⟩ := h.root_one o ca
      simpa [e, sub_eq_zero] using off (h.br _ hZ _ r) (by simp [z]) ca
    · simp [off hZ z cd, cd]
  have symm {a b} (ne : a ≠ b) : Q b a → Q a b := fun ⟨u, x, y, z⟩ =>
    let ⟨v, r, e⟩ := h.root_one o ne; ⟨_, h.triple r x r ne, by simp [y], by simp [e, z]⟩
  have left {a b c} (ne : a ≠ c) (q : Q b c) : Q a c := by
    obtain rfl | ab := eq_or_ne a b
    · exact q
    obtain ⟨u, x, y, z⟩ := q
    obtain ⟨v, r, e⟩ := h.root_one o ab
    exact ⟨_, h.mul r x ne, by simp [y], by simp [e, z]⟩
  obtain rfl | bd := eq_or_ne b d
  · exact left ne q
  · exact left ne (symm bd.symm (left bd q))

theorem single_mem [Fintype ι] [DecidableEq ι] (o : Onto g i) (s : ∀ j ≠ i, Sep g i j) (one : Pi.single i 1 ∈ g) (a b) :
    Pi.single i (single a b 1) ∈ g := by
  have off {a b : n} (ne : a ≠ b) : Pi.single i (single a b (1 : F)) ∈ g := by
    have (J : Finset ι) : i ∉ J → ∃ v, Root g a b v ∧ (∀ j ∈ J, v j = 0) ∧ v i ≠ 0 := by
      induction J using Finset.induction with
      | empty => exact fun _ => let ⟨v, r, e⟩ := h.root_one o ne; ⟨v, r, by simp [e]⟩
      | insert j J _ ih =>
        intro hi
        obtain ⟨v, r, z, e⟩ := ih (by grind)
        obtain ⟨u, r', z', e'⟩ := h.root_sep o (s j (by grind)) ne.symm
        exact ⟨_, h.triple r r' r ne, by simp +contextual [z, z', e, e']⟩
    obtain ⟨v, r, z, e⟩ := this {i}ᶜ (by simp)
    convert g.smul_mem (v i)⁻¹ r using 1; funext j
    by_cases q : j = i <;> simp [q, e, z]
  obtain rfl | ne := eq_or_ne a b
  swap; · exact off ne
  have d (c) : Pi.single i (single a a 1 - single c c (1 : F)) ∈ g := by
    obtain rfl | ne := eq_or_ne a c
    · simp
    simpa [← Pi.single_mul, Pi.single_sub] using h.br _ (off ne) _ (off ne.symm)
  have : Nonempty n := ⟨a⟩
  rw [← g.smul_mem_iff (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := n)) : (_ : F) ≠ 0), Nat.cast_smul_eq_nsmul]
  convert add_mem (g.sum_mem (t := .univ) fun c _ => d c) one using 1; funext j
  by_cases q : j = i <;> simp [q, sum_single_one, -nsmul_eq_mul]

end Tor

omit [CharZero F]
variable {g} {g' : Submodule F (ι → Matrix n n F)} (A : ι → (Matrix n n F)ˣ) (h : ∀ Z ∈ g, (fun i => (A i)⁻¹.1 * Z i * (A i).1) ∈ g') {i j : ι}
include h

theorem Onto.conj (o : Onto g i) : Onto g' i := fun Y =>
  let ⟨Z, hZ, e⟩ := o (A i * Y * ↑(A i)⁻¹); ⟨_, h Z hZ, by simp [e, mul_assoc]⟩

theorem Sep.conj (s : Sep g i j) : Sep g' i j := by
  obtain ⟨Z, hZ, e, Y, k⟩ := s
  refine ⟨_, h Z hZ, by simp [e], (A i)⁻¹.1 * Y * (A i).1, fun q => k ?_⟩
  simpa [mul_assoc] using congr((A i).1 * $q * (A i)⁻¹.1)

end ArtinSoluble.L.Blk.Dens
