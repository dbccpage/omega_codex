import Gln.GaussianModel.Arakelov.Digits.Basic
import Gln.GaussianModel.Varieties.Jets.ChainKernel

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Finset RamanujanBound RamanujanBound.Variety Digit
open GaussianVarieties.Jets (evalFst evalFst_mul box_deg_induction box_induction)
open Fintype (card)
variable {k I : Type} [CommRing k] {X Y : Variety k} {u : I → ℕ} {d : ℕ}

theorem Digits.tensor {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] {f : I → TensorProduct k A B} (h : Digits u f) :
    ∃ (V : I → GaussianVarieties.Jets.Idx) (a : ∀ i, V i → A) (b : ∀ i, V i → B), HasFewDigits u (card <| V ·) ∧ Digits₁ u a ∧ Digits₁ u b ∧ ∀ i, f i = ∑ v, a i v ⊗ₜ b i v := by
  obtain ⟨S, n, fin, few, h⟩ := h.cost
  choose s e using TensorProduct.exists_finset (R := k) (M := A) (N := B)
  obtain ⟨c, l⟩ := (fin.image fun f => #(s f)).bddAbove
  let T := ⋃ f ∈ S, (s f : Set (A × B))
  have key {f n} (h : HasGeneratedWeightLeCost S f n) : ∃ (V : GaussianVarieties.Jets.Idx) (a : V → A) (b : V → B), card V ≤ n ^ (c + 1) ∧
      (∀ v, HasGeneratedWeightLeCost (Prod.fst '' T) (a v) n ∧ HasGeneratedWeightLeCost (Prod.snd '' T) (b v) n) ∧ f = ∑ v, a v ⊗ₜ[k] b v := by
    classical
    induction h with
    | zero => exact ⟨.of Empty, 0, 0, by simp, by simp, by simp⟩
    | one => exact ⟨.of Unit, 1, 1, by simp, fun _ => ⟨.one, .one⟩, by simp; rfl⟩
    | @mem f m =>
      have (v : s f) : v.1 ∈ T := Set.mem_biUnion m v.2
      exact ⟨.of (s f), (·.1.1), (·.1.2), by simpa using (l ⟨f, m, rfl⟩).trans ((Nat.le_succ c).trans Nat.lt_two_pow_self.le),
        fun v => ⟨.mem ⟨_, this v, rfl⟩, .mem ⟨_, this v, rfl⟩⟩, (e f).trans (sum_attach ..).symm⟩
    | neg _ p => obtain ⟨V, a, b, l, p, rfl⟩ := p; exact ⟨V, -a, b, l, fun v => ⟨(p v).1.neg, (p v).2⟩, by simp [TensorProduct.neg_tmul]⟩
    | add _ _ p q =>
      obtain ⟨V, a, b, l, p, rfl⟩ := p; obtain ⟨W, a', b', l', q, rfl⟩ := q
      exact ⟨.of (V ⊕ W), Sum.elim a a', Sum.elim b b', by simpa using (add_le_add l l').trans (pow_add_pow_le (by simp) (by simp) (by simp)),
        Sum.rec (fun v => (p v).imp (·.le (by simp)) (·.le (by simp))) fun v => (q v).imp (·.le (by simp)) (·.le (by simp)), by simp⟩
    | mul _ _ p q =>
      obtain ⟨V, a, b, l, p, rfl⟩ := p; obtain ⟨W, a', b', l', q, rfl⟩ := q
      exact ⟨.of (V × W), fun v => a v.1 * a' v.2, fun v => b v.1 * b' v.2, by simpa [mul_pow] using Nat.mul_le_mul l l',
        fun v => ⟨(p _).1.mul (q _).1, (p _).2.mul (q _).2⟩, by simp [sum_mul_sum, Fintype.sum_prod_type]⟩
    | le _ m p => obtain ⟨V, a, b, l, p, e⟩ := p; exact ⟨V, a, b, l.trans (by gcongr), fun v => (p v).imp (·.le m) (·.le m), e⟩
  choose V a b l p e using fun i => key (h i)
  have fin : T.Finite := fin.biUnion (by simp)
  exact ⟨V, a, b, (few.pow _).mono l, DigitsOn.cost_digitsOn_of_hasFewDigits (fin.image _) few fun i => Set.forall_mem_range.2 fun v => (p i v).1,
    DigitsOn.cost_digitsOn_of_hasFewDigits (fin.image _) few fun i => Set.forall_mem_range.2 fun v => (p i v).2, e⟩

namespace Digit.Frame
variable (F : Frame X d) {a b c : X.G}

def mat (a b : X.G) : X.A →+ Matrix (F.V a) (F.V b) k := .mk' (fun f => .of fun p q => F.cov b q (F.vec a p * f)) fun _ _ => by ext; simp [mul_add]

theorem mat_apply (f p q) : F.mat a b f p q = F.cov b q (F.vec a p * f) := rfl

theorem mat_mul {f} (h : f ∈ X.deg (b - a)) (g) : F.mat a b f * F.mat b c g = F.mat a c (f * g) := by
  ext p r
  rw [mat_apply, ← mul_assoc, ← F.sum (X.mul_mem (F.vec_mem a p) h (add_sub_cancel a b))]
  simp [Matrix.mul_apply, mat_apply, sum_mul]

theorem push_box (f) (g : Y.A) : F.push a b ((X.snd Y).ring g * (X.fst Y).ring f) = g • (F.mat a b f).map (algebraMap k _) := by
  ext p q
  change evalFst _ _ = _
  rw [mul_left_comm, ← map_mul, evalFst_mul]
  simp [mat_apply, Algebra.smul_def, mul_comm]

theorem push_mul {e : Y.G} {f} (h : f ∈ (X.prod Y).deg (b - a, e)) (g) : F.push a b f * F.push b c g = F.push a c (f * g) := by
  refine box_deg_induction h (fun f h y _ => ?_) fun _ _ p q => by simp only [map_add, add_mul, Matrix.add_mul, p, q]
  refine box_induction (fun g z => ?_) (fun _ _ p q => by simp only [map_add, mul_add, Matrix.mul_add, p, q]) g
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul]
  simp only [push_box, ← F.mat_mul h, Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm z]

variable {a b : I → X.G} (p : ∀ i, F.V (a i)) (q : ∀ i, F.V (b i))

theorem mat_digits {f} (ha : ShortDeg u a) (hb : ShortDeg u b) (h : Digits u f) : Digits u fun i => F.mat _ _ (f i) (p i) (q i) :=
  F.cov_digits q hb ((F.vec_digits p ha).mul h)

theorem push_digits {f : I → (X.prod Y).A} (ha : ShortDeg u a) (hb : ShortDeg u b) (h : Digits u f) : Digits u fun i => F.push _ _ (f i) (p i) (q i) := by
  obtain ⟨V, x, y, few, hx, hy, e⟩ := h.tensor (k := k) (A := X.A) (B := Y.A)
  refine (Digits.univ_sum (f := fun i v => F.mat _ _ (x i v) (p i) (q i) • y i v)
    ((F.mat_digits (fun i : Σ i, V i => p i.1) (fun i => q i.1) (ha.comp Sigma.fst) (hb.comp _) (digits₁_iff.1 hx)).smul (digits₁_iff.1 hy)) few).congr fun i => ?_
  have this (v : V i) : (x i v ⊗ₜ[k] y i v : (X.prod Y).A) = (X.snd Y).ring (y i v) * (X.fst Y).ring (x i v) :=
    .symm ((Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp))
  rw [e, map_sum, Matrix.sum_apply]
  exact sum_congr rfl fun v _ => by rw [this, push_box]; simp [Algebra.smul_def, mul_comm]

end Digit.Frame

end Arakelov
