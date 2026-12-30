import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.GermCharts

noncomputable section
namespace ArthurParameters.Carrier.Germs
open RamanujanBound Variety MvPowerSeries
variable {k Z : Type} [Field k] {P : Variety k} {d : ℕ} (T : Z → Germ P d) {g h : P.G} {f f' : Z → MvPowerSeries (Fin d) k} {a : P.A} {y z : Z}

def evals : P.A →ₐ[k] Z → MvPowerSeries (Fin d) k := ⟨RingHom.pi fun z => (T z).eval, fun c => funext fun z => (T z).eval.commutes c⟩
@[simp] theorem evals_apply : evals T a z = (T z).eval a := rfl

theorem IsFormal.of_mem (ha : a ∈ P.deg g) : IsFormal T g (evals T a) := fun z _ => ⟨1, (T z).pt.ideal.one_notMem, a, by simpa, by simp⟩

variable {T} in
theorem IsFormal.mul (u : IsFormal T g f) (v : IsFormal T h f') : IsFormal T (g + h) (f * f') := fun z n => by
  obtain ⟨⟨s, hs, a, ha, e⟩, t, ht, b, hb, e'⟩ := And.intro (u z n) (v z n)
  exact ⟨s * t, (T z).pt.isPrime.mul_notMem hs ht, _, P.mul_mem ha hb (add_add_add_comm ..), fun y => mem_small.1 <| by
    simpa [mul_mul_mul_comm] using Ideal.mul_sub_mul_mem _ (mem_small.2 (e y)) (mem_small.2 (e' y))⟩

def formal (g : P.G) : Submodule k (Z → MvPowerSeries (Fin d) k) where
  carrier := {f | IsFormal T g f}
  zero_mem' := by simpa using IsFormal.of_mem T (zero_mem (P.deg g))
  smul_mem' c f h := by simpa [Algebra.smul_def] using (IsFormal.of_mem T (SetLike.algebraMap_mem_graded P.deg c)).mul h
  add_mem' u v z n := by
    obtain ⟨⟨s, hs, a, ha, e⟩, t, ht, b, hb, e'⟩ := And.intro (u z n) (v z n)
    refine ⟨s * t, (T z).pt.isPrime.mul_notMem hs ht, _, add_mem (P.mul_mem t.mem ha (by dsimp; abel)) (P.mul_mem s.mem hb (by dsimp; abel)),
      fun y => mem_small.1 ?_⟩
    convert add_mem (Ideal.mul_mem_left _ ((T y).eval t.val) (mem_small.2 (e y))) (Ideal.mul_mem_left _ ((T y).eval s.val) (mem_small.2 (e' y))) using 1
    simp; ring

theorem evals_mem (ha : a ∈ P.deg g) : evals T a ∈ formal T g := IsFormal.of_mem T ha

variable {T} in
theorem formal_mul {l : P.G} (u : f ∈ formal T g) (v : f' ∈ formal T h) (e : g + h = l := by first | rfl | abel) : f * f' ∈ formal T l :=
  e ▸ IsFormal.mul u v

def rational (g : P.G) : Submodule k (Z → MvPowerSeries (Fin d) k) where
  carrier := {f | ∃ h, ∃ b ∈ formal T h, (∀ z, b z ≠ 0) ∧ b * f ∈ formal T (h + g)}
  zero_mem' := ⟨0, _, evals_mem T P.one_mem, by simp, by simp⟩
  smul_mem' c f := fun ⟨h, b, m, n, e⟩ => ⟨h, b, m, n, by simpa using Submodule.smul_mem _ c e⟩
  add_mem' := fun ⟨h, b, m, n, e⟩ ⟨h', b', m', n', e'⟩ => ⟨h + h', _, formal_mul m m', fun z => mul_ne_zero (n z) (n' z), by
    convert add_mem (formal_mul (l := h + h' + g) m' e) (formal_mul m e') using 1; ring⟩

def sums : Subalgebra k (Z → MvPowerSeries (Fin d) k) := Algebra.adjoin k {f | ∃ g, f ∈ formal T g}

variable {T}

theorem formal_le : formal T g ≤ rational T g := fun f h => ⟨0, _, evals_mem T P.one_mem, by simp, by simpa⟩
theorem mem_sums (m : f ∈ formal T g) : f ∈ sums T := Algebra.subset_adjoin ⟨g, m⟩

instance : SetLike.GradedMonoid (rational T) where
  one_mem := formal_le (by simpa using evals_mem T P.one_mem)
  mul_mem g g' _ _ := fun ⟨h, b, m, n, e⟩ ⟨h', b', m', n', e'⟩ => ⟨h + h', _, formal_mul m m', fun z => mul_ne_zero (n z) (n' z),
    mul_mul_mul_comm b .. ▸ formal_mul e e'⟩

theorem rational_mul {l : P.G} (u : f ∈ rational T g) (v : f' ∈ rational T h) (e : g + h = l := by first | rfl | abel) : f * f' ∈ rational T l :=
  e ▸ SetLike.mul_mem_graded u v

theorem rational_div (u : f ∈ rational T g) (n : ∀ z, f z ≠ 0) (v : f * f' ∈ rational T h) : f' ∈ rational T (h - g) := by
  obtain ⟨⟨l, b, m, nb, e⟩, l', b', m', nb', e'⟩ := And.intro u v
  exact ⟨_, _, formal_mul e m' rfl, fun z => mul_ne_zero (mul_ne_zero (nb z) (n z)) (nb' z), by
    convert formal_mul (l := l + g + l' + (h - g)) m e' using 1; ring⟩

namespace IsTube
variable (H : IsTube T)
include H

theorem eq_zero (m : f ∈ rational T g) (e : f y = 0) : f = 0 :=
  let ⟨_, _, _, n, m⟩ := m; funext fun z => (mul_eq_zero.1 (H.identity m y z (by simp [e]))).resolve_left (n z)

theorem order_eq (m : f ∈ rational T g) (e : (T y).pt = (T z).pt) : (f y).order = (f z).order := by
  have key {g f} (m : f ∈ formal T g) : (f y).order = (f z).order := ENat.eq_of_forall_natCast_le_iff fun n => by
    obtain ⟨s, hs, a, ha, c⟩ := m z n
    have (y) (hs : s.val ∉ (T y).pt.ideal) : n ≤ (f y).order ↔ n ≤ ((T y).eval a).order := by
      rw [← mem_small, ← mem_small, ← Ideal.unit_mul_mem_iff_mem _ (Germ.isUnit hs), ← Submodule.sub_mem_iff_left _ (mem_small.2 (c y)), sub_sub_cancel]
    rw [this z hs, this y (e ▸ hs), H.unique e ⟨_, a, ha⟩]
  obtain ⟨_, b, hb, n, m⟩ := m
  have := key m
  simp only [Pi.mul_apply, order_mul, key hb] at this
  exact WithTop.add_left_cancel (mt order_eq_top_iff.1 (n z)) this

theorem value_eq_zero (m : f ∈ rational T g) (e : (T y).pt = (T z).pt) : constantCoeff (f y) = 0 ↔ constantCoeff (f z) = 0 := by
  simp only [← one_le_order_iff_constCoeff_eq_zero, H.order_eq m e]

end IsTube
end ArthurParameters.Carrier.Germs
