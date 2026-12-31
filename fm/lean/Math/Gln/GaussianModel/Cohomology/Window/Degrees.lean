import Gln.GaussianModel.Cohomology.Defs

namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety TensorProduct
variable {k : Type} [Field k] {X Y Z : Variety k} (a b : (X.prod Y).G)

theorem fst_add : (a + b).1 = a.1 + b.1 := rfl
theorem snd_add : (a + b).2 = a.2 + b.2 := rfl
theorem fst_sub : (a - b).1 = a.1 - b.1 := rfl
theorem snd_sub : (a - b).2 = a.2 - b.2 := rfl
theorem fst_neg : (-a).1 = -a.1 := rfl
theorem snd_neg : (-a).2 = -a.2 := rfl
theorem fst_zero : (0 : (X.prod Y).G).1 = 0 := rfl
theorem snd_zero : (0 : (X.prod Y).G).2 = 0 := rfl
theorem fst_nsmul (n : ℕ) : (n • a).1 = n • a.1 := rfl
theorem snd_nsmul (n : ℕ) : (n • a).2 = n • a.2 := rfl
theorem fst_zsmul (n : ℤ) : (n • a).1 = n • a.1 := rfl
theorem snd_zsmul (n : ℤ) : (n • a).2 = n • a.2 := rfl
theorem deg_fst (g : X.G) : (X.fst Y).deg g = (g, 0) := rfl
theorem deg_snd (g : Y.G) : (X.snd Y).deg g = (0, g) := rfl
theorem deg_pair (f : Map Z X) (g : Map Z Y) [f.Linear] [g.Linear] : (f.pair g).deg a = f.deg a.1 + g.deg a.2 := rfl
theorem deg_comp (f : Map Y X) (g : Map Z Y) (a : X.G) : (f.comp g).deg a = g.deg (f.deg a) := rfl
theorem deg_id (a : X.G) : (Map.id X).deg a = a := rfl

macro "product_degrees" : tactic => `(tactic| ((repeat' refine Prod.ext ?_ ?_) <;>
  (try simp only [Window.fst_add, Window.snd_add, Window.fst_sub, Window.snd_sub, Window.fst_neg, Window.snd_neg, Window.fst_zero, Window.snd_zero, Window.fst_nsmul, Window.snd_nsmul,
    Window.fst_zsmul, Window.snd_zsmul, deg_fst, deg_snd, deg_pair, deg_comp, deg_id]) <;> module))

def outer (a : X.A) (b : Y.A) : (X.prod Y).A := a ⊗ₜ b

theorem outer_mul (a c : X.A) (b d : Y.A) : outer a b * outer c d = outer (a * c) (b * d) := Algebra.TensorProduct.tmul_mul_tmul ..
theorem ring_fst (a : X.A) : (X.fst Y).ring a = outer a 1 := rfl
theorem ring_snd (b : Y.A) : (X.snd Y).ring b = outer 1 b := rfl
theorem ring_pair (f : Map Z X) (g : Map Z Y) [f.Linear] [g.Linear] (a b) : (f.pair g).ring (outer a b) = f.ring a * g.ring b := rfl

macro "outer_forms" : tactic => `(tactic| simp only [ring_pair, ring_fst, ring_snd, outer_mul, Map.comp_ring, Map.id_ring, RingHom.comp_apply, RingHom.id_apply, one_mul, mul_one])

theorem outer_mem {g : (X.prod Y).G} {a b} (ha : a ∈ X.deg g.1) (hb : b ∈ Y.deg g.2) : outer a b ∈ (X.prod Y).deg g := Submodule.apply_mem_map₂ _ ha hb

@[elab_as_elim] theorem outer_induction {g : (X.prod Y).G} {P : (X.prod Y).A → Prop} {z} (h : z ∈ (X.prod Y).deg g) (of : ∀ a ∈ X.deg g.1, ∀ b ∈ Y.deg g.2, P (outer a b))
    (add : ∀ x y, P x → P y → P (x + y)) : P z := prod_induction (C := P) h of add

end GaussianCohomology.Window
