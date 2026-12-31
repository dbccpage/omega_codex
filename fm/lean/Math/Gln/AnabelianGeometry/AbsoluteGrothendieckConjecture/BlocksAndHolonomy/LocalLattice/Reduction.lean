import Mathlib

namespace AbsoluteGrothendieck.HolonomyTower.LocalLattice
noncomputable section

variable {K : Type} [Field K]

structure constantTermDecomposition (k : Type) [Field k] [Algebra k K] (O : Subring K) (s : K) : Prop where
  alg : ∀ a : k, algebraMap k K a ∈ O
  sm : s ∈ O
  dec : ∀ x ∈ O, ∃ a : k, ∃ y ∈ O, x = algebraMap k K a + s * y
  uni : ∀ a : k, ∀ y ∈ O, algebraMap k K a = s * y → a = 0

variable {k : Type} [Field k] [Algebra k K] {O : Subring K} {s : K}

theorem constantTerm_unique_of_add_mul_eq (D : constantTermDecomposition k O s) {a a' : k} {y y' : K} (hy : y ∈ O) (hy' : y' ∈ O)
    (h : algebraMap k K a + s * y = algebraMap k K a' + s * y') : a = a' := by
  have := D.uni (a - a') (y' - y) (O.sub_mem hy' hy) (by rw [map_sub]; linear_combination h)
  exact sub_eq_zero.mp this

def localRingSubmodule (D : constantTermDecomposition k O s) : Submodule k K where
  carrier := O
  add_mem' := fun ha hb => O.add_mem ha hb
  zero_mem' := O.zero_mem
  smul_mem' := fun c x hx => by
    rw [Algebra.smul_def]; exact O.mul_mem (D.alg c) hx

def localConstantTerm (D : constantTermDecomposition k O s) (x : localRingSubmodule D) : k := Classical.choose (D.dec x.1 x.2)

theorem r0_spec (D : constantTermDecomposition k O s) (x : localRingSubmodule D) :
    ∃ y ∈ O, x.1 = algebraMap k K (localConstantTerm D x) + s * y :=
  Classical.choose_spec (D.dec x.1 x.2)

theorem localConstantTerm_eq (D : constantTermDecomposition k O s) (x : localRingSubmodule D) {a : k} {y : K} (hy : y ∈ O)
    (h : x.1 = algebraMap k K a + s * y) : localConstantTerm D x = a := by
  obtain ⟨y', hy', h'⟩ := r0_spec D x
  exact constantTerm_unique_of_add_mul_eq D hy' hy (h'.symm.trans h)

def localConstantTermLinear (D : constantTermDecomposition k O s) : localRingSubmodule D →ₗ[k] k where
  toFun := localConstantTerm D
  map_add' x x' := by
    obtain ⟨y, hy, h⟩ := r0_spec D x
    obtain ⟨y', hy', h'⟩ := r0_spec D x'
    apply localConstantTerm_eq D (x + x') (O.add_mem hy hy')
    have : (x + x').1 = x.1 + x'.1 := rfl
    rw [this, h, h', map_add]; ring
  map_smul' c x := by
    obtain ⟨y, hy, h⟩ := r0_spec D x
    apply localConstantTerm_eq D (c • x) (O.mul_mem (D.alg c) hy)
    have : (c • x).1 = algebraMap k K c * x.1 := Algebra.smul_def c x.1
    rw [this, h, RingHom.id_apply, smul_eq_mul, map_mul]; ring

theorem exists_linear_reduction_mod_uniformizer (D : constantTermDecomposition k O s) :
    ∃ red : K →ₗ[k] k, ∀ x ∈ O, ∃ y ∈ O, x = algebraMap k K (red x) + s * y := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (localConstantTermLinear D)
  refine ⟨g, fun x hx => ?_⟩
  have : g x = localConstantTerm D ⟨x, hx⟩ := by
    have := LinearMap.congr_fun hg ⟨x, hx⟩
    simpa [localConstantTermLinear] using this
  rw [this]; exact r0_spec D ⟨x, hx⟩

variable (D : constantTermDecomposition k O s) {red : K →ₗ[k] k}
  (hr : ∀ x ∈ O, ∃ y ∈ O, x = algebraMap k K (red x) + s * y)
include D hr

theorem red_eq_of_eq_algebraMap_add_mul {x y : K} {a : k} (hx : x ∈ O) (hy : y ∈ O) (h : x = algebraMap k K a + s * y) :
    red x = a := by
  obtain ⟨y', hy', h'⟩ := hr x hx
  exact constantTerm_unique_of_add_mul_eq D hy' hy (h'.symm.trans h)

theorem red_algebraMap_eq_self (a : k) : red (algebraMap k K a) = a :=
  red_eq_of_eq_algebraMap_add_mul D hr (D.alg a) O.zero_mem (by simp)

theorem red_mul_of_mem {x x' : K} (hx : x ∈ O) (hx' : x' ∈ O) : red (x * x') = red x * red x' := by
  obtain ⟨y, hy, h⟩ := hr x hx
  obtain ⟨y', hy', h'⟩ := hr x' hx'
  refine red_eq_of_eq_algebraMap_add_mul D hr (O.mul_mem hx hx')
    (y := y * algebraMap k K (red x') + algebraMap k K (red x) * y' + s * y * y')
    (O.add_mem (O.add_mem (O.mul_mem hy (D.alg _)) (O.mul_mem (D.alg _) hy'))
      (O.mul_mem (O.mul_mem D.sm hy) hy')) ?_
  calc x * x' = (algebraMap k K (red x) + s * y) * (algebraMap k K (red x') + s * y') := by
        rw [← h, ← h']
    _ = _ := by rw [map_mul]; ring

theorem exists_eq_mul_of_red_eq_zero {x : K} (hx : x ∈ O) (h0 : red x = 0) : ∃ y ∈ O, x = s * y := by
  obtain ⟨y, hy, h⟩ := hr x hx
  exact ⟨y, hy, by rw [h, h0, map_zero, zero_add]⟩

end
end AbsoluteGrothendieck.HolonomyTower.LocalLattice
