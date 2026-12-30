import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.CocycleValues
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
namespace ArtinSoluble.L.Rep.Uniq
open Matrix Density
variable {k G ν : Type} [Field k] [Fintype ν] [DecidableEq ν]

theorem exists_test {V : Submodule k (G → k)} (hV : V.FG) : ∃ X : Finset G, ∀ f ∈ V, (∀ x ∈ X, f x = 0) → f = 0 := by
  classical
  have := Module.Finite.iff_fg.2 hV
  obtain ⟨N, hN⟩ : ∃ N : Finset G → Submodule k V, ∀ X f, f ∈ N X ↔ ∀ x ∈ X, f.1 x = 0 :=
    ⟨fun X => ⨅ x ∈ X, LinearMap.ker (LinearMap.proj x ∘ₗ V.subtype), by simp⟩
  obtain ⟨_, ⟨X, rfl⟩, hX⟩ := IsArtinian.set_has_minimal (Set.range N) (Set.range_nonempty _)
  refine ⟨X, fun f hf h0 => funext fun x => ?_⟩
  have : N (insert x X) = N X := eq_of_le_of_not_lt (fun f => by simp [hN]) (hX _ ⟨_, rfl⟩)
  exact (hN _ ⟨f, hf⟩).1 (this.ge ((hN _ _).2 h0)) x (by simp)

variable [Group G] {H : Subgroup G} {W W' : MatRep G ν k}

theorem trace_eq_of_coeff (s : Submodule.span k (Set.range W.lin) = ⊤) (s' : Submodule.span k (Set.range W'.lin) = ⊤)
    {l l' v v' : ν → k} (h0 : l ⬝ᵥ v ≠ 0) (h : ∀ g, l ⬝ᵥ W g *ᵥ v = l' ⬝ᵥ W' g *ᵥ v') (g) : (W g).trace = (W' g).trace := by
  have h1 : l' ⬝ᵥ v' ≠ 0 := fun a => h0 (by simpa [a] using h 1)
  have key (x) : l ⬝ᵥ W.lin.asAlgebraHom x v = l' ⬝ᵥ W'.lin.asAlgebraHom x v' := by
    induction x using MonoidAlgebra.induction_on <;> simp_all
  obtain ⟨f, hf⟩ := exists_equiv s s' (v := v) (w := v') (fun a => by simp [a] at h1) fun x hx => by
    by_contra a
    obtain ⟨y, hy⟩ := orbit_surjective s' a v'
    exact h1 (by simpa [hx, hy] using (key (y * x)).symm)
  rw [← trace_toLin'_eq, ← trace_toLin'_eq, ← LinearMap.trace_conj' _ f]
  exact congrArg _ (LinearMap.ext fun x => (hf g (f.symm x)).trans (by simp))

structure Coc (W : MatRep G ν k) (H : Subgroup G) (τ : G) (a : k) (h : G → ν → k) : Prop where
  mul : ∀ x y, h (x * y) = h x + W.lin x (h y)
  triv : ∀ x ∈ H, W x = 1
  scalar : W τ = a • 1

variable {τ γ x y : G} {a a' : k} {h h' b b' : G → ν → k} {V V' : MatRep G ν k}

theorem Coc.add (c : Coc W H τ a h) (hx : x ∈ H) (g) : h (x * g) = h x + h g := by simp [c.mul, c.triv x hx]

theorem Coc.conj (c : Coc W H τ a h) (hx : x ∈ H) (g) : h (g * x * g⁻¹) = W g *ᵥ h x :=
  cocycle_conj c.mul (LinearMap.ext fun _ => by simp [c.triv x hx]) g

theorem trace_eq_of_mul (hn : H.Normal) (s : Submodule.span k (Set.range W.lin) = ⊤)
    (s' : Submodule.span k (Set.range W'.lin) = ⊤) (c : Coc W H τ a h) (c' : Coc W' H τ a h') (d : Coc V H τ a' b)
    (d' : Coc V' H τ a' b') (ha : a ≠ a') {l l' e e' : ν → k} (hx : ∃ x ∈ H, l ⬝ᵥ h x ≠ 0) (hy : ∃ y ∈ H, e ⬝ᵥ b y ≠ 0)
    (E : ∀ x ∈ H, l ⬝ᵥ h (x * γ) * e ⬝ᵥ b (x * γ) = l' ⬝ᵥ h' (x * γ) * e' ⬝ᵥ b' (x * γ)) (g) : (W g).trace = (W' g).trace := by
  obtain ⟨y, hy, y0⟩ := hy
  have E1 (x) (hx : x ∈ H) : l ⬝ᵥ h x * e ⬝ᵥ b y + l ⬝ᵥ h y * e ⬝ᵥ b x = l' ⬝ᵥ h' x * e' ⬝ᵥ b' y + l' ⬝ᵥ h' y * e' ⬝ᵥ b' x := by
    have e0 := E 1 H.one_mem
    have e1 := E x hx
    have e2 := E y hy
    have e3 := E _ (H.mul_mem hx hy)
    simp only [mul_assoc, one_mul, c.add, c'.add, d.add, d'.add, hx, hy, dotProduct_add] at e0 e1 e2 e3
    linear_combination e3 - e1 - e2 + e0
  have E2 (x) (hx : x ∈ H) : e ⬝ᵥ b y * l ⬝ᵥ h x = e' ⬝ᵥ b' y * l' ⬝ᵥ h' x := by
    have := E1 _ (hn.conj_mem x hx τ)
    simp only [c.conj hx, c'.conj hx, d.conj hx, d'.conj hx, c.scalar, c'.scalar, d.scalar, d'.scalar, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul] at this
    exact mul_left_cancel₀ (sub_ne_zero.2 ha) (by linear_combination this - a' * E1 x hx)
  obtain ⟨x, hx, x0⟩ := hx
  refine trace_eq_of_coeff s s' (l := (e ⬝ᵥ b y) • l) (l' := (e' ⬝ᵥ b' y) • l') (v := h x) (v' := h' x) (by simp [x0, y0]) (fun g => ?_) g
  simpa [c.conj hx, c'.conj hx] using E2 _ (hn.conj_mem x hx g)

end ArtinSoluble.L.Rep.Uniq
