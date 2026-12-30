import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SphericalHeckeOperators

open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCompactAverage

theorem avg_pure {K X V : Type} [Group K] [MulAction K X] [AddCommGroup V] [Module ℂ V] (e : X → V) (ρ : K → V →ₗ[ℂ] V)
    (hρ : ∀ κ x, ρ κ (e x) = e (κ • x)) (fin : ∀ x : X, (MulAction.orbit K x).Finite)
    (v : V) (hv : v ∈ Submodule.span ℂ (Set.range e)) (fx : ∀ κ, ρ κ v = v) :
    v ∈ Submodule.span ℂ {θ | ∃ x, θ = ∑ y ∈ (fin x).toFinset, e y} := by
  obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
  let Ys : SubMulAction K X :=
    { carrier := {y | ∃ x ∈ d.support, y ∈ MulAction.orbit K x}
      smul_mem' := fun κ y ⟨x, hx, hy⟩ => ⟨x, hx, MulAction.mem_orbit_of_mem_orbit κ hy⟩ }
  have : Finite Ys := by
    have : ({y | ∃ x ∈ d.support, y ∈ MulAction.orbit K x} : Set X).Finite :=
      (Set.Finite.biUnion d.support.finite_toSet fun x _ => fin x).subset fun y ⟨x, hx, hy⟩ => Set.mem_biUnion hx hy
    exact this.to_subtype
  let P := (MulAction.toPermHom K Ys).range
  have : Fintype P := Fintype.ofFinite _
  choose κ hκ using fun σ : P => σ.2
  have act : ∀ (σ : P) (z : Ys), κ σ • z.1 = (σ.1 z).1 := fun σ z => by rw [← hκ σ]; rfl
  have key : ∀ z : Ys, ∑ σ : P, e (σ.1 z).1 ∈ Submodule.span ℂ {θ | ∃ x, θ = ∑ y ∈ (fin x).toFinset, e y} := fun z => by
    have h1 : ∀ y ∈ (fin z.1).toFinset, ∑ σ : P, e (κ σ • y) = ∑ σ : P, e (σ.1 z).1 := fun y hy => by
      obtain ⟨τ, rfl⟩ := (fin z.1).mem_toFinset.1 hy
      let τ' : P := ⟨MulAction.toPermHom K Ys τ, τ, rfl⟩
      rw [← Equiv.sum_comp (Equiv.mulRight τ') (fun σ : P => e (σ.1 z).1)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have := act σ (τ • z)
      rw [show ((τ • z : Ys) : X) = τ • z.1 from rfl] at this
      rw [show (fun m : K => m • z.1) τ = τ • z.1 from rfl, this]
      rfl
    have h2 : ∀ σ : P, ∑ y ∈ (fin z.1).toFinset, e (κ σ • y) = ∑ y ∈ (fin z.1).toFinset, e y := fun σ =>
      Finset.sum_nbij' (fun y => κ σ • y) (fun y => (κ σ)⁻¹ • y)
        (fun y hy => (fin z.1).mem_toFinset.2 (MulAction.mem_orbit_of_mem_orbit _ ((fin z.1).mem_toFinset.1 hy)))
        (fun y hy => (fin z.1).mem_toFinset.2 (MulAction.mem_orbit_of_mem_orbit _ ((fin z.1).mem_toFinset.1 hy)))
        (fun y _ => inv_smul_smul _ _) (fun y _ => smul_inv_smul _ _) (fun _ _ => rfl)
    have h3 : ((fin z.1).toFinset.card : ℂ) • ∑ σ : P, e (σ.1 z).1 = (Fintype.card P : ℂ) • ∑ y ∈ (fin z.1).toFinset, e y := by
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← Finset.sum_const, ← Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun σ _ => h2 σ,
        Finset.sum_const, Finset.card_univ]
    have c0 : ((fin z.1).toFinset.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem ((fin z.1).mem_toFinset.2 (MulAction.mem_orbit_self z.1)))
    rw [← inv_smul_smul₀ c0 (∑ σ : P, e (σ.1 z).1), h3]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨z.1, rfl⟩))
  have p0 : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have s : (Fintype.card P : ℂ) • (d.sum fun i a => a • e i) = ∑ x ∈ d.support.attach, d x.1 • ∑ σ : P, e (κ σ • x.1) := by
    rw [Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_congr rfl fun σ _ => fx (κ σ)]
    simp only [Finsupp.sum, map_sum, map_smul, hρ, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_attach _ (fun x => ∑ σ : P, d x • e (κ σ • x))).symm
  rw [← inv_smul_smul₀ p0 (d.sum fun i a => a • e i), s]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_)
  have := key ⟨x.1, x.1, x.2, MulAction.mem_orbit_self _⟩
  rwa [← Finset.sum_congr rfl fun σ _ => congrArg e (act σ ⟨x.1, x.1, x.2, MulAction.mem_orbit_self _⟩)] at this

end GeneralLinearForms.Proofs₂.HeckeCompactAverage
