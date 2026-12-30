import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.WronskianHyperplane
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.LinearDisjointness

noncomputable section

open TensorProduct

namespace PadicSections.G.WronskianOnBasis

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def wl (dr : Derivation k F F) (U : Submodule k F) (v : F) : U →ₗ[k] F where
  toFun u := (u : F) * dr v - v * dr u
  map_add' a b := by
    simp only [Submodule.coe_add, map_add]
    ring
  map_smul' a u := by
    simp only [Submodule.coe_smul, RingHom.id_apply]
    rw [dr.map_smul]
    simp only [Algebra.smul_def]
    ring

theorem wronskianLinearMap_apply (dr : Derivation k F F) (U : Submodule k F) (v : F) (u : U) :
    wl dr U v u = (u : F) * dr v - v * dr u := rfl

theorem wronskian_vanishes_of_basis (dr : Derivation k F F) (U : Submodule k F) {n : ℕ}
    (b : Module.Basis (Fin n) k U) (h : ∀ j j', (b j : F) * dr (b j') = (b j' : F) * dr (b j)) :
    ∀ u ∈ U, ∀ u' ∈ U, u * dr u' = u' * dr u := by
  have h1 : ∀ j', wl dr U (b j') = 0 := by
    intro j'
    apply b.ext
    intro j
    rw [wronskianLinearMap_apply, LinearMap.zero_apply, h j j', sub_self]
  have h2 : ∀ u : U, wl dr U u = 0 := by
    intro u
    apply b.ext
    intro j
    have := LinearMap.congr_fun (h1 j) u
    rw [wronskianLinearMap_apply, LinearMap.zero_apply] at this ⊢
    linear_combination -this
  intro u hu u' hu'
  have := LinearMap.congr_fun (h2 ⟨u', hu'⟩) ⟨u, hu⟩
  rw [wronskianLinearMap_apply, LinearMap.zero_apply] at this
  linear_combination this

theorem fin_of_proj {K L : Type} [Field K] [Algebra k K] [Field L] [Algebra k L]
    (dr : Derivation k F F) (U : Submodule k F) [FiniteDimensional k U] {n : ℕ}
    (b : Module.Basis (Fin n) k U) (ψ : K →ₐ[k] L) (g : F →ₐ[k] L)
    (hinj : Function.Injective (Algebra.TensorProduct.productMap ψ g)) (c : Fin n → K) (hc : c ≠ 0)
    (x y : L) (hxy : ∀ j, ψ (c j) = x * g (b j) + y * g (dr (b j))) :
    ∃ U' : Submodule k F, U' ≤ U ∧ Module.finrank k U' + 1 = Module.finrank k U ∧
      ∀ u ∈ U', ∀ u' ∈ U', u * dr u' = u' * dr u := by
  obtain ⟨j0, hj0⟩ : ∃ j, c j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (funext hcon)
  have hpos : 0 < Module.finrank k U := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    exact Nat.pos_of_ne_zero (fun h0 => (h0 ▸ j0).elim0)
  by_cases hall : ∀ j j', (b j : F) * dr (b j') = (b j' : F) * dr (b j)
  · exact PadicSections.G.WronskianHyperplane.g_of_all dr U hpos (wronskian_vanishes_of_basis dr U b hall)
  push Not at hall
  obtain ⟨j1, j2, hm⟩ := hall
  set m : F := (b j1 : F) * dr (b j2) - (b j2 : F) * dr (b j1) with hmdef
  have hm' : m ≠ 0 := sub_ne_zero.mpr hm
  obtain ⟨ν, hν⟩ : ∃ ν : Module.Dual k K, ν (c j0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hj0 ((Module.forall_dual_apply_eq_zero_iff k (c j0)).mp hcon)
  have key : ∀ j, algebraMap k F (ν (c j)) * m
      - algebraMap k F (ν (c j1)) * ((b j : F) * dr (b j2) - (b j2 : F) * dr (b j))
      + algebraMap k F (ν (c j2)) * ((b j : F) * dr (b j1) - (b j1 : F) * dr (b j)) = 0 := by
    intro j
    have hL : ∑ i : Fin 3, ψ (![c j, c j1, c j2] i) *
        g (![m, -((b j : F) * dr (b j2) - (b j2 : F) * dr (b j)),
          (b j : F) * dr (b j1) - (b j1 : F) * dr (b j)] i) = 0 := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hxy j, hxy j1, hxy j2, hmdef]
      simp only [map_sub, map_mul, map_neg]
      ring
    have := PadicSections.G.LinearRelationDescent.proj ψ g hinj _ _ hL ν
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Algebra.smul_def] at this
    linear_combination this
  let cf : U →ₗ[k] k := ∑ j, ν (c j) • b.coord j
  have hcf : ∀ j, cf (b j) = ν (c j) := by
    intro j
    simp [cf, LinearMap.sum_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  have hcf0 : cf ≠ 0 := by
    intro h0
    have := hcf j0
    rw [h0, LinearMap.zero_apply] at this
    exact hν this.symm
  set α : F := (algebraMap k F (ν (c j1)) * dr (b j2) - algebraMap k F (ν (c j2)) * dr (b j1)) / m
  set β : F := (algebraMap k F (ν (c j2)) * (b j1 : F) - algebraMap k F (ν (c j1)) * (b j2 : F)) / m
  let R : U →ₗ[k] F :=
    { toFun := fun u => α * u + β * dr u
      map_add' := fun a a' => by
        simp only [Submodule.coe_add, map_add]
        ring
      map_smul' := fun a u => by
        simp only [Submodule.coe_smul, RingHom.id_apply]
        rw [dr.map_smul]
        simp only [Algebra.smul_def]
        ring }
  have hR : (Algebra.linearMap k F).comp cf = R := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, hcf j]
    change algebraMap k F (ν (c j)) = α * (b j : F) + β * dr (b j)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hm']
    linear_combination key j
  refine PadicSections.G.WronskianHyperplane.g_of_fun dr U cf hcf0 α β fun u => ?_
  exact LinearMap.congr_fun hR u

end PadicSections.G.WronskianOnBasis
