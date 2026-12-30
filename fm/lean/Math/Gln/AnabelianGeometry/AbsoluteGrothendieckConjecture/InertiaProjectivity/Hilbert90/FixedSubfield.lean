import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Hilbert90.Dedekind

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def fixedSubfieldOfSubgroup (H : Subgroup (padicInertiaSubgroup p)) : Subfield (PadicAlgebraicClosure p) where
  carrier := InertiaFixedElements₂ p H
  mul_mem' := fun {x y} hx hy σ hσ => by
    rw [map_mul, mem_inertiaFixed_iff.1 hx σ hσ, mem_inertiaFixed_iff.1 hy σ hσ]
  one_mem' := fun σ _ => map_one _
  add_mem' := fun {x y} hx hy σ hσ => by
    rw [map_add, mem_inertiaFixed_iff.1 hx σ hσ, mem_inertiaFixed_iff.1 hy σ hσ]
  zero_mem' := fun σ _ => map_zero _
  neg_mem' := fun {x} hx σ hσ => by rw [map_neg, mem_inertiaFixed_iff.1 hx σ hσ]
  inv_mem' := fun x hx σ hσ => by rw [map_inv₀, mem_inertiaFixed_iff.1 hx σ hσ]

theorem mem_fixedSubfieldOfSubgroup_iff {H : Subgroup (padicInertiaSubgroup p)} {x : PadicAlgebraicClosure p} : x ∈ fixedSubfieldOfSubgroup H ↔ x ∈ InertiaFixedElements₂ p H := Iff.rfl

theorem inertiaFixed_antitone {H' H'' : Subgroup (padicInertiaSubgroup p)} (hle : H'' ≤ H') {x : PadicAlgebraicClosure p}
    (hx : x ∈ InertiaFixedElements₂ p H') : x ∈ InertiaFixedElements₂ p H'' := fun σ hσ => hx σ (hle hσ)

theorem eval_mem_fixed_field_of_coeff_mem {H : Subgroup (padicInertiaSubgroup p)} (g : (PadicAlgebraicClosure p)[X]) (hg : ∀ i, g.coeff i ∈ InertiaFixedElements₂ p H)
    {x : PadicAlgebraicClosure p} (hx : x ∈ InertiaFixedElements₂ p H) : g.eval x ∈ InertiaFixedElements₂ p H := by
  rw [← mem_fixedSubfieldOfSubgroup_iff, eval_eq_sum_range]
  exact Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (hg i) (Subfield.pow_mem _ hx _)

theorem galois_apply_eval_of_coeff_fixed {H : Subgroup (padicInertiaSubgroup p)} {τ : padicInertiaSubgroup p} (hτ : τ ∈ H) (g : (PadicAlgebraicClosure p)[X])
    (hg : ∀ i, g.coeff i ∈ InertiaFixedElements₂ p H) (x : PadicAlgebraicClosure p) :
    (τ : padicAbsGaloisGroup p) (g.eval x) = g.eval ((τ : padicAbsGaloisGroup p) x) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, mem_inertiaFixed_iff.1 (hg i) τ hτ]

theorem pow_apply_eq_pow_mul_of_eigen₂ {H : Subgroup (padicInertiaSubgroup p)} {σ : padicInertiaSubgroup p} (hσ : σ ∈ H) {c x : PadicAlgebraicClosure p}
    (hc : c ∈ InertiaFixedElements₂ p H) (hx : (σ : padicAbsGaloisGroup p) x = c * x) (j : ℕ) :
    ((σ ^ j : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x = c ^ j * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Subgroup.coe_mul, AlgEquiv.mul_apply, hx, map_mul, ih,
      mem_inertiaFixed_iff.1 hc _ (pow_mem hσ j), pow_succ]
    ring

theorem prod_prim {η : PadicAlgebraicClosure p} (hη : IsPrimitiveRoot η p) (F : PadicAlgebraicClosure p → PadicAlgebraicClosure p) :
    ∏ j ∈ Finset.range p, F (η ^ j) = ∏ z ∈ nthRootsFinset p (1 : PadicAlgebraicClosure p), F z := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hinj : Set.InjOn (fun j : ℕ => η ^ j) (Finset.range p : Set ℕ) := by
    intro i hi j hj h
    exact hη.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  have himg : (Finset.range p).image (fun j : ℕ => η ^ j) = nthRootsFinset p (1 : PadicAlgebraicClosure p) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hz
      rw [mem_nthRootsFinset hp, ← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow]
    · rw [hη.card_nthRootsFinset, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← himg, Finset.prod_image hinj]

theorem prod_range_pow_coprime_reindex {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) {r : ℕ} (hr : r.Coprime p)
    (F : PadicAlgebraicClosure p → PadicAlgebraicClosure p) :
    ∏ j ∈ Finset.range p, F ((ζ ^ r) ^ j) = ∏ j ∈ Finset.range p, F (ζ ^ j) := by
  rw [prod_prim (hζ.pow_of_coprime r hr), prod_prim hζ]

end

end AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
