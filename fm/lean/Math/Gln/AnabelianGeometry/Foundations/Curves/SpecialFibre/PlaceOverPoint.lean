import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.CompositeValuation
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ValuationChartEvaluation
open ZeroSetFiniteness
section R
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [CommRing A] (W : HPlace k L) (j : A →+* L)
  (h : ∀ x, ∃ c, Val W (j x) c)
def resHom : A →+* k where
  toFun x := (h x).choose
  map_one' := val_uniq (h 1).choose_spec (by rw [map_one]; unfold Val PadicSections.V.IsValueAtPlace; simp)
  map_mul' x y := val_uniq (h (x * y)).choose_spec (by
    rw [map_mul]; exact val_mul (h x).choose_spec (h y).choose_spec (mem_of_val' (h y).choose_spec))
  map_zero' := val_uniq (h 0).choose_spec (by rw [map_zero]; unfold Val PadicSections.V.IsValueAtPlace; simp)
  map_add' x y := val_uniq (h (x + y)).choose_spec (by
    rw [map_add]; exact val_add (h x).choose_spec (h y).choose_spec)
theorem resHom_spec (x : A) : Val W (j x) (resHom W j h x) := (h x).choose_spec
end R
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem part_ex (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (ψ : IntegralClosureSubalgebra.I b u →+* κ)
    (hk : ∀ x, (∀ i, rh M hM1 hu i x = 0) → ψ x = 0) :
    ∃ i, ∀ x, rh M hM1 hu i x = 0 → ψ x = 0 := by
  by_contra hc
  push Not at hc
  choose x hx0 hx1 using hc
  have h1 : ψ (∏ i, x i) = 0 := hk _ (fun j => by
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (hx0 j))
  rw [map_prod] at h1
  exact (Finset.prod_ne_zero_iff.2 (fun i _ => hx1 i)) h1
theorem pt_core (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (ψ : IntegralClosureSubalgebra.I b u →+* κ) (i : Fin M.n)
    (hker : ∀ x, rh M hM1 hu i x = 0 → ψ x = 0) :
    ∃ W : ValuationSubring (M.Fb i), (∀ x, rh M hM1 hu i x ∈ W) ∧ ∀ x, ψ x = 0 → rh M hM1 hu i x ∈ W.nonunits := by
  set f := rh M hM1 hu i
  let g := f.rangeRestrict
  have hsurj : Function.Surjective g := f.rangeRestrict_surjective
  let P : Ideal (IntegralClosureSubalgebra.I b u) := RingHom.ker ψ
  have hP : P ≠ ⊤ := by
    intro h; have : (1 : IntegralClosureSubalgebra.I b u) ∈ P := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at this; exact one_ne_zero this
  let I : Ideal f.range := P.map g
  have hI : I ≠ ⊤ := by
    intro h
    have hc := Ideal.comap_map_of_surjective g hsurj P
    have hle : P ⊔ Ideal.comap g ⊥ ≤ P := sup_le le_rfl (fun x hx => by
      rw [Ideal.mem_comap, Ideal.mem_bot] at hx
      exact hker x (congrArg Subtype.val hx))
    rw [← hc, show Ideal.map g P = ⊤ from h, Ideal.comap_top] at hle
    exact hP (top_unique hle)
  obtain ⟨W, hSW, hIW⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨W, fun x => hSW (f.mem_range_self x), fun x hx => hIW ⟨g x, Ideal.mem_map_of_mem g hx, rfl⟩⟩
end M
end ValuationChartEvaluation
end PadicSections.G.LocalCurveModels
