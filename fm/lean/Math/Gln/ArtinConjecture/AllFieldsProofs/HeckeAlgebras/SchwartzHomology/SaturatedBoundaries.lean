import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ConcreteCategory

set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped TensorProduct
open CategoryTheory
noncomputable section
namespace ArtinAllFieldsLemmas.InducedUniversalCoefficients

section Alg
variable {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  {X : Type*} [AddCommGroup X] [Module O X]

def satur (B : Submodule O X) : Submodule O X where
  carrier := {x | ∃ r : O, r ≠ 0 ∧ r • x ∈ B}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' {x y} hx hy := by
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨s, hs, hy⟩ := hy
    refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
    rw [smul_add]
    exact B.add_mem (by rw [mul_comm, mul_smul]; exact B.smul_mem s hx) (by rw [mul_smul]; exact B.smul_mem r hy)
  smul_mem' a x hx := by
    obtain ⟨r, hr, hx⟩ := hx
    exact ⟨r, hr, by rw [smul_comm]; exact B.smul_mem a hx⟩

theorem satur_flat (B : Submodule O X) : Module.Flat O (X ⧸ satur B) := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  rintro x ⟨⟨r, hr⟩, h⟩
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    replace h : r • x ∈ satur B := (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨s, hs, h⟩ := h
    exact (Submodule.Quotient.mk_eq_zero _).2
      ⟨s * r, mul_ne_zero hs (nonZeroDivisors.ne_zero hr), by rwa [mul_smul]⟩

theorem satur_inj (B : Submodule O X) (M : Type*) [AddCommGroup M] [Module O M] :
    Function.Injective ((satur B).subtype.rTensor M) := by
  haveI := satur_flat B
  let π := Finsupp.linearCombination O (id : M → M)
  have hπ : Function.Surjective π := fun m => ⟨Finsupp.single m 1, by simp [π]⟩
  refine (LinearMap.lTensor_inj_iff_rTensor_inj M (satur B).subtype).1 ?_
  have e : Function.Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
  refine lTensor_injective_of_exact_of_exact_of_rTensor_injective
    (R := O) (M₁ := LinearMap.ker π) (M₂ := M →₀ O) (f₁ := (LinearMap.ker π).subtype) (f₂ := π) (g₂ := (satur B).mkQ)
    e hπ (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)
    ?_ (Module.Flat.lTensor_preserves_injective_linearMap (M := M →₀ O) (satur B).subtype (Submodule.injective_subtype _))
  exact Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)

theorem universal_coefficients_at_degree {X₂ X₁ : Type*} [AddCommGroup X₂] [Module O X₂] [AddCommGroup X₁] [Module O X₁]
    (d₂ : X₂ →ₗ[O] X₁) (d₁ : X₁ →ₗ[O] X) (f : X₁ →ₗ[O] X₁) (q : O)
    (h1 : ∀ ζ, d₁ ζ = 0 → q • f ζ ∈ LinearMap.range d₂)
    (h2 : ∀ x : X, (∃ r : O, r ≠ 0 ∧ r • x ∈ LinearMap.range d₁) → q • x ∈ LinearMap.range d₁)
    (M : Type*) [AddCommGroup M] [Module O M] (z : X₁ ⊗[O] M) (hz : d₁.rTensor M z = 0) :
    ∃ e, d₂.rTensor M e = (q * q) • f.rTensor M z := by
  let B := LinearMap.range d₁
  let j : B →ₗ[O] satur B := Submodule.inclusion fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩
  let μ : satur B →ₗ[O] B := ((q • LinearMap.id) ∘ₗ (satur B).subtype).codRestrict B fun x => h2 x.1 x.2
  have hw : q • d₁.rangeRestrict.rTensor M z = 0 := by
    have h0 : j.rTensor M (d₁.rangeRestrict.rTensor M z) = 0 := by
      apply satur_inj B M
      rw [map_zero, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
      exact hz
    have e : μ ∘ₗ j = q • (LinearMap.id : B →ₗ[O] B) := LinearMap.ext fun _ => rfl
    have := congrArg (μ.rTensor M) h0
    rw [map_zero, ← LinearMap.rTensor_comp_apply, e, LinearMap.rTensor_smul, LinearMap.rTensor_id] at this
    exact this
  have ex : Function.Exact (LinearMap.ker d₁).subtype d₁.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  rw [← map_smul] at hw
  obtain ⟨z', hz'⟩ := (rTensor_exact M ex d₁.surjective_rangeRestrict _).1 hw
  let g : LinearMap.ker d₁ →ₗ[O] LinearMap.range d₂ :=
    ((q • f) ∘ₗ (LinearMap.ker d₁).subtype).codRestrict _ fun ζ => h1 ζ.1 ζ.2
  obtain ⟨e, he⟩ := LinearMap.rTensor_surjective M d₂.surjective_rangeRestrict (g.rTensor M z')
  refine ⟨e, ?_⟩
  calc d₂.rTensor M e
      = (LinearMap.range d₂).subtype.rTensor M (d₂.rangeRestrict.rTensor M e) := by
        rw [← LinearMap.rTensor_comp_apply]; rfl
    _ = ((q • f) ∘ₗ (LinearMap.ker d₁).subtype).rTensor M z' := by
        rw [he, ← LinearMap.rTensor_comp_apply]; rfl
    _ = (q * q) • f.rTensor M z := by
        rw [LinearMap.rTensor_comp_apply, hz', LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, smul_smul]

end Alg

section Cx
universe u v
variable {k : Type u} [CommRing k] (C : ChainComplex (ModuleCat.{v} k) ℕ)

theorem bdry_iff (n : ℕ) (y : C.cycles n) :
    C.homologyπ n y = 0 ↔ ∃ t, C.iCycles n y = C.d (n + 1) n t := by
  have e : (ShortComplex.mk (C.toCycles (n + 1) n) (C.homologyπ n) (C.toCycles_comp_homologyπ _ _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel _ _ (ChainComplex.prev ℕ n))
  have hi : Function.Injective (C.iCycles n) := (ModuleCat.mono_iff_injective _).1 inferInstance
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).1 e y h
    refine ⟨t, ?_⟩
    rw [← ht]
    exact congr($(C.toCycles_i (n + 1) n).hom t)
  · rintro ⟨t, ht⟩
    have : C.toCycles (n + 1) n t = y := hi ((congr($(C.toCycles_i (n + 1) n).hom t)).trans ht.symm)
    rw [← this]
    exact congr($(C.toCycles_comp_homologyπ (n + 1) n).hom t)

theorem dd (i j l : ℕ) (t : C.X i) : C.d j l (C.d i j t) = 0 := congr($(C.d_comp_d i j l).hom t)

theorem tors (n : ℕ) (q : k) (tf : ∀ i (r : k) (x : C.X i), r ≠ 0 → r • x = 0 → x = 0)
    (hq : ∀ y : C.homology (n - 1), (∃ r : k, r ≠ 0 ∧ r • y = 0) → q • y = 0)
    (x : C.X (n - 1)) (h : ∃ r : k, r ≠ 0 ∧ r • x ∈ LinearMap.range (C.d n (n - 1)).hom) :
    q • x ∈ LinearMap.range (C.d n (n - 1)).hom := by
  obtain ⟨r, hr, t, ht⟩ := h
  cases n with
  | zero =>
    have : C.d 0 0 = 0 := C.shape _ _ (by simp)
    have h0 : r • x = 0 := by rw [← ht]; show C.d 0 0 t = 0; rw [this]; rfl
    rw [tf _ r x hr h0, smul_zero]
    exact Submodule.zero_mem _
  | succ m =>
    have hx : C.d m ((ComplexShape.down ℕ).next m) x = 0 := by
      refine tf _ r _ hr ?_
      rw [← map_smul]
      show C.d m _ (r • x) = 0
      rw [← ht]
      exact dd C _ _ _ t
    let c : C.cycles m := C.cyclesMk x _ rfl hx
    have hc : C.iCycles m c = x := C.i_cyclesMk x _ rfl hx
    have h0 : C.homologyπ m (r • c) = 0 := (bdry_iff C m _).2 ⟨t, by rw [map_smul, hc]; exact ht.symm⟩
    have h1 : C.homologyπ m (q • c) = 0 := by
      rw [map_smul]
      exact hq _ ⟨r, hr, by rw [← map_smul]; exact h0⟩
    obtain ⟨t', ht'⟩ := (bdry_iff C m _).1 h1
    exact ⟨t', ht'.symm.trans (by rw [map_smul, hc])⟩

end Cx
end ArtinAllFieldsLemmas.InducedUniversalCoefficients
