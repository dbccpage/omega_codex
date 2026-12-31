import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFiniteModel.FinitePresentation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open CategoryTheory
namespace ArtinAllFieldsProofs.LefschetzFiniteModelHomology
namespace ShortComplexElementwise
variable {k : Type} [Field k] (S : ShortComplex (ModuleCat.{0} k))

theorem factor_of_vanish (l0 : S.X₂ →ₗ[k] k) (h : ∀ x, S.g.hom x = 0 → l0 x = 0) :
    ∃ ν : S.X₃ →ₗ[k] k, ∀ x, ν (S.g.hom x) = l0 x := by
  have hle : LinearMap.ker S.g.hom ≤ LinearMap.ker l0 := fun x hx => h x hx
  let ν₀ : LinearMap.range S.g.hom →ₗ[k] k :=
    ((LinearMap.ker S.g.hom).liftQ l0 hle).comp (S.g.hom.quotKerEquivRange).symm.toLinearMap
  obtain ⟨ν, hν⟩ := LinearMap.exists_extend ν₀
  refine ⟨ν, fun x => ?_⟩
  have := congrArg (fun f => f ⟨S.g.hom x, x, rfl⟩) hν
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at this
  rw [this]
  simp only [ν₀, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [show (S.g.hom.quotKerEquivRange).symm ⟨S.g.hom x, x, rfl⟩ = Submodule.Quotient.mk x from
    (S.g.hom.quotKerEquivRange).symm_apply_eq.2 rfl]
  rfl

theorem separate (p : Submodule k S.X₂) (x : S.X₂) (hx : x ∉ p) :
    ∃ l0 : S.X₂ →ₗ[k] k, l0 x ≠ 0 ∧ ∀ y ∈ p, l0 y = 0 := by
  obtain ⟨f, hf, hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨f, hf, fun y hy => ?_⟩
  have : f y ∈ Submodule.map f p := ⟨y, hy, rfl⟩
  rw [hp] at this
  exact this

theorem subsingleton_iff_forms : Subsingleton S.homology ↔
    ∀ l0 : S.X₂ →ₗ[k] k, l0.comp S.f.hom = 0 → ∃ ν : S.X₃ →ₗ[k] k, ν.comp S.g.hom = l0 := by
  rw [subsingleton_iff]
  constructor
  · intro h l0 hl0
    obtain ⟨ν, hν⟩ := factor_of_vanish S l0 (fun x hx => by
      obtain ⟨y, rfl⟩ := h x hx
      exact LinearMap.congr_fun hl0 y)
    exact ⟨ν, LinearMap.ext hν⟩
  · intro h x hx
    by_contra hne
    obtain ⟨l0, h1, h2⟩ := separate S (LinearMap.range S.f.hom) x (fun ⟨y, hy⟩ => hne ⟨y, hy⟩)
    obtain ⟨ν, hν⟩ := h l0 (LinearMap.ext fun y => h2 _ ⟨y, rfl⟩)
    apply h1
    rw [← hν, LinearMap.comp_apply, hx, map_zero]

theorem finite_of_forms {n : ℕ} (ls : Fin n → (S.X₂ →ₗ[k] k))
    (h : ∀ l0 : S.X₂ →ₗ[k] k, l0.comp S.f.hom = 0 →
      ∃ (c : Fin n → k) (ν : S.X₃ →ₗ[k] k), ν.comp S.g.hom = l0 - ∑ j, c j • ls j) :
    Module.Finite k S.homology := by
  rw [finite_iff]
  let Ψ : LinearMap.ker S.g.hom →ₗ[k] (Fin n → k) :=
    LinearMap.pi (fun j => (ls j).comp (LinearMap.ker S.g.hom).subtype)
  have hle : LinearMap.ker Ψ ≤ LinearMap.range S.moduleCatToCycles := by
    intro z hz
    rw [mem_range_toCycles]
    by_contra hne
    obtain ⟨l0, h1, h2⟩ := separate S (LinearMap.range S.f.hom) z.1 (fun ⟨y, hy⟩ => hne ⟨y, hy⟩)
    obtain ⟨c, ν, hν⟩ := h l0 (LinearMap.ext fun y => h2 _ ⟨y, rfl⟩)
    apply h1
    have e := LinearMap.congr_fun hν z.1
    have hz' : ∀ j, ls j z.1 = 0 := fun j => congrFun hz j
    have hgz : S.g.hom z.1 = 0 := z.2
    rw [LinearMap.comp_apply, hgz, map_zero, LinearMap.sub_apply, LinearMap.sum_apply] at e
    simp only [LinearMap.smul_apply, hz', smul_zero, Finset.sum_const_zero, sub_zero] at e
    exact e.symm
  have : Module.Finite k (LinearMap.ker S.g.hom ⧸ LinearMap.ker Ψ) :=
    Module.Finite.equiv Ψ.quotKerEquivRange.symm
  exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

theorem forms_of_finite [Module.Finite k S.homology] :
    ∃ (n : ℕ) (ls : Fin n → (S.X₂ →ₗ[k] k)), (∀ j, (ls j).comp S.f.hom = 0) ∧
      ∀ l0 : S.X₂ →ₗ[k] k, l0.comp S.f.hom = 0 →
        ∃ (c : Fin n → k) (ν : S.X₃ →ₗ[k] k), ν.comp S.g.hom = l0 - ∑ j, c j • ls j := by
  classical
  have : Module.Finite k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    (finite_iff S).1 inferInstance
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin (R := k)
    (M := LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
  choose zz hzz using fun l => Submodule.Quotient.mk_surjective _ (q l)
  let Coc : Submodule k (S.X₂ →ₗ[k] k) := LinearMap.ker (LinearMap.lcomp k k S.f.hom)
  let Ev : Coc →ₗ[k] (Fin m → k) := LinearMap.pi (fun l => (LinearMap.applyₗ (zz l).1).comp Coc.subtype)
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := k) (M := LinearMap.range Ev)
  choose gg hgg using fun j => (g j).2
  refine ⟨n, fun j => (gg j).1, fun j => (gg j).2, fun l0 hl0 => ?_⟩
  have hmem : (⟨Ev ⟨l0, hl0⟩, ⟨l0, hl0⟩, rfl⟩ : LinearMap.range Ev) ∈ Submodule.span k (Set.range g) := by
    rw [hg]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
  refine ⟨c, ?_⟩
  let μ := l0 - ∑ j, c j • (gg j).1
  have hgf : ∀ j y, (gg j).1 (S.f.hom y) = 0 := fun j y => LinearMap.congr_fun (gg j).2 y
  have hμf : ∀ y, μ (S.f.hom y) = 0 := by
    intro y
    simp only [μ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, hgf, smul_zero,
      Finset.sum_const_zero, sub_zero]
    exact LinearMap.congr_fun hl0 y
  have hμz : ∀ l, μ (zz l).1 = 0 := by
    intro l
    have := congrArg (fun v : LinearMap.range Ev => (v : Fin m → k) l) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at this
    have e3 : ∀ j, (g j : Fin m → k) l = (gg j).1 (zz l).1 := fun j => by rw [← hgg j]; rfl
    simp only [e3] at this
    simp only [μ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [sub_eq_zero, this]
    rfl
  obtain ⟨ν, hν⟩ := factor_of_vanish S μ (fun x hx => by
    have hx' : (Submodule.Quotient.mk ⟨x, hx⟩ : LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ∈
        Submodule.span k (Set.range q) := by rw [hq]; trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hx'
    have hh : (Submodule.Quotient.mk (∑ l, a l • zz l) : LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) =
        Submodule.Quotient.mk ⟨x, hx⟩ := by
      rw [← ha]
      show Submodule.mkQ _ (∑ l, a l • zz l) = _
      rw [map_sum]; simp [hzz]
    rw [Submodule.Quotient.eq, mem_range_toCycles] at hh
    obtain ⟨y, hy⟩ := hh
    have e1 : x = ∑ l, a l • (zz l).1 - S.f.hom y := by
      rw [hy, Submodule.coe_sub, Submodule.coe_sum]
      simp
    rw [e1, map_sub, map_sum]
    simp only [map_smul, hμz, smul_zero, Finset.sum_const_zero, zero_sub, neg_eq_zero]
    exact hμf y)
  exact ⟨ν, LinearMap.ext hν⟩
end ShortComplexElementwise

namespace ShortComplexLinearForms
variable {k : Type} [Field k] {ι : Type} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{0} k) c) (h i j : ι)
  (hh : c.prev i = h) (hj : c.next i = j)
include hh hj

theorem subsingleton_iff_forms : Subsingleton (K.homology i) ↔
    ∀ l0 : K.X i →ₗ[k] k, l0.comp (K.d h i).hom = 0 → ∃ ν : K.X j →ₗ[k] k, ν.comp (K.d i j).hom = l0 := by
  subst hh hj; exact ShortComplexElementwise.subsingleton_iff_forms (K.sc i)

theorem finite_of_forms {n : ℕ} (ls : Fin n → (K.X i →ₗ[k] k))
    (H : ∀ l0 : K.X i →ₗ[k] k, l0.comp (K.d h i).hom = 0 →
      ∃ (c : Fin n → k) (ν : K.X j →ₗ[k] k), ν.comp (K.d i j).hom = l0 - ∑ j, c j • ls j) :
    Module.Finite k (K.homology i) := by
  subst hh hj; exact ShortComplexElementwise.finite_of_forms (K.sc i) ls H

theorem forms_of_finite [Module.Finite k (K.homology i)] :
    ∃ (n : ℕ) (ls : Fin n → (K.X i →ₗ[k] k)), (∀ l, (ls l).comp (K.d h i).hom = 0) ∧
      ∀ l0 : K.X i →ₗ[k] k, l0.comp (K.d h i).hom = 0 →
        ∃ (c : Fin n → k) (ν : K.X j →ₗ[k] k), ν.comp (K.d i j).hom = l0 - ∑ l, c l • ls l := by
  subst hh hj; exact @ShortComplexElementwise.forms_of_finite _ _ (K.sc i) ‹_›
end ShortComplexLinearForms
end ArtinAllFieldsProofs.LefschetzFiniteModelHomology
