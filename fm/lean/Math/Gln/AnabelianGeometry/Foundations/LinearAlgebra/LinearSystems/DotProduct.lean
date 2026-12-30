import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField

open Classical

namespace PadicSections.G.LocalCurveModels.Q

def DotProductLinearForm {K : Type} [Field K] {I : Type} [Fintype I] (v : I → K) : (I → K) →ₗ[K] K where
  toFun w := ∑ i, w i * v i
  map_add' a b := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem exists_det_ne_zero_of_span_eq_top₂ {Ph : Type} [Field Ph] (R2 : Subring Ph) {IN : Type} [Fintype IN] (E : Set (IN → R2))
    (hspan : Submodule.span Ph ((fun e : IN → R2 => fun i => (e i : Ph)) '' E) = ⊤) :
    ∃ r : IN → IN → R2, (∀ k, r k ∈ E) ∧ (Matrix.of r).det ≠ 0 := by
  set S : Set (IN → Ph) := (fun e : IN → R2 => fun i => (e i : Ph)) '' E with hS
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent Ph S
  rw [hspan] at hbspan
  let B := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan])
  have : Finite b := Module.Finite.finite_basis B
  letI : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card IN = Fintype.card b := by
    rw [← Module.finrank_fintype_fun_eq_card (R := Ph), Module.finrank_eq_card_basis B]
  let eqv : IN ≃ b := Fintype.equivOfCardEq hcard
  choose r hrE hr using fun k : IN => hbS (eqv k).2
  refine ⟨r, hrE, ?_⟩
  intro h0
  have h1 : (R2.subtype.mapMatrix (Matrix.of r)).det = 0 := by rw [← RingHom.map_det, h0, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h1
  apply hv0
  have hker : Submodule.span Ph (b : Set (IN → Ph)) ≤ LinearMap.ker (DotProductLinearForm v) := by
    rw [Submodule.span_le]
    intro β hβ
    obtain ⟨k, hk⟩ := eqv.surjective ⟨β, hβ⟩
    have hβk : β = fun i => ((r k i : R2) : Ph) := by
      have h2 := hr k
      rw [hk] at h2
      exact h2.symm
    have := congrFun hv k
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Subring.coe_subtype, Pi.zero_apply] at this
    show (DotProductLinearForm v) β = 0
    rw [hβk]
    simpa [DotProductLinearForm] using this
  rw [hbspan] at hker
  funext j
  have := hker (Submodule.mem_top (x := fun i => if i = j then (1 : Ph) else 0))
  simpa [DotProductLinearForm] using this

theorem SyP_4z_holds : NonzeroKernelOfInfinitePoints := by
  intro Ph L T _ _ _ R2 ev hfin IN _ E hker
  by_contra hcon
  push Not at hcon
  have hspan : Submodule.span Ph ((fun e : IN → R2 => fun i => (e i : Ph)) '' E) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    set y : IN → Ph := fun i => f (fun j => if i = j then 1 else 0) with hydef
    have hfy : ∀ w, f w = ∑ i, w i * y i := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      simp only [smul_eq_mul, hydef]
    have hy : y ∈ SystemKernel₂ R2.subtype E := by
      intro e he
      have h3 := hle (Submodule.subset_span ⟨e, he, rfl⟩)
      rw [LinearMap.mem_ker, hfy] at h3
      simpa using h3
    have hy0 : y = 0 := hcon y hy
    apply hf0
    ext w
    simp [hfy, hy0]
  obtain ⟨r, hrE, hdet⟩ := exists_det_ne_zero_of_span_eq_top₂ R2 E hspan
  obtain ⟨t, ht⟩ := (hfin _ hdet).infinite_compl.nonempty
  obtain ⟨y, hy, hyne⟩ := hker t
  have h4 : ((ev t).mapMatrix (Matrix.of r)).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hyne, ?_⟩
    funext k
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Pi.zero_apply]
    exact hy (r k) (hrE k)
  rw [← RingHom.map_det] at h4
  exact ht h4

end PadicSections.G.LocalCurveModels.Q
