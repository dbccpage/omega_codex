import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.ContractionProper

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem valuation_lt_one_iff_inv_notMem₈ {B : Type} [Field B] (u : ValuationSubring B) {z : B} (hz : z ≠ 0) :
    u.valuation z < 1 ↔ z⁻¹ ∉ u := by
  rw [← u.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hz), inv_inv]

theorem valuation_comap_lt_one_iff₁₄ {A B : Type} [Field A] [Field B] (f : A →+* B) (u : ValuationSubring B)
    (x : A) : (u.comap f).valuation x < 1 ↔ u.valuation (f x) < 1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [valuation_lt_one_iff_inv_notMem₈ _ hx, valuation_lt_one_iff_inv_notMem₈ _ ((map_ne_zero f).2 hx), ValuationSubring.mem_comap,
      map_inv₀]

theorem valuation_prod_sub_one_lt_one₃ {B ι : Type} [Field B] (u : ValuationSubring B) (s : Finset ι) (g : ι → B)
    (h : ∀ i ∈ s, u.valuation (g i - 1) < 1) : u.valuation (∏ i ∈ s, g i - 1) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hga : u.valuation (g a) ≤ 1 := by
      rw [u.valuation_le_one_iff]
      have : g a - 1 ∈ u := (u.valuation_le_one_iff _).1 h1.le
      simpa using u.add_mem _ _ this u.one_mem
    have e : g a * ∏ i ∈ s, g i - 1 = g a * (∏ i ∈ s, g i - 1) + (g a - 1) := by ring
    rw [e]
    apply Valuation.map_add_lt _ _ h1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hga) h2

theorem mem_valuationSubring_of_pow_eq_self₇ {B : Type} [Field B] (u : ValuationSubring B) (z : B) (q : ℕ) (hq : 1 < q)
    (hz : z ^ q = z) : z ∈ u := by
  by_contra hzs
  rw [← u.valuation_le_one_iff, not_le] at hzs
  have := lt_self_pow₀ hzs hq
  rw [← map_pow, hz] at this
  exact lt_irrefl _ this

theorem cong_holds : NormCongruentOneAtPlace := by
  intro ka K _ _ _ _ hK K1 hfd hsep ka1 _ _ _ hK1 b v hb
  obtain ⟨u, hu⟩ := exists_valuationSubring_comap_eq₇ (algebraMap K (HE.Cl K)) v.1
  have key : ∀ σ : K1 →ₐ[K] HE.Cl K, u.valuation (σ b - 1) < 1 := by
    intro σ
    let τ : HE.Cl K →ₐ[K] HE.Cl K := σ.liftNormal (HE.Cl K)
    have hτ : τ (algebraMap K1 (HE.Cl K) b) = σ b := by
      rw [AlgHom.liftNormal_commutes]
      rfl
    let W : ValuationSubring K1 := (u.comap τ.toRingHom).comap (algebraMap K1 (HE.Cl K))
    have hWK : W.comap (algebraMap K K1) = v.1 := by
      rw [← hu]
      simp only [W, ValuationSubring.comap_comap]
      congr 1
      ext c
      simp [← IsScalarTower.algebraMap_apply]
    have hWc : ∀ c : ka1, algebraMap ka1 K1 c ∈ W := by
      intro c
      let _ : Fintype ka1 := Fintype.ofFinite ka1
      apply mem_valuationSubring_of_pow_eq_self₇ W _ (Fintype.card ka1) Fintype.one_lt_card
      rw [← map_pow, FiniteField.pow_card]
    have hWt : W ≠ ⊤ := by
      intro h
      apply v.2.2
      rw [← hWK, h]
      ext z
      simp
    have hw := hb ⟨W, hWc, hWt⟩ hWK
    change W.valuation (b - 1) < 1 at hw
    simp only [W] at hw
    rw [valuation_comap_lt_one_iff₁₄, valuation_comap_lt_one_iff₁₄] at hw
    rw [← hτ]
    simpa using hw
  have hN := Algebra.norm_eq_prod_embeddings K (HE.Cl K) b
  rw [← hu, valuation_comap_lt_one_iff₁₄, map_sub, map_one, hN]
  exact valuation_prod_sub_one_lt_one₃ u _ _ fun σ _ => key σ

end FunctionFieldLFunctionRoots
end G
end PadicSections
