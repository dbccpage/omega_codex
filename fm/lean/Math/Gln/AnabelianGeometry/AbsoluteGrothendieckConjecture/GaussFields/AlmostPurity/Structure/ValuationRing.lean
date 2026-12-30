import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Structure.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Structure.Values

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical

def nonnegValueSubring {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) : Subring N where
  carrier := {z | 0 ≤ v z}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (AddValuation.map_add v a b)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [AddValuation.map_neg] using ha

theorem mem_nonnegValueSubring_iff {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (z : N) :
    z ∈ nonnegValueSubring v ↔ 0 ≤ v z := Iff.rfl

theorem mem_liftsRing_nonnegValueSubring_iff {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (P : N[X]) :
    P ∈ liftsRing (nonnegValueSubring v).subtype ↔ ∀ i, 0 ≤ v (P.coeff i) := by
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  constructor
  · intro h i
    obtain ⟨a, ha⟩ := h i
    rw [← ha]
    exact a.2
  · intro h i
    exact ⟨⟨_, h i⟩, rfl⟩

theorem X_sub_C_mem_liftsRing_nonnegValueSubring {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (y : N)
    (hy : 0 ≤ v y) : X - C y ∈ liftsRing (nonnegValueSubring v).subtype := by
  refine sub_mem ((lifts_iff_liftsRing _ _).mp (X_mem_lifts _)) ((lifts_iff_liftsRing _ _).mp ?_)
  exact C'_mem_lifts ⟨⟨y, hy⟩, rfl⟩

theorem C_mem_liftsRing_nonnegValueSubring {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (y : N)
    (hy : 0 ≤ v y) : C y ∈ liftsRing (nonnegValueSubring v).subtype :=
  (lifts_iff_liftsRing _ _).mp (C'_mem_lifts ⟨⟨y, hy⟩, rfl⟩)

theorem addValuation_inv_eq_zero_of_eq_zero {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (d : N)
    (hd : v d = 0) : v d⁻¹ = 0 := by
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hd
    exact WithTop.top_ne_coe hd
  have h := AddValuation.map_mul v d d⁻¹
  rw [mul_inv_cancel₀ hd0, AddValuation.map_one, hd, zero_add] at h
  exact h.symm

theorem unram_of_x {N : Type} [Field N] (v : AddValuation N (WithTop ℝ)) (K : Subfield N)
    [FiniteDimensional K N] [IsGalois K N] (hσ : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z)
    (S : Subgroup (N ≃ₐ[K] N)) (x : N) (hx0 : 0 ≤ v x) (hxS : ∀ σ ∈ S, σ x = x)
    (hxn : ∀ σ ∉ S, v (σ x - x) = 0) :
    ∃ F : N[X], F.Monic ∧ (∀ i, F.coeff i ∈ K ∧ 0 ≤ v (F.coeff i)) ∧ F.eval x = 0 ∧
      v (F.derivative.eval x) = 0 ∧
      ∀ z ∈ IntermediateField.fixedField S, 0 ≤ v z →
        ∃ f : N[X], (∀ i, f.coeff i ∈ K ∧ 0 ≤ v (f.coeff i)) ∧ z = f.eval x := by
  set Y : Finset N := Finset.univ.image (fun σ : N ≃ₐ[K] N => σ x) with hY
  have hmemY : ∀ y, y ∈ Y ↔ ∃ σ : N ≃ₐ[K] N, σ x = y := by
    intro y
    simp [hY]
  have hxY : x ∈ Y := (hmemY x).mpr ⟨1, rfl⟩
  have hYint : ∀ y ∈ Y, 0 ≤ v y := by
    intro y hy
    obtain ⟨σ, rfl⟩ := (hmemY y).mp hy
    rw [hσ]
    exact hx0
  have hYσ : ∀ σ : N ≃ₐ[K] N, Y.image σ = Y := by
    intro σ
    ext y
    rw [Finset.mem_image, hmemY]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨τ, rfl⟩ := (hmemY a).mp ha
      exact ⟨σ * τ, rfl⟩
    · rintro ⟨τ, rfl⟩
      refine ⟨(σ⁻¹ * τ) x, (hmemY _).mpr ⟨σ⁻¹ * τ, rfl⟩, ?_⟩
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  have hstab : ∀ σ : N ≃ₐ[K] N, σ x = x → σ ∈ S := by
    intro σ h
    by_contra hn
    have := hxn σ hn
    rw [h, sub_self, AddValuation.map_zero] at this
    exact WithTop.top_ne_coe this
  have hunit : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → v (y - y') = 0 := by
    intro y hy y' hy' hne
    obtain ⟨σ, rfl⟩ := (hmemY y).mp hy
    obtain ⟨τ, rfl⟩ := (hmemY y').mp hy'
    have he : σ (x - (σ⁻¹ * τ) x) = σ x - τ x := by
      rw [map_sub, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    rw [← he, hσ]
    have hρ : σ⁻¹ * τ ∉ S := by
      intro hS
      apply hne
      have h1 := hxS _ hS
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at h1
      have h2 := congrArg σ h1
      rw [AlgEquiv.apply_symm_apply] at h2
      exact h2.symm
    have := hxn _ hρ
    rw [← neg_sub, AddValuation.map_neg]
    exact this
  have hprodval : ∀ y ∈ Y, v (∏ y' ∈ Y.erase y, (y - y')) = 0 := by
    intro y hy
    rw [addValuation_map_finset_prod]
    apply Finset.sum_eq_zero
    intro y' hy'
    rw [Finset.mem_erase] at hy'
    exact hunit y hy y' hy'.2 (Ne.symm hy'.1)
  have hfixK : ∀ c : N, (∀ σ : N ≃ₐ[K] N, σ c = c) → c ∈ K := by
    intro c hc
    have : c ∈ (⊥ : IntermediateField K N) := (IsGalois.mem_bot_iff_fixed c).mpr hc
    rw [IntermediateField.mem_bot] at this
    obtain ⟨a, rfl⟩ := this
    exact a.2
  have hmapP : ∀ σ : N ≃ₐ[K] N, ∀ (s : Finset N),
      (∏ y ∈ s, (X - C y)).map (σ : N →+* N) = ∏ y ∈ s.image σ, (X - C y) := by
    intro σ s
    rw [Polynomial.map_prod, Finset.prod_image (fun a _ b _ h => σ.injective h)]
    simp
  set F : N[X] := ∏ y ∈ Y, (X - C y) with hF
  have hFint : F ∈ liftsRing (nonnegValueSubring v).subtype :=
    prod_mem (fun y hy => X_sub_C_mem_liftsRing_nonnegValueSubring v y (hYint y hy))
  refine ⟨F, monic_prod_of_monic _ _ (fun y _ => monic_X_sub_C y), ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hfixK _ (fun σ => ?_), (mem_liftsRing_nonnegValueSubring_iff v F).mp hFint i⟩
    have h := congrArg (fun P : N[X] => P.coeff i) (hmapP σ Y)
    simp only [coeff_map] at h
    rw [hYσ σ] at h
    exact h
  · rw [eval_prod]
    exact Finset.prod_eq_zero hxY (by simp)
  · have h := eval_multiset_prod_X_sub_C_derivative (S := Y.val) (r := x) hxY
    rw [hF, Finset.prod_eq_multiset_prod, h, ← Finset.erase_val, ← Finset.prod_eq_multiset_prod]
    exact hprodval x hxY
  · intro z hz hz0
    rw [IntermediateField.mem_fixedField_iff] at hz
    let g : N → N := fun y => if h : ∃ σ : N ≃ₐ[K] N, σ x = y then (Classical.choose h) z else 0
    have hg : ∀ σ : N ≃ₐ[K] N, g (σ x) = σ z := by
      intro σ
      have hex : ∃ τ : N ≃ₐ[K] N, τ x = σ x := ⟨σ, rfl⟩
      simp only [g, dif_pos hex]
      set τ := Classical.choose hex
      have hτ : τ x = σ x := Classical.choose_spec hex
      have hS : τ⁻¹ * σ ∈ S := by
        apply hstab
        rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, ← hτ, AlgEquiv.symm_apply_apply]
      have h1 := hz _ hS
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at h1
      have h2 := congrArg τ h1
      rw [AlgEquiv.apply_symm_apply] at h2
      exact h2.symm
    set P : N → N[X] := fun y => ∏ y' ∈ Y.erase y, (X - C y') with hP
    set d : N → N := fun y => ∏ y' ∈ Y.erase y, (y - y') with hd
    have hd0 : ∀ y ∈ Y, d y ≠ 0 := by
      intro y hy h
      have := hprodval y hy
      rw [show (∏ y' ∈ Y.erase y, (y - y')) = d y from rfl, h, AddValuation.map_zero] at this
      exact WithTop.top_ne_coe this
    set f : N[X] := ∑ y ∈ Y, C (g y * (d y)⁻¹) * P y with hf
    have hgint : ∀ y ∈ Y, 0 ≤ v (g y) := by
      intro y hy
      obtain ⟨σ, rfl⟩ := (hmemY y).mp hy
      rw [hg, hσ]
      exact hz0
    have hfint : f ∈ liftsRing (nonnegValueSubring v).subtype := by
      refine sum_mem (fun y hy => mul_mem (C_mem_liftsRing_nonnegValueSubring v _ ?_) ?_)
      · rw [AddValuation.map_mul, addValuation_inv_eq_zero_of_eq_zero v _ (hprodval y hy), add_zero]
        exact hgint y hy
      · exact prod_mem (fun y' hy' => X_sub_C_mem_liftsRing_nonnegValueSubring v y' (hYint y' (Finset.mem_of_mem_erase hy')))
    have hgσ : ∀ σ : N ≃ₐ[K] N, ∀ y ∈ Y, σ (g y) = g (σ y) := by
      intro σ y hy
      obtain ⟨τ, rfl⟩ := (hmemY y).mp hy
      rw [hg, ← AlgEquiv.mul_apply, ← hg, AlgEquiv.mul_apply]
    have herase : ∀ σ : N ≃ₐ[K] N, ∀ y, (Y.erase y).image σ = Y.erase (σ y) := by
      intro σ y
      rw [Finset.image_erase σ.injective, hYσ]
    have hdσ : ∀ σ : N ≃ₐ[K] N, ∀ y, σ (d y) = d (σ y) := by
      intro σ y
      simp only [hd, map_prod, map_sub]
      rw [← herase σ y, Finset.prod_image (fun a _ b _ h => σ.injective h)]
    have hPσ : ∀ σ : N ≃ₐ[K] N, ∀ y, (P y).map (σ : N →+* N) = P (σ y) := by
      intro σ y
      simp only [hP]
      rw [hmapP σ, herase]
    have hfσ : ∀ σ : N ≃ₐ[K] N, f.map (σ : N →+* N) = f := by
      intro σ
      simp only [hf, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
      conv_rhs => rw [← hYσ σ]
      rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [hPσ σ y]
      congr 2
      simp only [RingHom.coe_coe, map_mul, map_inv₀]
      rw [hgσ σ y hy, hdσ σ y]
    refine ⟨f, fun i => ⟨hfixK _ (fun σ => ?_), (mem_liftsRing_nonnegValueSubring_iff v f).mp hfint i⟩, ?_⟩
    · have h := congrArg (fun Q : N[X] => Q.coeff i) (hfσ σ)
      simp only [coeff_map] at h
      exact h
    · rw [hf, eval_finsetSum, Finset.sum_eq_single x]
      · rw [eval_mul, eval_C]
        have hPx : (P x).eval x = d x := by
          simp only [hP, hd, eval_prod, eval_sub, eval_X, eval_C]
        rw [hPx, mul_assoc, inv_mul_cancel₀ (hd0 x hxY), mul_one]
        have := hg 1
        simp only [AlgEquiv.one_apply] at this
        exact this.symm
      · intro y hy hyx
        rw [eval_mul]
        have : (P y).eval x = 0 := by
          simp only [hP, eval_prod, eval_sub, eval_X, eval_C]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hyx, hxY⟩) (sub_self x)
        rw [this, mul_zero]
      · intro h
        exact absurd hxY h

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
