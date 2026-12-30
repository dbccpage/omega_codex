import Mathlib

set_option autoImplicit false

namespace SectionsAndComplements.Jac.Constants
open IntermediateField

theorem exists_comap_eq {E F : Type} [Field E] [Field F] (φ : E →+* F) (V : ValuationSubring E) :
    ∃ W : ValuationSubring F, W.comap φ = V := by
  obtain ⟨W, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (φ.comp V.subtype)
  refine ⟨W, le_antisymm (fun x hx => ?_) fun x hx => h ⟨x, hx⟩⟩
  refine (V.mem_or_inv_mem x).elim id fun hi => ?_
  by_cases hx0 : x = 0
  · exact hx0 ▸ V.zero_mem
  have hu : IsUnit ((φ.comp V.subtype).codRestrict W.toSubring h ⟨x⁻¹, hi⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨φ x, hx⟩, Subtype.ext (by
      change φ x⁻¹ * φ x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one])⟩
  obtain ⟨x', hx'⟩ := isUnit_iff_exists_inv.mp (hl.1 _ hu)
  have e : x' = x := by simpa [Subtype.ext_iff, inv_mul_eq_iff_eq_mul₀ hx0] using hx'
  exact e ▸ x'.2

theorem mem_of_isIntegral {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F) (h : ∀ c, algebraMap K F c ∈ W)
    {x : F} (hx : IsIntegral K x) : x ∈ W := by
  let : Algebra K W := ((algebraMap K F).codRestrict W h).toAlgebra
  have : IsScalarTower K W F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := W))
  exact y.2

variable {K κ F₀ F : Type} [Field K] [Field κ] [Field F₀] [Field F] [Algebra K κ] [Algebra K F₀] [Algebra K F]
  [Algebra κ F] [Algebra F₀ F] [IsScalarTower K κ F] [IsScalarTower K F₀ F]

theorem valuation_sum_eq_one {ι : Type} {b : ι → κ} (hb : LinearIndependent K b) (W : ValuationSubring F) (hW : ∀ c, algebraMap κ F c ∈ W)
    (V : ValuationSubring F₀) (hV : W.comap (algebraMap F₀ F) = V) (res : ∀ x ∈ V, ∃ c : K, V.valuation (x - algebraMap K F₀ c) < 1)
    (s : Finset ι) (g : ι → F₀) (hg : ∀ i ∈ s, g i ∈ V) {j : ι} (hj : j ∈ s) (h1 : g j = 1) :
    W.valuation (∑ i ∈ s, g i • algebraMap κ F (b i)) = 1 := by
  choose! a ha using fun i hi => res (g i) (hg i hi)
  have haj : a j ≠ 0 := fun h => by simpa [h, h1] using ha j hj
  have hu : ∑ i ∈ s, a i • b i ≠ 0 := fun h => haj (linearIndependent_iff'.mp hb s a h j hj)
  have lt {m : F₀} (hm : V.valuation m < 1) : W.valuation (algebraMap F₀ F m) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hm ⊢
    rw [← hV, ValuationSubring.mem_comap, map_inv₀] at hm
    simpa using hm
  have one {c : κ} (hc : c ≠ 0) : W.valuation (algebraMap κ F c) = 1 := by
    refine le_antisymm ((W.valuation_le_one_iff _).mpr (hW c)) (not_lt.mp fun h => ?_)
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀] at h
    exact h.elim (by simpa using hc) fun h => h (hW _)
  have e : ∑ i ∈ s, g i • algebraMap κ F (b i) = algebraMap κ F (∑ i ∈ s, a i • b i) +
      ∑ i ∈ s, algebraMap F₀ F (g i - algebraMap K F₀ (a i)) * algebraMap κ F (b i) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def, map_mul, map_sub, ← IsScalarTower.algebraMap_apply]
    ring
  rw [e, Valuation.map_add_eq_of_lt_left, one hu]
  rw [one hu]
  refine W.valuation.map_sum_lt one_ne_zero fun i hi => ?_
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).mpr (hW _))) (lt (ha i hi))

variable [H : Algebra.IsPushout K κ F₀ F]
include H

theorem eq_top (S : Subring F) (h : ∀ c, algebraMap κ F c ∈ S) (h' : ∀ z, algebraMap F₀ F z ∈ S) (x : F) : x ∈ S := by
  refine H.1.inductionOn x h' (fun s y hy => ?_) fun _ _ => add_mem
  rw [Algebra.smul_def]
  exact mul_mem (h s) hy

theorem place_le (W W' : ValuationSubring F) (hW : ∀ c, algebraMap κ F c ∈ W) (hW' : ∀ c, algebraMap κ F c ∈ W')
    (V : ValuationSubring F₀) (hV : W.comap (algebraMap F₀ F) = V) (hV' : W'.comap (algebraMap F₀ F) = V)
    (res : ∀ x ∈ V, ∃ c : K, V.valuation (x - algebraMap K F₀ c) < 1) : W ≤ W' := by
  intro x hx
  let b := Module.Basis.ofVectorSpace K κ
  let B := H.symm.1.basis b
  have hB (i) : B i = algebraMap κ F (b i) := H.symm.1.basis_apply b i
  obtain ⟨f, rfl⟩ := B.repr.symm.surjective x
  rcases f.support.eq_empty_or_nonempty with h | h
  · rw [Finsupp.support_eq_empty.mp h, map_zero]
    exact W'.zero_mem
  obtain ⟨j, hj, hmax⟩ := f.support.exists_max_image (fun i => V.valuation (f i)) h
  have h0 : f j ≠ 0 := Finsupp.mem_support_iff.mp hj
  have hg : ∀ i ∈ f.support, f i / f j ∈ V := fun i hi => by
    rw [← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hmax i hi) zero_le'
  have e : B.repr.symm f = algebraMap F₀ F (f j) * ∑ i ∈ f.support, (f i / f j) • algebraMap κ F (b i) := by
    rw [B.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB, ← Algebra.smul_def, smul_smul, mul_div_cancel₀ _ h0]
  rw [e, ← ValuationSubring.valuation_le_one_iff, map_mul,
    valuation_sum_eq_one b.linearIndependent _ ‹_› V ‹_› res _ _ hg hj (div_self h0), mul_one,
    ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap] at hx ⊢
  rwa [hV', ← hV]

theorem adjoin_image {S : Set F₀} (hS : adjoin K S = ⊤) : adjoin κ (algebraMap F₀ F '' S) = ⊤ := by
  refine top_unique fun x _ => eq_top (K := K) (κ := κ) (F₀ := F₀) (adjoin κ (algebraMap F₀ F '' S)).toSubfield.toSubring
    (fun c => IntermediateField.algebraMap_mem _ c) (fun z => ?_) x
  have : adjoin K S ≤ ((adjoin κ (algebraMap F₀ F '' S)).restrictScalars K).comap (IsScalarTower.toAlgHom K F₀ F) :=
    adjoin_le_iff.mpr fun y hy => subset_adjoin κ _ ⟨y, hy, rfl⟩
  exact this (hS ▸ mem_top)

theorem trdeg_eq [Algebra.IsAlgebraic K κ] : Algebra.trdeg κ F = Algebra.trdeg K F₀ := by
  have := Algebra.IsPushout.isAlgebraic K κ F₀ F
  have h₁ := trdeg_add_eq K κ (A := F)
  have h₂ := trdeg_add_eq K F₀ (A := F)
  rw [trdeg_eq_zero, zero_add] at h₁
  rw [trdeg_eq_zero (R := F₀), add_zero] at h₂
  rw [h₁, h₂]

theorem normal [Normal K κ] : Normal F₀ F := by
  have alg := Algebra.IsPushout.isAlgebraic K κ F₀ F
  refine normal_iff.mpr fun x => ⟨(alg.1 x).isIntegral, ?_⟩
  refine splits_of_mem_adjoin F₀ F (S := Set.range (algebraMap κ F)) ?_
    (eq_top (K := K) (κ := κ) (F₀ := F₀) (adjoin F₀ (Set.range (algebraMap κ F))).toSubfield.toSubring
      (fun c => subset_adjoin F₀ _ ⟨c, rfl⟩) (fun z => IntermediateField.algebraMap_mem _ z) x)
  rintro _ ⟨c, rfl⟩
  refine ⟨(alg.1 _).isIntegral, ?_⟩
  have hc := Normal.isIntegral ‹Normal K κ› c
  have h := (Normal.splits ‹Normal K κ› c).map (algebraMap κ F)
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← minpoly.algebraMap_eq (algebraMap κ F).injective] at h
  exact IsIntegral.minpoly_splits_tower_top (K := F₀) hc.algebraMap h

theorem exists_lift [Algebra.IsAlgebraic K κ] (σ : Gal(κ/K)) :
    ∃ t : RingAut F, (∀ c, t (algebraMap κ F c) = algebraMap κ F (σ c)) ∧ ∀ z, t (algebraMap F₀ F z) = algebraMap F₀ F z := by
  have := Algebra.IsPushout.isAlgebraic K κ F₀ F
  let f := Algebra.pushoutDesc F ((IsScalarTower.toAlgHom K κ F).comp (σ : κ →ₐ[K] κ)) (IsScalarTower.toAlgHom K F₀ F) fun _ _ => mul_comm _ _
  have h₁ (c) : f (algebraMap κ F c) = algebraMap κ F (σ c) := Algebra.pushoutDesc_left ..
  have h₂ (z) : f (algebraMap F₀ F z) = algebraMap F₀ F z := Algebra.pushoutDesc_right ..
  let g : F →ₐ[F₀] F := ⟨f.toRingHom, h₂⟩
  exact ⟨RingEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g), h₁, h₂⟩

omit H in
theorem exists_restrict [Normal K κ] (t : RingAut F) (h : ∀ z, t (algebraMap F₀ F z) = algebraMap F₀ F z) :
    ∃ σ : Gal(κ/K), ∀ c, t (algebraMap κ F c) = algebraMap κ F (σ c) := by
  let g : F ≃ₐ[K] F := { t with commutes' := fun c => by rw [IsScalarTower.algebraMap_apply K F₀ F]; exact h _ }
  exact ⟨g.restrictNormal κ, fun c => (g.restrictNormal_commutes κ c).symm⟩

omit H in
theorem fixes {S : Set F₀} (hS : adjoin K S = ⊤) (t : RingAut F) (σ : Gal(κ/K)) (h : ∀ c, t (algebraMap κ F c) = algebraMap κ F (σ c))
    (h' : ∀ z ∈ S, t (algebraMap F₀ F z) = algebraMap F₀ F z) (z : F₀) : t (algebraMap F₀ F z) = algebraMap F₀ F z := by
  have hz : z ∈ adjoin K S := hS ▸ mem_top
  induction hz using adjoin_induction with
  | mem x hx => exact h' x hx
  | algebraMap c => rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K κ F, h, σ.commutes]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

end SectionsAndComplements.Jac.Constants
