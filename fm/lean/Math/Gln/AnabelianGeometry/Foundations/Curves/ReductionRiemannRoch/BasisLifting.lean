import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Scaling

noncomputable section

namespace PadicSections
namespace G

open Classical

theorem GrdNineBLift_of (hA : IntegralLatticeFree) : IndependentReductionsExist := by
  intro k₁ L _ _ _ p O z hS ι _ Wv Fb _ _ res hD U hU hUA
  have : IsAlgClosed k₁ := hS.1
  have hsep := hS.2.2.2.2.2.2
  obtain ⟨n, y, hyA, hli, hspan⟩ := hA k₁ L p O z hS U hU hUA
  have exists_pow_mul_mem₂ := GrdNineBLiftA_scale O z Wv hD.2.1 hD.2.2.1 hsep
  have hn : n = Module.finrank k₁ U := by
    apply le_antisymm
    · have h := (LinearIndependent.of_comp U.subtype
        (show LinearIndependent k₁ (U.subtype ∘ fun j => (⟨y j, (hyA j).1⟩ : U)) from hli))
      simpa using h.fintype_card_le_finrank
    · have hle : U ≤ Submodule.span k₁ (Set.range y) := by
        intro x hx
        obtain ⟨a, ha0, ha⟩ := exists_pow_mul_mem₂ x
        obtain ⟨c, -, hc⟩ := hspan (a • x) (U.smul_mem a hx) ha
        have e : x = a⁻¹ • (a • x) := by rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
        rw [e, hc]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      have : FiniteDimensional k₁ (Submodule.span k₁ (Set.range y)) :=
        FiniteDimensional.span_of_finite k₁ (Set.finite_range y)
      have h := Submodule.finrank_mono hle
      rwa [finrank_span_eq_card hli, Fintype.card_fin] at h
  subst hn
  have hyW : ∀ j i, y j ∈ Wv i := fun j i => (hyA j).2 _ (hD.2.1 i)
  refine ⟨y, hyW, hyA, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg j0
  by_contra hgj
  choose c hc using fun j => IsLocalRing.residue_surjective (g j)
  have hconst : ∀ i (e : k₁), algebraMap k₁ L e ∈ Wv i ↔ e ∈ O := fun i e =>
    GrdNineBLiftA_const O (Wv i) (hD.2.1 i).1 e
  have hYW : ∀ W, GrdGauss O z W → (∑ j, (c j : k₁) • y j) ∈ W := fun W hW =>
    sum_mem (fun j _ => by
      rw [Algebra.smul_def]
      exact W.mul_mem _ _ ((GrdNineBLiftA_const O W hW.1 _).2 (c j).2) ((hyA j).2 W hW))
  have hres0 : ∀ i, res i ⟨_, hYW _ (hD.2.1 i)⟩ = 0 := by
    intro i
    let ψ : O →+* Wv i := RingHom.codRestrict ((algebraMap k₁ L).comp O.subtype) (Wv i)
      (fun e => (hconst i e).2 e.2)
    have e : (⟨_, hYW _ (hD.2.1 i)⟩ : Wv i) = ∑ j, ψ (c j) * ⟨y j, hyW j i⟩ := by
      apply Subtype.ext
      show (∑ j, (c j : k₁) • y j) = (Wv i).subtype (∑ j, ψ (c j) * ⟨y j, hyW j i⟩)
      rw [map_sum]; simp only [map_mul, Algebra.smul_def]; rfl
    have hψ : ∀ e : O, res i (ψ e) = algebraMap _ (Fb i) (IsLocalRing.residue O e) := fun e =>
      (hD.2.2.2 i).2.2.1 e e.2 _
    rw [e, map_sum]
    simp only [map_mul, hψ, hc]
    have h := congrFun hg i
    simpa [Finset.sum_apply, Algebra.smul_def] using h
  have hY0 : (∑ j, (c j : k₁) • y j) ≠ 0 := by
    intro h0
    have h := Fintype.linearIndependent_iff.1 hli (fun j => (c j : k₁)) h0 j0
    apply hgj
    rw [← hc j0, show c j0 = 0 from Subtype.ext h, map_zero]
  choose β hβ using fun i => GrdNineCDivV2_holds O z (Wv i) (hD.2.1 i) hsep _ hY0
  have hβlt : ∀ i, (Wv i).valuation (algebraMap k₁ L (β i)) < 1 := fun i => by
    rw [← hβ i]; exact ((hD.2.2.2 i).2.1 _).1 (hres0 i)
  have hβ0 : ∀ i, β i ≠ 0 := fun i h0 => by
    have h := hβ i; rw [h0, map_zero, map_zero] at h
    exact hY0 ((Valuation.zero_iff _).1 h)
  have hβO : ∀ i, β i ∈ O := fun i =>
    (hconst i _).1 ((ValuationSubring.valuation_le_one_iff _ _).1 (hβlt i).le)
  have hβinv : ∀ i, (β i)⁻¹ ∉ O := fun i h => by
    have h1 := (ValuationSubring.valuation_le_one_iff _ _).2 ((hconst i _).2 h)
    rw [map_inv₀, map_inv₀] at h1
    have hne : (Wv i).valuation (algebraMap k₁ L (β i)) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, map_eq_zero]; exact hβ0 i
    have h2 := mul_le_mul' (le_refl ((Wv i).valuation (algebraMap k₁ L (β i)))) h1
    rw [mul_inv_cancel₀ hne, mul_one] at h2
    exact absurd (lt_of_le_of_lt h2 (hβlt i)) (lt_irrefl _)
  obtain ⟨a, haO, hainv, ha0, hadiv⟩ : ∃ a : k₁, a ∈ O ∧ a⁻¹ ∉ O ∧ a ≠ 0 ∧ ∀ i, β i * a⁻¹ ∈ O := by
    by_cases hι : Nonempty ι
    · obtain ⟨i0⟩ := hι
      obtain ⟨a, ha, hmin⟩ := GrdNineBLiftA_min O (Finset.univ.image β)
        ⟨β i0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        (fun b hb => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb; exact hβ0 i)
      obtain ⟨i1, -, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨β i1, hβO i1, hβinv i1, hβ0 i1,
        fun i => hmin _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    · have hO : O ≠ ⊤ := by
        intro hOt
        have hTop : GrdGauss O z ⊤ := by
          refine ⟨by rw [hOt]; ext x; simp, fun P _ hP1 => ?_⟩
          have hP0 : P ≠ 0 := by
            rintro rfl; obtain ⟨i, hi⟩ := hP1; simp at hi
          have hw : Polynomial.aeval z P ≠ 0 := fun h => hS.2.2.2.2.2.1 ⟨P, hP0, h⟩
          have hu : IsUnit (⟨Polynomial.aeval z P, ValuationSubring.mem_top _⟩ : (⊤ : ValuationSubring L)) :=
            isUnit_iff_exists_inv.2 ⟨⟨(Polynomial.aeval z P)⁻¹, ValuationSubring.mem_top _⟩,
              Subtype.ext (mul_inv_cancel₀ hw)⟩
          exact (ValuationSubring.valuation_eq_one_iff _ _).1 hu
        obtain ⟨i, -⟩ := hD.2.2.1 ⊤ hTop
        exact hι ⟨i⟩
      obtain ⟨x, hx⟩ : ∃ x, x ∉ O := by
        by_contra h; push_neg at h; exact hO (eq_top_iff.2 fun x _ => h x)
      have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
      exact ⟨x⁻¹, (O.mem_or_inv_mem x).resolve_left hx, by rwa [inv_inv], inv_ne_zero hx0,
        fun i => (hι ⟨i⟩).elim⟩
  have hY' : a⁻¹ • (∑ j, (c j : k₁) • y j) ∈ gaussIntegralFunctions O z := fun W hW => by
    obtain ⟨i, rfl⟩ := hD.2.2.1 W hW
    rw [← ValuationSubring.valuation_le_one_iff, Algebra.smul_def, map_mul, hβ i, ← map_mul,
      ← map_mul, mul_comm, ValuationSubring.valuation_le_one_iff]
    exact (hconst i _).2 (hadiv i)
  have hYU' : a⁻¹ • (∑ j, (c j : k₁) • y j) ∈ U :=
    U.smul_mem _ (U.sum_mem fun j _ => U.smul_mem _ (hyA j).1)
  obtain ⟨d, hdO, hd⟩ := hspan _ hYU' hY'
  have hcd : (c j0 : k₁) = a * d j0 := by
    have h := Fintype.linearIndependent_iff.1 hli (fun j => (c j : k₁) - a * d j) (by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul]
      rw [← Finset.smul_sum, ← hd, smul_smul, mul_inv_cancel₀ ha0, one_smul, sub_self]) j0
    exact sub_eq_zero.1 h
  have hmax : (⟨a, haO⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    apply hainv
    have h1 := congrArg Subtype.val u.mul_inv
    rw [hu] at h1
    have h2 : a * ((u⁻¹ : Oˣ) : O).1 = 1 := h1
    rw [← eq_inv_of_mul_eq_one_right h2]
    exact ((u⁻¹ : Oˣ) : O).2
  apply hgj
  rw [← hc j0]
  have e : c j0 = ⟨a, haO⟩ * ⟨d j0, hdO j0⟩ := Subtype.ext hcd
  rw [e, map_mul, (IsLocalRing.residue_eq_zero_iff _).2 hmax, zero_mul]
