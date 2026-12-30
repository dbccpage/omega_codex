import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.OrbitRelation

noncomputable section

open Classical

namespace PadicSections.G.OrbitDecomposition₃

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.GaloisLiftDivisorAction PadicSections.G.OrbitCorrespondence PadicSections.G.GaloisOrbitRelation

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem dec (hC : C.IsCurveModel) (L : Set Ω) (L0 : IntermediateField K Ω)
    (hfix0 : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → ∀ V, C.IsRationalPointOver L0 V → C.gp σ V = V)
    (D : C.Dv) (hD : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gs σ D = D) :
    ∃ (r : ℕ) (Q : Fin r → C.CurvePlace₂) (μ : Fin r → ℤ) (O : Fin r → C.Dv) (Dc : C.Dv),
      D = Dc + ∑ i, μ i • O i ∧ (∀ V ∈ Dc.support, C.IsRationalPointOver L0 V) ∧
      ∀ i, Orb C L (Q i) (O i) ∧ ¬ C.IsRationalPointOver L0 (Q i) := by
  set S : Finset C.CurvePlace₂ := D.support.filter (fun V => ¬ C.IsRationalPointOver L0 V) with hS
  have hRS : ∀ V W, V ∈ S → R C L V W → W ∈ S := by
    intro V W hV hR
    simp only [hS, Finset.mem_filter, Finsupp.mem_support_iff] at hV ⊢
    refine ⟨by rw [D_eq hD hR]; exact hV.1, fun hW => hV.2 ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := hR
    have h1 := hfix0 σ⁻¹ (inv_fix hσ) _ hW
    rw [galoisPlaceAction_inv_apply hC] at h1
    rw [h1]; exact hW
  let orbF : C.CurvePlace₂ → Finset C.CurvePlace₂ := fun V => S.filter (fun W => R C L V W)
  have horb : ∀ V W, V ∈ S → (W ∈ orbF V ↔ R C L V W) := fun V W hV =>
    ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨hRS V W hV h, h⟩⟩
  have horb_eq : ∀ V W, R C L V W → orbF V = orbF W := by
    intro V W h; ext U
    simp only [orbF, Finset.mem_filter]
    exact and_congr_right fun _ => ⟨fun h' => R_trans hC (R_symm hC h) h', fun h' => R_trans hC h h'⟩
  let orbs : Finset (Finset C.CurvePlace₂) := S.image orbF
  let e := orbs.equivFin
  have hrep : ∀ i : Fin orbs.card, ∃ V ∈ S, orbF V = (e.symm i).1 := fun i =>
    Finset.mem_image.1 (e.symm i).2
  choose Q hQS hQ using hrep
  refine ⟨orbs.card, Q, fun i => D (Q i), fun i => ∑ W ∈ orbF (Q i), Finsupp.single W 1,
    D.filter (fun V => C.IsRationalPointOver L0 V), ?_, ?_, ?_⟩
  · ext U
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.filter_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hU : U ∈ S
    · have hUP : ¬ C.IsRationalPointOver L0 U := (Finset.mem_filter.1 hU).2
      have hmem : orbF U ∈ orbs := Finset.mem_image_of_mem _ hU
      set i0 := e ⟨orbF U, hmem⟩ with hi0
      have hiff : ∀ i, U ∈ orbF (Q i) ↔ i = i0 := by
        intro i
        constructor
        · intro h
          have h1 := horb_eq _ _ ((horb _ _ (hQS i)).1 h)
          rw [hQ i] at h1
          rw [hi0, ← e.apply_symm_apply i]
          congr 1
          exact Subtype.ext h1
        · rintro rfl
          rw [hQ, hi0, e.symm_apply_apply]
          exact (horb _ _ hU).2 (R_refl hC L U)
      rw [if_neg hUP, zero_add, Finset.sum_eq_single i0]
      · rw [if_pos ((hiff i0).2 rfl), smul_eq_mul, mul_one]
        exact D_eq hD ((horb _ _ (hQS i0)).1 ((hiff i0).2 rfl))
      · intro i _ hi
        rw [if_neg (fun h => hi ((hiff i).1 h)), smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hz : ∀ i, U ∉ orbF (Q i) := fun i h => hU (Finset.mem_filter.1 h).1
      simp only [hz, if_false, smul_zero, Finset.sum_const_zero, add_zero]
      by_cases hP : C.IsRationalPointOver L0 U
      · rw [if_pos hP]
      · rw [if_neg hP]
        by_contra hne
        exact hU (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, hP⟩)
  · intro V hV
    rw [Finsupp.support_filter, Finset.mem_filter] at hV
    exact hV.2
  · intro i
    refine ⟨⟨?_, ?_⟩, (Finset.mem_filter.1 (hQS i)).2⟩
    · apply Set.Finite.subset (orbF (Q i)).finite_toSet
      intro V hV
      exact (horb _ _ (hQS i)).2 hV
    · intro V
      rw [Finsupp.finsetSum_apply]
      simp only [Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
      by_cases h : R C L (Q i) V
      · rw [if_pos ((horb _ _ (hQS i)).2 h)]; exact (if_pos (show ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ C.gp σ (Q i) = V from h)).symm
      · rw [if_neg (fun h' => h ((horb _ _ (hQS i)).1 h'))]; exact (if_neg (show ¬ ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ C.gp σ (Q i) = V from h)).symm

end PadicSections.G.OrbitDecomposition₃
