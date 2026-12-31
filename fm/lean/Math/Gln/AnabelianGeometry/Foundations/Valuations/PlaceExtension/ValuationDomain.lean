import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.LocalDomain
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.CommonRoot

noncomputable section

namespace PadicSections.G.FunctionalGraphSubring

open Polynomial

variable {Ω L : Type} [Field Ω] [Field L] [IsAlgClosed L]

section
variable {G : Subring (Ω × L)} (hG : Fn G)
    (hmax : ∀ G' : Subring (Ω × L), G ≤ G' → Fn G' → G' ≤ G)
include hG hmax

theorem unit_of_val (a : dom G) (ha : val hG a ≠ 0) : IsUnit a := by
  have h := loc_inv hG hmax a ha
  have ha0 : (a : Ω) ≠ 0 := by
    intro h0
    have : a = 0 := Subtype.ext h0
    exact ha (by rw [this, map_zero])
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, h⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

theorem ker_max : (RingHom.ker (val hG)).IsMaximal := by
  refine ⟨⟨RingHom.ker_ne_top _, fun J hJ => ?_⟩⟩
  obtain ⟨a, haJ, haI⟩ := SetLike.exists_of_lt hJ
  exact Ideal.eq_top_of_isUnit_mem _ haJ (unit_of_val hG hmax a haI)

theorem from_max (x : Ω) (M : Ideal (Algebra.adjoin (dom G) {x})) (hM : M.IsMaximal)
    (hC : ∀ a : dom G, val hG a = 0 → algebraMap (dom G) (Algebra.adjoin (dom G) {x}) a ∈ M) :
    x ∈ dom G := by
  let S := Algebra.adjoin (dom G) {x}
  let x' : S := ⟨x, Algebra.subset_adjoin rfl⟩
  let φ : (dom G)[X] →ₐ[dom G] S := aeval x'
  have hφ : ∀ P, ((φ P : S) : Ω) = aeval x P := by
    intro P
    have := aeval_algHom_apply S.val x' P
    simpa [φ, x'] using this.symm
  have hs : Function.Surjective φ := by
    intro w
    obtain ⟨p, hp⟩ := Algebra.adjoin_eq_exists_aeval (dom G) x w
    exact ⟨p, Subtype.ext ((hφ p).trans hp)⟩
  have hK : (M.comap φ).IsMaximal := Ideal.comap_isMaximal_of_surjective φ hs
  obtain ⟨y, hy⟩ := key_root (val hG) (ker_max hG hmax) (M.comap φ) hK (by
    intro a ha
    show φ (C a) ∈ M
    rw [aeval_C]; exact hC a ha)
  refine ext_mem hG hmax x y fun P hP => hy P ?_
  show φ P ∈ M
  have : φ P = 0 := Subtype.ext ((hφ P).trans hP)
  rw [this]; exact M.zero_mem

theorem int_mem (z : Ω) (hz : IsIntegral (dom G) z) : z ∈ dom G := by
  let T := Algebra.adjoin (dom G) {z}
  have : Algebra.IsIntegral (dom G) T := Algebra.IsIntegral.adjoin (by simpa using hz)
  have := ker_max hG hmax
  obtain ⟨Q, hQ, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := T)
    (RingHom.ker (val hG)) (by
      intro a ha
      rw [RingHom.mem_ker] at ha ⊢
      have h1 : ((algebraMap (dom G) T a : T) : Ω) = 0 := by rw [ha]; rfl
      have : a = 0 := Subtype.ext h1
      rw [this, map_zero])
  refine from_max hG hmax z Q hQ fun a ha => ?_
  have : a ∈ Q.comap (algebraMap (dom G) T) := by rw [hQc]; exact ha
  exact this

theorem val_or (x : Ω) (hx : x ≠ 0) : x ∈ dom G ∨ x⁻¹ ∈ dom G := by
  let m := RingHom.ker (val hG)
  have hmM := ker_max hG hmax
  by_cases hI : m.map (algebraMap (dom G) (Algebra.adjoin (dom G) {x})) = ⊤
  · right
    letI := invertibleOfNonzero hx
    obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top x m
      hmM.ne_top (by rw [hI]; exact top_sup_eq _)
    have hlc : val hG p.leadingCoeff ≠ 0 := by
      intro h0
      rw [RingHom.mem_ker, map_sub, map_one, h0] at hp
      simp at hp
    have H := unit_of_val hG hmax _ hlc
    refine int_mem hG hmax _ ⟨.C H.unit⁻¹.1 * p, by simp [Polynomial.Monic], ?_⟩
    have : aeval x⁻¹ p = 0 := by simpa using hpx
    rw [← aeval_def]; simp [this]
  · left
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hI
    exact from_max hG hmax x M hM fun a ha => hle (Ideal.mem_map_of_mem _ ha)

end

end PadicSections.G.FunctionalGraphSubring
