import Gln.AnabelianGeometry.Foundations.MagnusExpansion.NormalWordIndependence

namespace PadicSections
namespace MagnusFiltration
namespace NormalWordBasis

open Classical WordCoefficientFiltration FirstLetterOperator NilpotentLetterRelator NormalWordSpanning TruncatedWordAction

variable {g : ℕ} (n p w : ℕ)

theorem Phi_nil (hw : 1 ≤ w) (a : SL (g + 1)) : (Phi n p w (FreeAlgebra.ι ℤ a)) ^ n = 0 := by
  rw [← map_pow, pow_iota_eq p a n]
  exact phi_pow_mul_freeAlgebraWord_eq_zero n p w (by simp; nlinarith)

theorem rel2 (hw : 1 ≤ w) : Phi (g := g) n p w (truncatedSurfaceRelator (g + 1) n) = 1 := by
  have hs := Phi_eq n p w (phi_swap (g := g) n)
  simp only [map_mul, map_add, map_one] at hs
  exact (ring_lemma g n (Phi n p w).toRingHom (fun a => Phi_nil n p w hw a)).mpr hs

noncomputable def Psi (hw : 1 ≤ w) :
    SurfaceWordRing p (g + 1) w n →+* Module.End ℤ (FreeAlgebra ℤ (SL (g + 1)) ⧸ WeightFiltrationStep (g := g) n p w) :=
  RingQuot.lift ⟨(Phi n p w).toRingHom, fun x y h => by
    rcases h with ⟨rfl, k, e, hk, rfl⟩ | ⟨rfl, rfl⟩
    · rw [map_zero]; exact phi_pow_mul_freeAlgebraWord_eq_zero n p w hk
    · rw [map_one]; exact rel2 n p w hw⟩

theorem Psi_mk (hw : 1 ≤ w) (c : FreeAlgebra ℤ (SL (g + 1))) :
    Psi n p w hw (SurfaceWordRing.mk p (g + 1) w n c) = Phi n p w c := by
  rw [Psi, SurfaceWordRing.mk, RingQuot.lift_mkRingHom_apply]
  rfl

theorem phi_freeAlgebraWord_one : ∀ e : List (SL (g + 1)), SNormal (hg1 g) e → phi g n (freeAlgebraWord e) 1 = freeAlgebraWord e
  | [], _ => by simp [freeAlgebraWord_nil]
  | a :: e, he => by
    rw [freeAlgebraWord_cons₂, map_mul, Module.End.mul_apply, phi_freeAlgebraWord_one e (normal_tail g he), phi_iota]
    by_cases ha : a = ay g
    · subst ha
      rw [lop_ay_eq_letterOperator, letterOperator_freeAlgebraWord]
      cases e with
      | nil => rw [Lyw, freeAlgebraWord_nil, mul_one]
      | cons b e =>
        have hb : b ≠ ax g := fun h => by subst h; exact not_normal_letterY_letterX g e he
        rw [Lyw, if_neg hb]
    · rw [Lop_ne g n ha]

theorem phi_one_of_normalSpan {c : FreeAlgebra ℤ (SL (g + 1))} (hc : IsSupportedOnNormalWords g c) : phi g n c 1 = c := by
  conv_rhs => rw [decomp c]
  conv_lhs => rw [decomp c]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_zsmul, LinearMap.smul_apply, phi_freeAlgebraWord_one n _ ?_]
  by_contra hn; exact mem_supp hm (hc _ hn)

theorem part2 (hw : 1 ≤ w) {c : FreeAlgebra ℤ (SL (g + 1))} (hc : IsSupportedOnNormalWords g c)
    (h0 : SurfaceWordRing.mk p (g + 1) w n c = 0) : HasCoeffWeightGe p w n c := by
  have h1 : Phi n p w c = 0 := by rw [← Psi_mk n p w hw, h0, map_zero]
  have h2 := congrArg (fun f => f ((WeightFiltrationStep n p w).mkQ 1)) h1
  simp only [inter, LinearMap.zero_apply, phi_one_of_normalSpan n hc] at h2
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
  exact h2

end NormalWordBasis

theorem s2Norm : SurfaceNormalWords := by
  intro p _ _ g hg w n hw
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  exact ⟨fun q => NormalWordSpanning.part1 n p w hw q, fun c hc h0 => NormalWordBasis.part2 n p w hw hc h0⟩

end MagnusFiltration
end PadicSections
