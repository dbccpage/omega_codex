import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.Coefficients
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.DiscPlacesInjective
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem laurent_coeff_of_bddBelow_support {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (f : LaurentCoefficientFamily r S)
    (hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M) (h0 : ∃ i₀ : ℤ, ∀ j i, i < i₀ → f j i = 0) : L.co (L.of f) = f := by
  refine laurent_coeff_of_tendsto L f hb fun j => ?_
  obtain ⟨i₀, hi⟩ := h0
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, eventually_atBot]
  exact ⟨i₀ - 1, fun i hi' => (hi j i (by omega)).symm⟩

theorem coeff_const_mul_pointFactor {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (s : S) (x : K) (j : Fin (r + 1)) (n : ℤ) :
    L.co (L.c s * x) j n = s * L.co x j n := by
  have h1 := L.mu (L.c s) x j n
  have h2 : HasSum (fun i : ℤ => L.co (L.c s) j i * L.co x j (n - i)) (s * L.co x j n) := by
    have : (fun i : ℤ => L.co (L.c s) j i * L.co x j (n - i)) = fun i => if i = 0 then s * L.co x j n else 0 := by
      funext i; rw [L.cs]; split_ifs with hi <;> simp [hi]
    rw [this]; exact hasSum_ite_eq 0 _
  exact h1.unique h2

theorem laurent_coeff_monomial_mul {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) {e : K} (j : Fin (r + 1)) (m : ℤ)
    (he : L.co e j = fun i => if i = m then 1 else 0) (x : K) (n : ℤ) : L.co (e * x) j n = L.co x j (n - m) := by
  have h1 := L.mu e x j n
  rw [he] at h1
  have h2 : HasSum (fun i : ℤ => (if i = m then (1 : S) else 0) * L.co x j (n - i)) (L.co x j (n - m)) := by
    have : (fun i : ℤ => (if i = m then (1 : S) else 0) * L.co x j (n - i)) = fun i => if i = m then L.co x j (n - m) else 0 := by
      funext i; split_ifs with hi <;> simp [hi]
    rw [this]; exact hasSum_ite_eq m _
  exact h1.unique h2

theorem coeff_monomial_on_disc {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
    (ν : Fin (r + 1) → ℤ) (j : Fin (r + 1)) : C.co (mo C ν) j = fun i => if i = ν j then 1 else 0 := by
  unfold mo
  rw [laurent_coeff_of_bddBelow_support C.toLr]
  · funext i; rw [Pi.single_apply]
  · refine ⟨1, fun j i => ?_⟩
    rw [Pi.single_apply]; split_ifs
    · exact C.ul.2.2
    · simp
  · refine ⟨Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ ν, fun j i hi => ?_⟩
    rw [Pi.single_apply, if_neg]
    intro h; subst h
    exact absurd (Finset.inf'_le _ (Finset.mem_univ j)) (not_le.mpr hi)

theorem coeff_pointFactor {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
    (j' j : Fin (r + 1)) (y : S) (n : ℤ) :
    C.co (C.pt j' y) j n = (if n = 0 then 1 else 0) - (if j' = j then (if n = -1 then y else 0) else 0) := by
  unfold Lr.pt
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, laurent_coeff_one₂, laurent_coeff_of_bddBelow_support C.toLr]
  · congr 1
    by_cases h : j' = j
    · subst h; rw [Pi.single_eq_same, Pi.single_apply, if_pos rfl]
    · rw [Pi.single_eq_of_ne (Ne.symm h), if_neg h]; rfl
  · refine ⟨‖y‖, fun j i => ?_⟩
    rw [Pi.single_apply]; split_ifs
    · subst_vars; rw [Pi.single_apply]; split_ifs <;> simp
    · simp
  · refine ⟨-1, fun j i hi => ?_⟩
    rw [Pi.single_apply]; split_ifs
    · subst_vars; rw [Pi.single_apply, if_neg (by omega)]
    · rfl

end PadicSections.G.LocalCurveModels.Q.DeL
