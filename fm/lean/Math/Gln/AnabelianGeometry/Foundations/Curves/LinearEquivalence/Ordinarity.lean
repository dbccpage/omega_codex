import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.TowerHypotheses

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem divisorCoefficientRounding_eq_divisorMapRh (l : ℕ) (j : ℤ) (D : HDiv k F) : DivisorCoefficientRounding l j D = divisorMapRh l (j • D) := by
  ext V
  simp [DivisorCoefficientRounding, divisorMapRh, Lrh, rhZ]

theorem isDivOf_zpow_smul {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) (n : ℤ) :
    IsDivOf k F (f ^ n) (n • D) := by
  intro V t ht
  rw [map_zpow₀, hD V t ht, ← zpow_mul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem rhZ_add_mul_left (l : ℕ) (hl : 0 < l) (i m : ℤ) :
    rhZ l (i + l * m) = rhZ l i + m := by
  unfold rhZ
  have h2 : (2 * (l : ℤ)) ≠ 0 := by positivity
  have : 2 * (i + l * m) + l = (2 * i + l) + m * (2 * l) := by ring
  rw [this, Int.add_mul_ediv_right _ _ h2]

theorem riemannRochSpace_eq_bot_of_add_principal {X E : HDiv k F} {g : F} (hg : g ≠ 0) (hE : IsDivOf k F g E)
    (h : LSp (X + E) = ⊥) : LSp X = ⊥ := by
  by_contra hne
  have hex : ∃ a : F, a ≠ 0 ∧ InL X a := by
    by_contra hn
    push Not at hn
    apply hne
    rw [LSp, Submodule.span_eq_bot]
    intro a ha
    by_contra h0
    exact hn a h0 ha
  obtain ⟨a, ha0, ha⟩ := hex
  have hin : InL (X + E) (a * g⁻¹) := by
    intro V t ht
    have ht0 := Voc_unif_ne_zero V ht
    rw [map_mul, map_inv₀, hE V t ht, Finsupp.add_apply, neg_add, zpow_add₀ ht0, ← zpow_neg]
    gcongr
    exact ha V t ht
  have hmem : a * g⁻¹ ∈ LSp (X + E) := Submodule.subset_span hin
  rw [h, Submodule.mem_bot] at hmem
  exact mul_ne_zero ha0 (inv_ne_zero hg) hmem

end

theorem ordinarityFormsAgree_holds : OrdinarityFormsAgree := by
  intro l k F _ _ _ BB D
  unfold IsNewPartOrdinary Ord
  simp only [divisorCoefficientRounding_eq_divisorMapRh]

theorem divisorOfPower_holds : DivisorOfPower := by
  intro k F _ _ _ f D n hD
  have h := isDivOf_zpow_smul hD (n : ℤ)
  simpa using h

theorem ordinarityUnitMultiple_holds : OrdinarityUnitMultiple := by
  intro l k F _ _ _ hl u₀ hu BB D ⟨f, hf0, hfD⟩
  have hlp : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have hl0 : 0 < l := hl.pos
  constructor
  · intro hO j hj
    have hco : IsCoprime (u₀ : ℤ) (l : ℤ) := ((Prime.coprime_iff_not_dvd hlp).2 hu).symm
    obtain ⟨x, y, hxy⟩ := hco
    have hjx : ¬ (l : ℤ) ∣ j * x := by
      intro hd
      apply hj
      have : j = (j * x) * u₀ + (l : ℤ) * (j * y) := by linear_combination (-j) * hxy
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right _ _)
    have h1 := hO (j * x) hjx
    have hr : divisorMapRh l ((j * x) • ((u₀ : ℤ) • D)) = divisorMapRh l (j • D) + (-(j * y)) • D := by
      ext V
      simp only [divisorMapRh, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply]
      have : j * x * (u₀ * D V) = j * D V + l * (-(j * y) * D V) := by linear_combination (j * D V) * hxy
      rw [this, rhZ_add_mul_left l hl0]
    rw [hr, ← add_assoc] at h1
    exact riemannRochSpace_eq_bot_of_add_principal (zpow_ne_zero _ hf0) (isDivOf_zpow_smul hfD _) h1
  · intro hO j hj
    have hju : ¬ (l : ℤ) ∣ j * u₀ := by
      intro hd
      rcases hlp.dvd_or_dvd hd with h | h
      · exact hj h
      · exact hu h
    have := hO (j * u₀) hju
    rwa [mul_smul] at this

end G
end PadicSections
