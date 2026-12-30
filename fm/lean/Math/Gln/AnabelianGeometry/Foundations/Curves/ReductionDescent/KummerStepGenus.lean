import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.Lemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def KummerHurwitzOfNotPow : Prop :=
  ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] (l : ℕ) (y : F') (f : F) (D : HDiv k F), IsAlgClosed k → l.Prime →
    (l : k) ≠ 0 → f ≠ 0 → (¬ ∃ c : F, c ^ l = f) → y ^ l = algebraMap F F' f →
    IsDivOf k F f D → IntermediateField.adjoin F ({y} : Set F') = ⊤ → IsFunField k F →
    ∀ (g : ℤ) (s : Finset (HPlace k F)), IsGenus k F g → (∀ P, P ∈ s ↔ ¬ (l : ℤ) ∣ D P) →
      ∃ g' : ℤ, IsGenus k F' g' ∧ 2 * g' = l * (2 * g - 2) + 2 + (l - 1) * (s.card : ℤ)

def KummerFinitePlacesOverFinset : Prop :=
  ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] (S : Set (HPlace k F)) (l : ℕ) (y : F') (f : F), IsAlgClosed k →
    l.Prime → (l : k) ≠ 0 → IsFunField k F → S.Finite → IsDivisorDivisibleOff S l f → (¬ ∃ c : F, c ^ l = f) →
    y ^ l = algebraMap F F' f → IntermediateField.adjoin F ({y} : Set F') = ⊤ →
    (PlacesOverSet (K := k) (F' := F') S).Finite

theorem mk0_notMem_twPow_of_not_pow {F : Type} [Field F] {l : ℕ} {f : F} (hf0 : f ≠ 0)
    (hnp : ¬ ∃ c : F, c ^ l = f) : Units.mk0 f hf0 ∉ twPow F l := by
  rintro ⟨u, hu⟩
  apply hnp
  refine ⟨u, ?_⟩
  have := congrArg Units.val hu
  simpa using this

theorem kummer_hurwitz_of_tower_hurwitz (hT : KummerCoverHurwitzFormula) : KummerHurwitzOfNotPow := by
  intro k F F' _ _ _ _ _ _ _ l y f D hk hl hl0 hf0 hnp hy hD hyF hF g s hg hs
  haveI := hk
  obtain ⟨n, hn⟩ := (CBaseT_base k F hF).1
  have hgn : g = n := isGenus_unique₂ hg hn
  have hU : Units.mk0 f hf0 ∈ twU k F s l :=
    ⟨D, by simpa using hD, fun V hV => by
      by_contra h; exact hV ((hs V).2 h)⟩
  obtain ⟨hF', hgen, -⟩ := hT k F s n l ⟨hk, hF, hn, hl.one_lt.le, hl0⟩ hl _ hU
    (mk0_notMem_twPow_of_not_pow hf0 hnp) D (by simpa using hD) F' y (by simpa using hy) hyF
  obtain ⟨m, hm⟩ := (CBaseT_base k F' hF').1
  refine ⟨m, hm, ?_⟩
  have h1 := hgen m hm
  have hfilt : s.filter (fun V => ¬ (l : ℤ) ∣ D V) = s :=
    Finset.filter_true_of_mem fun V hV => (hs V).1 hV
  rw [hfilt] at h1
  subst hgn
  linarith

theorem kummerFinitePlacesOverFinset_of_hurwitz (hT : KummerCoverHurwitzFormula) : KummerFinitePlacesOverFinset := by
  intro k F F' _ _ _ _ _ _ _ S l y f hk hl hl0 hF hSf hU hnp hy hyF
  haveI := hk
  classical
  obtain ⟨hf0, D, hD, hDl⟩ := hU
  obtain ⟨n, hn⟩ := (CBaseT_base k F hF).1
  have hU' : Units.mk0 f hf0 ∈ twU k F hSf.toFinset l :=
    ⟨D, by simpa using hD, fun V hV => hDl V (by simpa using hV)⟩
  obtain ⟨-, -, hcard⟩ := hT k F hSf.toFinset n l ⟨hk, hF, hn, hl.one_lt.le, hl0⟩ hl _ hU'
    (mk0_notMem_twPow_of_not_pow hf0 hnp) D (by simpa using hD) F' y (by simpa using hy) hyF
  have hset : {W : HPlace k F' | twOverS k F hSf.toFinset F' W.1} = PlacesOverSet (K := k) (F' := F') S := by
    ext W; simp [twOverS, PlacesOverSet]
  rw [hset] at hcard
  by_cases hS0 : hSf.toFinset.card = 0
  · have hSe : S = ∅ := by
      rw [Finset.card_eq_zero, Set.Finite.toFinset_eq_empty] at hS0; exact hS0
    subst hSe
    have : PlacesOverSet (K := k) (F' := F') (∅ : Set (HPlace k F)) = ∅ := by
      ext W; simp [PlacesOverSet]
    rw [this]; exact Set.finite_empty
  · apply Set.finite_of_ncard_pos
    have hr : ((hSf.toFinset.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ) ≤ hSf.toFinset.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have hl2 : (2 : ℤ) ≤ l := by exact_mod_cast hl.two_le
    have hc : (1 : ℤ) ≤ hSf.toFinset.card := by
      have := Nat.pos_of_ne_zero hS0; exact_mod_cast this
    have h3 : ((l : ℤ) - 1) * ((hSf.toFinset.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ) ≤
        ((l : ℤ) - 1) * hSf.toFinset.card := mul_le_mul_of_nonneg_left hr (by linarith)
    have : (0 : ℤ) < ((PlacesOverSet (K := k) (F' := F') S).ncard : ℤ) := by
      rw [hcard]; nlinarith
    exact_mod_cast this

end G
end PadicSections
