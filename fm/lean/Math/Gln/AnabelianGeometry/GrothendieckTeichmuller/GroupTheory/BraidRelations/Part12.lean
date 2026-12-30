import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

section
variable {G : Type} [Group G]

private lemma commute_generator_jucysMurphy_of_lt {n : ℕ} {σ : ℕ → G} (h : SatisfiesBraidRelations n σ) :
    ∀ j i, j < i → i < n → Commute (σ i) (yy σ j) := by
  intro j
  induction j with
  | zero => intro i _ _; exact Commute.one_right _
  | succ j ih =>
    intro i hji hi
    have hc : Commute (σ i) (σ j) := (h.2 j i (by omega) hi).symm
    show Commute (σ i) (σ j * yy σ j * σ j)
    exact (hc.mul_right (ih i (by omega) hi)).mul_right hc

private lemma commute_generator_yy {n : ℕ} {σ : ℕ → G} (h : SatisfiesBraidRelations n σ) (i : ℕ) :
    ∀ d, i + 2 + d ≤ n → Commute (σ i) (yy σ (i + 2 + d)) := by
  intro d
  induction d with
  | zero =>
    intro hn
    have hv : Commute (yy σ i) (σ (i + 1)) := (commute_generator_jucysMurphy_of_lt h i (i + 1) (by omega) (by omega)).symm
    have hb : σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1) := h.1 i (by omega)
    show Commute (σ i) (σ (i + 1) * (σ i * yy σ i * σ i) * σ (i + 1))
    have key : σ i * (σ (i + 1) * (σ i * yy σ i * σ i) * σ (i + 1))
        = σ (i + 1) * (σ i * yy σ i * σ i) * σ (i + 1) * σ i := by
      calc σ i * (σ (i + 1) * (σ i * yy σ i * σ i) * σ (i + 1))
          = (σ i * σ (i + 1) * σ i) * yy σ i * σ i * σ (i + 1) := by simp only [mul_assoc]
        _ = (σ (i + 1) * σ i * σ (i + 1)) * yy σ i * σ i * σ (i + 1) := by rw [hb]
        _ = σ (i + 1) * σ i * (σ (i + 1) * yy σ i) * σ i * σ (i + 1) := by simp only [mul_assoc]
        _ = σ (i + 1) * σ i * (yy σ i * σ (i + 1)) * σ i * σ (i + 1) := by rw [← hv.eq]
        _ = σ (i + 1) * σ i * yy σ i * (σ (i + 1) * σ i * σ (i + 1)) := by simp only [mul_assoc]
        _ = σ (i + 1) * σ i * yy σ i * (σ i * σ (i + 1) * σ i) := by rw [hb]
        _ = σ (i + 1) * (σ i * yy σ i * σ i) * σ (i + 1) * σ i := by simp only [mul_assoc]
    exact key
  | succ d ih =>
    intro hn
    have hc : Commute (σ i) (σ (i + 2 + d)) := h.2 i _ (by omega) (by omega)
    show Commute (σ i) (σ (i + 2 + d) * yy σ (i + 2 + d) * σ (i + 2 + d))
    exact (hc.mul_right (ih (by omega))).mul_right hc

private lemma commute_generator_jucysMurphy_of_succ_lt {n : ℕ} {σ : ℕ → G} (h : SatisfiesBraidRelations n σ) :
    ∀ i j, i + 1 < j → j ≤ n → Commute (σ i) (yy σ j) := by
  intro i j hij hj
  obtain ⟨d, rfl⟩ : ∃ d, j = i + 2 + d := ⟨j - (i + 2), by omega⟩
  exact commute_generator_yy h i d hj

private lemma commute_yy_yy {n : ℕ} {σ : ℕ → G} (h : SatisfiesBraidRelations n σ) :
    ∀ i j, i < j → j ≤ n → Commute (yy σ i) (yy σ j) := by
  intro i
  induction i with
  | zero => intro j _ _; exact Commute.one_left _
  | succ i ih =>
    intro j hij hj
    have hc : Commute (σ i) (yy σ j) := commute_generator_jucysMurphy_of_succ_lt h i j (by omega) hj
    show Commute (σ i * yy σ i * σ i) (yy σ j)
    exact (hc.mul_left (ih j (by omega) hj)).mul_left hc

private lemma commute_jucysMurphy {n : ℕ} {σ : ℕ → G} (h : SatisfiesBraidRelations n σ) :
    ∀ i j, i ≤ n → j ≤ n → Commute (yy σ i) (yy σ j) := by
  intro i j hi hj
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact commute_yy_yy h i j hij hj
  · exact Commute.refl _
  · exact (commute_yy_yy h j i hij hi).symm

private lemma commute_generator_fullTwist {n : ℕ} {σ : ℕ → G} (h : SatisfiesBraidRelations n σ) :
    ∀ k i, k ≤ i → i < n → Commute (σ i) (om σ k) := by
  intro k
  induction k with
  | zero => intro i _ _; exact Commute.one_right _
  | succ k ih =>
    intro i hk hi
    show Commute (σ i) (om σ k * yy σ k)
    exact (ih i (by omega) hi).mul_right (commute_generator_jucysMurphy_of_lt h k i (by omega) hi)

private lemma commute_generator_om {n : ℕ} {σ : ℕ → G} (h : SatisfiesBraidRelations n σ) (i : ℕ) :
    ∀ d, i + 2 + d ≤ n + 1 → Commute (σ i) (om σ (i + 2 + d)) := by
  intro d
  induction d with
  | zero =>
    intro hn
    have hom : Commute (σ i) (om σ i) := commute_generator_fullTwist h i i le_rfl (by omega)
    have hvv : Commute (yy σ i) (σ i * yy σ i * σ i) := commute_jucysMurphy h i (i + 1) (by omega) (by omega)
    have hX : Commute (σ i) (yy σ i * (σ i * yy σ i * σ i)) := by
      have key : σ i * (yy σ i * (σ i * yy σ i * σ i))
          = yy σ i * (σ i * yy σ i * σ i) * σ i := by
        calc σ i * (yy σ i * (σ i * yy σ i * σ i))
            = (σ i * yy σ i * σ i) * yy σ i * σ i := by simp only [mul_assoc]
          _ = yy σ i * (σ i * yy σ i * σ i) * σ i := by rw [← hvv.eq]
      exact key
    show Commute (σ i) (om σ i * yy σ i * (σ i * yy σ i * σ i))
    rw [mul_assoc]
    exact hom.mul_right hX
  | succ d ih =>
    intro hn
    show Commute (σ i) (om σ (i + 2 + d) * yy σ (i + 2 + d))
    exact (ih (by omega)).mul_right (commute_generator_jucysMurphy_of_succ_lt h i (i + 2 + d) (by omega) (by omega))

end

theorem w1_holds₂ : W1 := by
  intro G _ n σ h
  refine ⟨commute_generator_jucysMurphy_of_succ_lt h, fun i j hji hi => commute_generator_jucysMurphy_of_lt h j i hji hi, commute_jucysMurphy h, ?_, fun i k hk hi => commute_generator_fullTwist h k i hk hi⟩
  intro i k hik hk
  obtain ⟨d, rfl⟩ : ∃ d, k = i + 2 + d := ⟨k - (i + 2), by omega⟩
  exact commute_generator_om h i d hk

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
