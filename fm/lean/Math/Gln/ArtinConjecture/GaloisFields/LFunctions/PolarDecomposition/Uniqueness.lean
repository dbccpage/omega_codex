import Gln.ArtinConjecture.GaloisFields.LFunctions.PolarDecomposition.DoubleKinds
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourPairFactorBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

theorem uniqueness_of_size_bounds (hW : W.Ax c) (hS : ArtinGalois.A6.Symm) {M : Set B.Form} (hch : Choice W c i M) {E : ℝ}
    (h41 : ∀ π π₁ π₂ z₁ z₂, (∀ ρ ∈ [π, π₁, π₂], B.rank ρ ≤ c.R ∧ B.cond ρ ≤ W.T i ^ E) →
      (∀ z ∈ [z₁, z₂], |z.im| ≤ W.T i ^ E ∧ -Real.log (W.T i) ^ (-2 : ℝ) ≤ z.re) →
      W.DD π π₁ z₁ = 0 → W.DD π π₂ z₂ = 0 → π₁ = π₂ ∧ z₁ = z₂)
    (hHE : W.H c i ≤ W.T i ^ E) (h7 : 7 * W.H c i ≤ W.T i ^ E)
    (h52 : W.𝓛 i ^ (-5 : ℝ) ≤ W.𝓛 i ^ (-2 : ℝ)) (h5ϑ : W.𝓛 i ^ (-5 : ℝ) ≤ c.ϑ) : Uniq W c i M := by
  have cp : ∀ p p' z, Couple W c i p p' z → W.DD p p' z = 0 ∧ W.DD p' p (conj z) = 0 ∧
      (∀ w ∈ [z, conj z], |w.im| ≤ W.T i ^ E ∧ -Real.log (W.T i) ^ (-2 : ℝ) ≤ w.re) ∧
      (B.rank p ≤ c.R ∧ B.cond p ≤ W.T i ^ E) ∧ (B.rank p' ≤ c.R ∧ B.cond p' ≤ W.T i ^ E) := by
    intro p p' z h
    obtain ⟨-, hp, hp', h0, hzr, hzi⟩ := h
    refine ⟨h0, ?_, ?_, ⟨hp.1, hp.2.trans hHE⟩, ⟨hp'.1, hp'.2.trans hHE⟩⟩
    · rw [(hS B c W hW.a4 p p' hp.1 hp'.1 z (by linarith)).1, h0, map_zero]
    · have : -Real.log (W.T i) ^ (-2 : ℝ) ≤ z.re := by
        have := h52; simp only [TowerWithFamilies.𝓛] at this hzr; linarith
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨hzi.trans h7, this⟩
      · simp only [conj_im, abs_neg, conj_re]; exact ⟨hzi.trans h7, this⟩
  intro κ₁ κ₂ h1 h2 r1 r2 q m1 m2
  cases κ₁ with
  | inl _ => simp at r1
  | inr x₁ =>
  cases κ₂ with
  | inl _ => simp at r2
  | inr x₂ =>
  obtain ⟨π₁, π₁', z₁⟩ := x₁
  obtain ⟨π₂, π₂', z₂⟩ := x₂
  obtain ⟨hc1, hM1⟩ := h1
  obtain ⟨hc2, hM2⟩ := h2
  obtain ⟨a1, b1, g1, f1, f1'⟩ := cp _ _ _ hc1
  obtain ⟨a2, b2, g2, f2, f2'⟩ := cp _ _ _ hc2
  have ch1 := hch.1 _ _ _ hc1
  have ch2 := hch.1 _ _ _ hc2
  simp only [formMemKind] at m1 m2
  have reg : ∀ u v : ℂ, (∀ w ∈ [u, conj u], |w.im| ≤ W.T i ^ E ∧ -Real.log (W.T i) ^ (-2 : ℝ) ≤ w.re) →
      (∀ w ∈ [v, conj v], |w.im| ≤ W.T i ^ E ∧ -Real.log (W.T i) ^ (-2 : ℝ) ≤ w.re) →
      ∀ u' ∈ [u, conj u], ∀ v' ∈ [v, conj v],
      ∀ w ∈ [u', v'], |w.im| ≤ W.T i ^ E ∧ -Real.log (W.T i) ^ (-2 : ℝ) ≤ w.re := by
    intro u v hu hv u' hu' v' hv' w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hu _ hu'
    · exact hv _ hv'
  have fr : ∀ x y w, (B.rank x ≤ c.R ∧ B.cond x ≤ W.T i ^ E) → (B.rank y ≤ c.R ∧ B.cond y ≤ W.T i ^ E) →
      (B.rank w ≤ c.R ∧ B.cond w ≤ W.T i ^ E) → ∀ ρ ∈ [x, y, w], B.rank ρ ≤ c.R ∧ B.cond ρ ≤ W.T i ^ E := by
    intro x y w hx hy hw ρ hρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl | rfl <;> assumption
  rcases m1 with rfl | rfl <;> rcases m2 with e | e
  · subst e
    obtain ⟨e1, e2⟩ := h41 _ _ _ _ _ (fr _ _ _ f1 f1' f2') (reg _ _ g1 g2 _ (by simp) _ (by simp)) a1 a2
    rw [e1, e2]
  · subst e
    obtain ⟨e1, e2⟩ := h41 _ _ _ _ _ (fr _ _ _ f1 f1' f2) (reg _ _ g1 g2 _ (by simp) _ (by simp)) a1 b2
    exact absurd hM1 (ch1.1 hM2)
  · subst e
    obtain ⟨e1, e2⟩ := h41 _ _ _ _ _ (fr _ _ _ f1' f1 f2') (reg _ _ g1 g2 _ (by simp) _ (by simp)) b1 a2
    exact absurd hM2 (ch2.1 hM1)
  · subst e
    obtain ⟨e1, e2⟩ := h41 _ _ _ _ _ (fr _ _ _ f1' f1 f2) (reg _ _ g1 g2 _ (by simp) _ (by simp)) b1 b2
    rw [e1, (starRingEnd ℂ).injective e2]

end ArtinGaloisProofs.ContourPairFactorBound
