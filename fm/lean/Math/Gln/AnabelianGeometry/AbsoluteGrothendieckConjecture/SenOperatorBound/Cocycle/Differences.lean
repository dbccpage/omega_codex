import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem co_dif_hom {F : Type} [Group F] {A : Type} [AddCommGroup A] (t : MulAut F) :
    ∀ (l : List F) (h : F → A), dif l (fun y => h (t y)) = dif (l.map t) h
  | [], h => by simp [dif]
  | v :: l, h => by
    have e := co_dif_hom t l (fun z => h (t v * z) - h z)
    simp only [dif, List.map_cons, map_mul]
    exact e

theorem co_dif_sum {F : Type} [Group F] {A : Type} [AddCommGroup A] {ι : Type} (s : Finset ι) :
    ∀ (l : List F) (g : ι → F → A), dif l (fun y => ∑ k ∈ s, g k y) = ∑ k ∈ s, dif l (g k)
  | [], g => rfl
  | v :: l, g => by
    have e := co_dif_sum s l (fun k y => g k (v * y) - g k y)
    simp only [dif, ← Finset.sum_sub_distrib]
    exact e

theorem co_dif_smul {F : Type} [Group F] {A : Type} [CommRing A] (a : A) :
    ∀ (l : List F) (h : F → A), dif l (fun y => a * h y) = a * dif l h
  | [], h => rfl
  | v :: l, h => by
    have e := co_dif_smul a l (fun y => h (v * y) - h y)
    simp only [dif, ← mul_sub]
    exact e

section
variable {F : Type} [Group F] [TopologicalSpace F] {R : ℕ} {b : Fin R → (⊤ : Subgroup F)}
  {μ : F → List (Fin R) → ℤ_[p]}

theorem co_A_lt (h0 : MagnusCoordinateDifferences p) (hM : IsMagnusSeries₂ p b μ) (t : MulAut F) (w w' : List (Fin R))
    (hl : w.length < w'.length) : AA p b μ t w w' = 0 := by
  have e := (h0 F R b μ hM).1 ((bw b w').map t) w 1 (by simpa [bw] using hl)
  simpa [AA] using e

theorem co_mu_one (h0 : MagnusCoordinateDifferences p) (hM : IsMagnusSeries₂ p b μ) (w : List (Fin R)) :
    μ 1 w = if w = [] then 1 else 0 := by
  have e := (h0 F R b μ hM).2 w []
  simpa [dif, bw] using e

theorem co_A_one (h0 : MagnusCoordinateDifferences p) (hM : IsMagnusSeries₂ p b μ) (w w' : List (Fin R)) :
    AA p b μ 1 w w' = if w = w' then 1 else 0 := by
  have e := (h0 F R b μ hM).2 w w'
  simpa [AA] using e

theorem co_A_nil (h0 : MagnusCoordinateDifferences p) (hM : IsMagnusSeries₂ p b μ) (t : MulAut F) (w : List (Fin R)) :
    AA p b μ t w [] = if w = [] then 1 else 0 := by
  simp only [AA, bw, List.map_nil, dif]
  exact co_mu_one p h0 hM w

theorem co_A_cons (hM : IsMagnusSeries₂ p b μ) (t : MulAut F) (w : List (Fin R)) (i : Fin R)
    (w' : List (Fin R)) : AA p b μ t w (i :: w') =
      ∑ k ∈ Finset.range (w.length + 1), AA p b μ t (w.take k) [i] * AA p b μ t (w.drop k) w' := by
  have key : ∀ y, μ (t (b i : F) * y) w - μ y w = ∑ k ∈ Finset.range (w.length + 1),
      AA p b μ t (w.take k) [i] * μ y (w.drop k) := by
    intro y
    have e1 := congrFun (hM.2.2.1 (t (b i : F)) y) w
    have e2 := congrFun (hM.2.2.1 1 y) w
    rw [one_mul] at e2
    rw [e1]
    conv_lhs => arg 2; rw [e2]
    simp only [wordSeriesMul, ← Finset.sum_sub_distrib, ← sub_mul, AA, bw, List.map_cons, List.map_nil, dif,
      mul_one]
  have e : AA p b μ t w (i :: w') =
      dif ((bw b w').map t) (fun y => μ (t (b i : F) * y) w - μ y w) := by
    simp only [AA, bw, List.map_cons, dif]
  rw [e, funext key, co_dif_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [co_dif_smul]
  rfl
end
end
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
