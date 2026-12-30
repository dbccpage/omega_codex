import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.FixedPolynomials

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)
  (ist : Idx X.J X.t) (b : ℕ) (rd : ∀ κ, Gt.A (κ + 1) →+* Kt)
  (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
  (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ) (j : Fin X.J)

def GaloisSymmetryLevelConclusion : Prop :=
  ∀ κ n0 x0, IsGoodExponent (p := p) X Kt yt Fs ht ist b κ n0 x0 →
  ∀ n : ℕ, 1 ≤ n → ∀ E' : Submodule (Wkk X om (κ + 1)) (Fin n → Gt.A (κ + 1)),
    (∀ m ∈ E', ∀ c, m c ∈ ThetaFixedPoints X om Gt ist κ n0 x0) →
    (∀ l : List ℕ, (∀ i ∈ l, i < qq X ^ n0) → ∀ m ∈ E',
      (fun c => LevelThetaOperator X om Gt ist κ n0 x0 (x0 ist) (l.foldr (fun i a => LevelThetaOperator X om Gt ist κ n0 x0 i a) (m c))) ∈ E') →
  ∃ Is : Set (ScalingGaloisElements X Kt yt ht → Fin n → Wkk X om (κ + 1)),
    (∀ i ∈ Is, ∀ et ∈ NNt X om Gt ist κ n0 x0, groupRingAction X om Gt Kt yt ht act κ i et ∈ E') ∧
    ∀ m ∈ E', ∃ D : Polynomial (Wkk X om (κ + 1)), (∃ j, IsUnit (D.coeff j)) ∧
      (fun c => (D.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y * m c) ∈
        AddSubmonoid.closure {z | ∃ i ∈ Is, ∃ a, z = groupRingAction X om Gt Kt yt ht act κ i a}

theorem mem_thetaFixedPoints_digitWordValue_of_Tw_fixed (hGt : Gt.IsGeometricModel) (κ : ℕ) (w : List (LetterTuple X)) (n : ℕ)
    (E' : Submodule (Wkk X om (κ + 1)) (Fin n → Gt.toModel.A (κ + 1)))
    (hE1 : ∀ m ∈ E', ∀ c, Gt.toModel.ModelWordOperator (κ + 1) w (m c) = m c) :
    ∀ m ∈ E', ∀ c, m c ∈ ThetaFixedPoints X om Gt ist κ w.length (DigitWordValue (qq X) (w.map (LetterToNat X))) :=
  fun m hm c => (action_digitWordValue_eq_model_word_action X om Gt ist hGt κ w (m c)).trans (hE1 m hm c)

theorem Tht_digitWordValue_mem (hGt : Gt.IsGeometricModel) (hist : (∃ i, ist = Sum.inr i) ∨ ∃ j', j' ≠ j ∧ ist = Sum.inl (j', 0))
    (hc1 : ∀ g : ScalingSubgroup X Kt yt ht, AutomorphismScalingConstant X Kt yt ht g ist = 1) (κ : ℕ) (w : List (LetterTuple X))
    (hwS : ∀ d ∈ w, d ∈ Slj X j) (hch : ∀ g, wordCharacterProduct (ScalingTeichmullerCharacter X om Kt yt ht) g w = 1) (n : ℕ)
    (E' : Submodule (Wkk X om (κ + 1)) (Fin n → Gt.toModel.A (κ + 1)))
    (hE2 : ∀ vs : List (List (LetterTuple X)), (∀ v ∈ vs, (∀ d ∈ v, d ∈ Slj X j) ∧ v.map (prj X j) = w.map (prj X j) ∧
        ∀ g, wordCharacterProduct (ScalingTeichmullerCharacter X om Kt yt ht) g v = 1) →
      ∀ m ∈ E', (fun c => Gt.toModel.ModelWordOperator (κ + 1) w (Gt.toModel.ModelWordOperator (κ + 1) vs.flatten (m c))) ∈ E') :
    ∀ l : List ℕ, (∀ i ∈ l, i < qq X ^ w.length) → ∀ m ∈ E',
      (fun c => LevelThetaOperator X om Gt ist κ w.length (DigitWordValue (qq X) (w.map (LetterToNat X)))
        (DigitWordValue (qq X) (w.map (LetterToNat X)) ist)
        (l.foldr (fun i a => LevelThetaOperator X om Gt ist κ w.length (DigitWordValue (qq X) (w.map (LetterToNat X))) i a) (m c))) ∈ E' := by
  intro l hl m hm
  have hv : ∀ v ∈ (l.map (WordWithDigits X ist w)).reverse, (∀ d ∈ v, d ∈ Slj X j) ∧
      v.map (prj X j) = w.map (prj X j) ∧ ∀ g, wordCharacterProduct (ScalingTeichmullerCharacter X om Kt yt ht) g v = 1 := by
    intro v hv
    rw [List.mem_reverse, List.mem_map] at hv
    obtain ⟨i, -, rfl⟩ := hv
    exact ⟨mem_of_mem_wordWithDigits X ist j hist w hwS i, map_proj_wordWithDigits X ist j hist w i,
      fun g => (scalingCharacter_wordWithDigits X om Kt yt ht ist hc1 g w i).trans (hch g)⟩
  have h := hE2 _ hv m hm
  have key : (fun c => LevelThetaOperator X om Gt ist κ w.length (DigitWordValue (qq X) (w.map (LetterToNat X)))
        (DigitWordValue (qq X) (w.map (LetterToNat X)) ist)
        (l.foldr (fun i a => LevelThetaOperator X om Gt ist κ w.length (DigitWordValue (qq X) (w.map (LetterToNat X))) i a) (m c))) =
      (fun c => Gt.toModel.ModelWordOperator (κ + 1) w (Gt.toModel.ModelWordOperator (κ + 1) ((l.map (WordWithDigits X ist w)).reverse.flatten) (m c))) := by
    funext c
    have h1 := foldr_eq_twoAdicTraceWeights_wordWithDigits X om Gt ist hGt κ w l hl (m c)
    have h2 := action_digitWordValue_eq_model_word_action X om Gt ist hGt κ w
      (Gt.toModel.ModelWordOperator (κ + 1) ((l.map (WordWithDigits X ist w)).reverse.flatten) (m c))
    rw [h1]
    exact h2
  rw [key]
  exact h

end

end Hzk
end G
end PadicSections
