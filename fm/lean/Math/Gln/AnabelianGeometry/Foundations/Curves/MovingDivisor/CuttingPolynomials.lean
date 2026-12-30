import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.RelationData

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]

def PlacesBelowPoint {N : ℕ} (Y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (P : HPlace k K₁) : Set (HPlace k F) :=
  {V | V.1 = VBs Y P ∨ ∃ j, V.1 = VBs (z j) P}

def SupportsOffSet (S : Set (HPlace k F)) (Z : HDiv k F × HDiv k F × HDiv k F) : Prop :=
  ∀ V, (Z.1 V ≠ 0 ∨ Z.2.1 V ≠ 0 ∨ Z.2.2 V ≠ 0) → V ∉ S

open Classical in
def ReductionAtPlace {σ : Type} (P : HPlace k K₁) (h : MvPolynomial σ K₁) : MvPolynomial σ k :=
  if H : ∃ hb, E2RedAt P h hb then H.choose else 0

open Classical in
def NetMemberAt (y g : F) (F₀ : HDiv k F) (s : Fin 3 → k) : HDiv k F :=
  if h : ∃ D, IsNetMember y g F₀ s D then h.choose else 0

def ReducedPairIndices {k' F' : Type} [Field k'] [Field F'] [Algebra k' F'] (n : ℕ) (mp : WGa k F n →+ Pic k' F')
    (y₀ : HPlace k F) (c₀ : HDiv k' F') : Set (HDiv k F × HDiv k F × HDiv k F) :=
  {Z | IsReducedPair Z.1 Z.2.1 ∧ Z.2.1 ≠ 0 ∧
    ∃ h : (Finsupp.single y₀ 1 + Z.1 - Z.2.1, Z.2.2) ∈ WGa k F n, mp ⟨_, h⟩ = QuotientAddGroup.mk c₀}

def IndexConditionAt {N ι : Type} [Fintype N] (p l n : ℕ) (Y : F →ₐ[k] K₁) (z : N → F →ₐ[k] K₁)
    (W₁ : HDiv k F) (Dr : ι → HDiv k F) (T : ι) (y g : F) (F₀ : HDiv k F) (P : HPlace k K₁)
    (Z : HDiv k F × HDiv k F × HDiv k F) (s s' : Fin 3 → k) : Prop :=
  (∃ V, (Z.1 + Z.2.1) V ≠ 0 ∧ ((NetMemberAt y g F₀ s + VPt Y P) V ≠ 0 ∨ NetMemberAt y g F₀ s' V ≠ 0)) ∨
    ¬ NoExactFormTriple p l n (NetMemberAt y g F₀ s + VPt Y P + Z.1) (NetMemberAt y g F₀ s' + Z.2.1)
      (Z.2.2 + Dr T + (∑ j, VPt (z j) P - W₁))

def IndexBihomPolynomials : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetStandingData p l n be mp y Z B₀ g W N φ →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ → ∀ (N₁ m : ℕ) (y₀ : HPlace k F)
    (Y : F →ₐ[k] K₁) (z : Fin N₁ → F →ₐ[k] K₁) (W₁ : HDiv k F) (ph : Fin m → F) (cr : Fin m → K₁)
    (bad : Finset (HPlace k K₁)), IsOneMovingPointFamily n y₀ Y z W₁ ph cr bad → PullbackRelationPrincipal n Y z →
  ∀ (K₁' : Type) [Field K₁'] [Algebra k' K₁'], IsFunField k' K₁' → ∀ (N₁' m' : ℕ)
    (Y' : F' →ₐ[k'] K₁') (z' : Fin N₁' → F' →ₐ[k'] K₁') (W₁' : HDiv k' F') (ph' : Fin m' → F')
    (cr' : Fin m' → K₁') (bad' : Finset (HPlace k' K₁')), IsOneMovingPointFamily n (be y₀) Y' z' W₁' ph' cr' bad' →
  ∀ c₀' : HDiv k' F', c₀'.deg = 0 → ∀ X₀ : WGa k F n, mp X₀ = QuotientAddGroup.mk c₀' →
  ∀ (ι : Type) [Finite ι] (Dr : ι → HDiv k F), IsPicTorsionRepresentatives n Dr →
    ∀ T, ∃ Bad₀ : Set (HPlace k K₁), Bad₀.Finite ∧ ∀ Z ∈ ReducedPairIndices n mp y₀ c₀',
      ∃ HZ : Finset (MvPolynomial (Fin 3 ⊕ Fin 3) K₁), (∀ h ∈ HZ, IsBihomogeneousForm h) ∧
        ∀ P ∉ Bad₀, SupportsOffSet (PlacesBelowPoint Y z P) Z →
          (∀ h ∈ HZ, E2RedAt P h (ReductionAtPlace P h)) ∧
          ∀ s s', N.Red s → N.Red s' →
            (IndexConditionAt p l n Y z W₁ Dr T y g (B₀ + W) P Z s s' ↔ ∀ h ∈ HZ, MvPolynomial.eval (Sum.elim s s') (ReductionAtPlace P h) = 0)

def IndexConditionAlmostAll : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetStandingData p l n be mp y Z B₀ g W N φ →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ → ∀ (N₁ m : ℕ) (y₀ : HPlace k F)
    (Y : F →ₐ[k] K₁) (z : Fin N₁ → F →ₐ[k] K₁) (W₁ : HDiv k F) (ph : Fin m → F) (cr : Fin m → K₁)
    (bad : Finset (HPlace k K₁)), IsOneMovingPointFamily n y₀ Y z W₁ ph cr bad → PullbackRelationPrincipal n Y z →
  ∀ (K₁' : Type) [Field K₁'] [Algebra k' K₁'], IsFunField k' K₁' → ∀ (N₁' m' : ℕ)
    (Y' : F' →ₐ[k'] K₁') (z' : Fin N₁' → F' →ₐ[k'] K₁') (W₁' : HDiv k' F') (ph' : Fin m' → F')
    (cr' : Fin m' → K₁') (bad' : Finset (HPlace k' K₁')), IsOneMovingPointFamily n (be y₀) Y' z' W₁' ph' cr' bad' →
  ∀ c₀' : HDiv k' F', c₀'.deg = 0 → ∀ X₀ : WGa k F n, mp X₀ = QuotientAddGroup.mk c₀' →
  ∀ (ι : Type) [Finite ι] (Dr : ι → HDiv k F), IsPicTorsionRepresentatives n Dr →
    ∀ T, {P | ¬ ∀ s s', N.Red s → N.Red s' → MvPolynomial.eval s (EvaluationFormAtPlace Y y g P) ≠ 0 →
      (ClassHasNoGoodReducedPair p l n (MovingDivisorTorsionImage n mp X₀ Y z W₁ y₀ Dr P T + E3t n mp y g s - E3t n mp y g s') ↔
        ∀ Z ∈ ReducedPairIndices n mp y₀ c₀', SupportsOffSet (PlacesBelowPoint Y z P) Z → IndexConditionAt p l n Y z W₁ Dr T y g (B₀ + W) P Z s s')}.Finite

def IndexMeetsFinitelyMany : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetStandingData p l n be mp y Z B₀ g W N φ →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ → ∀ (N₁ m : ℕ) (y₀ : HPlace k F)
    (Y : F →ₐ[k] K₁) (z : Fin N₁ → F →ₐ[k] K₁) (W₁ : HDiv k F) (ph : Fin m → F) (cr : Fin m → K₁)
    (bad : Finset (HPlace k K₁)), IsOneMovingPointFamily n y₀ Y z W₁ ph cr bad → PullbackRelationPrincipal n Y z →
    ∀ Z : HDiv k F × HDiv k F × HDiv k F, {P | ¬ SupportsOffSet (PlacesBelowPoint Y z P) Z}.Finite

theorem bihomPolynomialsCutOut_of (h1 : IndexBihomPolynomials) (h2 : IndexConditionAlmostAll) (hf : IndexMeetsFinitelyMany) : BihomPolynomialsCutOut := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI K₁ _ _ hK N₁ m y₀ Y z W₁ ph cr bad hV hRl
    K₁' _ _ hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι _ Dr hDr T
  obtain ⟨Bad₀, hB0, hC⟩ := h1 p l n k F k' F' be mp y Z B₀ g W N φ hI K₁ hK N₁ m y₀ Y z W₁ ph cr bad
    hV hRl K₁' hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι Dr hDr T
  have hC2 := h2 p l n k F k' F' be mp y Z B₀ g W N φ hI K₁ hK N₁ m y₀ Y z W₁ ph cr bad
    hV hRl K₁' hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι Dr hDr T
  have hF := hf p l n k F k' F' be mp y Z B₀ g W N φ hI K₁ hK N₁ m y₀ Y z W₁ ph cr bad hV hRl
  choose HZ hHb hHZ using hC
  refine ⟨{h | ∃ Zi, ∃ hZ : Zi ∈ ReducedPairIndices n mp y₀ c₀', h ∈ HZ Zi hZ},
    fun P => {h | P ∉ Bad₀ ∧ ∃ Zi, ∃ hZ : Zi ∈ ReducedPairIndices n mp y₀ c₀', SupportsOffSet (PlacesBelowPoint Y z P) Zi ∧ h ∈ HZ Zi hZ},
    fun P h => ReductionAtPlace P h, ?_, ?_, ?_, ?_, ?_⟩
  · rintro h ⟨Zi, hZ, hh⟩
    exact hHb Zi hZ h hh
  · rintro P h ⟨-, Zi, hZ, -, hh⟩
    exact ⟨Zi, hZ, hh⟩
  · rintro P h ⟨hP, Zi, hZ, hoff, hh⟩
    exact (hHZ Zi hZ P hP hoff).1 h hh
  · rintro h ⟨Zi, hZ, hh⟩
    refine (hB0.union (hF Zi)).subset ?_
    intro P hP
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hP ⟨hc.1, Zi, hZ, hc.2, hh⟩
  · refine (hC2.union hB0).subset ?_
    intro P hP
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    obtain ⟨hc2, hPB⟩ := hc
    apply hP
    intro s s' hs hs' he
    rw [hc2 s s' hs hs' he]
    constructor
    · rintro hall h ⟨-, Zi, hZ, hoff, hh⟩
      exact ((hHZ Zi hZ P hPB hoff).2 s s' hs hs').mp (hall Zi hZ hoff) h hh
    · intro hall Zi hZ hoff
      exact ((hHZ Zi hZ P hPB hoff).2 s s' hs hs').mpr
        (fun h hh => hall h ⟨hPB, Zi, hZ, hoff, hh⟩)

end G
end PadicSections

end
