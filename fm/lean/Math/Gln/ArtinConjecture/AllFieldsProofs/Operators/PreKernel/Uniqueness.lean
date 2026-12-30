import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelBoxes.LimitUniqueness
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.BoxDecomposition
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ThetaMeasures
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)}
  [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A] {𝔰 : Stage Q K F} (τ : 𝔰.Twist Λ A)

theorem isPre_sub_exact (N : ℕ) [NeZero N] {c c' : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A} (h : τ.IsPre c) (h' : τ.IsPre c') :
    (site p 𝔰.j k N τ.χ ∅).IsExact (c - c') := by
  have key : ∀ c₀ : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A, τ.IsPre c₀ → ∀ s U, Kron.IsTest (dom p 𝔰.j K N) U →
      ∃ (ι : Type) (_ : Fintype ι) (Yb : ι → Set (Mat K N N)) (Ub : ι → ∀ v, Set (GL (Fin N) (𝒦 v))),
        (∀ i, Kron.IsTest (dom p 𝔰.j K N) (Yb i) ∧ ∀ v, Kron.IsTest .univ (Ub i v)) ∧
        ∀ c₁ : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A, τ.IsPre c₁ → c₁ s U = ∑ i, c₁ s (𝔰.box (Yb i) (Ub i)) := by
    intro c₀ _ s U hU
    obtain ⟨ι, hι, Yb, Ub, hd, hU', hi⟩ := ArtinAllFieldsProofs.BoxDecompositionLift.cut_plain 𝔰 hU (fun _ : Unit => Set.univ)
      (fun _ => isOpen_univ) (fun y _ => Set.mem_iUnion.2 ⟨(), trivial⟩)
    refine ⟨ι, hι, Yb, Ub, fun i => ⟨(hi i).1, (hi i).2.2.1⟩, fun c₁ hc₁ => ?_⟩
    have e := ArtinAllFieldsProofs.TestSetAtoms.isDist_biUnion (hc₁.dist s trivial) Finset.univ (fun i => 𝔰.box (Yb i) (Ub i))
      (fun i _ => (hi i).2.1) (fun i _ j _ ne => hd ne)
    simpa only [Finset.mem_univ, Set.iUnion_true, hU'] using e
  refine ⟨0, ⟨rfl, fun _ _ _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩, fun s U _ hU => ?_⟩
  obtain ⟨ι, _, Yb, Ub, hi, hsum⟩ := key c h s U hU
  have e : c s U = c' s U := by
    rw [hsum c h, hsum c' h']
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ArtinAllFieldsProofs.TestSetAtoms.formalSum_unique (h.box s (Yb i) (Ub i) (hi i).1 (hi i).2) (h'.box s (Yb i) (Ub i) (hi i).1 (hi i).2)
  simp [e]

end ThetaMeasures
