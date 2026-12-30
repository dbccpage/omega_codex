import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private def IsSurjectiveOnPaths (f : C(X, Y)) : Prop := ∀ a b, SurjOn (umap f) (DiscretePathClasses a b) (DiscretePathClasses (f a) (f b))

private theorem discretePathMap_discretePathClass (f : C(X, Y)) {x y : X} (p : Path x y) :
    umap f (discretePathClass p) = discretePathClass (p.map f.continuous) := by
  rw [umap, PathGroupoidUniversalGroup.lift_apply_ucls]

private theorem discretePathMap_comp_discretePathClass (g : C(Y, Z)) (f : C(X, Y)) {x y : X} (p : Path x y) :
    umap (g.comp f) (discretePathClass p) = umap g (umap f (discretePathClass p)) := by
  rw [discretePathMap_discretePathClass, discretePathMap_discretePathClass, discretePathMap_discretePathClass]; rfl

private theorem isSurjectiveOnPaths_comp {g : C(Y, Z)} {f : C(X, Y)} (hg : IsSurjectiveOnPaths g) (hf : IsSurjectiveOnPaths f) :
    IsSurjectiveOnPaths (g.comp f) := by
  intro a b w hw
  obtain ⟨v, hv, rfl⟩ := hg (f a) (f b) hw
  obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hf a b hv
  exact ⟨_, ⟨p, rfl⟩, discretePathMap_comp_discretePathClass g f p⟩

private theorem isSurjectiveOnPaths_of_comp {g : C(Y, Z)} (f : C(X, Y)) (hf : Function.Surjective f)
    (h : IsSurjectiveOnPaths (g.comp f)) : IsSurjectiveOnPaths g := by
  intro a b w hw
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨b, rfl⟩ := hf b
  obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := h a b hw
  exact ⟨_, ⟨p.map f.continuous, rfl⟩, by rw [discretePathMap_comp_discretePathClass, discretePathMap_discretePathClass f]⟩

private theorem isSurjectiveOnPaths_id : IsSurjectiveOnPaths (ContinuousMap.id X) := by
  rintro a b _ ⟨p, rfl⟩
  exact ⟨_, ⟨p, rfl⟩, discretePathMap_discretePathClass (ContinuousMap.id X) (x := a) (y := b) p⟩
end

private theorem isSurjectiveOnPaths_forgetConfiguration_equiv {I J : Type} (e : J ≃ I) : IsSurjectiveOnPaths (forgetConfiguration e.toEmbedding) := by
  refine isSurjectiveOnPaths_of_comp (forgetConfiguration e.symm.toEmbedding) (fun a => ⟨forgetConfiguration e.toEmbedding a, ?_⟩) ?_
  · exact Subtype.ext (funext fun i => congrArg a.1 (e.apply_symm_apply i))
  · have : (forgetConfiguration e.toEmbedding).comp (forgetConfiguration e.symm.toEmbedding) = ContinuousMap.id _ :=
      ContinuousMap.ext fun a => Subtype.ext (funext fun i => congrArg a.1 (e.symm_apply_apply i))
    rw [this]; exact isSurjectiveOnPaths_id

private theorem forgetConfiguration_On_of_card_eq (hFibD : FibD) (coveringThirdLemma : TcH) (J : Type) (n : ℕ) :
    ∀ (I : Type) [Finite I] (j : J ↪ I), Nat.card I = n → IsSurjectiveOnPaths (forgetConfiguration j) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I _ j hn
  by_cases hj : Function.Surjective j
  · exact isSurjectiveOnPaths_forgetConfiguration_equiv (Equiv.ofBijective j ⟨j.injective, hj⟩)
  · obtain ⟨i, hi⟩ := not_forall.1 hj
    let e := Equiv.optionSubtypeNe i
    let j' : J ↪ {k // k ≠ i} :=
      ⟨fun k => ⟨j k, fun h => hi ⟨k, h⟩⟩, fun _ _ h => j.injective (congrArg Subtype.val h)⟩
    have hc : Nat.card {k // k ≠ i} < n := by
      rw [← hn, ← Nat.card_congr e, Finite.card_option]; omega
    have h1 : IsSurjectiveOnPaths (forgetConfiguration (sm {k // k ≠ i})) :=
      isSurjectiveOnPaths_of_comp _ (coveringThirdLemma _).surjective (hFibD _ _ (ContinuousMap.id _)).1
    have h2 := isSurjectiveOnPaths_comp (ih _ hc _ j' rfl) (isSurjectiveOnPaths_comp h1 (isSurjectiveOnPaths_forgetConfiguration_equiv e))
    have h3 : (forgetConfiguration j').comp ((forgetConfiguration (sm {k // k ≠ i})).comp (forgetConfiguration e.toEmbedding)) = forgetConfiguration j :=
      ContinuousMap.ext fun a => Subtype.ext (funext fun k =>
        congrArg a.1 (Equiv.optionSubtypeNe_some i (j' k)))
    rwa [h3] at h2

theorem forget_onto_of (hFibD : FibD) (coveringThirdLemma : TcH) (hMkK : MkK) :
    FgOn := by
  intro I J _ j
  have := Finite.of_injective j j.injective
  have h := forgetConfiguration_On_of_card_eq hFibD coveringThirdLemma J _ I j rfl
  have hm : IsSurjectiveOnPaths (mk (I := J)) := fun a b => (hMkK J a b (.refl a) (.refl b)).1
  have h2 := isSurjectiveOnPaths_comp hm h
  exact ⟨h, isSurjectiveOnPaths_of_comp (g := fg j) mk Quotient.mk_surjective h2⟩

end PadicSections.GrothendieckTeichmullerTheory.T
