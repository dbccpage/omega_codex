import Gln.AlgebraicGeometry.Flattening.Chow.Immersion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.Chow

lemma extend {U : Scheme.{u}} (A : U.Opens) (hA : IsClosed (A : Set U)) {κ : Type u}
    (s : κ → Γ(A.toScheme, ⊤)) :
    ∃ y : κ → Γ(U, ⊤), ∀ a, A.ι.appTop (y a) = s a ∧ U.basicOpen (y a) ≤ A := by
  let A' : U.Opens := ⟨(A : Set U)ᶜ, hA.isOpen_compl⟩
  obtain ⟨hc⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl A.ι A'.ι (by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact IsCompl.of_eq (Opens.ext (Set.inter_compl_self _)) (Opens.ext (Set.union_compl_self _)))
  obtain ⟨g, h1, h2⟩ : ∃ g : U ⟶ 𝔸(κ; U), A.ι ≫ g = AffineSpace.homOfVector A.ι s ∧
      A'.ι ≫ g = AffineSpace.homOfVector A'.ι fun _ : κ => 0 :=
    ⟨_, (BinaryCofan.IsColimit.desc' hc _ _).2⟩
  refine ⟨fun a => Scheme.Hom.appTop g (AffineSpace.coord U a), fun a => ⟨?_, fun p hp => ?_⟩⟩
  · rw [← AffineSpace.homOfVector_appTop_coord A.ι s a, ← h1]
    rfl
  · by_contra hn
    have h3 : A'.ι.appTop (Scheme.Hom.appTop g (AffineSpace.coord U a)) = 0 := by
      rw [← AffineSpace.homOfVector_appTop_coord A'.ι (fun _ : κ => 0) a, ← h2]
      rfl
    have : (⟨p, hn⟩ : A'.toScheme) ∈
        A'.ι ⁻¹ᵁ U.basicOpen (Scheme.Hom.appTop g (AffineSpace.coord U a)) := hp
    rw [Scheme.preimage_basicOpen_top, h3, Scheme.basicOpen_zero] at this
    exact this

lemma embed {W V : Scheme.{u}} [IsAffine W] [IsAffine V] (φ : W ⟶ V) [LocallyOfFiniteType φ] :
    ∃ (σ : Type u) (_ : Finite σ) (x : Option (Option σ) → Γ(W, ⊤)), x none = 1 ∧
      x (some none) = 1 ∧ IsClosedImmersion (AffineSpace.homOfVector φ x) := by
  obtain ⟨n, x, hx⟩ := AffineBlowup₂.gens _ (HasRingHomProperty.appTop @LocallyOfFiniteType φ inferInstance)
  let x' : Option (Option (ULift.{u} (Fin n))) → Γ(W, ⊤) := fun a =>
    a.elim 1 fun b => b.elim 1 fun j => x j.down
  refine ⟨_, inferInstance, x', rfl, rfl, IsClosedImmersion.of_surjective_of_isAffine _ ?_⟩
  refine hx (AffineSpace.homOfVector φ x').appTop.hom.range (fun a => ?_) fun i =>
    ⟨_, AffineSpace.homOfVector_appTop_coord φ x' (some (some ⟨i⟩))⟩
  refine ⟨(𝔸(Option (Option (ULift.{u} (Fin n))); V) ↘ V).appTop a, ?_⟩
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.homOfVector_over]

theorem main {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f]
    [CompactSpace X] : ∃ (ι : Type u) (_ : Finite ι) (W : ι → X.Opens),
      (∀ i, IsCompact (W i : Set X)) ∧ ∀ (U : Scheme.{u}) (u : U ⟶ X) [QuasiCompact u],
        (∀ i, IsClosed ((u ⁻¹ᵁ W i : U.Opens) : Set U)) → ∃ (n : ℕ) (γ : U ⟶ projSpace n X),
          γ ≫ projSpace.over n X = u ∧
          IsHQuasiProjective ((γ.imageι ≫ projSpace.over n X) ≫ f) := by
  have h0 : ∀ p : X, ∃ (W : X.Opens) (V : S.Opens), IsAffineOpen W ∧ IsAffineOpen V ∧ p ∈ W ∧
      W ≤ f ⁻¹ᵁ V := by
    intro p
    obtain ⟨_, ⟨V, hV, rfl⟩, h1, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f p)) isOpen_univ
    obtain ⟨_, ⟨W, hW, rfl⟩, h2, h3⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show p ∈ ((f ⁻¹ᵁ V : X.Opens) : Set X) from h1) (f ⁻¹ᵁ V).2
    exact ⟨W, V, hW, hV, h2, h3⟩
  choose W V hW hV hp hle using h0
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => (W p : Set X))
    (fun p => (W p).2) fun p _ => Set.mem_iUnion.2 ⟨p, hp p⟩
  refine ⟨t, inferInstance, fun i => W i, fun i => (hW i).isCompact, fun U u _ hu => ?_⟩
  choose σ hσ x hx1 hx2 hc using fun i : t =>
    @embed _ _ (hW i) (hV i) (f.resLE (V i) (W i) (hle i)) inferInstance
  choose y hy using fun i : t => extend (u ⁻¹ᵁ W i) (hu i)
    fun a : Option (σ i) => (u ∣_ W i).appTop (x i (some a))
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty ((∀ i, Option (Option (σ i))) ≃ Fin (n + 1)) := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (∀ i, Option (Option (σ i)))
    cases n with
    | zero => exact (e fun _ => none).elim0
    | succ n => exact ⟨n, ⟨e⟩⟩
  obtain ⟨C⟩ := nonempty_coord_projectiveSpaceInt n e
  let y' : ∀ i, Option (Option (σ i)) → Γ(U, ⊤) := fun i a => a.elim 1 (y i)
  obtain ⟨g, hg⟩ := C.ex (fun a => ∏ i, y' i (a i)) (fun _ => none) Finset.prod_const_one
  have hP : IsProper (pullback.fst (terminal.from X) (terminal.from (projectiveSpaceInt.{u} n))) :=
    proper_over n X
  obtain ⟨γ, h1, h2⟩ : ∃ γ : U ⟶ pullback (terminal.from X) (terminal.from (projectiveSpaceInt.{u} n)),
      γ ≫ pullback.fst _ _ = u ∧ γ ≫ pullback.snd _ _ = g := ⟨_, pair_fst u g, pair_snd u g⟩
  have : QuasiCompact (γ ≫ pullback.fst _ _) := by rwa [h1]
  have : QuasiCompact γ := .of_comp γ (pullback.fst _ _)
  have := AffineBlowup₂.dom γ
  have : IsImmersion (pair (γ.imageι ≫ pullback.fst _ _) (γ.imageι ≫ pullback.snd _ _)) := by
    have e : pair (γ.imageι ≫ pullback.fst _ _) (γ.imageι ≫ pullback.snd _ _) = γ.imageι := by
      apply pullback.hom_ext <;> simp
    rw [e]
    infer_instance
  have h3 : γ.toImage ≫ γ.imageι ≫ pullback.fst _ _ = u := by
    rw [← Category.assoc, γ.toImage_imageι, h1]
  suffices H : IsImmersion (pair ((γ.imageι ≫ pullback.fst _ _) ≫ f)
      (γ.imageι ≫ pullback.snd _ _)) from ⟨n, γ, h1, n, _, H, pair_fst _ _⟩
  refine core f C (fun i => W i) (fun i => V i) (fun p => ?_) _
    (fun i => Scheme.Hom.resLE_comp_ι _ _) x hc (fun _ => none) (fun _ => some none) hx2
    γ.toImage (γ.imageι ≫ pullback.fst _ _) _ y' (fun _ => rfl) ?_ ?_ ?_
  · obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ p))
    exact ⟨⟨i, hi⟩, h⟩
  · intro i Y k w hw a
    rw [h3] at hw
    cases a with
    | none => rw [hx1, map_one]; exact map_one _
    | some a =>
      have P := isPullback_morphismRestrict u (W i)
      obtain ⟨l, rfl, rfl⟩ : ∃ l, l ≫ u ∣_ W i = w ∧ l ≫ (u ⁻¹ᵁ W i).ι = k :=
        ⟨_, P.lift_fst w k hw, P.lift_snd w k hw⟩
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact congrArg _ (hy i a).1
  · intro i
    rw [h3]
    exact (hy i none).2
  · rwa [← Category.assoc, γ.toImage_imageι, h2]

end FlatteningTheory.Chow
