import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.BasisIndependence
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ArtinGaloisProofs.SemilinearTraceIntegrality
open ArtinGalois.FA

section Split
variable {S : Type} [CommRing S]
variable {N' N N'' : Type} [AddCommGroup N'] [Module S N'] [AddCommGroup N] [Module S N]
  [AddCommGroup N''] [Module S N'']

def splitEquiv (f : N' →ₗ[S] N) (g : N →ₗ[S] N'') (s : N'' →ₗ[S] N) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hs : ∀ z, g (s z) = z) : (N' × N'') ≃ₗ[S] N :=
  LinearEquiv.ofBijective (f.coprod s) (by
    constructor
    · refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨y, z⟩ h
      simp only [LinearMap.coprod_apply] at h
      have hz : z = 0 := by
        have := congrArg g h
        rwa [map_add, hs, hfg.apply_apply_eq_zero, zero_add, map_zero] at this
      subst hz
      rw [map_zero, add_zero] at h
      have hy : y = 0 := hf (h.trans (map_zero f).symm)
      rw [hy]; rfl
    · intro x
      obtain ⟨y, hy⟩ := (hfg (x - s (g x))).1 (by rw [map_sub, hs, sub_self])
      exact ⟨(y, g x), by simp [hy]⟩)

variable (f : N' →ₗ[S] N) (g : N →ₗ[S] N'') (s : N'' →ₗ[S] N) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hs : ∀ z, g (s z) = z)

lemma splitEquiv_apply (p : N' × N'') : splitEquiv f g s hf hfg hs p = f p.1 + s p.2 := rfl

lemma splitEquiv_symm_f (y : N') : (splitEquiv f g s hf hfg hs).symm (f y) = (y, 0) := by
  rw [LinearEquiv.symm_apply_eq, splitEquiv_apply]; simp

lemma splitEquiv_symm_snd (x : N) : ((splitEquiv f g s hf hfg hs).symm x).2 = g x := by
  have h := (splitEquiv f g s hf hfg hs).apply_symm_apply x
  rw [splitEquiv_apply] at h
  conv_rhs => rw [← h]
  rw [map_add, hs, hfg.apply_apply_eq_zero, zero_add]

def splitB {n m : ℕ} (b' : Module.Basis (Fin n) S N') (b'' : Module.Basis (Fin m) S N'') :
    Module.Basis (Fin n ⊕ Fin m) S N :=
  (b'.prod b'').map (splitEquiv f g s hf hfg hs)

lemma splitB_inl {n m : ℕ} (b' : Module.Basis (Fin n) S N') (b'' : Module.Basis (Fin m) S N'')
    (i : Fin n) : splitB f g s hf hfg hs b' b'' (Sum.inl i) = f (b' i) := by
  simp [splitB, Module.Basis.prod_apply, splitEquiv_apply]

lemma splitB_inr {n m : ℕ} (b' : Module.Basis (Fin n) S N') (b'' : Module.Basis (Fin m) S N'')
    (i : Fin m) : splitB f g s hf hfg hs b' b'' (Sum.inr i) = s (b'' i) := by
  simp [splitB, Module.Basis.prod_apply, splitEquiv_apply]

lemma splitB_repr_f_inl {n m : ℕ} (b' : Module.Basis (Fin n) S N') (b'' : Module.Basis (Fin m) S N'')
    (y : N') (i : Fin n) : (splitB f g s hf hfg hs b' b'').repr (f y) (Sum.inl i) = b'.repr y i := by
  simp [splitB, Module.Basis.map_repr, splitEquiv_symm_f, Module.Basis.prod_repr_inl]

lemma splitB_repr_f_inr {n m : ℕ} (b' : Module.Basis (Fin n) S N') (b'' : Module.Basis (Fin m) S N'')
    (y : N') (i : Fin m) : (splitB f g s hf hfg hs b' b'').repr (f y) (Sum.inr i) = 0 := by
  simp [splitB, Module.Basis.map_repr, splitEquiv_symm_f, Module.Basis.prod_repr_inr]

lemma splitB_repr_inr {n m : ℕ} (b' : Module.Basis (Fin n) S N') (b'' : Module.Basis (Fin m) S N'')
    (x : N) (i : Fin m) : (splitB f g s hf hfg hs b' b'').repr x (Sum.inr i) = b''.repr (g x) i := by
  simp only [splitB, Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.prod_repr_inr]
  rw [splitEquiv_symm_snd]

lemma mx_eq_fromBlocks_of_split {T : Type} [Zero T] (Φ : S → T) (hΦ : Φ 0 = 0) {n m : ℕ}
    (b' : Module.Basis (Fin n) S N') (b'' : Module.Basis (Fin m) S N'')
    (F' : N' → N') (F : N → N) (F'' : N'' → N'') (hF : ∀ y, f (F' y) = F (f y))
    (hG : ∀ x, g (F x) = F'' (g x)) :
    (mx ((splitB f g s hf hfg hs b' b'').reindex finSumFinEquiv) F).map Φ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks ((mx b' F').map Φ)
        (Matrix.of fun i i' => Φ ((splitB f g s hf hfg hs b' b'').repr (F (s (b'' i'))) (Sum.inl i)))
        0 ((mx b'' F'').map Φ)) := by
  ext i i'
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective i'
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, mx, Matrix.map_apply, Matrix.of_apply,
    Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]
  rcases p with p | p <;> rcases q with q | q
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.map_apply, mx, Matrix.of_apply, splitB_inl, ← hF,
      splitB_repr_f_inl]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, splitB_inr]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, splitB_inl, ← hF, splitB_repr_f_inr, hΦ]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.map_apply, mx, Matrix.of_apply, splitB_inr,
      splitB_repr_inr, hG, hs]

omit [CommRing S] in
lemma mapId {ι : Type} (M : Matrix ι ι S) : M.map (fun x => x) = M := by ext; rfl

lemma Tv_splitB_eq_add {R : Type} [CommRing R] (htr : TwistedTraceBasisIndependent) {σ : S →+* S} {j : ℕ} (π : S →+* R)
    (d : Fin j → S →+ R) (hd : ∀ l, IsDer π (d l))
    (O' : SO σ j N') (O : SO σ j N) (O'' : SO σ j N'')
    (hfa : ∀ k y, f (O'.a k y) = O.a k (f y)) (hfu : ∀ y, f (O'.u y) = O.u (f y))
    (hga : ∀ k x, g (O.a k x) = O''.a k (g x)) (hgu : ∀ x, g (O.u x) = O''.u (g x))
    {n m : ℕ} (b' : Module.Basis (Fin n) S N') (b'' : Module.Basis (Fin m) S N'') :
    TwistedTraceInBasis π d O ((splitB f g s hf hfg hs b' b'').reindex finSumFinEquiv) =
      TwistedTraceInBasis π d O' b' + TwistedTraceInBasis π d O'' b'' := by
  unfold TwistedTraceInBasis
  rw [mx_eq_fromBlocks_of_split f g s hf hfg hs π (map_zero π) b' b'' O'.u O.u O''.u hfu hgu]
  have ha : (fun k => mx ((splitB f g s hf hfg hs b' b'').reindex finSumFinEquiv) (O.a k)) =
      fun k => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (mx b' (O'.a k))
        (Matrix.of fun i i' => (fun x => x) ((splitB f g s hf hfg hs b' b'').repr (O.a k (s (b'' i'))) (Sum.inl i)))
        0 (mx b'' (O''.a k))) := by
    funext k
    have := mx_eq_fromBlocks_of_split f g s hf hfg hs (fun x => x) rfl b' b'' (O'.a k) (O.a k) (O''.a k) (hfa k) (hga k)
    rwa [mapId, mapId, mapId] at this
  rw [ha]
  exact (htr S R π j d hd).2 n m _ _ _ _ _ _

lemma exists_sec (hg : Function.Surjective g) [Module.Projective S N''] :
    ∃ s : N'' →ₗ[S] N, ∀ z, g (s z) = z := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  exact ⟨s, fun z => LinearMap.congr_fun hs z⟩

include f g s hf hfg hs in
lemma free_split [IsLocalRing S] [Module.Free S N] [Module.Finite S N] :
    Module.Free S N' ∧ Module.Finite S N' := by
  let r : N →ₗ[S] N' := (LinearMap.fst S N' N'').comp (splitEquiv f g s hf hfg hs).symm.toLinearMap
  have hr : r.comp f = LinearMap.id := by
    ext y; simp [r, splitEquiv_symm_f]
  have : Module.Projective S N' := Module.Projective.of_split f r hr
  have : Module.Finite S N' := Module.Finite.of_surjective r (fun y => ⟨f y, LinearMap.congr_fun hr y⟩)
  exact ⟨Module.free_of_flat_of_isLocalRing, this⟩

end Split
end ArtinGaloisProofs.SemilinearTraceIntegrality
