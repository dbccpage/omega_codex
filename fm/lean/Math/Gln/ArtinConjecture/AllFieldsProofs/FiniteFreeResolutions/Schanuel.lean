import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.Defs
set_option autoImplicit false

namespace ArtinAllFieldsProofs.HomStack

open LinearMap

section general
variable {R : Type} [CommRing R]

theorem exists_equiv_prod_of_surjective {X Q : Type} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    [Module.Projective R Q] (π : X →ₗ[R] Q) (hπ : Function.Surjective π) :
    Nonempty (X ≃ₗ[R] (LinearMap.ker π) × Q) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hs' : ∀ q, π (s q) = q := fun q => LinearMap.congr_fun hs q
  refine ⟨
    { toFun := fun x => (⟨x - s (π x), by simp [hs']⟩, π x)
      invFun := fun y => (y.1 : X) + s y.2
      map_add' := fun x y => by ext <;> simp; abel
      map_smul' := fun c x => by ext <;> simp [smul_sub]
      left_inv := fun x => by simp
      right_inv := fun y => by
        obtain ⟨⟨k, hk⟩, q⟩ := y
        rw [LinearMap.mem_ker] at hk
        ext <;> simp [hk, hs'] }⟩

def kerCompEquiv {P P' M : Type} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
    [AddCommGroup M] [Module R M] (e : P' ≃ₗ[R] P) (f : P →ₗ[R] M) :
    LinearMap.ker (f ∘ₗ e.toLinearMap) ≃ₗ[R] LinearMap.ker f :=
  e.ofSubmodules _ _ (by
    rw [LinearMap.ker_comp]
    exact Submodule.map_comap_eq_of_surjective e.surjective _)

def kerProdMapEquiv {P P' M M' : Type} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (f : P →ₗ[R] M) (g : P' →ₗ[R] M') :
    LinearMap.ker (f.prodMap g) ≃ₗ[R] (LinearMap.ker f × LinearMap.ker g) where
  toFun x := (⟨x.1.1, by
      have := x.2; rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero] at this
      exact this.1⟩, ⟨x.1.2, by
      have := x.2; rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero] at this
      exact this.2⟩)
  invFun y := ⟨((y.1 : P), (y.2 : P')), by
      rw [LinearMap.mem_ker, LinearMap.prodMap_apply, LinearMap.mem_ker.1 y.1.2, LinearMap.mem_ker.1 y.2.2]
      rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem schanuel {P Q M : Type} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup M] [Module R M] [Module.Projective R P] [Module.Projective R Q]
    (f : P →ₗ[R] M) (g : Q →ₗ[R] M) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Nonempty ((LinearMap.ker f × Q) ≃ₗ[R] (LinearMap.ker g × P)) := by
  let X : Submodule R (P × Q) := LinearMap.ker (f.coprod (-g))
  have memX : ∀ y : P × Q, y ∈ X ↔ f y.1 = g y.2 := fun y => by
    simp only [X, LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero]
  let πQ : X →ₗ[R] Q := LinearMap.snd R P Q ∘ₗ X.subtype
  let πP : X →ₗ[R] P := LinearMap.fst R P Q ∘ₗ X.subtype
  have hQ : Function.Surjective πQ := fun q => by
    obtain ⟨p, hp⟩ := hf (g q)
    exact ⟨⟨(p, q), (memX _).2 hp⟩, rfl⟩
  have hP : Function.Surjective πP := fun p => by
    obtain ⟨q, hq⟩ := hg (f p)
    exact ⟨⟨(p, q), (memX _).2 hq.symm⟩, rfl⟩
  obtain ⟨e1⟩ := exists_equiv_prod_of_surjective πQ hQ
  obtain ⟨e2⟩ := exists_equiv_prod_of_surjective πP hP
  let k1 : LinearMap.ker πQ ≃ₗ[R] LinearMap.ker f :=
    { toFun := fun x => ⟨x.1.1.1, by
        have h1 := (memX _).1 x.1.2
        have h2 : x.1.1.2 = 0 := LinearMap.mem_ker.1 x.2
        rw [LinearMap.mem_ker, h1, h2, map_zero]⟩
      invFun := fun k => ⟨⟨((k : P), 0), (memX _).2 (by rw [LinearMap.mem_ker.1 k.2, map_zero])⟩, by
        rw [LinearMap.mem_ker]; rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        obtain ⟨⟨⟨p, q⟩, hx⟩, hk⟩ := x
        have h2 : q = 0 := LinearMap.mem_ker.1 hk
        subst h2; rfl
      right_inv := fun _ => rfl }
  let k2 : LinearMap.ker πP ≃ₗ[R] LinearMap.ker g :=
    { toFun := fun x => ⟨x.1.1.2, by
        have h1 := (memX _).1 x.1.2
        have h2 : x.1.1.1 = 0 := LinearMap.mem_ker.1 x.2
        rw [LinearMap.mem_ker, ← h1, h2, map_zero]⟩
      invFun := fun k => ⟨⟨(0, (k : Q)), (memX _).2 (by rw [LinearMap.mem_ker.1 k.2, map_zero])⟩, by
        rw [LinearMap.mem_ker]; rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        obtain ⟨⟨⟨p, q⟩, hx⟩, hk⟩ := x
        have h2 : p = 0 := LinearMap.mem_ker.1 hk
        subst h2; rfl
      right_inv := fun _ => rfl }
  exact ⟨(k1.symm.prodCongr (LinearEquiv.refl R Q)).trans
    (e1.symm.trans (e2.trans (k2.prodCongr (LinearEquiv.refl R P))))⟩

theorem exists_fin_equiv (P : Type) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Free R P] :
    ∃ r : ℕ, Nonempty ((Fin r → R) ≃ₗ[R] P) := by
  let b := Module.Free.chooseBasis R P
  have : Fintype (Module.Free.ChooseBasisIndex R P) := Fintype.ofFinite _
  exact ⟨_, ⟨(LinearEquiv.funCongrLeft R R (Fintype.equivFin _)).trans b.equivFun.symm⟩⟩

theorem HasFiniteFreeResolution₂.succ_of_surjective {M P : Type} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Free R P] {n : ℕ} (f : P →ₗ[R] M) (hf : Function.Surjective f)
    (hk : HasFiniteFreeResolution₂ R (LinearMap.ker f) n) : HasFiniteFreeResolution₂ R M (n + 1) := by
  obtain ⟨r, ⟨e⟩⟩ := exists_fin_equiv (R := R) P
  exact ⟨Module.Finite.of_surjective f hf, r, f ∘ₗ e.toLinearMap, hf.comp e.surjective,
    hk.of_linearEquiv (kerCompEquiv e f).symm⟩

theorem HasFiniteFreeResolution₂.prod_free {n : ℕ} {K : Type} [AddCommGroup K] [Module R K] {s : ℕ} (h : HasFiniteFreeResolution₂ R K n) :
    HasFiniteFreeResolution₂ R (K × (Fin s → R)) n := by
  cases n with
  | zero =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨inferInstance, inferInstance⟩
  | succ n =>
    obtain ⟨hfin, r, f, hs, hk⟩ := h
    refine HasFiniteFreeResolution₂.succ_of_surjective (f.prodMap (LinearMap.id : (Fin s → R) →ₗ[R] (Fin s → R)))
      (fun y => by obtain ⟨x, hx⟩ := hs y.1; exact ⟨(x, y.2), by simp [hx]⟩) ?_
    refine HasFiniteFreeResolution₂.of_linearEquiv ?_ hk
    exact LinearEquiv.prodUnique.symm.trans
      (((LinearEquiv.refl R _).prodCongr (LinearEquiv.ofEq _ _ LinearMap.ker_id).symm).trans
        (kerProdMapEquiv f LinearMap.id).symm)

end general

section localRing
variable {A : Type} [CommRing A] [IsLocalRing A]

theorem HasFiniteFreeResolution₂.of_prod_left_zero {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (h : HasFiniteFreeResolution₂ A (M × M') 0) : HasFiniteFreeResolution₂ A M 0 := by
  obtain ⟨h1, h2⟩ := h
  have : Module.Finite A M := Module.Finite.of_surjective (LinearMap.fst A M M') Prod.fst_surjective
  have : Module.Projective A M :=
    Module.Projective.of_split (LinearMap.inl A M M') (LinearMap.fst A M M') (by ext; simp)
  exact ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩

omit [IsLocalRing A] in
theorem HasFiniteFreeResolution₂.ker_of_surjective_of {n : ℕ}
    (L : ∀ {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'],
      HasFiniteFreeResolution₂ A (M × M') n → HasFiniteFreeResolution₂ A M n)
    {M : Type} [AddCommGroup M] [Module A M] (h : HasFiniteFreeResolution₂ A M (n + 1)) {s : ℕ} (g : (Fin s → A) →ₗ[A] M)
    (hg : Function.Surjective g) : HasFiniteFreeResolution₂ A (LinearMap.ker g) n := by
  obtain ⟨_, r, f, hf, hk⟩ := h
  obtain ⟨e⟩ := schanuel f g hf hg
  exact L ((HasFiniteFreeResolution₂.prod_free (s := s) hk).of_linearEquiv e)

omit [IsLocalRing A] in
theorem HasFiniteFreeResolution₂.of_prod_left_succ {n : ℕ}
    (L : ∀ {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'],
      HasFiniteFreeResolution₂ A (M × M') n → HasFiniteFreeResolution₂ A M n)
    (S : ∀ {M : Type} [AddCommGroup M] [Module A M], HasFiniteFreeResolution₂ A M (n + 1) → ∀ {s : ℕ} (g : (Fin s → A) →ₗ[A] M),
      Function.Surjective g → HasFiniteFreeResolution₂ A (LinearMap.ker g) n)
    {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (h : HasFiniteFreeResolution₂ A (M × M') (n + 1)) : HasFiniteFreeResolution₂ A M (n + 1) := by
  have := h.finite
  have : Module.Finite A M := Module.Finite.of_surjective (LinearMap.fst A M M') Prod.fst_surjective
  have : Module.Finite A M' := Module.Finite.of_surjective (LinearMap.snd A M M') Prod.snd_surjective
  obtain ⟨a, g1, hg1⟩ := Module.Finite.exists_fin' A M
  obtain ⟨b, g2, hg2⟩ := Module.Finite.exists_fin' A M'
  let e : (Fin (a + b) → A) ≃ₗ[A] (Fin a → A) × (Fin b → A) :=
    (LinearEquiv.funCongrLeft A A finSumFinEquiv).trans (LinearEquiv.sumArrowLequivProdArrow _ _ _ _)
  have hG : Function.Surjective ((g1.prodMap g2) ∘ₗ e.toLinearMap) := by
    intro y
    obtain ⟨x1, hx1⟩ := hg1 y.1
    obtain ⟨x2, hx2⟩ := hg2 y.2
    refine ⟨e.symm (x1, x2), ?_⟩
    simp [hx1, hx2]
  have hk := S h _ hG
  have hk' : HasFiniteFreeResolution₂ A (LinearMap.ker g1 × LinearMap.ker g2) n :=
    hk.of_linearEquiv ((kerCompEquiv e _).trans (kerProdMapEquiv g1 g2))
  exact ⟨inferInstance, a, g1, hg1, L hk'⟩

theorem HasFiniteFreeResolution₂.of_prod_left_aux : ∀ (n : ℕ) {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M']
    [Module A M'], HasFiniteFreeResolution₂ A (M × M') n → HasFiniteFreeResolution₂ A M n
  | 0 => fun h => HasFiniteFreeResolution₂.of_prod_left_zero h
  | n + 1 => fun h => HasFiniteFreeResolution₂.of_prod_left_succ (HasFiniteFreeResolution₂.of_prod_left_aux n)
      (by intro M _ _ h s g hg; exact HasFiniteFreeResolution₂.ker_of_surjective_of (HasFiniteFreeResolution₂.of_prod_left_aux n) h g hg) h

theorem HasFiniteFreeResolution₂.of_prod_left {n : ℕ} {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (h : HasFiniteFreeResolution₂ A (M × M') n) : HasFiniteFreeResolution₂ A M n :=
  HasFiniteFreeResolution₂.of_prod_left_aux n h

theorem HasFiniteFreeResolution₂.ker_of_surjective {n : ℕ} {M : Type} [AddCommGroup M] [Module A M] (h : HasFiniteFreeResolution₂ A M (n + 1))
    {s : ℕ} (g : (Fin s → A) →ₗ[A] M) (hg : Function.Surjective g) : HasFiniteFreeResolution₂ A (LinearMap.ker g) n :=
  HasFiniteFreeResolution₂.ker_of_surjective_of (HasFiniteFreeResolution₂.of_prod_left_aux n) h g hg

end localRing

end ArtinAllFieldsProofs.HomStack
