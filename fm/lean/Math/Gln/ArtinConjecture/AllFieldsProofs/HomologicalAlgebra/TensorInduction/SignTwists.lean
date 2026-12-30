import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.SignedPermutationModules

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.SignedResolutionBound

open CategoryTheory Limits TensorProduct Representation

variable {k : Type} [CommRing k]

theorem shortExact_of {G : Type} [Group G] {A B C : Rep.{0} k G} (f : A ⟶ B) (g : B ⟶ C)
    (w : f ≫ g = 0) (hf : Function.Injective f.hom) (hg : Function.Surjective g.hom)
    (h : ∀ x, g.hom x = 0 → ∃ y, f.hom y = x) : (ShortComplex.mk f g w).ShortExact where
  exact := (ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{0} k G) (ModuleCat.{0} k))).1
    ((ShortComplex.moduleCat_exact_iff _).2 h)
  mono_f := (Rep.mono_iff_injective f).2 hf
  epi_g := (Rep.epi_iff_surjective g).2 hg

theorem isZero_left {G : Type} [Group G] {S : ShortComplex (Rep.{0} k G)} (hS : S.ShortExact)
    (j : ℕ) (h₂ : IsZero (groupHomology S.X₂ j)) (h₃ : IsZero (groupHomology S.X₃ (j + 1))) :
    IsZero (groupHomology S.X₁ j) :=
  (groupHomology.mapShortComplex₁_exact hS (i := j + 1) (j := j) rfl).isZero_X₂
    (h₃.eq_of_src _ _) (h₂.eq_of_tgt _ _)

theorem isZero_right {G : Type} [Group G] {S : ShortComplex (Rep.{0} k G)} (hS : S.ShortExact)
    (j : ℕ) (h₂ : IsZero (groupHomology S.X₂ (j + 1))) (h₁ : IsZero (groupHomology S.X₁ j)) :
    IsZero (groupHomology S.X₃ (j + 1)) :=
  (groupHomology.mapShortComplex₃_exact hS (i := j + 1) (j := j) rfl).isZero_X₂
    (h₂.eq_of_src _ _) (h₁.eq_of_tgt _ _)

theorem isZero_subsingleton {G : Type} [Group G] (Z : Rep.{0} k G) (h : ∀ z : Z.V, z = 0)
    (n : ℕ) : IsZero (groupHomology Z n) :=
  ArtinAllFieldsLemmas.MackeyInductionAcyclic.isZero_of_decomp (fun _ : Empty => Z) (fun _ => 𝟙 Z) (fun _ => 𝟙 Z)
    (fun m => ⟨∅, fun _ _ => (h _).trans (h m).symm⟩) n (fun e => e.elim)

section twist

variable {F A : Type} [Group F] [AddCommGroup A] [Module k A] (ρ σ : Representation k F A) (χ : F →* ℤˣ)

def pS : F →* Equiv.Perm ℤˣ := (MulAction.toPermHom ℤˣ ℤˣ).comp χ

theorem pS_apply (g : F) (y : ℤˣ) : pS χ g y = χ g * y := rfl

def πS : Representation k F (ℤˣ →₀ k) where
  toFun g := Finsupp.lmapDomain k k (pS χ g)
  map_one' := by ext y; simp
  map_mul' g h := by ext y; simp

theorem signed_S : Signed (πS (k := k) χ) (pS χ) := fun g x => Or.inl (by simp [πS])

def fL : A →ₗ[k] (ℤˣ →₀ k) ⊗[k] A :=
  TensorProduct.mk k _ A (Finsupp.single 1 (1 : k) - Finsupp.single (-1) (1 : k))

def gL : (ℤˣ →₀ k) ⊗[k] A →ₗ[k] A :=
  TensorProduct.lift (Finsupp.lift _ k ℤˣ fun _ => LinearMap.id)

def cL : (ℤˣ →₀ k) ⊗[k] A →ₗ[k] A :=
  TensorProduct.lift (LinearMap.lsmul k A ∘ₗ Finsupp.lapply 1)

theorem decomp (z : (ℤˣ →₀ k) ⊗[k] A) :
    z = Finsupp.single 1 (1 : k) ⊗ₜ cL z + Finsupp.single (-1) (1 : k) ⊗ₜ (gL z - cL z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv =>
    conv_lhs => rw [hu, hv]
    simp only [map_add, tmul_add, tmul_sub]
    abel
  | tmul v a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw =>
      rw [add_tmul]
      conv_lhs => rw [hu, hw]
      simp only [map_add, tmul_add, tmul_sub]
      abel
    | single y r =>
      rw [show (Finsupp.single y r : ℤˣ →₀ k) ⊗ₜ[k] a = Finsupp.single y 1 ⊗ₜ (r • a) by
        rw [← TensorProduct.smul_tmul]; simp]
      rcases Int.units_eq_one_or y with rfl | rfl <;>
        simp [gL, cL, show (-1 : ℤˣ) ≠ 1 by decide, show (1 : ℤˣ) ≠ -1 by decide]

variable (hσ : ∀ g a, σ g a = ((χ g : ℤ) : k) • ρ g a)

include hσ in
theorem fL_equivariant (g : F) : fL ∘ₗ σ g = ((πS (k := k) χ).tprod ρ) g ∘ₗ fL := by
  ext a
  simp only [LinearMap.comp_apply, fL, mk_apply, hσ, Representation.tprod_apply,
    TensorProduct.map_tmul]
  rcases Int.units_eq_one_or (χ g) with h | h
  · simp [h, πS, pS_apply, Finsupp.mapDomain_sub]
  · simp [h, πS, pS_apply, Finsupp.mapDomain_sub, tmul_neg, ← neg_tmul]

theorem gL_comm (g : F) : gL ∘ₗ ((πS (k := k) χ).tprod ρ) g = ρ g ∘ₗ gL := by
  refine TensorProduct.ext' fun v a => ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [add_tmul, map_add, hu, hw]
  | single y r => simp [gL, πS, Representation.tprod_apply]

include hσ in
theorem isZero_twist (n : ℕ) (hn : 0 < n)
    (hA : ∀ (K : Subgroup F) (m : ℕ), 0 < m →
      IsZero (groupHomology (Rep.of (ρ.comp K.subtype)) m)) :
    IsZero (groupHomology (Rep.of σ) n) := by
  let M : Rep.{0} k F := Rep.of (X := (ℤˣ →₀ k) ⊗[k] A) ((πS (k := k) χ).tprod ρ)
  let f : Rep.of σ ⟶ M := Rep.ofHom ⟨fL, fL_equivariant ρ σ χ hσ⟩
  let g : M ⟶ Rep.of ρ := Rep.ofHom ⟨gL, gL_comm ρ χ⟩
  have w : f ≫ g = 0 := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a => ?_))
    change gL (fL a) = 0
    simp [gL, fL, sub_tmul]
  have hS := shortExact_of f g w
    (Function.LeftInverse.injective (g := cL) fun a => by
      change cL (fL a) = a
      simp [cL, fL, sub_tmul, show (-1 : ℤˣ) ≠ 1 by decide])
    (fun a => ⟨Finsupp.single 1 (1 : k) ⊗ₜ a, by
      change gL _ = a
      simp [gL]⟩)
    (fun z hz => ⟨cL z, by
      change fL (cL z) = z
      have hz' : gL z = 0 := hz
      conv_rhs => rw [decomp z, hz', zero_sub]
      simp [fL, tmul_neg, neg_tmul, sub_eq_add_neg]⟩)
  have hM : ∀ m, 0 < m → IsZero (groupHomology M m) := fun m hm =>
    isZero_signed (signed_S (k := k) χ) ρ m fun x => by
      have e : tw (signed_S (k := k) χ) ρ x = ρ.comp (ArtinAllFieldsProofs.Dim.stabOf (pS χ) x).subtype := by
        ext s a
        simp [tw, sg, πS]
      rw [e]
      exact hA _ m hm
  refine isZero_left hS n (hM n hn) ?_
  refine (hA ⊤ (n + 1) (by omega)).of_iso
    (groupHomology.mapIso (A := Rep.of ρ) (B := Rep.of (ρ.comp (⊤ : Subgroup F).subtype))
      Subgroup.topEquiv.symm (LinearEquiv.refl k A) (fun u => rfl) (n + 1))

end twist

theorem shift {Γ : Type} [Group Γ] (M : ℕ → Rep.{0} k Γ) (dd : ∀ i, M (i + 1) ⟶ M i)
    (hex : ∀ i x, (dd i).hom x = 0 ↔ ∃ y, (dd (i + 1)).hom y = x) (D : ℕ)
    (hz : ∀ i, D < i → ∀ x : (M i).V, x = 0)
    (hac : ∀ i n, 0 < n → IsZero (groupHomology (M i) n)) (n : ℕ) :
    ∀ (m : ℕ) (A : Rep.{0} k Γ) (e : M m ⟶ A), Function.Surjective e.hom →
      (∀ x, e.hom x = 0 ↔ ∃ y, (dd m).hom y = x) → D < m + n →
      ∀ j, 0 < j → D < j + m → IsZero (groupHomology A j) := by
  induction n with
  | zero =>
    intro m A e he _ hm j _ _
    refine isZero_subsingleton A (fun a => ?_) j
    obtain ⟨x, rfl⟩ := he a
    rw [hz m (by omega) x, map_zero]
  | succ n ih =>
    intro m A e he hker hm j hj hjm
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    let W : Submodule k (M m).V := LinearMap.ker e.hom.toLinearMap
    have hW : ∀ g, W ≤ W.comap ((M m).ρ g) := fun g x hx => by
      change e.hom ((M m).ρ g x) = 0
      rw [Rep.hom_comm_apply, show e.hom x = 0 from hx, map_zero]
    let e' : M (m + 1) ⟶ Rep.subrepresentation (M m) W hW :=
      Rep.ofHom ⟨(dd m).hom.toLinearMap.codRestrict W fun y => (hker _).2 ⟨y, rfl⟩,
        fun g => LinearMap.ext fun y => Subtype.ext (Rep.hom_comm_apply (dd m) g y)⟩
    have he' : Function.Surjective e'.hom := fun w => by
      obtain ⟨y, hy⟩ := (hker w.1).1 w.2
      exact ⟨y, Subtype.ext hy⟩
    have hker' : ∀ x, e'.hom x = 0 ↔ ∃ y, (dd (m + 1)).hom y = x := fun x => by
      rw [← hex m x]
      exact Subtype.ext_iff
    have w : Rep.subtype (M m) W hW ≫ e = 0 := by
      refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
      exact x.2
    have hS := shortExact_of _ e w Subtype.val_injective he fun x hx => ⟨⟨x, hx⟩, rfl⟩
    refine isZero_right hS j (hac m (j + 1) (by omega)) ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · refine isZero_subsingleton _ (fun z => ?_) 0
      obtain ⟨y, rfl⟩ := he' z
      rw [hz (m + 1) (by omega) y, map_zero]
    · exact ih (m + 1) _ e' he' hker' (by omega) j hj' (by omega)

end ArtinAllFieldsLemmas.SignedResolutionBound
