import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits
namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) (S : Set (Pl K)) (A : Set (Pos K))
  {W W' W'' : Type} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] [AddCommGroup W''] [Module R W'']

omit [Fact p.Prime] in
theorem power_mem_aux (ψ : W →ₗ[R] W') {π : Submodule R (GA K N → W)} {π' : Submodule R (GA K N → W')}
    (h : ∀ f ∈ π, (fun a => ψ (f a)) ∈ π') {f : GA K N → W} (m : f ∈ coef S (cong p K N) π) :
    (fun a => ψ (f a)) ∈ coef S (cong p K N) π' :=
  Lc.coef_pointwise m (fun _ w => ψ w) (fun _ => map_zero ψ) (fun _ _ _ => rfl) (.of_forall fun _ _ => rfl) fun _ g hg => h g hg

omit [Fact p.Prime] in
theorem isMap_pointwise_comp (ψ : W →ₗ[R] W') {π : Submodule R (GA K N → W)} {π' : Submodule R (GA K N → W')}
    (h : ∀ f ∈ π, (fun a => ψ (f a)) ∈ π') :
    (X.sys (coef S (cong p K N) π) A).IsMap (X.sys (coef S (cong p K N) π') A) id id (fun f => ψ ∘ f) where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => funext fun _ => map_add ψ _ _, fun _ _ _ => funext fun _ => map_smul ψ _ _⟩
  eqv _ _ _ _ _ := rfl
  sub _ _ f m := power_mem_aux S ψ h m
  null _ _ f _ z := mem_vanish.2 fun y m => by
    rw [List.map_id] at m
    simp [mem_vanish.1 z y m]

def pmap (ψ : W →ₗ[R] W') (π : Submodule R (GA K N → W)) (π' : Submodule R (GA K N → W')) : functionChainComplex X S π A ⟶ functionChainComplex X S π' A :=
  IsDifferentialGraded.toHom _ _ ((X.sys (coef S (cong p K N) π) A).map (X.sys (coef S (cong p K N) π') A) id (fun f => ψ ∘ f))

variable {X S A}

theorem val_pmap (ψ : W →ₗ[R] W') {π : Submodule R (GA K N → W)} {π' : Submodule R (GA K N → W')}
    (h : ∀ f ∈ π, (fun a => ψ (f a)) ∈ π') (i : ℤ) (x) :
    IsDifferentialGraded.val _ i (((pmap X S A ψ π π').f i).hom x) =
      (X.sys (coef S (cong p K N) π) A).map (X.sys (coef S (cong p K N) π') A) id (fun f => ψ ∘ f) (IsDifferentialGraded.val _ i x) :=
  IsDifferentialGraded.val_toHom _ _ ((isMap_pointwise_comp X S A ψ h).isHom X.valid_sys X.valid_sys) x

theorem pmap_surj (ψ : W →ₗ[R] W') {π : Submodule R (GA K N → W)} {π' : Submodule R (GA K N → W')}
    (h : ∀ f ∈ π, (fun a => ψ (f a)) ∈ π')
    (lift : ∀ f ∈ coef S (cong p K N) π', ∃ g ∈ coef S (cong p K N) π, (fun a => ψ (g a)) = f) (i : ℤ) :
    Function.Surjective ((pmap X S A ψ π π').f i).hom := by
  have v := (X.valid_sys (S := S) (U := cong p K N) (π := π) (A := A)).isDifferentialGraded₂
  have v' := (X.valid_sys (S := S) (U := cong p K N) (π := π') (A := A)).isDifferentialGraded₂
  have hm := isMap_pointwise_comp X S A ψ h
  have hh := hm.isHom X.valid_sys X.valid_sys
  have all : ∀ y, ∃ x, (X.sys (coef S (cong p K N) π) A).map (X.sys (coef S (cong p K N) π') A) id (fun f => ψ ∘ f) x = y := by
    intro y
    induction y using Sys.Ch.ind with
    | of s F m =>
      obtain ⟨g, mg, e⟩ := lift F m
      exact ⟨Sys.of _ s g, (hm.map_of mg).trans (by rw [List.map_id]; exact congrArg _ e)⟩
    | add _ _ a b =>
      obtain ⟨x, rfl⟩ := a
      obtain ⟨y, rfl⟩ := b
      exact ⟨x + y, map_add _ _ _⟩
  intro y
  obtain ⟨x, e⟩ := all (IsDifferentialGraded.val _ i y)
  refine ⟨⟨v.part (-i) x, v.part_mem (-i) x⟩, v'.val_injective ?_⟩
  refine (val_pmap ψ h i _).trans ?_
  refine (hh.deg.map_part v v' (-i) x).trans ?_
  rw [e, add_zero]
  exact v'.part_self (v'.val_mem y)

theorem pmap_inj (ψ : W →ₗ[R] W') {π : Submodule R (GA K N → W)} {π' : Submodule R (GA K N → W')}
    (h : ∀ f ∈ π, (fun a => ψ (f a)) ∈ π')
    (n : ∀ s, ∀ f ∈ coef S (cong p K N) π, (fun a => ψ (f a)) ∈ vanish R W' (X.alive A s) → f ∈ vanish R W (X.alive A s)) (i : ℤ) :
    Function.Injective ((pmap X S A ψ π π').f i).hom := by
  have hm := isMap_pointwise_comp X S A ψ h
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have k : IsDifferentialGraded.val _ i x ∈ LinearMap.ker ((X.sys (coef S (cong p K N) π) A).map (X.sys (coef S (cong p K N) π') A) id (fun f => ψ ∘ f)) :=
    (val_pmap ψ h i x).symm.trans (by rw [hx, map_zero])
  rw [hm.ker X.valid_sys X.valid_sys] at k
  have z : IsDifferentialGraded.val _ i x = 0 := by
    refine (Submodule.mem_bot R).1 ((Submodule.span_le.2 ?_) k)
    rintro _ ⟨s, F, mF, nF, rfl⟩
    exact (Submodule.mem_bot R).2 (Sys.of_null (n s F mF nF))
  exact IsDifferentialGraded.val_injective _ (z.trans (map_zero _).symm)

theorem map_map_zero (ψ₁ : W →ₗ[R] W') (ψ₂ : W' →ₗ[R] W'') {π₀ : Submodule R (GA K N → W)} {π : Submodule R (GA K N → W')}
    {π₂ : Submodule R (GA K N → W'')} (h₁ : ∀ f ∈ π₀, (fun a => ψ₁ (f a)) ∈ π) (h₂ : ∀ f ∈ π, (fun a => ψ₂ (f a)) ∈ π₂)
    (z : ∀ w, ψ₂ (ψ₁ w) = 0) (x) :
    (X.sys (coef S (cong p K N) π) A).map (X.sys (coef S (cong p K N) π₂) A) id (fun f => ψ₂ ∘ f)
      ((X.sys (coef S (cong p K N) π₀) A).map (X.sys (coef S (cong p K N) π) A) id (fun f => ψ₁ ∘ f) x) = 0 := by
  induction x using Sys.Ch.ind with
  | of s g m =>
    rw [(isMap_pointwise_comp X S A ψ₁ h₁).map_of m, List.map_id,
      (isMap_pointwise_comp X S A ψ₂ h₂).map_of (a := ⇑ψ₁ ∘ g) (power_mem_aux S ψ₁ h₁ m), List.map_id]
    exact Sys.of_null (mem_vanish.2 fun _ _ => z _)
  | add _ _ a b => rw [map_add, map_add, a, b, add_zero]

theorem pmap_comp_zero (ψ₁ : W →ₗ[R] W') (ψ₂ : W' →ₗ[R] W'') {π₀ : Submodule R (GA K N → W)} {π : Submodule R (GA K N → W')}
    {π₂ : Submodule R (GA K N → W'')} (h₁ : ∀ f ∈ π₀, (fun a => ψ₁ (f a)) ∈ π) (h₂ : ∀ f ∈ π, (fun a => ψ₂ (f a)) ∈ π₂)
    (z : ∀ w, ψ₂ (ψ₁ w) = 0) : pmap X S A ψ₁ π₀ π ≫ pmap X S A ψ₂ π π₂ = 0 := by
  ext i x
  apply IsDifferentialGraded.val_injective (X.valid_sys (S := S) (U := cong p K N) (π := π₂) (A := A)).isDifferentialGraded₂
  change IsDifferentialGraded.val _ i (((pmap X S A ψ₂ π π₂).f i).hom (((pmap X S A ψ₁ π₀ π).f i).hom x)) = IsDifferentialGraded.val _ i 0
  rw [val_pmap ψ₂ h₂, val_pmap ψ₁ h₁, map_map_zero ψ₁ ψ₂ h₁ h₂ z, map_zero]

theorem pmap_exact (ψ₁ : W →ₗ[R] W') (ψ₂ : W' →ₗ[R] W'') {π₀ : Submodule R (GA K N → W)} {π : Submodule R (GA K N → W')}
    {π₂ : Submodule R (GA K N → W'')} (h₁ : ∀ f ∈ π₀, (fun a => ψ₁ (f a)) ∈ π) (h₂ : ∀ f ∈ π, (fun a => ψ₂ (f a)) ∈ π₂)
    (z : ∀ w, ψ₂ (ψ₁ w) = 0)
    (split : ∀ s, ∀ f ∈ coef S (cong p K N) π, (fun a => ψ₂ (f a)) ∈ vanish R W'' (X.alive A s) →
      ∃ g ∈ coef S (cong p K N) π₀, (fun a => f a - ψ₁ (g a)) ∈ vanish R W' (X.alive A s)) (i : ℤ) :
    Function.Exact ((pmap X S A ψ₁ π₀ π).f i).hom ((pmap X S A ψ₂ π π₂).f i).hom := by
  have v0 := (X.valid_sys (S := S) (U := cong p K N) (π := π₀) (A := A)).isDifferentialGraded₂
  have v := (X.valid_sys (S := S) (U := cong p K N) (π := π) (A := A)).isDifferentialGraded₂
  have m1 := isMap_pointwise_comp X S A ψ₁ h₁
  have m2 := isMap_pointwise_comp X S A ψ₂ h₂
  have le : LinearMap.ker ((X.sys (coef S (cong p K N) π) A).map (X.sys (coef S (cong p K N) π₂) A) id (fun f => ψ₂ ∘ f)) ≤
      LinearMap.range ((X.sys (coef S (cong p K N) π₀) A).map (X.sys (coef S (cong p K N) π) A) id (fun f => ψ₁ ∘ f)) := by
    rw [m2.ker X.valid_sys X.valid_sys, Submodule.span_le]
    rintro _ ⟨s, F, m, n, rfl⟩
    obtain ⟨g, mg, e⟩ := split s F m n
    have mg' := power_mem_aux S ψ₁ h₁ mg
    have md : (fun a => F a - ψ₁ (g a)) ∈ coef S (cong p K N) π := sub_mem m mg'
    refine ⟨Sys.of _ s g, ?_⟩
    rw [m1.map_of mg, List.map_id]
    have eF : F = (fun a => ψ₁ (g a)) + (fun a => F a - ψ₁ (g a)) := by funext a; simp
    change _ = (X.sys (coef S (cong p K N) π) A).of s F
    have e0 : (X.sys (coef S (cong p K N) π) A).of s (fun a => F a - ψ₁ (g a)) = 0 := Sys.of_null e
    rw [eF, ((X.sys (coef S (cong p K N) π) A).isCo_of.lin s).add _ mg' _ md, e0, add_zero]
    rfl
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, e⟩ := le ((val_pmap ψ₂ h₂ i y).symm.trans (by rw [hy, map_zero]))
    refine ⟨⟨v0.part (-i) x, v0.part_mem (-i) x⟩, v.val_injective ?_⟩
    refine (val_pmap ψ₁ h₁ i _).trans ?_
    refine ((m1.isHom X.valid_sys X.valid_sys).deg.map_part v0 v (-i) x).trans ?_
    rw [e, add_zero]
    exact v.part_self (v.val_mem y)
  · rintro ⟨x, rfl⟩
    have := congrArg (fun φ => (φ.f i).hom x) (pmap_comp_zero (X := X) (S := S) (A := A) ψ₁ ψ₂ h₁ h₂ z)
    exact this

end ArtinAllFieldsProofs.NeatLevelResolution
