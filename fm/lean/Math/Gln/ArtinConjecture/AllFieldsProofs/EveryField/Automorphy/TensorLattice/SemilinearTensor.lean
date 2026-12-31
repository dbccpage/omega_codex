import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.EfAuto.S1OffLatP
open CategoryTheory MonoidalCategory ArtinAllFields.Cx ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble.L ArtinSoluble.L.Loc

section
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] {R R' : Type} [CommRing R] [CommRing R']

theorem rep_comm_semilinear_tprod (V : Places p K) (f : R →+* R') {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)} {M' : ∀ u, LocalMonoidModule N R' (V.𝒦 u)}
    (a : ∀ u, IsAct (mon _ N) fun g => (M u).A g) (a' : ∀ u, IsAct (mon _ N) fun g => (M' u).A g)
    (b : ∀ u, LocalMonoidModule.LocalModuleBaseChange f (M u) (M' u)) (η : (⨂[R] u, (M u).M) →ₛₗ[f] ⨂[R'] u, (M' u).M)
    (h : ∀ m, η (PiTensorProduct.tprod R m) = ⨂ₜ[R'] u, (b u).η (m u)) (g : V.J N) (x : V.rep M) :
    η ((V.rep M).ρ g x) = (V.rep M').ρ g (η x) := by
  rw [rep_apply_of a, rep_apply_of a']
  change η (PiTensorProduct.map _ (x : ⨂[R] u, (M u).M)) = PiTensorProduct.map _ (η x)
  induction (x : ⨂[R] u, (M u).M) using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    rw [map_smul, η.map_smulₛₗ, η.map_smulₛₗ, map_smul, PiTensorProduct.map_tprod, h, h, PiTensorProduct.map_tprod]
    congr 2
    funext u
    exact (b u).act _ _
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

omit [Fact p.Prime] [NeZero N] in
theorem tensSemi (f : R →+* R') {A B A' B' : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup A'] [Module R' A'] [AddCommGroup B'] [Module R' B'] (η₁ : A →ₛₗ[f] A') (η₂ : B →ₛₗ[f] B') :
    ∃ η : A ⊗[R] B →ₛₗ[f] A' ⊗[R'] B', ∀ x y, η (x ⊗ₜ[R] y) = η₁ x ⊗ₜ[R'] η₂ y := by
  let _ : Module R (A' ⊗[R'] B') := Module.compHom _ f
  let β : A →ₗ[R] B →ₗ[R] (A' ⊗[R'] B') :=
    LinearMap.mk₂ R (fun x y => η₁ x ⊗ₜ[R'] η₂ y)
      (fun x x' y => by rw [map_add, TensorProduct.add_tmul])
      (fun r x y => by rw [η₁.map_smulₛₗ]; exact (TensorProduct.smul_tmul' (f r) (η₁ x) (η₂ y)).symm)
      (fun x y y' => by rw [map_add, TensorProduct.tmul_add])
      (fun r x y => by rw [η₂.map_smulₛₗ]; exact TensorProduct.tmul_smul (f r) (η₁ x) (η₂ y))
  refine ⟨⟨(TensorProduct.lift β).toAddHom, fun r x => (TensorProduct.lift β).map_smul r x⟩, fun x y => ?_⟩
  show TensorProduct.lift β (x ⊗ₜ[R] y) = _
  rw [TensorProduct.lift.tmul]
  rfl

omit [Fact p.Prime] [NeZero N] in
theorem isBaseChange_semilinear_tensor (f : R →+* R') {A B A' B' : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup A'] [Module R' A'] [AddCommGroup B'] [Module R' B'] (η₁ : A →ₛₗ[f] A') (η₂ : B →ₛₗ[f] B')
    (η : A ⊗[R] B →ₛₗ[f] A' ⊗[R'] B') (hη : ∀ x y, η (x ⊗ₜ[R] y) = η₁ x ⊗ₜ[R'] η₂ y)
    (h₁ : Sh.IsBC η₁) (h₂ : Sh.IsBC η₂) : Sh.IsBC η := by
  obtain ⟨ι₁, B₁, B₁', e₁⟩ := h₁
  obtain ⟨ι₂, B₂, B₂', e₂⟩ := h₂
  exact ⟨ι₁ × ι₂, B₁.tensorProduct B₂, B₁'.tensorProduct B₂', fun k => by
    rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply, hη, e₁, e₂]⟩

omit [Fact p.Prime] [NeZero N] in
theorem tens_semi_eqv (f : R →+* R') {T₁ T₂ : Set (Pl K)} {J₁ J₂ : Subgroup (GA K N)} {W₁ : Rep.{0} R J₁}
    {W₂ : Rep.{0} R J₂} {W₁' : Rep.{0} R' J₁} {W₂' : Rep.{0} R' J₂} (η₁ : W₁ →ₛₗ[f] W₁') (η₂ : W₂ →ₛₗ[f] W₂')
    (e₁ : ∀ g x, η₁ (W₁.ρ g x) = W₁'.ρ g (η₁ x)) (e₂ : ∀ g x, η₂ (W₂.ρ g x) = W₂'.ρ g (η₂ x))
    (η : W₁ ⊗[R] W₂ →ₛₗ[f] W₁' ⊗[R'] W₂') (hη : ∀ x y, η (x ⊗ₜ[R] y) = η₁ x ⊗ₜ[R'] η₂ y)
    (g : grp T₁ T₂ J₁ J₂) (v : W₁ ⊗[R] W₂) :
    η (TensorProduct.map (W₁.ρ (p₁ g)) (W₂.ρ (p₂ g)) v) = TensorProduct.map (W₁'.ρ (p₁ g)) (W₂'.ρ (p₂ g)) (η v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => rw [TensorProduct.map_tmul, hη, hη, TensorProduct.map_tmul, e₁, e₂]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

set_option maxHeartbeats 1000000 in
theorem semiTensP_holds : SemiTensP := by
  intro p _ N _ K _ _ V₁ V₂ R R' _ _ f M₁ M₁' M₂ M₂' a₁ a₁' a₂ a₂' b₁ b₂ fin₁ fin₂
  obtain ⟨η₁, bc₁, h₁⟩ := V₁.exists_baseChange_piTensorProduct b₁
  obtain ⟨η₂, bc₂, h₂⟩ := V₂.exists_baseChange_piTensorProduct b₂
  obtain ⟨η, hη⟩ := tensSemi f (A := V₁.rep M₁) (B := V₂.rep M₂) (A' := V₁.rep M₁') (B' := V₂.rep M₂') η₁ η₂
  refine ⟨⟨⟨η, fun g v => tens_semi_eqv f η₁ η₂ (rep_comm_semilinear_tprod V₁ f a₁ a₁' b₁ η₁ h₁) (rep_comm_semilinear_tprod V₂ f a₂ a₂' b₂ η₂ h₂) η hη g v⟩,
    isBaseChange_semilinear_tensor f η₁ η₂ η hη bc₁ bc₂⟩, ?_⟩
  exact (inferInstance : Module.Finite R ((⨂[R] u, (M₁ u).M) ⊗[R] (⨂[R] u, (M₂ u).M)))
end

end ArtinAllFieldsProofs.EfAuto.S1OffLatP
