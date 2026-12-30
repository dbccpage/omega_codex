import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.ExactFunctorPresentation
open CategoryTheory MonoidalCategory
open scoped TensorProduct

section
variable {R : Type} [CommRing R] {J : Type} [Group J]

def mkHom {V W : Rep.{0} R J} (f : V →ₗ[R] W) (h : ∀ g v, f (V.ρ g v) = W.ρ g (f v)) : V ⟶ W :=
  Rep.ofHom (f.intertwiningMap_of_isIntertwiningMap V.ρ W.ρ h)

theorem mkHom_apply {V W : Rep.{0} R J} (f : V →ₗ[R] W) (h) (v : V) : (mkHom f h).hom v = f v := rfl

def iota (V : Rep.{0} R J) (A : ModuleCat.{0} R) (a : A) : V ⟶ V ⊗ Rep.trivial R J A :=
  mkHom ((TensorProduct.mk R V A).flip a) fun _ _ => rfl

theorem iota_apply (V : Rep.{0} R J) (A : ModuleCat.{0} R) (a : A) (v : V) : (iota V A a).hom v = v ⊗ₜ[R] a := rfl

theorem hom_ext' {V W : Rep.{0} R J} {f g : V ⟶ W} (h : ∀ v, f.hom v = g.hom v) : f = g :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext h))

end

section
variable {R : Type} [CommRing R] {J : Type} [Group J] (H : Subgroup J) [H.Normal]

theorem ofMulAction_trivial (x : J) (hx : x ∈ H) : (Rep.ofMulAction R J (J ⧸ H)).ρ x = 1 := by
  refine MonoidAlgebra.lhom_ext' fun q => LinearMap.ext_ring ?_
  induction q using QuotientGroup.induction_on with | H a => ?_
  show (Representation.ofMulAction R J (J ⧸ H)) x (MonoidAlgebra.single (a : J ⧸ H) 1) = MonoidAlgebra.single (a : J ⧸ H) 1
  rw [Representation.ofMulAction_single, MulAction.Quotient.smul_mk, smul_eq_mul]
  congr 1
  exact QuotientGroup.eq.2 (by simpa [mul_assoc] using ‹H.Normal›.conj_mem _ (inv_mem hx) a⁻¹)

omit [H.Normal] in
theorem tensor_trivial {V : Rep.{0} R J} (A : ModuleCat.{0} R) (hV : ∀ x ∈ H, V.ρ x = 1) :
    ∀ x ∈ H, (V ⊗ Rep.trivial R J A).ρ x = 1 := by
  intro x hx
  rw [Rep.tensor_ρ, Representation.tprod_apply, hV x hx]
  exact TensorProduct.map_id

omit [H.Normal] in
theorem rho_congr {W : Rep.{0} R J} (hW : ∀ x ∈ H, W.ρ x = 1) {a b : J} (e : (a : J ⧸ H) = b) : W.ρ a = W.ρ b := by
  have m := QuotientGroup.eq.1 e
  have : b = a * (a⁻¹ * b) := by group
  rw [this, map_mul, hW _ m, mul_one]

end

section main
variable {R : Type} [CommRing R] {J : Type} [Group J] {H : Subgroup J} [H.Normal]
  {W : Rep.{0} R J} (hW : ∀ x ∈ H, W.ρ x = 1)
  (φ : W → (Rep.ofMulAction R J (J ⧸ H) ⟶ W))
  (hφ : ∀ w q c, (φ w).hom (MonoidAlgebra.single q c) = c • W.ρ (Quotient.out q) w)
include hφ

omit [H.Normal] in
theorem phi_add (w₁ w₂ : W) (x) : (φ (w₁ + w₂)).hom x = (φ w₁).hom x + (φ w₂).hom x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]; abel
  | single q c => simp only [hφ, map_add, smul_add]

omit [H.Normal] in
theorem phi_smul (r : R) (w : W) (x) : (φ (r • w)).hom x = r • (φ w).hom x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y a b => simp only [map_add, a, b, smul_add]
  | single q c => simp only [hφ, map_smul, smul_comm c r]

def piLin : Rep.ofMulAction R J (J ⧸ H) ⊗[R] W →ₗ[R] W :=
  TensorProduct.lift (LinearMap.mk₂ R (fun x w => (φ w).hom x) (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
    (fun x w₁ w₂ => phi_add φ hφ w₁ w₂ x) (fun r x w => phi_smul φ hφ r w x))

omit [H.Normal] in
theorem piLin_tmul (x w) : piLin φ hφ (x ⊗ₜ w) = (φ w).hom x := rfl

def piHom : Rep.ofMulAction R J (J ⧸ H) ⊗ Rep.trivial R J (ModuleCat.of R W) ⟶ W :=
  mkHom (V := Rep.ofMulAction R J (J ⧸ H) ⊗ Rep.trivial R J (ModuleCat.of R W)) (W := W) (piLin (W := W) φ hφ) fun g t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t a b => simp only [map_add, a, b]
    | tmul x w => exact Rep.hom_comm_apply (φ w) g x

theorem piHom_apply (x : Rep.ofMulAction R J (J ⧸ H)) (w : W) : (piHom (W := W) φ hφ).hom (x ⊗ₜ[R] w) = (φ w).hom x := rfl

theorem iota_piHom (w : W) : iota _ (ModuleCat.of R W) w ≫ piHom (W := W) φ hφ = φ w := hom_ext' fun _ => rfl

include hW

theorem piHom_surjective : Function.Surjective (piHom (W := W) φ hφ).hom := fun w => by
  refine ⟨(MonoidAlgebra.single (1 : J ⧸ H) (1 : R) : Rep.ofMulAction R J (J ⧸ H)) ⊗ₜ[R] (w : W), ?_⟩
  rw [piHom_apply, hφ, one_smul, rho_congr H hW (b := 1) (by rw [QuotientGroup.out_eq']; rfl), map_one]; rfl

end main

section kappa
variable {R : Type} [CommRing R] {J : Type} [Group J] {H : Subgroup J} [H.Normal] (W : Rep.{0} R J)

def balancingRelationMap (q : J ⧸ H) : (Rep.ofMulAction R J (J ⧸ H) : Type) ⊗[R] W →ₗ[R] (Rep.ofMulAction R J (J ⧸ H) : Type) ⊗[R] W :=
  TensorProduct.map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q).hom.toLinearMap LinearMap.id - TensorProduct.map LinearMap.id (W.ρ (Quotient.out q))

theorem balancingRelationMap_tmul (q : J ⧸ H) (x : Rep.ofMulAction R J (J ⧸ H)) (w : W) :
    balancingRelationMap W q (x ⊗ₜ w) = (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q).hom x ⊗ₜ w - x ⊗ₜ W.ρ (Quotient.out q) w := rfl

theorem rmul_apply (q : J ⧸ H) (x : Rep.ofMulAction R J (J ⧸ H)) :
    (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q).hom x = (x : MonoidAlgebra R (J ⧸ H)) * MonoidAlgebra.single q (1 : R) := rfl

def kapLin : (Rep.ofMulAction R J (J ⧸ H) : Type) ⊗[R] ((J ⧸ H) →₀ W) →ₗ[R] (Rep.ofMulAction R J (J ⧸ H) : Type) ⊗[R] W :=
  TensorProduct.lift (LinearMap.mk₂ R (fun x f => f.sum fun q w => balancingRelationMap W q (x ⊗ₜ w))
    (fun x₁ x₂ f => by simp only [TensorProduct.add_tmul, map_add, Finsupp.sum_add])
    (fun c x f => by simp only [← TensorProduct.smul_tmul', map_smul, Finsupp.smul_sum])
    (fun x f g => Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by simp [TensorProduct.tmul_add])
    (fun c x f => by
      rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
      exact Finsupp.sum_congr fun _ _ => by rw [TensorProduct.tmul_smul, map_smul]))

theorem kapLin_tmul (x : Rep.ofMulAction R J (J ⧸ H)) (f : (J ⧸ H) →₀ W) :
    kapLin W (x ⊗ₜ f) = f.sum fun q w => balancingRelationMap W q (x ⊗ₜ w) := rfl

theorem kapLin_single (x : Rep.ofMulAction R J (J ⧸ H)) (q : J ⧸ H) (w : W) :
    kapLin W (x ⊗ₜ Finsupp.single q w) = balancingRelationMap W q (x ⊗ₜ w) := by
  rw [kapLin_tmul, Finsupp.sum_single_index (by simp)]

def kapHom : Rep.ofMulAction R J (J ⧸ H) ⊗ Rep.trivial R J (ModuleCat.of R ((J ⧸ H) →₀ W)) ⟶
    Rep.ofMulAction R J (J ⧸ H) ⊗ Rep.trivial R J (ModuleCat.of R W) :=
  mkHom (V := Rep.ofMulAction R J (J ⧸ H) ⊗ Rep.trivial R J (ModuleCat.of R ((J ⧸ H) →₀ W)))
    (W := Rep.ofMulAction R J (J ⧸ H) ⊗ Rep.trivial R J (ModuleCat.of R W)) (kapLin W) fun g t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t a b => simp only [map_add, a, b]
    | tmul x f =>
      show kapLin W ((Rep.ofMulAction R J (J ⧸ H)).ρ g x ⊗ₜ f) = _
      rw [kapLin_tmul, kapLin_tmul, map_finsuppSum]
      refine Finsupp.sum_congr fun q _ => ?_
      rw [balancingRelationMap_tmul, balancingRelationMap_tmul, map_sub, Rep.hom_comm_apply]; rfl

theorem kapHom_apply (t) : (kapHom W (H := H)).hom t = kapLin W t := rfl

theorem iota_kapHom (q : J ⧸ H) (w : W) :
    iota _ (ModuleCat.of R ((J ⧸ H) →₀ W)) (Finsupp.single q w) ≫ kapHom W =
      ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q ≫ iota _ (ModuleCat.of R W) w - iota _ (ModuleCat.of R W) (W.ρ (Quotient.out q) w) :=
  hom_ext' fun x => by
    show kapLin W (x ⊗ₜ Finsupp.single q w) = _
    rw [kapLin_single, balancingRelationMap_tmul]; rfl

def coordLin : (Rep.ofMulAction R J (J ⧸ H) : Type) ⊗[R] W →ₗ[R] ((J ⧸ H) →₀ W) :=
  (TensorProduct.finsuppScalarLeft R W (J ⧸ H)).toLinearMap ∘ₗ
    TensorProduct.map (MonoidAlgebra.coeffLinearEquiv R).toLinearMap LinearMap.id

theorem coordLin_single (q : J ⧸ H) (c : R) (w : W) :
    coordLin W (MonoidAlgebra.single q c ⊗ₜ w) = Finsupp.single q (c • w) := by
  simp [coordLin, MonoidAlgebra.coeff_single, TensorProduct.finsuppScalarLeft_apply_tmul]

variable {W} (hW : ∀ x ∈ H, W.ρ x = 1)
  (φ : W → (Rep.ofMulAction R J (J ⧸ H) ⟶ W))
  (hφ : ∀ w q c, (φ w).hom (MonoidAlgebra.single q c) = c • W.ρ (Quotient.out q) w)
include hφ

theorem decomp (t : (Rep.ofMulAction R J (J ⧸ H) : Type) ⊗[R] W) :
    t = kapLin W (MonoidAlgebra.single 1 1 ⊗ₜ coordLin W t) + MonoidAlgebra.single 1 1 ⊗ₜ piLin φ hφ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t a b =>
    conv_lhs => rw [a, b]
    simp only [map_add, TensorProduct.tmul_add]; abel
  | tmul x w =>
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y a b =>
      rw [TensorProduct.add_tmul]
      conv_lhs => rw [a, b]
      simp only [map_add, TensorProduct.tmul_add]; abel
    | single q c =>
      rw [coordLin_single, kapLin_single, balancingRelationMap_tmul, piLin_tmul, hφ]
      rw [rmul_apply, MonoidAlgebra.single_mul_single, one_mul, one_mul, map_smul, sub_add_cancel, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', MonoidAlgebra.smul_single', mul_one]

include hW

theorem pi_kap (t) : piLin φ hφ (kapLin W t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t a b => rw [map_add, map_add, a, b, add_zero]
  | tmul x f =>
    rw [kapLin_tmul, map_finsuppSum]
    refine Finset.sum_eq_zero fun q _ => ?_
    beta_reduce
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y a b => rw [TensorProduct.add_tmul, map_add, map_add, a, b, add_zero]
    | single q' c =>
      rw [balancingRelationMap_tmul, map_sub, piLin_tmul, piLin_tmul, hφ]
      rw [rmul_apply, MonoidAlgebra.single_mul_single, mul_one, hφ,
        rho_congr H hW (b := Quotient.out q' * Quotient.out q) (by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq', QuotientGroup.out_eq']),
        map_mul, Module.End.mul_apply, sub_self]

theorem kap_pi_exact : Function.Exact (kapHom W (H := H)).hom (piHom (W := W) φ hφ).hom := fun y => by
  constructor
  · intro hy
    refine ⟨MonoidAlgebra.single 1 1 ⊗ₜ coordLin W y, ?_⟩
    have e := decomp φ hφ y
    rw [show piLin φ hφ y = 0 from hy, TensorProduct.tmul_zero, add_zero] at e
    exact e.symm
  · rintro ⟨t, rfl⟩
    exact pi_kap hW φ hφ t

end kappa

section pres
variable {R : Type} [CommRing R] {J : Type} [Group J] {H : Subgroup J} [H.Normal]

theorem pres_of (𝔽 : Rep.{0} R J ⥤ ModuleCat.{0} R) [𝔽.Additive]
    (ex : ∀ {U V X : Rep.{0} R J} (f : U ⟶ V) (g : V ⟶ X), (∀ x ∈ H, U.ρ x = 1) → (∀ x ∈ H, V.ρ x = 1) →
      (∀ x ∈ H, X.ρ x = 1) → Function.Exact f.hom g.hom → Function.Exact (𝔽.map f).hom (𝔽.map g).hom)
    (tens : ∀ A : ModuleCat.{0} R, ∃ τ : (𝔽.obj (Rep.ofMulAction R J (J ⧸ H)) : Type) ⊗[R] A ≃ₗ[R]
        𝔽.obj (Rep.ofMulAction R J (J ⧸ H) ⊗ Rep.trivial R J A),
      ∀ x a, τ (x ⊗ₜ a) = (𝔽.map (iota _ A a)).hom x)
    (W : Rep.{0} R J) (hW : ∀ x ∈ H, W.ρ x = 1)
    (φ : W → (Rep.ofMulAction R J (J ⧸ H) ⟶ W))
    (hφ : ∀ w q c, (φ w).hom (MonoidAlgebra.single q c) = c • W.ρ (Quotient.out q) w)
    (Ψ : (𝔽.obj (Rep.ofMulAction R J (J ⧸ H)) : Type) ⊗[R] W →ₗ[R] 𝔽.obj W)
    (hΨ : ∀ x w, Ψ (x ⊗ₜ w) = (𝔽.map (φ w)).hom x) :
    Function.Surjective Ψ ∧ LinearMap.ker Ψ ≤ Submodule.span R {z | ∃ (q : J ⧸ H)
      (x : 𝔽.obj (Rep.ofMulAction R J (J ⧸ H))) (w : W),
        z = (𝔽.map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q)).hom x ⊗ₜ w - x ⊗ₜ W.ρ (Quotient.out q) w} := by
  obtain ⟨τ, hτ⟩ := tens (ModuleCat.of R W)
  obtain ⟨σ, hσ⟩ := tens (ModuleCat.of R ((J ⧸ H) →₀ W))
  have hP : ∀ x ∈ H, (Rep.ofMulAction R J (J ⧸ H)).ρ x = 1 := ofMulAction_trivial H
  have hPW := tensor_trivial H (ModuleCat.of R W) hP
  have hQ := tensor_trivial H (ModuleCat.of R ((J ⧸ H) →₀ W)) hP
  have key : ∀ t, Ψ t = (𝔽.map (piHom (W := W) φ hφ)).hom (τ t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t a b => simp only [map_add, a, b]
    | tmul x w =>
      rw [hΨ, hτ]
      conv_lhs => rw [← iota_piHom φ hφ w]
      rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine ⟨fun y => ?_, fun z hz => ?_⟩
  · have hex := ex (piHom (W := W) φ hφ) (0 : W ⟶ W) hPW hW hW
      (fun y => ⟨fun _ => piHom_surjective hW φ hφ y, fun _ => rfl⟩)
    obtain ⟨u, hu⟩ := (hex y).1 (by rw [Functor.map_zero]; rfl)
    exact ⟨τ.symm u, by rw [key, LinearEquiv.apply_symm_apply, hu]⟩
  · rw [LinearMap.mem_ker, key] at hz
    obtain ⟨y, hy⟩ := (ex (kapHom W) (piHom (W := W) φ hφ) hQ hPW hW (kap_pi_exact hW φ hφ) (τ z)).1 hz
    have C : ∀ t, ∃ s ∈ Submodule.span R {z | ∃ (q : J ⧸ H) (x : 𝔽.obj (Rep.ofMulAction R J (J ⧸ H))) (w : W),
        z = (𝔽.map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q)).hom x ⊗ₜ w - x ⊗ₜ W.ρ (Quotient.out q) w},
        (𝔽.map (kapHom W)).hom (σ t) = τ s := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add s t a b =>
        obtain ⟨s₁, m₁, e₁⟩ := a
        obtain ⟨s₂, m₂, e₂⟩ := b
        exact ⟨s₁ + s₂, add_mem m₁ m₂, by simp only [map_add, e₁, e₂]⟩
      | tmul x f =>
        induction f using Finsupp.induction_linear with
        | zero => exact ⟨0, zero_mem _, by simp⟩
        | add f g a b =>
          obtain ⟨s₁, m₁, e₁⟩ := a
          obtain ⟨s₂, m₂, e₂⟩ := b
          exact ⟨s₁ + s₂, add_mem m₁ m₂, by simp only [TensorProduct.tmul_add, map_add, e₁, e₂]⟩
        | single q w =>
          refine ⟨(𝔽.map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q)).hom x ⊗ₜ w - x ⊗ₜ W.ρ (Quotient.out q) w,
            Submodule.subset_span ⟨q, x, w, rfl⟩, ?_⟩
          have e := congrArg (fun f => (𝔽.map f).hom x) (iota_kapHom W q w)
          simp only [Functor.map_comp, Functor.map_sub, ModuleCat.hom_comp, ModuleCat.hom_sub, LinearMap.comp_apply,
            LinearMap.sub_apply] at e
          rw [hσ, e, map_sub, hτ, hτ]
    obtain ⟨s, hs, e⟩ := C (σ.symm y)
    rw [LinearEquiv.apply_symm_apply, hy] at e
    exact τ.injective e ▸ hs

end pres

end ArtinAllFieldsProofs.ExactFunctorPresentation
