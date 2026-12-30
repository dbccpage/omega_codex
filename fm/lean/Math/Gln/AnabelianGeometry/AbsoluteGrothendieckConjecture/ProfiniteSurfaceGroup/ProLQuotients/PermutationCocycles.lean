import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.ExistenceAndFactorisation

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def gr_act (X P : Type) [Group P] : Equiv.Perm X →* MulAut (X → P) where
  toFun σ :=
    { toFun := fun n a => n (σ⁻¹ a)
      invFun := fun n a => n (σ a)
      left_inv := fun n => by funext a; simp
      right_inv := fun n => by funext a; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext n a; simp
  map_mul' σ τ := by
    ext n a
    show n ((σ * τ)⁻¹ a) = n (τ⁻¹ (σ⁻¹ a))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

abbrev gr_W (X P : Type) [Group P] := (X → P) ⋊[gr_act X P] Equiv.Perm X

theorem gr_act_apply {X P : Type} [Group P] (σ : Equiv.Perm X) (n : X → P) (a : X) :
    gr_act X P σ n a = n (σ⁻¹ a) := rfl

theorem gr_W_finite (X P : Type) [Group P] [Finite X] [Finite P] : Finite (gr_W X P) := by
  classical
  haveI := Fintype.ofFinite X
  exact Finite.of_equiv _ SemidirectProduct.equivProd.symm

theorem gr_lc_inv {F β : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (c : F → β)
    (N : Subgroup F) (hN : IsOpen (N : Set F)) (h : ∀ f : F, ∀ n ∈ N, c (f * n) = c f) : IsLocallyConstant c := by
  intro s
  rw [isOpen_iff_forall_mem_open]
  intro f hf
  refine ⟨{g | f⁻¹ * g ∈ N}, fun g hg => ?_, hN.preimage (continuous_const.mul continuous_id), ?_⟩
  · have := h f (f⁻¹ * g) hg
    rw [mul_inv_cancel_left] at this
    show c g ∈ s
    rw [this]; exact hf
  · show f⁻¹ * f ∈ N
    rw [inv_mul_cancel]; exact N.one_mem

section
variable {F X P : Type} [Group F] [MulAction F X] [Group P]

def gr_rho : F →* Equiv.Perm X := MulAction.toPermHom F X

theorem gr_rho_apply (f : F) (a : X) : gr_rho f a = f • a := rfl

theorem gr_rho_inv (f : F) (a : X) : (gr_rho f)⁻¹ a = f⁻¹ • a := by
  rw [← map_inv]; rfl

def gr_hom (c : F → X → P) (hc : ∀ (f g : F) (a : X), c (f * g) a = c f a * c g (f⁻¹ • a)) :
    F →* gr_W X P where
  toFun f := ⟨c f, gr_rho f⟩
  map_one' := by
    refine SemidirectProduct.ext (funext fun a => ?_) (map_one _)
    have := hc 1 1 a
    simp only [mul_one, inv_one, one_smul] at this
    exact (mul_eq_left.1 this.symm)
  map_mul' f g := by
    refine SemidirectProduct.ext (funext fun a => ?_) (map_mul _ _ _)
    show c (f * g) a = c f a * c g ((gr_rho f)⁻¹ a)
    rw [hc, gr_rho_inv]

theorem gr_hom_left (c : F → X → P) (hc : ∀ (f g : F) (a : X), c (f * g) a = c f a * c g (f⁻¹ • a)) (f : F) :
    (gr_hom c hc f).left = c f := rfl

theorem gr_hom_right (c : F → X → P) (hc : ∀ (f g : F) (a : X), c (f * g) a = c f a * c g (f⁻¹ • a)) (f : F) :
    (gr_hom c hc f).right = gr_rho f := rfl

theorem wreath_hom_left_mul_cocycle (S : F →* gr_W X P) (hS : ∀ f : F, (S f).right = gr_rho f) (f g : F) (a : X) :
    (S (f * g)).left a = (S f).left a * (S g).left (f⁻¹ • a) := by
  rw [map_mul, SemidirectProduct.mul_left, hS, Pi.mul_apply, gr_act_apply, gr_rho_inv]

def gr_res (S : F →* gr_W X P) (hS : ∀ f : F, (S f).right = gr_rho f) (U : Subgroup F) (x0 : X)
    (hx : ∀ u ∈ U, u • x0 = x0) : U →* P where
  toFun u := (S u).left x0
  map_one' := by simp
  map_mul' u v := by
    rw [Subgroup.coe_mul, wreath_hom_left_mul_cocycle S hS, hx _ (U.inv_mem u.2)]

theorem gr_res_apply (S : F →* gr_W X P) (hS : ∀ f : F, (S f).right = gr_rho f) (U : Subgroup F) (x0 : X)
    (hx : ∀ u ∈ U, u • x0 = x0) (u : U) : gr_res S hS U x0 hx u = (S u).left x0 := rfl
end

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
