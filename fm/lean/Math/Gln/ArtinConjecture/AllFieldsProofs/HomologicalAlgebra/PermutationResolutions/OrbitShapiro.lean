import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.PermutationResolutions.Defs
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.AcyclicModules.MackeyInduction

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.OrbitShapiro₂

open CategoryTheory Limits TensorProduct Representation ArtinAllFieldsProofs.Dim ArtinAllFieldsLemmas.MackeyInductionAcyclic

variable {Γ X A : Type} [Group Γ] [AddCommGroup A] (ρX : Γ →* Equiv.Perm X)
  (ρ : Representation ℤ Γ A) (x0 : X)

abbrev resStab : Representation ℤ (stabOf ρX x0) A := ρ.comp (stabOf ρX x0).subtype

theorem permRep_single (g : Γ) (x : X) (r : ℤ) :
    permRep ρX g (Finsupp.single x r) = Finsupp.single (ρX g x) r :=
  Finsupp.mapDomain_single

theorem act_tmul (g : Γ) (x : X) (r : ℤ) (a : A) :
    (permRep ρX).tprod ρ g (Finsupp.single x r ⊗ₜ[ℤ] a) =
      Finsupp.single (ρX g x) r ⊗ₜ[ℤ] ρ g a := by
  rw [Representation.tprod_apply, TensorProduct.map_tmul, permRep_single]

def fwdFun (h : Γ) : A →ₗ[ℤ] (X →₀ ℤ) ⊗[ℤ] A :=
  (TensorProduct.mk ℤ (X →₀ ℤ) A (Finsupp.single (ρX h⁻¹ x0) 1)) ∘ₗ ρ h⁻¹

theorem fwdFun_stabilizer_mul (s : stabOf ρX x0) (h : Γ) (a : A) :
    fwdFun ρX ρ x0 ((stabOf ρX x0).subtype s * h) (resStab ρX ρ x0 s a) =
      fwdFun ρX ρ x0 h a := by
  have hs : ρX (s : Γ)⁻¹ x0 = x0 := ((stabOf ρX x0).inv_mem s.2 :)
  change Finsupp.single (ρX ((s : Γ) * h)⁻¹ x0) (1 : ℤ) ⊗ₜ[ℤ] ρ ((s : Γ) * h)⁻¹ (ρ (s : Γ) a) =
    Finsupp.single (ρX h⁻¹ x0) (1 : ℤ) ⊗ₜ[ℤ] ρ h⁻¹ a
  rw [mul_inv_rev, map_mul ρX, Equiv.Perm.mul_apply, hs, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel_right]

def fwd : IndV (stabOf ρX x0).subtype (resStab ρX ρ x0) →ₗ[ℤ] (X →₀ ℤ) ⊗[ℤ] A :=
  indLift _ _ (fwdFun ρX ρ x0) (fwdFun_stabilizer_mul ρX ρ x0)

theorem fwd_mk (h : Γ) (a : A) :
    fwd ρX ρ x0 (IndV.mk (stabOf ρX x0).subtype (resStab ρX ρ x0) h a) =
      Finsupp.single (ρX h⁻¹ x0) 1 ⊗ₜ[ℤ] ρ h⁻¹ a :=
  indLift_mk _ _ _ _ _ _

variable (c : X → Γ)

def bwd : (X →₀ ℤ) ⊗[ℤ] A →ₗ[ℤ] IndV (stabOf ρX x0).subtype (resStab ρX ρ x0) :=
  TensorProduct.lift (Finsupp.linearCombination ℤ fun x =>
    IndV.mk (stabOf ρX x0).subtype (resStab ρX ρ x0) (c x)⁻¹ ∘ₗ ρ (c x)⁻¹)

theorem shapiroBackward_tmul (x : X) (a : A) :
    bwd ρX ρ x0 c (Finsupp.single x 1 ⊗ₜ[ℤ] a) =
      IndV.mk (stabOf ρX x0).subtype (resStab ρX ρ x0) (c x)⁻¹ (ρ (c x)⁻¹ a) := by
  change (Finsupp.linearCombination ℤ fun x =>
    IndV.mk (stabOf ρX x0).subtype (resStab ρX ρ x0) (c x)⁻¹ ∘ₗ ρ (c x)⁻¹)
      (Finsupp.single x 1) a = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

theorem shapiroForward_backward (hc : ∀ x, ρX (c x) x0 = x) (v : (X →₀ ℤ) ⊗[ℤ] A) :
    fwd ρX ρ x0 (bwd ρX ρ x0 c v) = v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | tmul u a =>
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => rw [add_tmul, map_add, map_add, hu, hw]
    | single x r =>
      have e : Finsupp.single x r ⊗ₜ[ℤ] a = Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] (r • a) := by
        rw [← TensorProduct.smul_tmul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e, shapiroBackward_tmul, fwd_mk, inv_inv, hc, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
        map_one]
      rfl

theorem shapiroBackward_forward (hc : ∀ x, ρX (c x) x0 = x)
    (v : IndV (stabOf ρX x0).subtype (resStab ρX ρ x0)) :
    bwd ρX ρ x0 c (fwd ρX ρ x0 v) = v := by
  induction v using indV_induction with
  | h0 => simp
  | hadd v w hv hw => rw [map_add, map_add, hv, hw]
  | hmk h a =>
    rw [fwd_mk, shapiroBackward_tmul]
    have hm : (c (ρX h⁻¹ x0))⁻¹ * h⁻¹ ∈ stabOf ρX x0 := by
      change ρX ((c (ρX h⁻¹ x0))⁻¹ * h⁻¹) x0 = x0
      rw [map_mul, Equiv.Perm.mul_apply, map_inv, Equiv.Perm.inv_eq_iff_eq]
      exact (hc _).symm
    have := mk_mul (stabOf ρX x0).subtype (resStab ρX ρ x0) ⟨_, hm⟩ h a
    simpa [resStab, mul_assoc, Module.End.mul_apply] using this

def indEquiv (hc : ∀ x, ρX (c x) x0 = x) :
    ((resStab ρX ρ x0).ind (stabOf ρX x0).subtype).Equiv ((permRep ρX).tprod ρ) :=
  Representation.Equiv.mk
    { fwd ρX ρ x0 with
      invFun := bwd ρX ρ x0 c
      left_inv := shapiroBackward_forward ρX ρ x0 c hc
      right_inv := shapiroForward_backward ρX ρ x0 c hc }
    fun g => by
      refine IndV.hom_ext _ _ fun h => LinearMap.ext fun a => ?_
      change fwd ρX ρ x0 ((resStab ρX ρ x0).ind (stabOf ρX x0).subtype g
          (IndV.mk (stabOf ρX x0).subtype (resStab ρX ρ x0) h a)) =
        (permRep ρX).tprod ρ g
          (fwd ρX ρ x0 (IndV.mk (stabOf ρX x0).subtype (resStab ρX ρ x0) h a))
      rw [ind_mk, fwd_mk, fwd_mk, act_tmul]
      simp [mul_inv_rev, Equiv.Perm.mul_apply, Module.End.mul_apply]

theorem vanishes_orbit (hc : ∀ x, ρX (c x) x0 = x) (b : ℕ)
    (hS : Vanishes (ρ.comp (stabOf ρX x0).subtype) b) :
    Vanishes ((permRep ρX).tprod ρ) b := by
  classical
  intro i hi
  exact (hS i hi).of_iso ((groupHomology.functor ℤ Γ i).mapIso
      (Rep.mkIso (indEquiv ρX ρ x0 c hc)).symm ≪≫
    groupHomology.indIso (S := stabOf ρX x0) (Rep.of (resStab ρX ρ x0)) i)

end ArtinAllFieldsLemmas.OrbitShapiro₂

theorem ArtinAllFieldsProofs.Dim.actOrbit_holds : ArtinAllFieldsProofs.Dim.ActOrbit := by
  unfold ArtinAllFieldsProofs.Dim.ActOrbit
  intro Γ X A _ _ ρX ρ b x0 htr hS
  exact ArtinAllFieldsLemmas.OrbitShapiro₂.vanishes_orbit ρX ρ x0 (fun x => (htr x).choose)
    (fun x => (htr x).choose_spec) b hS
