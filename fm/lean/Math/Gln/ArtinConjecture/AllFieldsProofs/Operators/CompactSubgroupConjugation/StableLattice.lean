import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.AdelicOperators
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open Matrix

namespace ArtinAllFieldsProofs.CompactConjugateIntegral

variable {F : Type} [Field F] (O : ValuationSubring F) [IsPrincipalIdealRing O] {M : ℕ}

def stableIntegralLattice (H : Subgroup (GL (Fin M) F)) : Submodule O (Fin M → O) where
  carrier := {z | ∀ h ∈ H, ∀ i, ((h : GL (Fin M) F).val *ᵥ fun k => (z k : F)) i ∈ O}
  zero_mem' := by
    intro h _ i
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero]
    rw [show (fun _ : Fin M => (0 : F)) = 0 from rfl, mulVec_zero]
    exact O.zero_mem
  add_mem' := by
    intro z z' hz hz' h m i
    have e : (fun k => ((z + z') k : F)) = (fun k => (z k : F)) + fun k => (z' k : F) := by
      funext k; simp
    rw [e, mulVec_add]
    exact add_mem (hz h m i) (hz' h m i)
  smul_mem' := by
    intro a z hz h m i
    have e : (fun k => ((a • z) k : F)) = (a : F) • fun k => (z k : F) := by
      funext k; simp
    rw [e, mulVec_smul]
    simpa using mul_mem a.2 (hz h m i)

theorem exists_conj (H : Subgroup (GL (Fin M) F)) (a : O) (a0 : a ≠ 0)
    (bd : ∀ h ∈ H, ∀ i j, (a : F) * (h : GL (Fin M) F).val i j ∈ O) :
    ∃ c : GL (Fin M) F, ∀ h ∈ H, ∀ i j, (c⁻¹ * h * c).val i j ∈ O := by
  classical
  set L := stableIntegralLattice O H with hL
  have hA : ∀ e : Fin M → O, a • e ∈ L := by
    intro e h m i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
    refine sum_mem fun k _ => ?_
    rw [show (h : GL (Fin M) F).val i k * ((a : F) * (e k : F)) = ((a : F) * (h : GL (Fin M) F).val i k) * (e k : F) by ring]
    exact mul_mem (bd h m i k) (e k).2
  have stab : ∀ h ∈ H, ∀ z ∈ L, ∃ z' ∈ L, (fun k => (z' k : F)) = (h : GL (Fin M) F).val *ᵥ fun k => (z k : F) := by
    intro h m z hz
    refine ⟨fun k => ⟨_, hz h m k⟩, ?_, rfl⟩
    intro h' m' i
    simp only
    rw [show (fun k => (((h : GL (Fin M) F).val *ᵥ fun k => (z k : F)) k)) = (h : GL (Fin M) F).val *ᵥ fun k => (z k : F) from rfl,
      mulVec_mulVec, ← Units.val_mul]
    exact hz (h' * h) (mul_mem m' m) i
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun O (Fin M)) L
  have hn : n = M := by
    have e1 : Module.finrank O L = n := by simpa using Module.finrank_eq_card_basis b
    have h1 : Module.finrank O L ≤ M := by simpa using Submodule.finrank_le L
    let f : (Fin M → O) →ₗ[O] L :=
      { toFun := fun e => ⟨a • e, hA e⟩
        map_add' := fun e e' => by ext; simp [mul_add]
        map_smul' := fun r e => Subtype.ext (funext fun k => by
          simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring) }
    have inj : Function.Injective f := fun e e' h => by
      have : a • e = a • e' := congrArg Subtype.val h
      exact smul_right_injective _ a0 this
    have h2 : M ≤ Module.finrank O L := by simpa using LinearMap.finrank_le_finrank_of_injective inj
    omega
  subst hn
  let C : Matrix (Fin n) (Fin n) F := Matrix.of fun i k => (((b k : L) : Fin n → O) i : F)
  have hC : ∀ i k, C i k = (((b k : L) : Fin n → O) i : F) := fun _ _ => rfl
  have col : ∀ w : L, ∀ i, ∑ k, C i k * (b.repr w k : F) = ((w : Fin n → O) i : F) := by
    intro w i
    have e : ((w : Fin n → O) i) = ∑ k, b.repr w k * ((b k : L) : Fin n → O) i := by
      have e := congrArg (fun x : L => (x : Fin n → O) i) (b.sum_repr w)
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
      exact e.symm
    rw [e]
    push_cast
    simp only [hC, mul_comm]
  let X : Matrix (Fin n) (Fin n) F := Matrix.of fun k i => (b.repr ⟨a • Pi.single i 1, hA _⟩ k : F)
  have CX : C * X = (a : F) • (1 : Matrix (Fin n) (Fin n) F) := by
    ext i l
    rw [mul_apply]
    simp only [X, of_apply]
    rw [col]
    simp only [Pi.single_apply, one_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    split_ifs <;> simp_all
  have hdet : C.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det CX
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact a0 (by exact_mod_cast (pow_eq_zero_iff (n := Fintype.card (Fin n)) (by
      intro hc; simp [Fintype.card_fin] at hc; subst hc; simp at this)).1 this.symm)
  refine ⟨.mkOfDetNeZero C hdet, fun h m i j => ?_⟩
  choose z' hz' ez' using fun l => stab h m _ (b l).2
  let A : Matrix (Fin n) (Fin n) F := Matrix.of fun k l => (b.repr ⟨z' l, hz' l⟩ k : F)
  have CA : C * A = (h : GL (Fin n) F).val * C := by
    ext i l
    rw [mul_apply]
    simp only [A, of_apply]
    rw [col]
    simp only
    rw [congrFun (ez' l) i]
    simp [mulVec, dotProduct, mul_apply, hC]
  set c := GeneralLinearGroup.mkOfDetNeZero C hdet with hc
  have cv : c.val = C := rfl
  have e : (c⁻¹ * h * c).val = A := by
    calc (c⁻¹ * h * c).val = c⁻¹.val * ((h : GL (Fin n) F).val * c.val) := by rw [Units.val_mul, Units.val_mul, mul_assoc]
      _ = c⁻¹.val * (c.val * A) := by rw [cv, CA]
      _ = A := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [e]
  simp [A]

end ArtinAllFieldsProofs.CompactConjugateIntegral
