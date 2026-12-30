import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.TensorIsField
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.Periodic

namespace PadicSections
namespace G
namespace ChebotarevTwistMain

open scoped TensorProduct
open IntermediateField

private theorem frobPow {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F]
    [Algebra.IsAlgebraic K F] (a : ℕ) (x : F) :
    ((FiniteField.frobeniusAlgEquivOfAlgebraic K F) ^ a) x = x ^ (Fintype.card K ^ a) := by
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

private theorem finPow {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] (x : F)
    (hx : IsIntegral K x) : ∃ M, 1 ≤ M ∧ x ^ (Fintype.card K ^ M) = x := by
  have hfd : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional hx
  have hfin : Finite K⟮x⟯ := Module.finite_of_finite K
  have := Fintype.ofFinite K⟮x⟯
  have hcard : Fintype.card K⟮x⟯ = Fintype.card K ^ Module.finrank K K⟮x⟯ :=
    Module.card_eq_pow_finrank
  have h1 : (AdjoinSimple.gen K x) ^ Fintype.card K⟮x⟯ = AdjoinSimple.gen K x :=
    FiniteField.pow_card _
  have h2 := congrArg (fun y : K⟮x⟯ => (y : F)) h1
  simp only [SubmonoidClass.coe_pow, AdjoinSimple.coe_gen] at h2
  exact ⟨Module.finrank K K⟮x⟯, Module.finrank_pos, hcard ▸ h2⟩

private theorem powPow {F : Type} [Monoid F] (x : F) (Q : ℕ) (hx : x ^ Q = x) (j : ℕ) :
    x ^ (Q ^ j) = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, hx]

theorem cw1_main : FunctionFieldChebotarev.ConstantTwistExists := by
  intro ka E E₁ _ _ _ _ _ _ hE hfd hgal σ
  classical
  let _ : Algebra ka E₁ := ((algebraMap E E₁).comp (algebraMap ka E)).toAlgebra
  have : IsScalarTower ka E E₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcl := hE.2.2
  have := Fintype.ofFinite ka
  have hcf : Finite (algebraicClosure ka E₁) := ConstantFieldFinite.const_finite hcl
  have := Fintype.ofFinite (algebraicClosure ka E₁)
  have hclc : ∀ x : E₁, IsAlgebraic (algebraicClosure ka E₁) x →
      x ∈ Set.range (algebraMap (algebraicClosure ka E₁) E₁) := fun x hx =>
    ⟨⟨x, mem_algebraicClosure_iff.2
      (isIntegral_trans (A := algebraicClosure ka E₁) x hx.isIntegral).isAlgebraic⟩, rfl⟩
  have hT := ConstantTensorIsField.isField hclc
  obtain ⟨a, ha, hσa⟩ := ConstantFrobeniusPower.frob_pow hcl σ
  let c := algebraicClosure ka E₁
  let k := AlgebraicClosure c
  have : Algebra.IsAlgebraic ka k := Algebra.IsAlgebraic.trans ka c k
  have hq : Nat.card ka = Fintype.card ka := Nat.card_eq_fintype_card
  let incR : E₁ →ₐ[c] k ⊗[c] E₁ := Algebra.TensorProduct.includeRight
  have hgen : Algebra.adjoin k (Set.range incR) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => exact Subalgebra.zero_mem _
    | tmul x y =>
      have hxy : x ⊗ₜ[c] y = x • (1 ⊗ₜ[c] y : k ⊗[c] E₁) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hxy]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := ⇑incR) y)) x
    | add z w hz hw => exact Subalgebra.add_mem _ hz hw
  let φe := (FiniteField.frobeniusAlgEquivOfAlgebraic ka k) ^ a
  let σce := (FiniteField.frobeniusAlgEquivOfAlgebraic ka c) ^ a
  have hφ : ∀ x : k, φe x = x ^ (Fintype.card ka ^ a) := frobPow a
  have hσc : ∀ r : c, σce r = r ^ (Fintype.card ka ^ a) := frobPow a
  let φ : k →+* k := φe.toRingEquiv.toRingHom
  let σc : c →+* c := σce.toRingEquiv.toRingHom
  let σr : E₁ →+* E₁ := σ.toRingEquiv.toRingHom
  let φi : k →+* k := φe.symm.toRingEquiv.toRingHom
  let σci : c →+* c := σce.symm.toRingEquiv.toRingHom
  let σri : E₁ →+* E₁ := σ.symm.toRingEquiv.toRingHom
  have cφ : ∀ r, φ (algebraMap c k r) = algebraMap c k (σc r) := fun r => by
    change φe _ = algebraMap c k (σce r)
    rw [hφ, hσc, map_pow]
  have cσ : ∀ r, σr (algebraMap c E₁ r) = algebraMap c E₁ (σc r) := fun r => by
    change σ (r : E₁) = ((σce r : c) : E₁)
    rw [hσa _ (mem_algebraicClosure_iff.1 r.2), hσc, hq, SubmonoidClass.coe_pow]
  have cφi : ∀ r, φi (algebraMap c k r) = algebraMap c k (σci r) := fun r => by
    apply φe.injective
    have h := cφ (σce.symm r)
    change φe (algebraMap c k (σce.symm r)) = algebraMap c k (σce (σce.symm r)) at h
    change φe (φe.symm (algebraMap c k r)) = φe (algebraMap c k (σce.symm r))
    rw [AlgEquiv.apply_symm_apply, h, AlgEquiv.apply_symm_apply]
  have cσi : ∀ r, σri (algebraMap c E₁ r) = algebraMap c E₁ (σci r) := fun r => by
    apply σ.injective
    have h := cσ (σce.symm r)
    change σ (algebraMap c E₁ (σce.symm r)) = algebraMap c E₁ (σce (σce.symm r)) at h
    change σ (σ.symm (algebraMap c E₁ r)) = σ (algebraMap c E₁ (σce.symm r))
    rw [AlgEquiv.apply_symm_apply, h, AlgEquiv.apply_symm_apply]
  let ψf := TensorFrobeniusTwist.twistedTensorMap σc φ σr cφ cσ
  let ψb := TensorFrobeniusTwist.twistedTensorMap σci φi σri cφi cσi
  have hl : ∀ z, ψb (ψf z) = z := TensorFrobeniusTwist.twistedTensorMap_leftInverse σc σci φ φi σr σri cφ cσ cφi cσi
    (fun x => φe.symm_apply_apply x) (fun y => σ.symm_apply_apply y)
  have hr : ∀ z, ψf (ψb z) = z := TensorFrobeniusTwist.twistedTensorMap_leftInverse σci σc φi φ σri σr cφi cσi cφ cσ
    (fun x => φe.apply_symm_apply x) (fun y => σ.apply_symm_apply y)
  have hT1 : ∀ x : k, ψf (x ⊗ₜ 1) = φ x ⊗ₜ 1 := fun x => by
    rw [TensorFrobeniusTwist.twistedTensorMap_tmul, map_one]
  have hT2 : ∀ x : k, ψb (x ⊗ₜ 1) = φi x ⊗ₜ 1 := fun x => by
    rw [TensorFrobeniusTwist.twistedTensorMap_tmul, map_one]
  have hper : ∀ x : k, ∃ N, 1 ≤ N ∧ φ^[N] x = x := fun x => by
    obtain ⟨M, hM, hx⟩ := finPow x (Algebra.IsIntegral.isIntegral (R := ka) x)
    refine ⟨M, hM, ?_⟩
    have hfun : ⇑φ = fun x : k => x ^ (Fintype.card ka ^ a) := funext hφ
    rw [hfun, pow_iterate, ← pow_mul, mul_comm, pow_mul]
    exact powPow x _ hx a
  have hopos : 1 ≤ orderOf σ := orderOf_pos σ
  have hσo : ∀ y : E₁, σr^[orderOf σ] y = y := fun y => by
    change (⇑σ)^[orderOf σ] y = y
    rw [← AlgEquiv.coe_pow, pow_orderOf_eq_one]
    rfl
  letI fL : Field (k ⊗[c] E₁) :=
    { (Algebra.TensorProduct.instCommRing : CommRing (k ⊗[c] E₁)), hT.toField with }
  let ψ : (k ⊗[c] E₁) ≃+* (k ⊗[c] E₁) :=
    { toFun := ψf, invFun := ψb, left_inv := hl, right_inv := hr,
      map_mul' := ψf.map_mul, map_add' := ψf.map_add }
  refine ⟨{
    k := k
    L := (k ⊗[c] E₁)
    fk := inferInstance
    fL := fL
    akL := Algebra.TensorProduct.leftAlgebra
    aEL := incR.toRingHom.toAlgebra
    ac := inferInstance
    fun_field := ?_
    gen := ?_
    ps := ⟨ψ, ?_, ?_⟩
    o := orderOf σ
    a := a
    o_pos := hopos
    a_pos := ha
    frob := ?_
    orb := ?_
    res := ?_ }⟩
  · exact ConstantExtensionFunctionField.funField hE incR hgen
  · exact hgen
  · intro x
    refine ⟨φ x, ?_⟩
    change ψf (algebraMap k (k ⊗[c] E₁) x) = algebraMap k (k ⊗[c] E₁) (φ x)
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact hT1 x
  · intro x
    refine ⟨φi x, ?_⟩
    change ψb (algebraMap k (k ⊗[c] E₁) x) = algebraMap k (k ⊗[c] E₁) (φi x)
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact hT2 x
  · intro x
    change ψf (algebraMap k (k ⊗[c] E₁) x) = algebraMap k (k ⊗[c] E₁) (x ^ (Nat.card ka ^ a))
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hT1, hq]
    congr 1
    exact hφ x
  · intro z
    obtain ⟨N, hN, hz⟩ := TwistedFrobeniusPeriodic.periodic σc φ σr cφ cσ hper (orderOf σ) hopos hσo z
    exact TwistedFrobeniusPeriodic.orbit_finite ψf z N hN hz
  · intro s hs x
    change ψf^[s] (1 ⊗ₜ x) = 1 ⊗ₜ σ x
    rw [TwistedFrobeniusPeriodic.iter_tmul, Function.iterate_fixed (map_one φ)]
    congr 1
    change (⇑σ)^[s] x = σ x
    rw [← AlgEquiv.coe_pow, ← pow_mod_orderOf, hs, pow_mod_orderOf, pow_one]

end ChebotarevTwistMain

namespace FunctionFieldChebotarev

theorem chebotarev_twist_holds : ConstantTwistExists := ChebotarevTwistMain.cw1_main

end FunctionFieldChebotarev
end G
end PadicSections
