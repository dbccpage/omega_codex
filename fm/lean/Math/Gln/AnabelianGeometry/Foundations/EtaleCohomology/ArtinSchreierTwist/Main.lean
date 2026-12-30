import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.BaseChange
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.FibreDuality
noncomputable section
open Classical Polynomial TensorProduct
namespace PadicSections.G.PurityGeneralLinear
open HE FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution InertiaValues ExceptionalParameters BaseChange₂ FibreDuality
theorem artinSchreierTwist_five_of_different (hD : ProductFormulaTraceTheory.DifferentInCovers) (hP : Pts) (hR : Rst) (u0 : U0) (wg : LFunctionRootPoleBounds) (ws : CompleteLFunctionSymmetry) : F5 := by
  intro ka kb _ _ _ l _ A _ _ _ R f ψ io hB hA hf hN hψ
  have := hB.1
  have := hB.2.1
  have := IsAlgClosure.isAlgClosed ka (K := kb)
  have fi := ExceptionalParameters.fin2 (ρ := R.ρ) (ψ := ψ.compAddMonoidHom (algebraMap ka kb).toAddMonoidHom) (f := algebraMap A _ f) hD hB.2.2 hf.1 hψ
    (S := {V | ¬ ∀ x : A, algebraMap A _ x ∈ V.1}) ((CentredValuation.finite_places_not_centred_off_zero_locus hf.1 hA).subset fun V v n => v n.1) (fun V v => by
      obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds ka _ hf.1).1 V
      obtain ⟨m, hm⟩ := (hf.2 V t ht).resolve_left v
      exact ⟨t, m, ht, hm⟩) kb
  refine ⟨fi.toFinset, fun e t he ht => ?_⟩
  obtain ⟨p, hp⟩ := CharP.exists ka
  have := Fact.mk (CharP.char_is_prime ka p)
  have : NeZero e := ⟨by omega⟩
  obtain ⟨k, _, _, _, hc⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra ka k), Finite k ∧ Nat.card k = Nat.card ka ^ e :=
    ⟨FiniteField.Extension ka p e, _, inferInstance, inferInstance, FiniteField.natCard_extension ka p e⟩
  have : FiniteDimensional ka k := .of_finite
  let j : k →ₐ[ka] kb := IsAlgClosed.lift
  let := j.toRingHom.toAlgebra
  have : IsScalarTower ka k kb := .of_algebraMap_eq fun c => (j.commutes c).symm
  obtain ⟨τ, rfl⟩ := InertiaValues.root (ka := k) (hc ▸ ht)
  obtain ⟨_, h1, h2⟩ := BaseChange₂.bc k hA hf.1
  obtain ⟨B, B', b1, b2, b3, b4, b5⟩ := FibreDuality.fib hP hR u0 wg ws (Algebra.TensorProduct.includeRight : A →ₐ[ka] k ⊗[ka] A)
    (Algebra.TensorProduct.includeRight_injective (algebraMap ka k).injective) (fun S a b x => by
      induction x with
      | zero => simp
      | add a b x y => exact add_mem x y
      | tmul u v => simpa using mul_mem (a u) (b v))
    (fun z => ⟨Algebra.TensorProduct.lift (Algebra.ofId k kb) z fun _ _ => .all _ _, by ext; simp⟩) hB
    ⟨inferInstance, ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ka) k⟩, fun z => hB.2.2 ((algebraMap ka k).injective (by simpa using z))⟩
    hA h1 h2 he hc R f ψ io hN.2.2.1 (hN.2.2.2 io) τ
  rw [hc, Nat.cast_pow] at b2 b3 b5
  refine ⟨B, B', b1, b2, b3, b4, fun n => ?_⟩
  rw [← Complex.ofReal_pow]
  refine b5 fun ⟨V, v, s, τ', x, y, z⟩ => n (fi.mem_toFinset.2 ⟨V, v, s, τ', x, y, ?_⟩)
  rw [z, aeval_algebraMap_apply, minpoly.aeval, map_zero]
end PadicSections.G.PurityGeneralLinear
