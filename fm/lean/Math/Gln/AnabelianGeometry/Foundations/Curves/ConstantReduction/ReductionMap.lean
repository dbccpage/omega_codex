import Mathlib

noncomputable section

namespace PadicSections
namespace G

open scoped TensorProduct

theorem exists_subring_reduction_hom (k Om : Type) [Field k] [Field Om] [Algebra k Om] (O : ValuationSubring Om)
    (hkO : ∀ c : k, algebraMap k Om c ∈ O)
    (L : Type) [Field L] [Algebra k L] [Algebra (IsLocalRing.ResidueField O) L]
    (hres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    (F : Type) [Field F] [Algebra Om F] [Algebra L F]
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i))) :
    ∃ (M : Subring F) (red : M →+* L),
      (∀ o : O, ∃ h : algebraMap Om F (o : Om) ∈ M,
        red ⟨_, h⟩ = algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O o)) ∧
      (∀ a : L, ∃ h : algebraMap L F a ∈ M, red ⟨_, h⟩ = a) := by
  classical
  let iKO : Algebra k O := ((algebraMap k Om).codRestrict O.toSubring hkO).toAlgebra
  let iKF : Algebra k F := ((algebraMap L F).comp (algebraMap k L)).toAlgebra
  let fO : O →ₐ[k] F :=
    { toRingHom := (algebraMap Om F).comp (algebraMap O Om)
      commutes' := fun c => hc c }
  let fL : L →ₐ[k] F :=
    { toRingHom := algebraMap L F
      commutes' := fun _ => rfl }
  let φ : O ⊗[k] L →ₐ[k] F := Algebra.TensorProduct.lift fO fL (fun _ _ => Commute.all _ _)
  let ρ : O →ₐ[k] L :=
    { toRingHom := (algebraMap (IsLocalRing.ResidueField O) L).comp (IsLocalRing.residue O)
      commutes' := fun c => hres c (hkO c) }
  let rT : O ⊗[k] L →ₐ[k] L := Algebra.TensorProduct.lift ρ (AlgHom.id k L)
    (fun _ _ => Commute.all _ _)
  have hsmul : ∀ (o : O) (t : O ⊗[k] L), φ (o • t) = fO o * φ t := by
    intro o t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a l =>
      rw [TensorProduct.smul_tmul']
      simp only [φ, Algebra.TensorProduct.lift_tmul, smul_eq_mul, map_mul, mul_assoc]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
  let b := Module.Basis.ofVectorSpace k L
  let bT := Algebra.TensorProduct.basis O b
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have hli' := hli _ b b.linearIndependent
    rw [linearIndependent_iff] at hli'
    have key := hli' ((bT.repr t).mapRange (algebraMap O Om) (map_zero _)) ?_
    · have : bT.repr t = 0 := by
        ext i
        have := congr_arg (fun l => l i) key
        simpa using this
      simpa using this
    · rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap L F (b i)) (fun _ => zero_smul _ _)]
      have e := congr_arg φ (bT.linearCombination_repr t)
      rw [ht, Finsupp.linearCombination_apply, map_finsuppSum] at e
      rw [← e]
      refine Finsupp.sum_congr (fun i _ => ?_)
      rw [hsmul, Algebra.smul_def]
      simp [bT, φ, fL, Algebra.TensorProduct.basis_apply]
      left; rfl
  let e := AlgEquiv.ofInjective φ hinj
  refine ⟨φ.range.toSubring, (rT.toRingHom.comp e.symm.toRingEquiv.toRingHom), ?_, ?_⟩
  · intro o
    have hm : algebraMap Om F (o : Om) ∈ φ.range.toSubring := ⟨o ⊗ₜ 1, by simp [φ]; rfl⟩
    refine ⟨hm, ?_⟩
    have : e.symm ⟨_, hm⟩ = o ⊗ₜ 1 := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      simp [e, φ]; rfl
    simp only [RingHom.comp_apply]
    change rT (e.symm ⟨_, hm⟩) = _
    rw [this]
    simp [rT, ρ]
  · intro a
    have hm : algebraMap L F a ∈ φ.range.toSubring := ⟨1 ⊗ₜ a, by simp [φ, fL]⟩
    refine ⟨hm, ?_⟩
    have : e.symm ⟨_, hm⟩ = 1 ⊗ₜ a := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      simp [e, φ, fL]
    simp only [RingHom.comp_apply]
    change rT (e.symm ⟨_, hm⟩) = _
    rw [this]
    simp [rT]

end G
end PadicSections
