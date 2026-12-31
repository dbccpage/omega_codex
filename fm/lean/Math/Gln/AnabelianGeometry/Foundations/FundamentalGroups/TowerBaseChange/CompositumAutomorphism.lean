import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.TwistedTensorMap

noncomputable section

namespace PadicSections.G
namespace GenBCStepAutB

open scoped TensorProduct
open GenBCStepAutA

theorem linInd_all {ka A' Lb L' : Type} [Field ka] [Field A'] [Field Lb] [Field L'] [Algebra ka Lb]
    [Algebra A' L'] (jL : Lb →+* L')
    (hli : ∀ (m : ℕ) (v : Fin m → Lb), LinearIndependent ka v →
      LinearIndependent A' (fun i => jL (v i)))
    {ι : Type} (v : ι → Lb) (hv : LinearIndependent ka v) :
    LinearIndependent A' (fun i => jL (v i)) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  have h0 : LinearIndependent ka (fun k : Fin s.card => v (s.equivFin.symm k)) :=
    (hv.comp (Subtype.val : s → ι) Subtype.val_injective).comp _ s.equivFin.symm.injective
  have h1 := (hli s.card _ h0).comp s.equivFin s.equivFin.injective
  convert h1 using 1
  funext i
  simp

theorem exists_hom {ka A' Lb L' : Type} [Field ka] [Field A'] [Field Lb] [Field L'] [Algebra ka Lb]
    [Algebra ka A'] [Algebra A' L'] (jL : Lb →+* L')
    (hc : ∀ c : ka, jL (algebraMap ka Lb c) = algebraMap A' L' (algebraMap ka A' c))
    (htop : IntermediateField.adjoin A' (Set.range jL) = ⊤)
    (hli : ∀ (m : ℕ) (v : Fin m → Lb), LinearIndependent ka v →
      LinearIndependent A' (fun i => jL (v i)))
    (τ τ' : ka →+* ka) (γ : A' ≃+* A') (θ : Lb ≃+* Lb)
    (hA : ∀ c, γ (algebraMap ka A' c) = algebraMap ka A' (τ c))
    (hB : ∀ c, θ (algebraMap ka Lb c) = algebraMap ka Lb (τ c))
    (hA' : ∀ c, γ.symm (algebraMap ka A' c) = algebraMap ka A' (τ' c))
    (hB' : ∀ c, θ.symm (algebraMap ka Lb c) = algebraMap ka Lb (τ' c)) :
    ∃ σ : L' →+* L', (∀ a, σ (algebraMap A' L' a) = algebraMap A' L' (γ a)) ∧
      ∀ x, σ (jL x) = jL (θ x) := by
  let _ : Algebra ka L' := ((algebraMap A' L').comp (algebraMap ka A')).toAlgebra
  have : IsScalarTower ka A' L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let jA : Lb →ₐ[ka] L' := { toRingHom := jL, commutes' := hc }
  let Φ : A' ⊗[ka] Lb →ₐ[A'] L' :=
    Algebra.TensorProduct.lift (Algebra.ofId A' L') jA (fun _ _ => Commute.all _ _)
  have hΦ : ∀ a b, Φ (a ⊗ₜ b) = algebraMap A' L' a * jL b := fun a b => by
    simp only [Φ, Algebra.TensorProduct.lift_tmul]
    rfl
  let b := Module.Basis.ofVectorSpace ka Lb
  let bT := Algebra.TensorProduct.basis A' b
  have hli' := linInd_all jL hli b b.linearIndependent
  have hinj : Function.Injective Φ := by
    intro x y hxy
    apply bT.repr.injective
    have key : ∀ z, Φ z = Finsupp.linearCombination A' (fun i => jL (b i)) (bT.repr z) := by
      intro z
      conv_lhs => rw [← bT.linearCombination_repr z]
      rw [show (Φ : _ → L') = Φ.toLinearMap from rfl, Finsupp.apply_linearCombination]
      have hf : (⇑Φ.toLinearMap ∘ ⇑bT) = fun i => jL (b i) := by
        funext i
        simp [bT, Algebra.TensorProduct.basis_apply, hΦ]
      rw [hf]
    rw [key, key] at hxy
    exact hli' hxy
  let Φ' := AlgEquiv.ofInjective Φ hinj
  have hle : Algebra.adjoin A' (Set.range jL) ≤ Φ.range := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, by show Φ (1 ⊗ₜ x) = jL x; rw [hΦ, map_one, one_mul]⟩
  have : IsFractionRing Φ.range L' := IsFractionRing.of_field _ _ (fun z => by
    have hz : z ∈ IntermediateField.adjoin A' (Set.range jL) := htop ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨r, hle hr⟩, ⟨s, hle hs⟩, rfl⟩)
  have hA2 : ∀ c, (γ : A' →+* A') (algebraMap ka A' c) = algebraMap ka A' (τ c) := hA
  have hB2 : ∀ c, (θ : Lb →+* Lb) (algebraMap ka Lb c) = algebraMap ka Lb (τ c) := hB
  have hA3 : ∀ c, (γ.symm : A' →+* A') (algebraMap ka A' c) = algebraMap ka A' (τ' c) := hA'
  have hB3 : ∀ c, (θ.symm : Lb →+* Lb) (algebraMap ka Lb c) = algebraMap ka Lb (τ' c) := hB'
  let tw := twHom τ (γ : A' →+* A') (θ : Lb →+* Lb) hA2 hB2
  have htw : Function.Injective tw :=
    (twHom_left_inv τ τ' (γ : A' →+* A') (γ.symm : A' →+* A') (θ : Lb →+* Lb) (θ.symm : Lb →+* Lb)
      hA2 hB2 hA3 hB3
      (fun a => γ.symm_apply_apply a) (fun b => θ.symm_apply_apply b)).injective
  let g : Φ.range →+* L' := Φ.toRingHom.comp (tw.comp Φ'.symm.toAlgHom.toRingHom)
  have hg : Function.Injective g := hinj.comp (htw.comp Φ'.symm.injective)
  have hval : ∀ t, algebraMap Φ.range L' (Φ' t) = Φ t := fun t => by
    show ((Φ' t : Φ.range) : L') = Φ t
    exact AlgEquiv.ofInjective_apply Φ hinj t
  have hgv : ∀ t, g (Φ' t) = Φ (tw t) := fun t => by
    show Φ (tw (Φ'.symm (Φ' t))) = _
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨IsFractionRing.lift (K := L') hg, ?_, ?_⟩
  · intro a
    have e : algebraMap A' L' a = algebraMap Φ.range L' (Φ' (a ⊗ₜ 1)) := by
      rw [hval, hΦ, map_one, mul_one]
    rw [e, IsFractionRing.lift_algebraMap, hgv]
    simp only [tw]
    rw [twHom_tmul, hΦ]
    simp
  · intro x
    have e : jL x = algebraMap Φ.range L' (Φ' (1 ⊗ₜ x)) := by
      rw [hval, hΦ, map_one, one_mul]
    rw [e, IsFractionRing.lift_algebraMap, hgv]
    simp only [tw]
    rw [twHom_tmul, hΦ]
    simp

end GenBCStepAutB
end PadicSections.G
