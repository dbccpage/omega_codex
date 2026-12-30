import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.CompositumAutomorphism
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.TranscendenceDegreeOne
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G
namespace LinearDisjointnessClosedField

open scoped TensorProduct

theorem phi_inj {ka A' Lb L' : Type} [Field ka] [Field A'] [Field Lb] [Field L'] [Algebra ka Lb]
    [Algebra ka A'] [Algebra A' L'] [Algebra ka L'] [IsScalarTower ka A' L'] (jL : Lb →ₐ[ka] L')
    (hli : ∀ (m : ℕ) (v : Fin m → Lb), LinearIndependent ka v →
      LinearIndependent A' (fun i => jL (v i))) :
    Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId A' L') jL (fun _ _ => Commute.all _ _)) := by
  set Φ := Algebra.TensorProduct.lift (Algebra.ofId A' L') jL (fun _ _ => Commute.all _ _)
  have hΦ : ∀ a b, Φ (a ⊗ₜ b) = algebraMap A' L' a * jL b := fun a b => by
    simp only [Φ, Algebra.TensorProduct.lift_tmul]
    rfl
  let b := Module.Basis.ofVectorSpace ka Lb
  let bT := Algebra.TensorProduct.basis A' b
  have hli' := GenBCStepAutB.linInd_all (jL : Lb →+* L') hli b b.linearIndependent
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


theorem exists_hom2 {ka A1 A2 Lb L1 L2 : Type} [Field ka] [Field A1] [Field A2] [Field Lb] [Field L1]
    [Field L2] [Algebra ka Lb] [Algebra A1 L1] [Algebra A2 L2]
    (io1 : ka →+* A1) (io2 : ka →+* A2) (j1 : Lb →+* L1) (j2 : Lb →+* L2)
    (hc1 : ∀ c : ka, j1 (algebraMap ka Lb c) = algebraMap A1 L1 (io1 c))
    (hc2 : ∀ c : ka, j2 (algebraMap ka Lb c) = algebraMap A2 L2 (io2 c))
    (htop1 : IntermediateField.adjoin A1 (Set.range j1) = ⊤)
    (hli1 : ∀ (m : ℕ) (v : Fin m → Lb), LinearIndependent ka v →
      LinearIndependent A1 (fun i => j1 (v i)))
    (hli2 : ∀ (m : ℕ) (v : Fin m → Lb), LinearIndependent ka v →
      LinearIndependent A2 (fun i => j2 (v i)))
    (γ : A1 ≃+* A2) (hγ : ∀ c, γ (io1 c) = io2 c) :
    ∃ σ : L1 →+* L2, (∀ a, σ (algebraMap A1 L1 a) = algebraMap A2 L2 (γ a)) ∧ ∀ x, σ (j1 x) = j2 x := by
  let _ : Algebra ka A1 := io1.toAlgebra
  let _ : Algebra ka A2 := io2.toAlgebra
  let _ : Algebra ka L1 := ((algebraMap A1 L1).comp io1).toAlgebra
  let _ : Algebra ka L2 := ((algebraMap A2 L2).comp io2).toAlgebra
  have : IsScalarTower ka A1 L1 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower ka A2 L2 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let j1a : Lb →ₐ[ka] L1 := { toRingHom := j1, commutes' := hc1 }
  let j2a : Lb →ₐ[ka] L2 := { toRingHom := j2, commutes' := hc2 }
  let Φ1 := Algebra.TensorProduct.lift (Algebra.ofId A1 L1) j1a (fun _ _ => Commute.all _ _)
  let Φ2 := Algebra.TensorProduct.lift (Algebra.ofId A2 L2) j2a (fun _ _ => Commute.all _ _)
  have hinj1 : Function.Injective Φ1 := phi_inj j1a hli1
  have hinj2 : Function.Injective Φ2 := phi_inj j2a hli2
  have hΦ1 : ∀ a b, Φ1 (a ⊗ₜ b) = algebraMap A1 L1 a * j1 b := fun a b => by
    simp only [Φ1, Algebra.TensorProduct.lift_tmul]
    rfl
  have hΦ2 : ∀ a b, Φ2 (a ⊗ₜ b) = algebraMap A2 L2 a * j2 b := fun a b => by
    simp only [Φ2, Algebra.TensorProduct.lift_tmul]
    rfl
  let γa : A1 ≃ₐ[ka] A2 := AlgEquiv.ofRingEquiv (f := γ) hγ
  let T : A1 ⊗[ka] Lb ≃ₐ[ka] A2 ⊗[ka] Lb := Algebra.TensorProduct.congr γa AlgEquiv.refl
  have hT : ∀ a b, T (a ⊗ₜ b) = γ a ⊗ₜ b := fun a b => rfl
  let Φ1' := AlgEquiv.ofInjective Φ1 hinj1
  have hle : Algebra.adjoin A1 (Set.range j1) ≤ Φ1.range := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, by show Φ1 (1 ⊗ₜ x) = j1 x; rw [hΦ1, map_one, one_mul]⟩
  have : IsFractionRing Φ1.range L1 := IsFractionRing.of_field _ _ (fun z => by
    have hz : z ∈ IntermediateField.adjoin A1 (Set.range j1) := htop1 ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨r, hle hr⟩, ⟨s, hle hs⟩, rfl⟩)
  let g : Φ1.range →+* L2 :=
    (Φ2 : A2 ⊗[ka] Lb →+* L2).comp ((T : A1 ⊗[ka] Lb →+* A2 ⊗[ka] Lb).comp (Φ1'.symm : Φ1.range →+* A1 ⊗[ka] Lb))
  have hg : Function.Injective g := hinj2.comp (T.injective.comp Φ1'.symm.injective)
  have hval : ∀ t, algebraMap Φ1.range L1 (Φ1' t) = Φ1 t := fun t => by
    show ((Φ1' t : Φ1.range) : L1) = Φ1 t
    exact AlgEquiv.ofInjective_apply Φ1 hinj1 t
  have hgv : ∀ t, g (Φ1' t) = Φ2 (T t) := fun t => by
    show Φ2 (T (Φ1'.symm (Φ1' t))) = _
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨IsFractionRing.lift (K := L1) hg, ?_, ?_⟩
  · intro a
    have e : algebraMap A1 L1 a = algebraMap Φ1.range L1 (Φ1' (a ⊗ₜ 1)) := by
      rw [hval, hΦ1, map_one, mul_one]
    rw [e, IsFractionRing.lift_algebraMap, hgv, hT, hΦ2, map_one, mul_one]
  · intro x
    have e : j1 x = algebraMap Φ1.range L1 (Φ1' (1 ⊗ₜ x)) := by
      rw [hval, hΦ1, map_one, one_mul]
    rw [e, IsFractionRing.lift_algebraMap, hgv, hT, map_one, hΦ2, map_one, one_mul]


theorem iso2 {ka A1 A2 Lb L1 L2 : Type} [Field ka] [Field A1] [Field A2] [Field Lb] [Field L1]
    [Field L2] [Algebra ka Lb] [Algebra A1 L1] [Algebra A2 L2]
    (io1 : ka →+* A1) (io2 : ka →+* A2) (j1 : Lb →+* L1) (j2 : Lb →+* L2)
    (hc1 : ∀ c : ka, j1 (algebraMap ka Lb c) = algebraMap A1 L1 (io1 c))
    (hc2 : ∀ c : ka, j2 (algebraMap ka Lb c) = algebraMap A2 L2 (io2 c))
    (htop1 : IntermediateField.adjoin A1 (Set.range j1) = ⊤)
    (htop2 : IntermediateField.adjoin A2 (Set.range j2) = ⊤)
    (hli1 : ∀ (m : ℕ) (v : Fin m → Lb), LinearIndependent ka v →
      LinearIndependent A1 (fun i => j1 (v i)))
    (hli2 : ∀ (m : ℕ) (v : Fin m → Lb), LinearIndependent ka v →
      LinearIndependent A2 (fun i => j2 (v i)))
    (γ : A1 ≃+* A2) (hγ : ∀ c, γ (io1 c) = io2 c) :
    ∃ e : L1 ≃+* L2, (∀ a, e (algebraMap A1 L1 a) = algebraMap A2 L2 (γ a)) ∧ ∀ x, e (j1 x) = j2 x := by
  obtain ⟨σ, hσa, hσj⟩ := exists_hom2 io1 io2 j1 j2 hc1 hc2 htop1 hli1 hli2 γ hγ
  have hγ' : ∀ c, γ.symm (io2 c) = io1 c := fun c => by rw [RingEquiv.symm_apply_eq, hγ]
  obtain ⟨τ, hτa, hτj⟩ := exists_hom2 io2 io1 j2 j1 hc2 hc1 htop2 hli2 hli1 γ.symm hγ'
  have e1 : τ.comp σ = RingHom.id L1 :=
    GenBCStepAutA.uniq j1 htop1 _ _ (fun a => by simp [hσa, hτa]) (fun a => by simp [hσj, hτj])
  have e2 : σ.comp τ = RingHom.id L2 :=
    GenBCStepAutA.uniq j2 htop2 _ _ (fun a => by simp [hσa, hτa]) (fun a => by simp [hσj, hτj])
  exact ⟨RingEquiv.ofRingHom σ τ e2 e1, hσa, hσj⟩

theorem linearIndependent_of_closed_constants {k' KK L₁ Sf : Type} [Field k'] [Field KK] [Field L₁] [Field Sf] [Algebra k' L₁]
    [Algebra KK Sf] [IsAlgClosed k'] (io : k' →+* KK) (jL : L₁ →+* Sf)
    (hc : ∀ c : k', jL (algebraMap k' L₁ c) = algebraMap KK Sf (io c)) (hL : B.IsFunField k' L₁)
    (t : L₁) (ht : Transcendental KK (jL t)) :
    ∀ (m : ℕ) (v : Fin m → L₁), LinearIndependent k' v → LinearIndependent KK (fun i => jL (v i)) := by
  let _ : Algebra k' KK := io.toAlgebra
  have hc' : ∀ c : k', jL (algebraMap k' L₁ c) = algebraMap KK Sf (algebraMap k' KK c) := hc
  have htk : Transcendental k' t := by
    rintro ⟨p, hp0, hpt⟩
    apply ht
    refine ⟨p.map (algebraMap k' KK), (Polynomial.map_ne_zero_iff io.injective).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e : (algebraMap KK Sf).comp (algebraMap k' KK) = jL.comp (algebraMap k' L₁) := by
      ext c; exact (hc' c).symm
    rw [e, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpt, map_zero]
  obtain ⟨-, ⟨x, -, hxalg⟩, -⟩ := hL
  have halg := TranscendenceDegreeOne₂.alg_of_fun x t hxalg htk
  exact LinearDisjointOverAlgClosed.lin_disj jL hc' t ht halg

end LinearDisjointnessClosedField
end G
end PadicSections
