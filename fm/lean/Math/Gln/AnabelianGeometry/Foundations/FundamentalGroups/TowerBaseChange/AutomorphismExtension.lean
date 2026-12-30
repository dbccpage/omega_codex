import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.RestrictionReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.IndependenceFromTensorInjectivity

noncomputable section

namespace PadicSections.G
namespace GenBCOntoB

open B GenBCGlue
open scoped TensorProduct

theorem onto_core {ka A' Lb L' M Ω : Type} [Field ka] [Field A'] [Field Lb] [Field L'] [Field M]
    [Field Ω] [IsAlgClosed ka] [Algebra ka A'] [Algebra ka Lb] [Algebra A' L'] [Algebra Lb M]
    [Algebra L' Ω] [Normal L' Ω] [Algebra.IsIntegral Lb M]
    (jL : Lb →+* L') (j : M →+* Ω) (hj : ∀ x, j (algebraMap Lb M x) = algebraMap L' Ω (jL x))
    (hc : ∀ c, jL (algebraMap ka Lb c) = algebraMap A' L' (algebraMap ka A' c))
    (htop : IntermediateField.adjoin A' (Set.range jL) = ⊤)
    (hd : ∀ (m : ℕ) (v : Fin m → Lb), LinearIndependent ka v →
      LinearIndependent A' (fun i => jL (v i)))
    (τ : M ≃ₐ[Lb] M) : ∃ σ : Ω ≃ₐ[L'] Ω, ∀ a, σ (j a) = j (τ a) := by
  letI : Algebra ka M := ((algebraMap Lb M).comp (algebraMap ka Lb)).toAlgebra
  haveI : IsScalarTower ka Lb M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A' Ω := ((algebraMap L' Ω).comp (algebraMap A' L')).toAlgebra
  haveI : IsScalarTower A' L' Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra ka Ω := ((algebraMap A' Ω).comp (algebraMap ka A')).toAlgebra
  haveI : IsScalarTower ka A' Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra M Ω := j.toAlgebra
  haveI : IsScalarTower ka M Ω := IsScalarTower.of_algebraMap_eq (fun c => by
    show (algebraMap L' Ω) ((algebraMap A' L') (algebraMap ka A' c)) =
      j ((algebraMap Lb M) ((algebraMap ka Lb) c))
    rw [hj, hc])
  have hjM : ∀ m : M, algebraMap M Ω m = j m := fun _ => rfl
  let f0 : Lb →ₐ[ka] Ω := (IsScalarTower.toAlgHom ka M Ω).comp (IsScalarTower.toAlgHom ka Lb M)
  have hf0 : ∀ x, f0 x = algebraMap L' Ω (jL x) := fun x => by
    show j (algebraMap Lb M x) = _
    rw [hj]
  have hL := GenBCOntoA.lift_inj (A' := A') f0 (fun ι b hb => by
    have h1 := GenBCOntoA.disj_all jL hd ι b hb
    have h2 := h1.map' (IsScalarTower.toAlgHom A' L' Ω).toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraMap L' Ω).injective)
    have e : (fun i => f0 (b i)) = (IsScalarTower.toAlgHom A' L' Ω).toLinearMap ∘ (fun i => jL (b i)) := by
      funext i
      rw [hf0]
      rfl
    rw [e]
    exact h2)
  have hI := tensorProduct_lift_ofId_injective (k := ka) (A := A') (L := Lb) (E := M) (Ω := Ω) inferInstance hL
  haveI : IsDomain (A' ⊗[ka] M) := isDomain_tensorProduct_of_isAlgClosed₂ ka A' M
  let φ := Algebra.TensorProduct.lift (Algebra.ofId A' Ω) (IsScalarTower.toAlgHom ka M Ω)
    (fun _ _ => Commute.all _ _)
  have hφt : ∀ (a : A') (m : M), φ (a ⊗ₜ m) = algebraMap A' Ω a * j m := fun a m => by
    simp [φ, hjM]
  let C : IntermediateField A' Ω := IntermediateField.adjoin A' (Set.range (algebraMap M Ω))
  have hφC : ∀ x, φ x ∈ C := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      rw [hφt]
      exact mul_mem (C.algebraMap_mem a) (IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  let φC : A' ⊗[ka] M →+* C :=
    { toFun := fun x => ⟨φ x, hφC x⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  letI : Algebra (A' ⊗[ka] M) C := φC.toAlgebra
  have hφCv : ∀ x, ((algebraMap (A' ⊗[ka] M) C x : C) : Ω) = φ x := fun _ => rfl
  haveI : FaithfulSMul (A' ⊗[ka] M) C := (faithfulSMul_iff_algebraMap_injective _ _).2
    (fun x y h => hI (by
      have := congrArg Subtype.val h
      exact this))
  have hle : Algebra.adjoin A' (Set.range (algebraMap M Ω)) ≤ φ.range :=
    Algebra.adjoin_le (by
      rintro _ ⟨m, rfl⟩
      exact ⟨1 ⊗ₜ m, by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφt, map_one, one_mul]; rfl⟩)
  haveI : IsFractionRing (A' ⊗[ka] M) C := IsFractionRing.of_field _ _ (fun z => by
    obtain ⟨r, hr, s, hs, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 z.2
    obtain ⟨x, hx⟩ := hle hr
    obtain ⟨y, hy⟩ := hle hs
    refine ⟨x, y, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div, hφCv, hφCv]
    rw [hz, ← hx, ← hy]
    rfl)
  let τk : M ≃ₐ[ka] M := τ.restrictScalars ka
  let u : A' ⊗[ka] M ≃ₐ[A'] A' ⊗[ka] M := Algebra.TensorProduct.congr AlgEquiv.refl τk
  have hu : ∀ (a : A') (m : M), u (a ⊗ₜ m) = a ⊗ₜ τ m := fun a m => by
    simp [u, τk]
  let χ0 : C ≃+* C := IsFractionRing.ringEquivOfRingEquiv u.toRingEquiv
  have hχ0 : ∀ x, χ0 (algebraMap (A' ⊗[ka] M) C x) = algebraMap (A' ⊗[ka] M) C (u x) := fun x =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ x
  have hL'C : ∀ y : L', algebraMap L' Ω y ∈ C := by
    have hle2 : IntermediateField.adjoin A' (Set.range jL) ≤
        C.comap (IsScalarTower.toAlgHom A' L' Ω) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      show algebraMap L' Ω (jL x) ∈ C
      rw [← hj]
      exact IntermediateField.subset_adjoin _ _ ⟨algebraMap Lb M x, rfl⟩
    rw [htop] at hle2
    intro y
    exact hle2 (IntermediateField.mem_top (x := y))
  let ιC : L' →+* C :=
    { toFun := fun y => ⟨algebraMap L' Ω y, hL'C y⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  letI : Algebra L' C := ιC.toAlgebra
  haveI : IsScalarTower L' C Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hA : ∀ a : A', ιC (algebraMap A' L' a) = algebraMap (A' ⊗[ka] M) C (a ⊗ₜ 1) := fun a => by
    apply Subtype.ext
    rw [hφCv, hφt, map_one, mul_one]
    rfl
  have hB : ∀ x : Lb, ιC (jL x) = algebraMap (A' ⊗[ka] M) C (1 ⊗ₜ algebraMap Lb M x) := fun x => by
    apply Subtype.ext
    rw [hφCv, hφt, map_one, one_mul, hj]
    rfl
  have hfix : ∀ y : L', χ0 (ιC y) = ιC y := by
    let E0 : IntermediateField A' L' :=
      (RingHom.eqLocusField (χ0.toRingHom.comp ιC) ιC).toIntermediateField (fun a => by
        show χ0 (ιC (algebraMap A' L' a)) = ιC (algebraMap A' L' a)
        rw [hA, hχ0, hu, map_one])
    have hle3 : IntermediateField.adjoin A' (Set.range jL) ≤ E0 := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      show χ0 (ιC (jL x)) = ιC (jL x)
      rw [hB, hχ0, hu, AlgEquiv.commutes]
    rw [htop] at hle3
    intro y
    exact hle3 (IntermediateField.mem_top (x := y))
  let χ : C ≃ₐ[L'] C := { χ0 with commutes' := fun y => hfix y }
  refine ⟨χ.liftNormal Ω, fun a => ?_⟩
  have h1 : j a = algebraMap C Ω (algebraMap (A' ⊗[ka] M) C (1 ⊗ₜ a)) := by
    show j a = φ (1 ⊗ₜ a)
    rw [hφt, map_one, one_mul]
  rw [h1, AlgEquiv.liftNormal_commutes]
  show ((χ0 (algebraMap (A' ⊗[ka] M) C (1 ⊗ₜ a)) : C) : Ω) = j (τ a)
  rw [hχ0, hu, hφCv, hφt, map_one, one_mul]

end GenBCOntoB
end PadicSections.G
