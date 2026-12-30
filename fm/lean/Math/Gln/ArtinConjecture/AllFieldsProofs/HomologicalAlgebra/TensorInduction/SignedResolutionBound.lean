import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.Statement
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.SignTwists

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.SignedResolutionBound

open CategoryTheory Limits TensorProduct Representation

theorem split_step {X₀ X₁ X₂ : Type} [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup X₂]
    [Module.Projective ℤ X₁] (d₁ : X₁ →ₗ[ℤ] X₀) (d₂ : X₂ →ₗ[ℤ] X₁)
    (he : LinearMap.range d₂ = LinearMap.ker d₁) (h : X₀ →ₗ[ℤ] X₁)
    (hh : ∀ x, d₁ (h (d₁ x)) = d₁ x) :
    ∃ q : X₁ →ₗ[ℤ] X₂, (LinearMap.id : X₁ →ₗ[ℤ] X₁) = d₂ ∘ₗ q + h ∘ₗ d₁ ∧
      ∀ x, d₂ (q (d₂ x)) = d₂ x := by
  have hm : ∀ x, (LinearMap.id - h ∘ₗ d₁ : X₁ →ₗ[ℤ] X₁) x ∈ LinearMap.range d₂ := by
    intro x
    rw [he, LinearMap.mem_ker]
    simp [map_sub, hh]
  obtain ⟨q, hq⟩ := Module.projective_lifting_property d₂.rangeRestrict
    ((LinearMap.id - h ∘ₗ d₁).codRestrict (LinearMap.range d₂) hm) d₂.surjective_rangeRestrict
  have hq' : ∀ x, d₂ (q x) = x - h (d₁ x) := fun x =>
    congrArg Subtype.val (LinearMap.congr_fun hq x)
  refine ⟨q, LinearMap.ext fun x => by simp [hq'], fun x => ?_⟩
  have h0 : d₁ (d₂ x) = 0 := LinearMap.mem_ker.1 (he ▸ LinearMap.mem_range_self d₂ x)
  simp [hq', h0]

theorem exact_rTensor {X₀ X₁ X₂ : Type} [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup X₂]
    [Module.Projective ℤ X₁] (A : Type) [AddCommGroup A] (d₁ : X₁ →ₗ[ℤ] X₀) (d₂ : X₂ →ₗ[ℤ] X₁)
    (he : LinearMap.range d₂ = LinearMap.ker d₁) (h : X₀ →ₗ[ℤ] X₁)
    (hh : ∀ x, d₁ (h (d₁ x)) = d₁ x) (x : X₁ ⊗[ℤ] A) :
    d₁.rTensor A x = 0 ↔ ∃ y, d₂.rTensor A y = x := by
  obtain ⟨q, hq, -⟩ := split_step d₁ d₂ he h hh
  constructor
  · intro hx
    refine ⟨q.rTensor A x, ?_⟩
    have := LinearMap.congr_fun (congrArg (LinearMap.rTensor A) hq) x
    rw [LinearMap.rTensor_id, LinearMap.rTensor_add, LinearMap.rTensor_comp,
      LinearMap.rTensor_comp, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hx, map_zero, add_zero] at this
    exact this.symm
  · rintro ⟨y, rfl⟩
    have h0 : d₁ ∘ₗ d₂ = 0 := LinearMap.ext fun z => by
      have hz : d₂ z ∈ LinearMap.ker d₁ := he ▸ LinearMap.mem_range_self d₂ z
      exact LinearMap.mem_ker.1 hz
    rw [← LinearMap.rTensor_comp_apply, h0, LinearMap.rTensor_zero, LinearMap.zero_apply]

end ArtinAllFieldsLemmas.SignedResolutionBound

open CategoryTheory Limits TensorProduct in
theorem ArtinAllFieldsProofs.Dim.signedAction_holds : ArtinAllFieldsProofs.Dim.SignedAction := by
  unfold ArtinAllFieldsProofs.Dim.SignedAction ArtinAllFieldsProofs.Dim.HasSignedResolution
  rintro Γ _ D ⟨X, π, ρ, hπ, hfin, hD, d, ε, hd, hε, hsurj, h0, hs⟩
  intro A _ ρA hA j hj
  obtain ⟨s, hs1⟩ := hsurj 1
  let sε : ℤ →ₗ[ℤ] (X 0 →₀ ℤ) := LinearMap.toSpanSingleton ℤ _ s
  have hsε : ∀ x, ε (sε (ε x)) = ε x := fun x => by simp [sε, hs1]
  have hh : ∀ i, ∃ h : (X i →₀ ℤ) →ₗ[ℤ] (X (i + 1) →₀ ℤ), ∀ x, d i (h (d i x)) = d i x := by
    intro i
    induction i with
    | zero =>
      obtain ⟨q, -, hq⟩ := ArtinAllFieldsLemmas.SignedResolutionBound.split_step ε (d 0) h0 sε hsε
      exact ⟨q, hq⟩
    | succ i ih =>
      obtain ⟨h, hh⟩ := ih
      obtain ⟨q, -, hq⟩ := ArtinAllFieldsLemmas.SignedResolutionBound.split_step (d i) (d (i + 1)) (hs i) h hh
      exact ⟨q, hq⟩
  let M : ℕ → Rep.{0} ℤ Γ := fun i =>
    Rep.of (X := (X i →₀ ℤ) ⊗[ℤ] A) ((π i).tprod ρA)
  let dd : ∀ i, M (i + 1) ⟶ M i := fun i =>
    Rep.ofHom ⟨(d i).rTensor A, fun g => TensorProduct.ext' fun v a => by
      have := LinearMap.congr_fun (hd i g) v
      simp only [LinearMap.comp_apply] at this
      simp [Representation.tprod_apply, this]⟩
  let e : M 0 ⟶ Rep.of ρA :=
    Rep.ofHom ⟨(TensorProduct.lid ℤ A).toLinearMap ∘ₗ ε.rTensor A, fun g =>
      TensorProduct.ext' fun v a => by
        simp [Representation.tprod_apply, hε]⟩
  refine ArtinAllFieldsLemmas.SignedResolutionBound.shift M dd (fun i x => ?_) D (fun i hi x => ?_)
    (fun i n hn => ?_) (D + 1) 0 (Rep.of ρA) e (fun a => ⟨s ⊗ₜ a, ?_⟩) (fun x => ?_)
    (by omega) j (by omega) (by omega)
  · obtain ⟨h, hh⟩ := hh i
    exact ArtinAllFieldsLemmas.SignedResolutionBound.exact_rTensor A (d i) (d (i + 1)) (hs i) h hh x
  · have := hD i hi
    change (X i →₀ ℤ) ⊗[ℤ] A at x
    change x = 0
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | add u v hu hv => rw [hu, hv, add_zero]
    | tmul v a => rw [Subsingleton.elim v 0, zero_tmul]
  · refine ArtinAllFieldsLemmas.SignedResolutionBound.isZero_signed (k := ℤ) (hπ i) ρA n fun x => ?_
    let St := ArtinAllFieldsProofs.Dim.stabOf (ρ i) x
    let c : St → ℤ := fun t => ArtinAllFieldsLemmas.SignedResolutionBound.sg (π i) (ρ i) t x
    let χ : St →* ℤˣ :=
      { toFun := fun t => ⟨c t, c t, ArtinAllFieldsLemmas.SignedResolutionBound.sign_mul_self_permutation (hπ i) _ _,
          ArtinAllFieldsLemmas.SignedResolutionBound.sign_mul_self_permutation (hπ i) _ _⟩
        map_one' := Units.ext (ArtinAllFieldsLemmas.SignedResolutionBound.sign_one_permutation x)
        map_mul' := fun t u => Units.ext (by
          have hu : ρ i (u : Γ) x = x := u.2
          simp [c, ArtinAllFieldsLemmas.SignedResolutionBound.sign_mul_cocycle (hπ i), hu]) }
    refine ArtinAllFieldsLemmas.SignedResolutionBound.isZero_twist (k := ℤ) (ρA.comp St.subtype) _ χ
      (fun t a => ?_) n hn fun K m hm => ?_
    · simp [ArtinAllFieldsLemmas.SignedResolutionBound.tw, χ, c]
    · have : Finite St := hfin i x
      have hK : Finite (K.map St.subtype) :=
        Finite.of_equiv K (K.equivMapOfInjective St.subtype Subtype.coe_injective).toEquiv
      exact (hA (K.map St.subtype) hK m hm).of_iso
        (groupHomology.mapIso (A := Rep.of ((ρA.comp St.subtype).comp K.subtype))
          (B := Rep.of (ρA.comp (K.map St.subtype).subtype))
          (K.equivMapOfInjective St.subtype Subtype.coe_injective)
          (LinearEquiv.refl ℤ A) (fun u => rfl) m)
  · change TensorProduct.lid ℤ A (ε.rTensor A (s ⊗ₜ a)) = a
    simp [hs1]
  · change TensorProduct.lid ℤ A (ε.rTensor A x) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    exact ArtinAllFieldsLemmas.SignedResolutionBound.exact_rTensor A ε (d 0) h0 sε hsε x

end
