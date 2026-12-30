import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Coefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Pointwise Topology
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Ind ArtinAllFields.Cx.Lc

theorem units_id1 {G : Type} [CommGroup G] (a k ψ : G) : a * k * ψ * a⁻¹ = ψ * k :=
  calc a * k * ψ * a⁻¹ = (a * a⁻¹) * (ψ * k) := by ac_rfl
    _ = ψ * k := by rw [mul_inv_cancel, one_mul]

theorem units_id2 {G : Type} [CommGroup G] (a k ψ : G) : (a * k)⁻¹ * (ψ * k) = ψ * a⁻¹ :=
  calc (a * k)⁻¹ * (ψ * k) = a⁻¹ * k⁻¹ * (ψ * k) := by rw [mul_inv_rev, mul_comm k⁻¹]
    _ = (k⁻¹ * k) * (ψ * a⁻¹) := by ac_rfl
    _ = ψ * a⁻¹ := by rw [inv_mul_cancel, one_mul]

variable {p N : ℕ} {K A W : Type} [Field K] [NumberField K] [CommRing A] [AddCommGroup W] [Module A W]
  {T : Set (Pl K)} (X : Side p K) {π π' : Submodule A (GA K N → W)} {Hs : Subgroup (GA K N)} {ψ : Hs →* Aˣ} {χ : (Af K)ˣ →* Aˣ}

variable (T) in
abbrev twChr (χ : (Af K)ˣ →* Aˣ) : GA K N →* Aˣ := χ.comp ((part T).comp X.cls)

theorem cls_part' (a : GA K N) : X.cls (part T a) = part T (X.cls a) := by
  simp only [Side.cls, MonoidHom.comp_apply, X.nat_part]
  exact idele_ext fun v => by by_cases h : v ∈ T <;> simp [h]

theorem isIndAt_twist (hi : IsIndAt T π Hs ψ) (sχ : IsLocallyConstant (χ ∘ part T))
    (h : ∀ f, f ∈ π' ↔ (fun a => (twChr T X χ a)⁻¹ • f a) ∈ π) :
    IsIndAt T π' Hs (ψ * (twChr T X χ).comp Hs.subtype) where
  sat := hi.sat
  off h e := by
    have : part T (X.cls (h : GA K N)) = 1 := by rw [← cls_part' X, e, map_one]
    simp [hi.off h e, this]
  mem f := by
    have lu : IsLocallyConstant (twChr T X χ (N := N)) := sχ.comp_continuous (continuous_cls (N := N) X)
    rw [h, hi.mem]
    constructor
    · intro hg
      obtain ⟨C, c, s⟩ := hg.cpt
      refine ⟨fun a k => ?_, ?_, C, c, fun a nz => s a fun z => nz ?_⟩
      · have e2 : f (a * k) = twChr T X χ (a * (k : GA K N)) • ((twChr T X χ (a * (k : GA K N)))⁻¹ • f (a * k)) := (smul_inv_smul _ _).symm
        have e3 : f a = twChr T X χ a • ((twChr T X χ a)⁻¹ • f a) := (smul_inv_smul _ _).symm
        rw [e2, hg.eqv a k]
        conv_rhs => rw [e3]
        simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, smul_smul, map_mul]
        congr 1
        rw [mul_inv_cancel, mul_one, ← mul_assoc, units_id1]
      · have e : f = fun x => twChr T X χ x • ((twChr T X χ x)⁻¹ • f x) := funext fun x => (smul_inv_smul _ _).symm
        rw [e]
        exact lu.comp₂ hg.lc fun u v => u • v
      · simpa using congrArg (twChr T X χ a • ·) z
    · intro hf
      obtain ⟨C, c, s⟩ := hf.cpt
      refine ⟨fun a k => ?_, (lu.comp (·⁻¹)).comp₂ hf.lc fun u v => u • v, C, c, fun a nz => s a fun z => nz (by simp [z])⟩
      show (twChr T X χ (a * (k : GA K N)))⁻¹ • f (a * k) = ψ k • ((twChr T X χ a)⁻¹ • f a)
      rw [hf.eqv a k, smul_smul, smul_smul]
      congr 1
      simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul]
      exact units_id2 _ _ _

end ArtinAllFieldsProofs.FineGroupModule
