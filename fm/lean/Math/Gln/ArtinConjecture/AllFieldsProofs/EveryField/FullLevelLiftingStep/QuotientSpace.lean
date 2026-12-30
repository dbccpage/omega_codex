import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinAllFields.Gal ArtinAllFields.EF.EveryFieldAutomorphy

section ActV
variable {R : Type} [CommRing R] {n : ℕ} (𝒜 : Subalgebra R (Mat n R)) (I : Ideal R)

abbrev IdealQuotientSpace : Type := 𝒜.toSubmodule ⧸ (I • (⊤ : Submodule R 𝒜.toSubmodule))

variable {𝒜 I}

theorem mem_smul_top_iff {a : 𝒜.toSubmodule} :
    a ∈ I • (⊤ : Submodule R 𝒜.toSubmodule) ↔ (a : Mat n R) ∈ I • 𝒜.toSubmodule := by
  have h := Submodule.map_smul'' I (⊤ : Submodule R 𝒜.toSubmodule) 𝒜.toSubmodule.subtype
  rw [Submodule.map_subtype_top] at h
  rw [← h, Submodule.mem_map]
  constructor
  · intro ha; exact ⟨a, ha, rfl⟩
  · rintro ⟨y, hy, hya⟩
    have : y = a := Subtype.ext hya
    rwa [this] at hy

theorem quotient_mk_eq_iff_sub_mem_smul {a b : 𝒜.toSubmodule} :
    (Submodule.Quotient.mk a : IdealQuotientSpace 𝒜 I) = Submodule.Quotient.mk b ↔ (a : Mat n R) - b ∈ I • 𝒜.toSubmodule := by
  rw [Submodule.Quotient.eq, mem_smul_top_iff, Submodule.coe_sub]

def twLin (u w : Mat n R) : Mat n R →ₗ[R] Mat n R := (LinearMap.mulLeft R u).comp (LinearMap.mulRight R w)

theorem twLin_apply (u w a : Mat n R) : twLin u w a = u * a * w := by
  simp [twLin, mul_assoc]

theorem tw_mem_smul {u w : Mat n R} (h : ∀ a ∈ 𝒜, u * a * w ∈ 𝒜) {J : Ideal R} {m : Mat n R}
    (hm : m ∈ J • 𝒜.toSubmodule) : u * m * w ∈ J • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on hm (fun r hr a ha => ?_) (fun x y hx hy => ?_)
  · rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem_smul hr (h a ha)
  · rw [mul_add, add_mul]; exact add_mem hx hy

variable (𝒜 I) in
open Classical in
def twV (u w : Mat n R) : IdealQuotientSpace 𝒜 I →ₗ[R] IdealQuotientSpace 𝒜 I :=
  if h : ∀ a ∈ 𝒜, u * a * w ∈ 𝒜 then
    Submodule.mapQ _ _ ((twLin u w).restrict (p := 𝒜.toSubmodule) (q := 𝒜.toSubmodule)
      fun a ha => by rw [twLin_apply]; exact h a ha)
      fun a ha => by
        rw [Submodule.mem_comap]
        refine mem_smul_top_iff.2 ?_
        show twLin u w a ∈ _
        rw [twLin_apply]
        exact tw_mem_smul h (mem_smul_top_iff.1 ha)
  else LinearMap.id

theorem twistQuotient_mk {u w : Mat n R} (h : ∀ a ∈ 𝒜, u * a * w ∈ 𝒜) (a : 𝒜.toSubmodule) :
    twV 𝒜 I u w (Submodule.Quotient.mk a) = Submodule.Quotient.mk ⟨u * a * w, h a a.2⟩ := by
  rw [twV, dif_pos h, Submodule.mapQ_apply]
  congr 1
  exact Subtype.ext (twLin_apply u w a)

theorem twistQuotient_eq_id_iff {u w : Mat n R} (h : ∀ a ∈ 𝒜, u * a * w ∈ 𝒜) :
    twV 𝒜 I u w = LinearMap.id ↔ ∀ a ∈ 𝒜, u * a * w - a ∈ I • 𝒜.toSubmodule := by
  constructor
  · intro hid a ha
    have := LinearMap.congr_fun hid (Submodule.Quotient.mk ⟨a, ha⟩)
    rw [twistQuotient_mk h, LinearMap.id_apply, quotient_mk_eq_iff_sub_mem_smul] at this
    exact this
  · intro hs
    refine Submodule.linearMap_qext _ (LinearMap.ext fun a => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, LinearMap.id_comp]
    rw [twistQuotient_mk h, quotient_mk_eq_iff_sub_mem_smul]
    exact hs a a.2

theorem twistQuotient_eq_of_sub_mem {u w u' w' : Mat n R} (h : ∀ a ∈ 𝒜, u * a * w ∈ 𝒜) (h' : ∀ a ∈ 𝒜, u' * a * w' ∈ 𝒜)
    (hs : ∀ a ∈ 𝒜, u * a * w - u' * a * w' ∈ I • 𝒜.toSubmodule) : twV 𝒜 I u w = twV 𝒜 I u' w' := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun a => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
  rw [twistQuotient_mk h, twistQuotient_mk h', quotient_mk_eq_iff_sub_mem_smul]
  exact hs a a.2

theorem twistQuotient_eq_comp_of_sub_mem {u w u₁ w₁ u₂ w₂ : Mat n R} (h : ∀ a ∈ 𝒜, u * a * w ∈ 𝒜)
    (h₁ : ∀ a ∈ 𝒜, u₁ * a * w₁ ∈ 𝒜) (h₂ : ∀ a ∈ 𝒜, u₂ * a * w₂ ∈ 𝒜)
    (hs : ∀ a ∈ 𝒜, u * a * w - u₁ * (u₂ * a * w₂) * w₁ ∈ I • 𝒜.toSubmodule) :
    twV 𝒜 I u w = twV 𝒜 I u₁ w₁ ∘ₗ twV 𝒜 I u₂ w₂ := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun a => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
  rw [twistQuotient_mk h, twistQuotient_mk h₂, twistQuotient_mk h₁, quotient_mk_eq_iff_sub_mem_smul]
  exact hs a a.2

end ActV

end ArtinAllFieldsProofs.OrderLiftingStep
