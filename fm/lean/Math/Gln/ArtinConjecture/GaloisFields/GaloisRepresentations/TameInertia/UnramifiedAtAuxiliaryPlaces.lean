import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.LevelCocycles

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33 ArtinGaloisProofs.RigidityModEta ArtinGaloisProofs.RigidityLimitStep
open Filter
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnramifiedInertiaVanishing

theorem z_one {X : Type} [AddCommGroup X] {H : Subgroup G} {a : G → X → X} {z : G → X} (h1 : ∀ x, a 1 x = x)
    (hz : Z1 H a z) : z 1 = 0 := by
  have h := hz 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, h1] at h
  have h' : z 1 + z 1 = z 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h'

theorem conj_mem_inertia_smul₁₇ {P : Ideal Zb} {h u : G} (hu : u ∈ Ine P) : h * u * h⁻¹ ∈ Ine (h • P) := by
  have hu' : ∀ x : Zb, u • x - x ∈ P := hu
  show ∀ x : Zb, (h * u * h⁻¹) • x - x ∈ h • P
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul, mul_smul, inv_smul_smul]
  exact hu' _

theorem gal_le {F N : Fld} (h : F ≤ N) : Gal N ≤ Gal F := fun _ hσ =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x (h hx)

theorem cocycle_vanishes_on_inertia {p : ℕ} {F : Fld} {ι : Type} {Q : FrobeniusTameData ι} {X : Type} [AddCommGroup X] {a : G → X → X} {z : G → X} {N : Fld}
    (hT : ∀ i, TameGen p F (Q.P i) (Q.τ i)) (k : ℕ) (hk : ∀ x : X, p ^ k • x = 0)
    (haQ : ∀ i, ∀ u ∈ Ine (Q.P i) ⊓ Gal F, ∀ x, a u x = x) (hz : Z1 (Gal F) a z) (hNfd : FiniteDimensional ℚ N)
    (hNfac : FactorsThroughGalQuotient (Gal F) N z) (hτ : ∀ i, z (Q.τ i) = 0) (i : ι) : ∀ u ∈ Ine (Q.P i) ⊓ Gal F, z u = 0 := by
  intro u hu
  let f : G → Multiplicative X := fun g => Multiplicative.ofAdd (z g)
  have hhom : IsHom (Ine (Q.P i) ⊓ Gal F) f := by
    intro x hx y hy
    simp only [f]
    rw [hz x hx.2 y hy.2, haQ i x hx, ofAdd_add]
  have hsm : IsLocallyConstantOnSubgroup (Ine (Q.P i) ⊓ Gal F) f := ⟨N, hNfd, fun g hg v hv => by
    simp only [f]
    rw [hNfac g hg.2 v ⟨hv.1.2, hv.2⟩]⟩
  have htor : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∃ a : ℕ, f g ^ p ^ a = 1 := fun g _ =>
    ⟨k, by simp only [f]; rw [← ofAdd_nsmul, hk]; rfl⟩
  have h := (hT i).2 (Multiplicative X) f hhom hsm htor u hu
  have hf1 : f (Q.τ i) = 1 := by simp only [f]; rw [hτ i]; rfl
  rw [hf1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at h
  exact h

end ArtinGaloisProofs.UnramifiedInertiaVanishing

namespace ArtinGaloisProofs.LevelCocyclesUnramified
open ArtinGaloisProofs.UnramifiedInertiaVanishing

theorem unramifiedAtAuxiliaryPlaces_holds : ArtinGaloisProofs.LevelCocyclesUnramified.UnramifiedOfKillsTameGenerators := by
  unfold ArtinGaloisProofs.LevelCocyclesUnramified.UnramifiedOfKillsTameGenerators
  intro p F ι Q X _ a z hT hk0 ha1 ha0 haQ hz hzS hτ
  obtain ⟨k, hk⟩ := hk0
  obtain ⟨N, ⟨hNfd, hNgal, hNunr⟩, hNfac⟩ := hzS
  have hz1 : z 1 = 0 := z_one ha1 hz
  have hv0 := cocycle_vanishes_on_inertia hT k hk haQ hz hNfd hNfac hτ
  have hvan : ∀ P' : Ideal Zb, (∃ i, Same F (Q.P i) P') → ∀ v ∈ Ine P' ⊓ Gal F, z v = 0 := by
    rintro P' ⟨i, h, hh, rfl⟩ v hv
    have hw : h⁻¹ * v * h ∈ Ine (Q.P i) ⊓ Gal F := by
      refine Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem (inv_mem hh) (Subgroup.mem_inf.1 hv).2) hh⟩
      have := conj_mem_inertia_smul₁₇ (h := h⁻¹) (Subgroup.mem_inf.1 hv).1
      simpa only [inv_inv, inv_smul_smul] using this
    have hwh : h⁻¹ * v * h * h⁻¹ ∈ Gal F := mul_mem hw.2 (inv_mem hh)
    have e : v = h * (h⁻¹ * v * h * h⁻¹) := by group
    rw [e, hz h hh _ hwh, hz _ hw.2 _ (inv_mem hh), hv0 i _ hw, haQ i _ hw, zero_add, ← hz h hh _ (inv_mem hh),
      mul_inv_cancel, hz1]
  let C : Subgroup G :=
    { carrier := {u | u ∈ Gal F ∧ ∀ h ∈ Gal F, ∀ g ∈ Gal F, z (g * (h * u * h⁻¹)) = z g}
      mul_mem' := by
        rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
        refine ⟨mul_mem hu hv, fun h hh g hg => ?_⟩
        have e : g * (h * (u * v) * h⁻¹) = (g * (h * u * h⁻¹)) * (h * v * h⁻¹) := by group
        have hm : g * (h * u * h⁻¹) ∈ Gal F := mul_mem hg (mul_mem (mul_mem hh hu) (inv_mem hh))
        rw [e, hv' h hh _ hm, hu' h hh g hg]
      one_mem' := ⟨one_mem _, fun h _ g _ => by simp⟩
      inv_mem' := by
        rintro u ⟨hu, hu'⟩
        refine ⟨inv_mem hu, fun h hh g hg => ?_⟩
        have hx : h * u * h⁻¹ ∈ Gal F := mul_mem (mul_mem hh hu) (inv_mem hh)
        have hm : g * (h * u⁻¹ * h⁻¹) ∈ Gal F := mul_mem hg (mul_mem (mul_mem hh (inv_mem hu)) (inv_mem hh))
        have e : g * (h * u⁻¹ * h⁻¹) * (h * u * h⁻¹) = g := by group
        have := hu' h hh _ hm
        rw [e] at this
        exact this.symm }
  have hmemC : ∀ u, u ∈ C ↔ u ∈ Gal F ∧ ∀ h ∈ Gal F, ∀ g ∈ Gal F, z (g * (h * u * h⁻¹)) = z g := fun _ => Iff.rfl
  have hNF : Gal N ≤ Gal F := gal_le hNgal.1
  have hle : Gal N ≤ C := by
    intro u hu
    refine (hmemC u).2 ⟨hNF hu, fun h hh g hg => ?_⟩
    have hx : h * u * h⁻¹ ∈ Gal N := hNgal.2 h hh u hu
    exact hNfac g hg _ ⟨hNF hx, hx⟩
  have : FiniteDimensional ℚ N := hNfd
  have hopen : IsOpen (C : Set G) := Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen N)
  have hcl : IsClosed (C : Set G) := Subgroup.isClosed_of_isOpen C hopen
  let N' : Fld := IntermediateField.fixedField C
  have hGN' : Gal N' = C :=
    InfiniteGalois.fixingSubgroup_fixedField ({ toSubgroup := C, isClosed' := hcl } : ClosedSubgroup G)
  have hN'N : N' ≤ N := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup N, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact (IntermediateField.mem_fixedField_iff _ _).1 hx σ (hle hσ)
  refine ⟨N', ⟨Module.Finite.of_injective (IntermediateField.inclusion hN'N).toLinearMap
      (fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :)), ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 ((hmemC σ).1 hσ).1 x hx
  · intro g hg u hu
    rw [hGN'] at hu ⊢
    obtain ⟨huF, hu'⟩ := (hmemC u).1 hu
    refine (hmemC _).2 ⟨mul_mem (mul_mem hg huF) (inv_mem hg), fun h hh g' hg' => ?_⟩
    have e : h * (g * u * g⁻¹) * h⁻¹ = (h * g) * u * (h * g)⁻¹ := by group
    rw [e]
    exact hu' _ (mul_mem hh hg) g' hg'
  · intro P hP hpP u hu
    rw [hGN']
    by_cases hS : Q.S p F P
    · obtain ⟨i, hi⟩ : ∃ i, Same F (Q.P i) P := hS.resolve_left hpP
      refine (hmemC u).2 ⟨hu.2, fun h hh g hg => ?_⟩
      have hx : h * u * h⁻¹ ∈ Gal F := mul_mem (mul_mem hh hu.2) (inv_mem hh)
      have hsame : ∃ i, Same F (Q.P i) (h • P) := by
        obtain ⟨h₀, hh₀, rfl⟩ := hi
        exact ⟨i, h * h₀, mul_mem hh hh₀, (mul_smul h h₀ _).symm⟩
      rw [hz g hg _ hx, hvan _ hsame _ ⟨conj_mem_inertia_smul₁₇ hu.1, hx⟩, ha0 g hg, add_zero]
    · exact hle (hNunr P hP hS hu)
  · intro g hg u hu
    have hC : u ∈ C := hGN' ▸ hu.2
    have := ((hmemC u).1 hC).2 1 (one_mem _) g hg
    simpa using this

end ArtinGaloisProofs.LevelCocyclesUnramified
