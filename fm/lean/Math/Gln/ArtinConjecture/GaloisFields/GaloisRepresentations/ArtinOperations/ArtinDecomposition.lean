import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.IrreducibleConstituents
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Polynomial Topology Filter
noncomputable section
namespace ArtinGaloisProofs.ArtinFamilyOperations
open DworkFamily.St (Qb AbsGaloisRat Fld Gal)

section art
variable {F : Fld} [NumberField F] {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ}

theorem rho_pow (hρ : ArtinGalois.Aut.ArtinRep F ρ) {h : AbsGaloisRat} (hF : h ∈ Gal F) (k : ℕ) : ρ (h ^ k) = ρ h ^ k := by
  induction k with
  | zero => simp [rho_one hρ]
  | succ k ih => rw [pow_succ, hρ.1 _ (pow_mem hF k) _ hF, ih, pow_succ]

theorem exists_finite_field_fixing_le_ker (hρ : ArtinGalois.Aut.ArtinRep F ρ) : ∃ E : IntermediateField ℚ Qb, FiniteDimensional ℚ E ∧
    ∀ h ∈ E.fixingSubgroup, h ∈ Gal F → ρ h = 1 := by
  have hopen : IsOpen (Gal F : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen F
  have hca : ContinuousAt (fun g => (ρ g).val) 1 := hρ.2.continuousAt (hopen.mem_nhds (one_mem _))
  letI : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have hball : Metric.closedBall (1 : Matrix (Fin n) (Fin n) ℂ) (1 / 2) ∈ 𝓝 (ρ 1).val := by
    rw [rho_one hρ, Units.val_one]; exact Metric.closedBall_mem_nhds _ (by norm_num)
  have hb : (fun g => (ρ g).val) ⁻¹' Metric.closedBall 1 (1 / 2) ∩ (Gal F : Set AbsGaloisRat) ∈ 𝓝 (1 : AbsGaloisRat) :=
    inter_mem (hca.preimage_mem_nhds hball) (hopen.mem_nhds (one_mem _))
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hb
  refine ⟨E, hE, fun h hh hF => Units.ext (ArtinSatoTate.Ok.nss fun k => ?_)⟩
  have := (hs (pow_mem hh k)).1
  rw [Set.mem_preimage, mem_closedBall_iff_norm, rho_pow hρ hF k, Units.val_pow_eq_pow_val] at this
  exact this

theorem finIm (hρ : ArtinGalois.Aut.ArtinRep F ρ) : (ρ '' (Gal F : Set AbsGaloisRat)).Finite := by
  obtain ⟨E, hE, hker⟩ := exists_finite_field_fixing_le_ker hρ
  haveI := hE
  let r : AbsGaloisRat → (E →ₐ[ℚ] Qb) := fun g => g.toAlgHom.comp E.val
  have key : ∀ g ∈ Gal F, ∀ g' ∈ Gal F, r g = r g' → ρ g = ρ g' := by
    intro g hg g' hg' hr
    have h1 : g⁻¹ * g' ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have := congrArg (fun φ : E →ₐ[ℚ] Qb => φ ⟨x, hx⟩) hr
      have this' : g x = g' x := this
      rw [AlgEquiv.mul_apply, ← this', ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have h2 := hker _ h1 (mul_mem (inv_mem hg) hg')
    have h3 := hρ.1 g hg _ (mul_mem (inv_mem hg) hg')
    rw [h2, mul_one, mul_inv_cancel_left] at h3
    exact h3.symm
  classical
  let Φ : (E →ₐ[ℚ] Qb) → GL (Fin n) ℂ := fun φ => if h : ∃ g ∈ Gal F, r g = φ then ρ h.choose else 1
  refine (Set.finite_range Φ).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨r g, ?_⟩
  have hex : ∃ g' ∈ Gal F, r g' = r g := ⟨g, hg, rfl⟩
  simp only [Φ, dif_pos hex]
  exact key _ hex.choose_spec.1 _ hg hex.choose_spec.2

def imgSub (hρ : ArtinGalois.Aut.ArtinRep F ρ) : Subgroup (GL (Fin n) ℂ) where
  carrier := ρ '' (Gal F : Set AbsGaloisRat)
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, hρ.1 a ha b hb⟩
  one_mem' := ⟨1, one_mem _, rho_one hρ⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨a⁻¹, inv_mem ha, ?_⟩
    have := hρ.1 a ha a⁻¹ (inv_mem ha)
    rw [mul_inv_cancel, rho_one hρ] at this
    exact (inv_eq_of_mul_eq_one_right this.symm).symm

theorem finOrd (hρ : ArtinGalois.Aut.ArtinRep F ρ) {g : AbsGaloisRat} (hg : g ∈ Gal F) : ∃ m, 0 < m ∧ (ρ g).val ^ m = 1 := by
  haveI : Finite (imgSub hρ) := (finIm hρ).to_subtype
  let x : imgSub hρ := ⟨ρ g, g, hg, rfl⟩
  refine ⟨orderOf x, orderOf_pos x, ?_⟩
  have h2 := congrArg (fun y : imgSub hρ => (y : GL (Fin n) ℂ).val) (pow_orderOf_eq_one x)
  simp only [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one, Units.val_one] at h2
  exact h2

theorem cont_factor {d : ℕ} (hρ : ArtinGalois.Aut.ArtinRep F ρ) (σ : AbsGaloisRat → GL (Fin d) ℂ)
    (hf : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ρ g = ρ h → σ g = σ h) : ContinuousOn (fun g => (σ g).val) (Gal F) := by
  obtain ⟨E, hE, hker⟩ := exists_finite_field_fixing_le_ker hρ
  haveI := hE
  intro g0 hg0
  have hU : {g | g0⁻¹ * g ∈ E.fixingSubgroup} ∈ 𝓝 g0 :=
    IsOpen.mem_nhds ((IntermediateField.fixingSubgroup_isOpen E).preimage (continuous_const.mul continuous_id))
      (by simp [one_mem])
  refine (continuousWithinAt_const (b := (σ g0).val)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with g hg hgF
  have hg' : g0⁻¹ * g ∈ Gal F := mul_mem (inv_mem hg0) hgF
  have h3 := hρ.1 g0 hg0 _ hg'
  rw [hker _ hg hg', mul_one, mul_inv_cancel_left] at h3
  rw [hf g hgF g0 hg0 h3]
theorem exists_irreducible_artin_decomposition (hρ : ArtinGalois.Aut.ArtinRep F ρ) : ∃ L : List (Σ d : ℕ, AbsGaloisRat → GL (Fin d) ℂ),
    (∀ p ∈ L, ArtinGalois.Aut.ArtinRep F p.2 ∧ ArtinGalois.Aut.ArtinIrr F p.2 ∧
      ∀ g ∈ Gal F, ∀ h ∈ Gal F, ρ g = ρ h → p.2 g = p.2 h) ∧
    ∀ g ∈ Gal F, (ρ g).val.trace = (L.map fun p => (p.2 g).val.trace).sum := by
  haveI : Finite (imgSub hρ) := (finIm hρ).to_subtype
  letI : Fintype (imgSub hρ) := Fintype.ofFinite _
  obtain ⟨L0, hL0, htr⟩ := decomp n (imgSub hρ).subtype
  classical
  let lift : (Σ d : ℕ, imgSub hρ →* GL (Fin d) ℂ) → (Σ d : ℕ, AbsGaloisRat → GL (Fin d) ℂ) := fun p =>
    ⟨p.1, fun g => if hg : g ∈ Gal F then p.2 ⟨ρ g, g, hg, rfl⟩ else 1⟩
  have hlift : ∀ p g (hg : g ∈ Gal F), (lift p).2 g = p.2 ⟨ρ g, g, hg, rfl⟩ := fun p g hg => dif_pos hg
  refine ⟨L0.map lift, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    have hfac : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ρ g = ρ h → (lift p).2 g = (lift p).2 h := fun g hg h hh e => by
      rw [hlift p g hg, hlift p h hh]; congr 1; exact Subtype.ext e
    have hhom : ∀ a ∈ Gal F, ∀ b ∈ Gal F, (lift p).2 (a * b) = (lift p).2 a * (lift p).2 b := fun a ha b hb => by
      rw [hlift p _ (mul_mem ha hb), hlift p a ha, hlift p b hb, ← map_mul]
      congr 1; exact Subtype.ext (hρ.1 a ha b hb)
    refine ⟨⟨hhom, cont_factor hρ _ hfac⟩, ⟨(hL0 p hp).1, fun W hW => (hL0 p hp).2 W ?_⟩, hfac⟩
    intro x y hy
    obtain ⟨g, hg, hx⟩ := x.2
    have : x = ⟨ρ g, g, hg, rfl⟩ := Subtype.ext hx.symm
    rw [this, ← hlift p g hg]
    exact hW g hg y hy
  · intro g hg
    rw [List.map_map]
    have := htr ⟨ρ g, g, hg, rfl⟩
    simp only [Subgroup.coe_subtype] at this
    rw [this]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, hlift p g hg]
end art
end ArtinGaloisProofs.ArtinFamilyOperations
