import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Matrix
open DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.InducedConjugateSelfDual
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem char_inv {H : Subgroup AbsGaloisRat} (φ : AbsGaloisRat → Ql p) (hmul : ∀ a ∈ H, ∀ b ∈ H, φ (a * b) = φ a * φ b)
    (h1 : φ 1 = 1) : ∀ a ∈ H, φ a ≠ 0 ∧ φ a⁻¹ = (φ a)⁻¹ := by
  intro a ha
  have e : φ a * φ a⁻¹ = 1 := by rw [← hmul a ha a⁻¹ (H.inv_mem ha), mul_inv_cancel, h1]
  exact ⟨left_ne_zero_of_mul_eq_one e, eq_inv_of_mul_eq_one_right e⟩

open Classical in
def InducedMonomialMatrix₂ (H : Subgroup AbsGaloisRat) (s : Fin N → AbsGaloisRat) (φ : AbsGaloisRat → Ql p) (g : AbsGaloisRat) : Matrix (Fin N) (Fin N) (Ql p) :=
  fun a b => if (s a)⁻¹ * g * s b ∈ H then φ ((s a)⁻¹ * g * s b) else 0

def InducedMonomialInvMatrix (H : Subgroup AbsGaloisRat) (s : Fin N → AbsGaloisRat) (φ : AbsGaloisRat → Ql p) (g : AbsGaloisRat) : Matrix (Fin N) (Fin N) (Ql p) :=
  fun a b => (InducedMonomialMatrix₂ H s φ g a b)⁻¹

theorem transpose_inducedMonomialMatrix_mul_inv {K H : Subgroup AbsGaloisRat} (s : Fin N → AbsGaloisRat) (hs : ∀ a, s a ∈ K)
    (huniq : ∀ a b, (s a)⁻¹ * s b ∈ H → a = b) (hcov : ∀ g ∈ K, ∃ a, (s a)⁻¹ * g ∈ H)
    (φ : AbsGaloisRat → Ql p) (hne : ∀ a ∈ H, φ a ≠ 0) {g : AbsGaloisRat} (hg : g ∈ K) :
    (InducedMonomialMatrix₂ H s φ g)ᵀ * InducedMonomialInvMatrix H s φ g = 1 := by
  classical
  ext j b
  obtain ⟨i, hi⟩ := hcov (g * s b) (K.mul_mem hg (hs b))
  have hi' : (s i)⁻¹ * g * s b ∈ H := by simpa [mul_assoc] using hi
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp only [Matrix.transpose_apply, InducedMonomialInvMatrix, InducedMonomialMatrix₂, if_pos hi']
    by_cases hj : (s i)⁻¹ * g * s j ∈ H
    · have : j = b := huniq j b (by
        have := H.mul_mem (H.inv_mem hj) hi'
        simpa [mul_assoc] using this)
      subst this
      rw [if_pos hj, Matrix.one_apply_eq, mul_inv_cancel₀ (hne _ hj)]
    · have : j ≠ b := fun h => hj (h ▸ hi')
      rw [if_neg hj, zero_mul, Matrix.one_apply_ne this]
  · intro k _ hk
    have : (s k)⁻¹ * g * s b ∉ H := fun h => hk (huniq k i (by
      have := H.mul_mem h (H.inv_mem hi')
      simpa [mul_assoc] using this))
    simp [InducedMonomialInvMatrix, InducedMonomialMatrix₂, this]
  · simp

theorem ind_val {kf Mf : Fld} (s : Fin N → AbsGaloisRat) (hc : ArtinGalois.Data.Cosets kf Mf s) (ψ : Rep p 1)
    (hne : ∀ a ∈ Gal Mf, (ψ a).val 0 0 ≠ 0) {g : AbsGaloisRat} (hg : g ∈ Gal kf) :
    (ArtinGalois.Data.IndRep s Mf ψ g).val = InducedMonomialMatrix₂ (Gal Mf) s (fun a => (ψ a).val 0 0) g := by
  classical
  have hu : IsUnit (InducedMonomialMatrix₂ (Gal Mf) s (fun a => (ψ a).val 0 0) g) := by
    rw [← Matrix.isUnit_transpose]
    exact IsUnit.of_mul_eq_one _ (transpose_inducedMonomialMatrix_mul_inv s hc.1 hc.2.1 hc.2.2 _ hne hg)
  change (ArtinGalois.Data.IndRep s Mf ψ g).val = _
  unfold ArtinGalois.Data.IndRep
  unfold InducedMonomialMatrix₂ at hu ⊢
  simp only [dif_pos hu]
  exact hu.unit_spec

theorem indRep_conjugate_selfDual {kf Mf : Fld} (s : Fin N → AbsGaloisRat) (hc : ArtinGalois.Data.Cosets kf Mf s) (ψ : Rep p 1)
    (hmul : ∀ a ∈ Gal Mf, ∀ b ∈ Gal Mf, ψ (a * b) = ψ a * ψ b) (c : AbsGaloisRat) (c2 : c * c = 1)
    (hnK : ∀ h ∈ Gal kf, c * h * c ∈ Gal kf) (hnM : ∀ h ∈ Gal Mf, c * h * c ∈ Gal Mf)
    (hanti : ∀ h ∈ Gal Mf, ψ (c * h * c) = (ψ h)⁻¹) :
    ∃ X : GL (Fin N) (Ql p), ∀ g ∈ Gal kf,
      (ArtinGalois.Data.IndRep s Mf ψ g).valᵀ * X.val * (ArtinGalois.Data.IndRep s Mf ψ (c * g * c)).val = X.val := by
  classical
  set H := Gal Mf with hH
  set φ : AbsGaloisRat → Ql p := fun a => (ψ a).val 0 0 with hφ
  have hφm : ∀ a ∈ H, ∀ b ∈ H, φ (a * b) = φ a * φ b := fun a ha b hb => by
    simp [hφ, hmul a ha b hb, Matrix.mul_apply]
  have hφ1 : φ 1 = 1 := by
    have h : ψ 1 = 1 := by simpa using hmul 1 H.one_mem 1 H.one_mem
    simp [hφ, h]
  have hne : ∀ a ∈ H, φ a ≠ 0 := fun a ha => (char_inv φ hφm hφ1 a ha).1
  have hinv : ∀ a ∈ H, φ a⁻¹ = (φ a)⁻¹ := fun a ha => (char_inv φ hφm hφ1 a ha).2
  have hφc : ∀ a ∈ H, φ (c * a * c) = (φ a)⁻¹ := fun a ha => by
    have h : ψ (c * a * c) * ψ a = 1 := by rw [hanti a ha, inv_mul_cancel]
    have h' := congrArg (fun M : GL (Fin 1) (Ql p) => M.val 0 0) h
    simp [Matrix.mul_apply] at h'
    exact eq_inv_of_mul_eq_one_left h'
  choose π hπ using fun b => hc.2.2 (c * s b * c) (hnK _ (hc.1 b))
  set u : Fin N → AbsGaloisRat := fun b => (s (π b))⁻¹ * (c * s b * c) with hu
  have inj : Function.Injective π := fun a b h => hc.2.1 a b (by
    have h1 : (u a)⁻¹ * u b ∈ H := H.mul_mem (H.inv_mem (hπ a)) (hπ b)
    have h2 := hnM _ h1
    have e : c * ((u a)⁻¹ * u b) * c = (s a)⁻¹ * s b := by
      have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
      simp only [hu, h, mul_inv_rev, inv_inv, ci, mul_assoc]
      simp [← mul_assoc c c, c2]
    rwa [← e])
  let X : Matrix (Fin N) (Fin N) (Ql p) := fun i a => if i = π a then (φ (u a))⁻¹ else 0
  let Y : Matrix (Fin N) (Fin N) (Ql p) := fun a i => if i = π a then φ (u a) else 0
  have hYX : Y * X = 1 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (π a)]
    · by_cases h : a = b
      · subst h; simpa [X, Y] using mul_inv_cancel₀ (hne _ (hπ a))
      · simp [X, Y, h, inj.eq_iff]
    · intro i _ hi; simp [Y, hi]
    · simp
  refine ⟨⟨X, Y, mul_eq_one_comm.1 hYX, hYX⟩, fun g hg => ?_⟩
  rw [ind_val s hc ψ hne hg, ind_val s hc ψ hne (hnK g hg)]
  change (InducedMonomialMatrix₂ H s φ g)ᵀ * X * InducedMonomialMatrix₂ H s φ (c * g * c) = X
  have ent : ∀ a b, InducedMonomialMatrix₂ H s φ (c * g * c) a b = φ (u a) * (φ (u b))⁻¹ * InducedMonomialInvMatrix H s φ g (π a) (π b) := by
    intro a b
    have e : c * ((s a)⁻¹ * (c * g * c) * s b) * c = (u a)⁻¹ * ((s (π a))⁻¹ * g * s (π b)) * u b := by
      have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
      simp [hu, ci, mul_assoc]
    have e' : (s a)⁻¹ * (c * g * c) * s b = c * ((u a)⁻¹ * ((s (π a))⁻¹ * g * s (π b)) * u b) * c := by
      rw [← e]
      simp [← mul_assoc, c2]
      simp [mul_assoc, c2]
    by_cases hk : (s (π a))⁻¹ * g * s (π b) ∈ H
    · have hm : (u a)⁻¹ * ((s (π a))⁻¹ * g * s (π b)) * u b ∈ H :=
        H.mul_mem (H.mul_mem (H.inv_mem (hπ a)) hk) (hπ b)
      have hm' : (s a)⁻¹ * (c * g * c) * s b ∈ H := e'.symm ▸ hnM _ hm
      simp only [InducedMonomialInvMatrix, InducedMonomialMatrix₂, if_pos hk, if_pos hm']
      rw [e', hφc _ hm, hφm _ (H.mul_mem (H.inv_mem (hπ a)) hk) _ (hπ b), hφm _ (H.inv_mem (hπ a)) _ hk,
        hinv _ (hπ a)]
      rw [mul_inv, mul_inv, inv_inv]
      ring
    · have hm' : (s a)⁻¹ * (c * g * c) * s b ∉ H := fun h => hk (by
        have h2 := hnM _ h
        rw [e] at h2
        have h3 := H.mul_mem (H.mul_mem (hπ a) h2) (H.inv_mem (hπ b))
        simpa [hu, mul_assoc] using h3)
      simp [InducedMonomialInvMatrix, InducedMonomialMatrix₂, hk, hm']
  ext j b
  have key := congrFun (congrFun (transpose_inducedMonomialMatrix_mul_inv (K := Gal kf) (H := H) s hc.1 hc.2.1 hc.2.2 φ hne hg) j) (π b)
  rw [Matrix.mul_apply] at key
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have bij : Function.Bijective π := Finite.injective_iff_bijective.1 inj
  rw [← bij.sum_comp] at key ⊢
  have row : ∀ a, (X * InducedMonomialMatrix₂ H s φ (c * g * c)) (π a) b = (φ (u b))⁻¹ * InducedMonomialInvMatrix H s φ g (π a) (π b) := fun a => by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp only [X, if_pos, ent]
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hne _ (hπ a)), one_mul]
    · intro k _ hk; simp [X, inj.eq_iff, hk.symm]
    · simp
  calc ∑ a, (InducedMonomialMatrix₂ H s φ g)ᵀ j (π a) * (X * InducedMonomialMatrix₂ H s φ (c * g * c)) (π a) b
      = (φ (u b))⁻¹ * ∑ a, (InducedMonomialMatrix₂ H s φ g)ᵀ j (π a) * InducedMonomialInvMatrix H s φ g (π a) (π b) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [row]; ring
    _ = X j b := by
        rw [key, Matrix.one_apply]
        simp [X]

end ArtinGaloisProofs.InducedConjugateSelfDual
