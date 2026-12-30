import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.TotallyRealBase
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise NumberField
open DworkFamily.St RegularReciprocity.PadicHodgeComparison NumberField
open ArtinGalois.Data (LieOverSamePlace Over sqrtF I1 I2 I3 I4 I5 I6 I7 I8)
noncomputable section
namespace ArtinGaloisProofs.LargeFieldExistence

theorem one_ext {R : Type} [Semiring R] {x y : Matrix (Fin 1) (Fin 1) R} (h : x 0 0 = y 0 0) : x = y := by
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  exact h

section psi
variable {p : ℕ} [Fact p.Prime] {Mf : Fld} {ψ : Rep p 1}

theorem val_mul (hψ : IsRep Mf ψ) {a b : AbsGaloisRat} (ha : a ∈ Gal Mf) (hb : b ∈ Gal Mf) :
    (ψ (a * b)).val 0 0 = (ψ a).val 0 0 * (ψ b).val 0 0 := by
  rw [hψ.1 a ha b hb]
  simp [Matrix.mul_apply]

theorem psi_conj (hψ : IsRep Mf ψ) {a b : AbsGaloisRat} (ha : a ∈ Gal Mf) (hb : b ∈ Gal Mf) : ψ (a⁻¹ * b * a) = ψ b := by
  refine Units.ext (one_ext ?_)
  have h1 : (ψ 1).val 0 0 = 1 := by
    have h := hψ.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h
    have h1 : ψ 1 = 1 := mul_left_cancel (h.symm.trans (mul_one _).symm)
    simp [h1]
  have hi : (ψ a⁻¹).val 0 0 * (ψ a).val 0 0 = 1 := by
    rw [← val_mul hψ (inv_mem ha) ha, inv_mul_cancel, h1]
  rw [val_mul hψ (mul_mem (inv_mem ha) hb) ha, val_mul hψ (inv_mem ha) hb]
  calc (ψ a⁻¹).val 0 0 * (ψ b).val 0 0 * (ψ a).val 0 0
      = ((ψ a⁻¹).val 0 0 * (ψ a).val 0 0) * (ψ b).val 0 0 := by ring
    _ = _ := by rw [hi, one_mul]

end psi

section crys
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6}

theorem subfieldE_le_compositum (d7 : I7 d6) : d2.E ≤ d7.frakKCompositumM :=
  ((le_sup_left.trans le_sup_left : d2.E ≤ d2.k).trans le_sup_left).trans le_sup_left

theorem crys_fields (d8 : I8 d7) (R : Finset AbsGaloisRat) : ∃ X : Fld, FiniteDimensional ℚ X ∧ d7.frakKCompositumM ≤ X ∧
    ∀ ρ ∈ R, (∀ x ∈ d2.E, (d3.j.comp (ρ : Qb →+* Qb)) x = d3.j x) → ∃ (F' : Fld) (P' : Ideal Zb), F' ≤ X ∧
      Ind (d3.j.comp (ρ : Qb →+* Qb)) P' ∧
      IsCrystallineRep (localGaloisSubgroup (d3.j.comp (ρ : Qb →+* Qb)) F' P') (pullbackToLocalGalois (d3.j.comp (ρ : Qb →+* Qb)) d8.ψ) := by
  have C := ctx p
  induction R using Finset.induction_on with
  | empty => exact ⟨d7.frakKCompositumM, finiteDimensional_kM d7, le_rfl, fun ρ h => absurd h (Finset.notMem_empty ρ)⟩
  | insert ρ R _ ih =>
    obtain ⟨X, fX, hX, hR⟩ := ih
    by_cases e : ∀ x ∈ d2.E, (d3.j.comp (ρ : Qb →+* Qb)) x = d3.j x
    · obtain ⟨P', m, q, hP'⟩ := C.tr.ind (d3.j.comp (ρ : Qb →+* Qb))
      obtain ⟨F', -, fF', -, cr, -⟩ := d8.hψ.2.2.2.2 P' ⟨m, q⟩ _ hP' e
      refine ⟨X ⊔ F', inferInstance, hX.trans le_sup_left, fun σ hσ hσe => ?_⟩
      rcases Finset.mem_insert.1 hσ with rfl | hσ
      · exact ⟨F', P', le_sup_right, hP', cr⟩
      · obtain ⟨F'', P'', h1, h2, h3⟩ := hR σ hσ hσe
        exact ⟨F'', P'', h1.trans le_sup_left, h2, h3⟩
    · refine ⟨X, fX, hX, fun σ hσ hσe => ?_⟩
      rcases Finset.mem_insert.1 hσ with rfl | hσ
      · exact absurd hσe e
      · exact hR σ hσ hσe

theorem crys_all (d8 : I8 d7) : ∃ X : Fld, FiniteDimensional ℚ X ∧ d7.frakKCompositumM ≤ X ∧ ∀ N : Fld, Normal ℚ N → X ≤ N →
    ∀ (j'' : Qb →+* Ql p) (G : Subgroup (Γ p)), IsOpen (G : Set (Γ p)) → (∀ γ ∈ G, res j'' γ ∈ Gal N) →
      IsCrystallineRep G (pullbackToLocalGalois j'' d8.ψ) := by
  have C := ctx p
  have := finiteDimensional_kM d7
  obtain ⟨R, hR⟩ := cosets d7.frakKCompositumM
  obtain ⟨X, fX, hMX, hX⟩ := crys_fields d8 R
  refine ⟨X, fX, hMX, fun N hN hXN => ?_⟩
  have hψ := d8.hψ.1
  have key : ∀ j'' : Qb →+* Ql p, (∀ x ∈ d2.E, j'' x = d3.j x) → ∀ G : Subgroup (Γ p),
      IsOpen (G : Set (Γ p)) → (∀ γ ∈ G, res j'' γ ∈ Gal N) → IsCrystallineRep G (pullbackToLocalGalois j'' d8.ψ) := by
    intro j'' hj G oG hG
    obtain ⟨τ, hτ⟩ := exists_comp' d3.j j''
    obtain ⟨ρ, hρR, hρ⟩ := hR τ
    have hh : ρ⁻¹ * τ ∈ Gal (d2.E) := gle (subfieldE_le_compositum d7) hρ
    have agree : ∀ x ∈ d2.E, (d3.j.comp (ρ : Qb →+* Qb)) x = d3.j x := by
      intro x hx
      have e1 : ρ x = τ x := by
        have := mem_gal.1 hh x hx
        have e2 : τ x = ρ ((ρ⁻¹ * τ) x) := by simp [AlgEquiv.mul_apply]
        rw [e2, this]
      show d3.j (ρ x) = d3.j x
      rw [e1]
      have := hj x hx
      rw [hτ] at this
      exact this
    obtain ⟨F', P', hF'X, hInd, hcr⟩ := hX ρ hρR agree
    set h := ρ⁻¹ * τ with hdef
    have e1 : j'' = (d3.j.comp (ρ : Qb →+* Qb)).comp (h : Qb →+* Qb) := by
      rw [hτ]; ext x; simp [hdef, AlgEquiv.mul_apply]
    have hres : ∀ γ, res j'' γ = h⁻¹ * res (d3.j.comp (ρ : Qb →+* Qb)) γ * h := fun γ => by
      rw [e1, res_comp']
    refine (loc_move C (1 : GL (Fin 1) (PadicAlgClosure p)) oG (fun γ hγ => ?_) (fun γ hγ => ?_)).1 hcr
    · refine mem_locR.2 ⟨((ctx p).tr.range P' _ hInd).le ⟨γ, rfl⟩, ?_⟩
      have y := conj_mem_gal_of_normal hN h (hG γ hγ)
      rw [hres γ] at y
      have : h * (h⁻¹ * res (d3.j.comp (ρ : Qb →+* Qb)) γ * h) * h⁻¹ = res (d3.j.comp (ρ : Qb →+* Qb)) γ := by
        group
      rw [this] at y
      exact gle (hF'X.trans hXN) y
    · have hy : res (d3.j.comp (ρ : Qb →+* Qb)) γ ∈ Gal d7.frakKCompositumM := by
        have y := conj_mem_gal_of_normal hN h (hG γ hγ)
        rw [hres γ] at y
        have : h * (h⁻¹ * res (d3.j.comp (ρ : Qb →+* Qb)) γ * h) * h⁻¹ = res (d3.j.comp (ρ : Qb →+* Qb)) γ := by
          group
        rw [this] at y
        exact gle (hMX.trans hXN) y
      show d8.ψ (res j'' γ) = 1 * d8.ψ (res (d3.j.comp (ρ : Qb →+* Qb)) γ) * 1⁻¹
      rw [hres γ, psi_conj hψ hρ hy]
      simp
  intro j'' G oG hG
  by_cases e : ∀ x ∈ d2.E, j'' x = d3.j x
  · exact key j'' e G oG hG
  · obtain ⟨c, hc⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.exists_cc
    have cinv := ArtinGaloisProofs.InducedHodgeTateWeightStep.cc_inv hc
    have hq : (-(d2.q1 : ℚ)) < 0 := neg_lt_zero.2 (by exact_mod_cast d2.prime.1.pos)
    have e' : ∀ x ∈ d2.E, (j''.comp (c : Qb →+* Qb)) x = d3.j x := by
      have hs : j'' (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) ≠ d3.j (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) := fun hs => e fun x hx => by
        induction hx using IntermediateField.adjoin_induction with
        | mem x hx => rw [Set.mem_singleton_iff.1 hx, hs]
        | algebraMap r => rw [eq_ratCast, map_ratCast, map_ratCast]
        | add x y _ _ a b => rw [map_add, map_add, a, b]
        | inv x _ a => rw [map_inv₀, map_inv₀, a]
        | mul x y _ _ a b => rw [map_mul, map_mul, a, b]
      have hn : j'' (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = -d3.j (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) := by
        refine (sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_left hs
        rw [← map_pow, ← map_pow, ArtinGaloisProofs.InducedHodgeTateWeightStep.sq_sq, eq_ratCast, map_ratCast, map_ratCast]
      intro x hx
      show j'' (c x) = d3.j x
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.1 hx, ArtinGaloisProofs.InducedHodgeTateWeightStep.cc_neg hc hq, map_neg, hn, neg_neg]
      | algebraMap r => rw [AlgEquiv.commutes, eq_ratCast, map_ratCast, map_ratCast]
      | add x y _ _ a b => rw [map_add, map_add, map_add, a, b]
      | inv x _ a => rw [map_inv₀, map_inv₀, map_inv₀, a]
      | mul x y _ _ a b => rw [map_mul, map_mul, map_mul, a, b]
    have hres : ∀ γ, res (j''.comp (c : Qb →+* Qb)) γ = c⁻¹ * res j'' γ * c := fun γ => res_comp' j'' c γ
    have k := key (j''.comp (c : Qb →+* Qb)) e' G oG fun γ hγ => by
      rw [hres γ]; exact inv_conj_mem_gal_of_normal hN c (hG γ hγ)
    refine (C.law.dual 1 G _ _ (fun γ hγ => ?_)).1 k
    have hy : c⁻¹ * res j'' γ * c ∈ Gal d7.frakKCompositumM := gle (hMX.trans hXN) (inv_conj_mem_gal_of_normal hN c (hG γ hγ))
    have inv := d8.hψ.2.2.2.1 c hc _ hy
    have cc1 : c * c = 1 := by nth_rewrite 2 [← cinv]; exact mul_inv_cancel c
    have cc : c * (c⁻¹ * res j'' γ * c) * c = res j'' γ := by
      rw [cinv]
      calc c * (c * res j'' γ * c) * c = (c * c) * res j'' γ * (c * c) := by group
        _ = res j'' γ := by rw [cc1]; simp
    rw [cc] at inv
    show (d8.ψ (res j'' γ)).val = ((d8.ψ (res (j''.comp (c : Qb →+* Qb)) γ))⁻¹).val.transpose
    rw [hres γ, inv]
    exact one_ext rfl

end crys
end ArtinGaloisProofs.LargeFieldExistence
