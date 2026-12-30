import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.DistinctPlaces

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets IsAbelianProPQuotient₂ SmallV sqrtF I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum)
noncomputable section
namespace ArtinGaloisProofs.InertiaImageInvariantHom

def InertiaW : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (c : AbsGaloisRat) (Pv : Ideal Zb) (dW : ℕ)
  (aw : AbsGaloisRat → Fin dW → ℤ_[p]), d9.IsAdaptedConjugation c → SmallV d8 Pv → IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c Pv dW aw →
  ∃ x ∈ Ine Pv ⊓ Gal (d9.K ⊔ d6.Mt), aw x ≠ 0

theorem of_inertia (hX : InertiaW) : ArtinGalois.BNodes18.ConjDistinctW := by
  unfold ArtinGalois.BNodes18.ConjDistinctW
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 c Pv dW aw tt hc hsv hW htt a b hab F' hF'
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, hx0⟩ := hX p d1 d2 d3 d4 d5 d6 d7 d8 d9 c Pv dW aw hc hsv hW
  obtain ⟨hxI, hxA⟩ := Subgroup.mem_inf.mp hx
  have tF : ∀ i, tt i ∈ Gal d9.F := fun i => ArtinGaloisProofs.b1_b23.gal_anti le_sup_right (htt.1 i)
  have conjG : ∀ g ∈ Gal d9.F, ∀ h ∈ Gal (d9.K ⊔ d6.Mt), g * h * g⁻¹ ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M) :=
    fun g hg h hh => mem_gal_k_sup_F_sup_M d9 (ArtinGaloisProofs.b1_b23.conj_mem_gal_sup_dihedralField d9 hg hh)
  have conjG' : ∀ i, ∀ h ∈ Gal (d9.K ⊔ d6.Mt), (tt i)⁻¹ * h * tt i ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M) := by
    intro i h hh
    simpa using conjG _ (inv_mem (tF i)) h hh
  have hl : ∀ u ∈ Gal (d9.K ⊔ d6.Mt), ∀ v ∈ Gal (d9.K ⊔ d6.Mt),
      (fun h => aw ((tt a)⁻¹ * h * tt a) - aw ((tt b)⁻¹ * h * tt b)) (u * v) =
      (fun h => aw ((tt a)⁻¹ * h * tt a) - aw ((tt b)⁻¹ * h * tt b)) u +
      (fun h => aw ((tt a)⁻¹ * h * tt a) - aw ((tt b)⁻¹ * h * tt b)) v := by
    intro u hu v hv
    have e : ∀ i, (tt i)⁻¹ * (u * v) * tt i = ((tt i)⁻¹ * u * tt i) * ((tt i)⁻¹ * v * tt i) := fun i => by group
    dsimp only
    rw [e a, e b, hW.hom _ (conjG' a u hu) _ (conjG' a v hv), hW.hom _ (conjG' b u hu) _ (conjG' b v hv)]
    abel
  haveI := hF'
  have hinv := inv_of_vanish (ArtinGaloisProofs.b1_b23.F_le d9) d10.hΩ.1 d10.hΩ.2.2.2.2.1 d10.hΩ.2.1
    (fun g hg h hh => ArtinGaloisProofs.b1_b23.conj_mem_gal_sup_dihedralField d9 hg hh) hl (Gal F') (IntermediateField.fixingSubgroup_isOpen F')
    (fun h hh => sub_eq_zero.mpr (hcon h hh))
  have zero : ∀ i j : Fin p, i ≠ j → aw (((tt j)⁻¹ * tt i) * x * ((tt j)⁻¹ * tt i)⁻¹) = 0 := by
    intro i j hij
    have hvF : (tt j)⁻¹ * tt i ∈ Gal d9.F := mul_mem (inv_mem (tF j)) (tF i)
    exact hW.ram _ (max_smul hsv.1.1 _) (not_same_v d9 htt hsv.1 hij) (not_same_c d9 hc htt hsv.1 i j) _
      (Subgroup.mem_inf.mpr ⟨conj_mem_inertia_smul₁₆ hxI, conjG _ hvF x hxA⟩)
  have hh : tt a * x * (tt a)⁻¹ ∈ Gal (d9.K ⊔ d6.Mt) := ArtinGaloisProofs.b1_b23.conj_mem_gal_sup_dihedralField d9 (tF a) hxA
  have hg : tt b * (tt a)⁻¹ ∈ Gal d9.F := mul_mem (tF b) (inv_mem (tF a))
  have e := hinv _ hg _ hh
  have r1 : (tt a)⁻¹ * (tt b * (tt a)⁻¹ * (tt a * x * (tt a)⁻¹) * (tt b * (tt a)⁻¹)⁻¹) * tt a =
      ((tt a)⁻¹ * tt b) * x * ((tt a)⁻¹ * tt b)⁻¹ := by group
  have r2 : (tt b)⁻¹ * (tt b * (tt a)⁻¹ * (tt a * x * (tt a)⁻¹) * (tt b * (tt a)⁻¹)⁻¹) * tt b = x := by group
  have r3 : (tt a)⁻¹ * (tt a * x * (tt a)⁻¹) * tt a = x := by group
  have r4 : (tt b)⁻¹ * (tt a * x * (tt a)⁻¹) * tt b = ((tt b)⁻¹ * tt a) * x * ((tt b)⁻¹ * tt a)⁻¹ := by group
  rw [r1, r2, r3, r4, zero b a (Ne.symm hab), zero a b hab, zero_sub, sub_zero] at e
  apply hx0
  have h2 : (2 : ℕ) • aw x = 0 := by
    rw [two_nsmul]
    nth_rewrite 1 [← e]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end ArtinGaloisProofs.InertiaImageInvariantHom
