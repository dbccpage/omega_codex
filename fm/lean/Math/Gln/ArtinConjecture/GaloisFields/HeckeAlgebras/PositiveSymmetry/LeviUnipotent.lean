import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveSymmetry.ParahoricSubgroup
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PositiveMonoidSymmetry
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K} (p : Fin D.N → Prop)

lemma hasIntegralValuedEntries_of_mem_integralPoints {g : LocalGeneralLinear D w} (hg : g ∈ IntegralGeneralLinear₃ D w) : HasIntegralValuedEntries g.val := hg.1
lemma hasIntegralValuedEntries_inv_of_mem_integralPoints {g : LocalGeneralLinear D w} (hg : g ∈ IntegralGeneralLinear₃ D w) : HasIntegralValuedEntries (g⁻¹).val := hg.2

lemma levi_conj_mem_unipotent {m n : LocalGeneralLinear D w} (hm : m ∈ LKs p) (hn : n ∈ NKs p) : m * n * m⁻¹ ∈ NKs p := by
  have hm' : (m⁻¹).val * CoordinateProjection D w p = CoordinateProjection D w p * (m⁻¹).val := (LKs p).inv_mem hm
  have hP := (isComplementaryIdempotents_coordinateProjection (D := D) (w := w) p).comm_P (show m.val * CoordinateProjection D w p = CoordinateProjection D w p * m.val from hm)
  have hP' := (isComplementaryIdempotents_coordinateProjection (D := D) (w := w) p).comm_P hm'
  have hmE : m.val * CoordinateProjection D w p = CoordinateProjection D w p * m.val := hm
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    calc ComplementProjectionMatrix D w p * (m.val * n.val * (m⁻¹).val) = (ComplementProjectionMatrix D w p * m.val) * n.val * (m⁻¹).val := by
          simp only [mul_assoc]
      _ = m.val * (ComplementProjectionMatrix D w p * n.val) * (m⁻¹).val := by rw [← hP]; simp only [mul_assoc]
      _ = _ := by rw [hn.1, hP, mul_assoc, Units.mul_inv, mul_one]
  · rw [Units.val_mul, Units.val_mul]
    calc m.val * n.val * (m⁻¹).val * CoordinateProjection D w p = m.val * n.val * ((m⁻¹).val * CoordinateProjection D w p) := by
          simp only [mul_assoc]
      _ = m.val * (n.val * CoordinateProjection D w p) * (m⁻¹).val := by rw [hm']; simp only [mul_assoc]
      _ = _ := by rw [hn.2, hmE, mul_assoc, Units.mul_inv, mul_one]

def mkS (J : Subgroup (LocalGeneralLinear D w)) (hJ : ∀ g, g ∈ J ↔ g ∈ ParahoricSideSet p) : Setup (LocalGeneralLinear D w) where
  J := J
  L0 := LKs p ⊓ GOs D w
  N0 := NKs p ⊓ GOs D w
  NK := NKs p
  LK := LKs p
  hN0 := fun g hg => (hJ g).2 ⟨hg.2, fun i j hi hj => by
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    by_cases h0 : g.val i j = 0
    · rw [h0, Valuation.map_zero]; exact zero_le'
    · exact absurd hi (not_not.2 (and_not_of_entry_ne_zero_of_mem_NKs p hg.1 hij h0).1)⟩
  hL0 := fun g hg => (hJ g).2 ⟨hg.2, fun i j hi hj => by
    rw [entry_eq_zero_of_mem_LKs p hg.1 (show p i ↔ ¬ p j from ⟨fun h => absurd h hi, fun h => absurd hj h⟩), Valuation.map_zero]
    exact zero_le'⟩
  baseSubgroup_le := inf_le_left
  L0_le_LK := inf_le_left
  hnorm := fun m hm n hn => levi_conj_mem_unipotent p hm hn
  L0_normalizes_N0 := fun m hm n hn => ⟨levi_conj_mem_unipotent p hm.1 hn.1, (GOs D w).mul_mem ((GOs D w).mul_mem hm.2 hn.2) ((GOs D w).inv_mem hm.2)⟩
  hM4 := fun n hn m hm hJm => by
    have hI := isComplementaryIdempotents_coordinateProjection (D := D) (w := w) p
    have hnm : n * m ∈ IntegralGeneralLinear₃ D w := ((hJ _).1 hJm).1
    have hmE : m.val * CoordinateProjection D w p = CoordinateProjection D w p * m.val := hm
    have hmi : (m⁻¹).val * CoordinateProjection D w p = CoordinateProjection D w p * (m⁻¹).val := (LKs p).inv_mem hm
    have hni := (NKs p).inv_mem hn
    have e1 := hI.blk hn.1 hn.2 hmE
    have e2 := hI.blk' hni.1 hni.2 hmi
    have i1 : HasIntegralValuedEntries m.val := by
      rw [e1, ← Units.val_mul]
      exact hasIntegralValuedEntries_add (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_coordinateProjection p) hnm.1) (hasIntegralValuedEntries_coordinateProjection p)) (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_complementProjectionMatrix p) hnm.1) (hasIntegralValuedEntries_complementProjectionMatrix p))
    have i2 : HasIntegralValuedEntries (m⁻¹).val := by
      rw [e2, ← Units.val_mul, ← mul_inv_rev]
      exact hasIntegralValuedEntries_add (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_coordinateProjection p) hnm.2) (hasIntegralValuedEntries_coordinateProjection p)) (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_complementProjectionMatrix p) hnm.2) (hasIntegralValuedEntries_complementProjectionMatrix p))
    have hmO : m ∈ GOs D w := ⟨i1, i2⟩
    refine ⟨⟨hn, ?_⟩, ⟨hm, hmO⟩⟩
    have : n = n * m * m⁻¹ := by group
    rw [this]; exact (GOs D w).mul_mem hnm ((GOs D w).inv_mem hmO)

end ArtinGaloisProofs.PositiveMonoidSymmetry
