import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.CoreStatements
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.EvenValuation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DistinctBlocks
open ArtinGalois.Fam ArtinGalois.Fam.InertHeckePolyShape ArtinGaloisProofs.InertHeckePolyShape
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
variable {B : Base} {D : Datum B}

theorem blk_distinct (A : F0 D) {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (hω : A.ω g = -1) :
    Function.Injective (blk A hg hω).x ∧ Function.Injective (blk A hg hω).y ∧
      ∀ k k', (blk A hg hω).x k ≠ (blk A hg hω).y k' ∧ (blk A hg hω).x k ≠ (blk A hg hω).z ∧
        (blk A hg hω).y k ≠ (blk A hg hω).z := by
  refine ⟨fun k k' h => ?_, fun k k' h => ?_, fun k k' => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩ <;>
    simpa using phi_inj A g h

theorem inertHeckePolyShape_of_axisValues (hC : AxisValuesAtAlmostAllPlaces) (h1 : InHecke2) (h2 : CoefficientRingProperties) (h3 : WeightRingProperties) (h4 : AxisWeightMapUnique) : InertHeckePolyShape := by
  intro B D A c hc
  filter_upwards [hC B D A c h1 h2 h3 h4 hc] with w hw
  intro P f hP hf hω
  have hfF : f ∈ Gal D.F := ArtinGaloisProofs.F8E_8a.kF_F (ArtinGaloisProofs.F8E_8a.K_kF hf.1)
  have hg : f⁻¹ ∈ Gal D.kF := ArtinGaloisProofs.F8E_8a.K_kF (inv_mem hf.1)
  have hω' : A.ω f⁻¹ = -1 := by rw [ArtinGaloisProofs.F8E_8a.ω_inv A hfF]; exact hω
  refine ⟨A.InducedAxisMatrix c f⁻¹ (blk A hg hω').z (blk A hg hω').z, fun k => A.InducedAxisMatrix c f⁻¹ ((blk A hg hω').x k)
    ((blk A hg hω').y k) * A.InducedAxisMatrix c f⁻¹ ((blk A hg hω').y k) ((blk A hg hω').x k), charpoly_blk A c hg hω', fun i => ?_⟩
  obtain ⟨η₁, E, v, hn, hv, hmem, hz1, hz2, hodd, hne⟩ := hw P f hP hf hω (blk A hg hω') i (blk_distinct A hg hω')
  set bl := blk A hg hω'
  set h0 := (A.t bl.z)⁻¹ * f⁻¹ * A.t bl.z
  have key : ∀ (n : ℕ) (e : A.AxisIwasawaAlgebra c →+* Ql B.p), A.EvI (η₁ ^ n) e → ∀ k,
      e (A.InducedAxisMatrix c f⁻¹ (bl.x k) (bl.y k) * A.InducedAxisMatrix c f⁻¹ (bl.y k) (bl.x k)) = psp A bl k * etp A bl η₁ k ^ n := by
    intro n e he k
    rw [map_mul, ev_entry A c hc he (bl.hxy k), ev_entry A c hc he (bl.hyx k)]
    simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, psp, etp]
    ring
  have key0 : ∀ (n : ℕ) (e : A.AxisIwasawaAlgebra c →+* Ql B.p), A.EvI (η₁ ^ n) e →
      e (A.InducedAxisMatrix c f⁻¹ bl.z bl.z) = (A.ψ h0).val 0 0 * (η₁ (A.xi h0) : Ql B.p) ^ n := by
    intro n e he
    rw [ev_entry A c hc he bl.hz]
    simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    rfl
  have ha : ∀ k, psp A bl k ∈ E := fun k => (hmem k).1
  have hb : ∀ k, etp A bl η₁ k ∈ E := fun k => (hmem k).2
  set M : ℕ := (∑ k, (v (psp A bl k) - v (psp A bl i)).natAbs) + 1 with hM
  set n : ℕ := 2 * M + (if Even (v (psp A bl i)) then 1 else 0) with hn'
  obtain ⟨hAri, ⟨e, he⟩, hVal⟩ := hn n
  have hvu : ∀ k, v (psp A bl k * etp A bl η₁ k ^ n) = v (psp A bl k) + n * v (etp A bl η₁ k) := fun k =>
    v_pow hv (ha k) (hb k) (psp_ne A bl k) (etp_ne_zero A bl η₁ k) n
  have hu0 : psp A bl i * etp A bl η₁ i ^ n ≠ 0 := mul_ne_zero (psp_ne A bl i) (pow_ne_zero _ (etp_ne_zero A bl η₁ i))
  have huE : psp A bl i * etp A bl η₁ i ^ n ∈ E := mul_mem (ha i) (pow_mem (hb i) n)
  have hodd_u : Odd (v (psp A bl i * etp A bl η₁ i ^ n)) := by
    rw [hvu i]
    rcases Int.even_or_odd (v (psp A bl i)) with h | h
    · have hn1 : Odd (n : ℤ) := by
        rw [hn', if_pos h]; push_cast; exact ⟨M, by ring⟩
      exact Even.add_odd h (Odd.mul hn1 hodd)
    · have hn1 : Even (n : ℤ) := by
        rw [hn', if_neg (Int.not_even_iff_odd.2 h)]; push_cast; exact ⟨M, by ring⟩
      exact Odd.add_even h (Even.mul_right hn1 _)
  refine ⟨η₁ ^ n, e, E, hAri, he, hVal, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key n e he]; exact hu0
  · intro z hz hzu
    rw [key n e he] at hzu
    have hz0 : z ≠ 0 := by rintro rfl; exact hu0 (by rw [← hzu]; ring)
    have := v_sq hv hz hz0
    rw [hzu] at this
    exact (Int.not_even_iff_odd.2 hodd_u) this
  · rw [key n e he]; exact huE
  · rw [key n e he, key0 n e he]
    intro hzu
    have hw0 : (A.ψ h0).val 0 0 * (η₁ (A.xi h0) : Ql B.p) ^ n ∈ E := mul_mem hz1 (pow_mem hz2 n)
    have hw00 : (A.ψ h0).val 0 0 * (η₁ (A.xi h0) : Ql B.p) ^ n ≠ 0 :=
      mul_ne_zero (ψ_ne A h0) (pow_ne_zero _ (Units.ne_zero _))
    have := v_sq hv hw0 hw00
    rw [← hzu] at this
    exact (Int.not_even_iff_odd.2 hodd_u) this
  · intro k hk hku
    rw [key n e he, key n e he] at hku
    have e1 := congrArg v hku
    rw [hvu i, hvu k] at e1
    have hd : v (etp A bl η₁ i) - v (etp A bl η₁ k) ≠ 0 := sub_ne_zero.2 (hne k hk).symm
    have e2 : (n : ℤ) * (v (etp A bl η₁ i) - v (etp A bl η₁ k)) = v (psp A bl k) - v (psp A bl i) := by
      linear_combination e1
    have e3 := congrArg Int.natAbs e2
    rw [Int.natAbs_mul, Int.natAbs_natCast] at e3
    have e4 : n ≤ n * (v (etp A bl η₁ i) - v (etp A bl η₁ k)).natAbs :=
      Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hd)
    have e5 : (v (psp A bl k) - v (psp A bl i)).natAbs ≤ ∑ k, (v (psp A bl k) - v (psp A bl i)).natAbs :=
      Finset.single_le_sum (f := fun k => (v (psp A bl k) - v (psp A bl i)).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
    have e6 : M ≤ n := by rw [hn']; split_ifs <;> omega
    omega

theorem familyValueImplication_of_axisValues (hC : AxisValuesAtAlmostAllPlaces) : ArtinGalois.Fam.InertHeckePolyShapeImplication := by
  unfold ArtinGalois.Fam.InertHeckePolyShapeImplication
  intro _ h1 h2 h3 h4
  exact inertHeckePolyShape_of_axisValues hC h1 h2 h3 h4

end ArtinGaloisProofs.DistinctBlocks

theorem ArtinGalois.Fam.InertHeckePolyShape.n_join2_holds : ArtinGalois.Fam.InertHeckePolyShape.FamilyValueOfAxisValues := by
  unfold ArtinGalois.Fam.InertHeckePolyShape.FamilyValueOfAxisValues
  exact ArtinGaloisProofs.DistinctBlocks.familyValueImplication_of_axisValues
