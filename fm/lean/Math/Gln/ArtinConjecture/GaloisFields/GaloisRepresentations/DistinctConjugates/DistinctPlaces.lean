import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.InvariantHomomorphisms

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets IsAbelianProPQuotient₂ SmallV sqrtF I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum)
noncomputable section
namespace ArtinGaloisProofs.InertiaImageInvariantHom

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7}

theorem mem_gal_k_sup_F_sup_M (d9 : I9 d8) {h : AbsGaloisRat} (hh : h ∈ Gal (d9.K ⊔ d6.Mt)) :
    h ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M) := by
  simp only [I9.K, ArtinGalois.Data.Kf, ArtinGaloisProofs.b1_b23.gal_sup] at hh ⊢
  obtain ⟨⟨⟨⟨_, hk⟩, hF⟩, _⟩, hMt⟩ := hh
  obtain ⟨hkp, hc, -⟩ := (d6.hMt h).mp hMt
  exact ⟨⟨hk, hF⟩, (d6.hM h).mpr ⟨hkp, hc⟩⟩

theorem extensionField_le_sup_auxiliaryField (d9 : I9 d8) : d7.kk ≤ d2.k ⊔ d9.F :=
  sup_le le_sup_left ((le_sup_left.trans (ArtinGaloisProofs.b1_b23.base_le d9)).trans le_sup_right)

theorem subfieldE_le_compositum : d2.E ≤ d7.frakKCompositumM :=
  ((le_sup_left.trans le_sup_left : d2.E ≤ d2.k).trans (le_sup_left : d2.k ≤ d7.kk)).trans le_sup_left

theorem not_same_v (d9 : I9 d8) {tt : Fin p → AbsGaloisRat}
    (htt : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt)
    {Pv : Ideal Zb} (hPv : Over p Pv) {a b : Fin p} (hab : a ≠ b) :
    ¬ LieOverSamePlace d7.frakKCompositumM (((tt b)⁻¹ * tt a) • Pv) Pv := by
  intro hs
  haveI := hPv.1
  haveI := ArtinGaloisProofs.InducedHodgeTateWeightStep.finiteDimensional_compositum d7
  obtain ⟨g, hg, e⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F d7.frakKCompositumM Pv (((tt b)⁻¹ * tt a) • Pv) (Eq.symm hs)
  have hv : (tt b)⁻¹ * tt a ∈ Gal (d2.k ⊔ d9.F) := mul_mem (inv_mem (htt.1 b)) (htt.1 a)
  have hd : g⁻¹ * ((tt b)⁻¹ * tt a) ∈ DecompositionGroupAt Pv := by
    show (g⁻¹ * ((tt b)⁻¹ * tt a)) • Pv = Pv
    rw [mul_smul, e, inv_smul_smul]
  have hk : g⁻¹ * ((tt b)⁻¹ * tt a) ∈ Gal d7.kk :=
    mul_mem (inv_mem (ArtinGaloisProofs.b1_b23.gal_anti le_sup_left hg)) (ArtinGaloisProofs.b1_b23.gal_anti (extensionField_le_sup_auxiliaryField d9) hv)
  have h1 := ArtinGaloisProofs.InducedRepresentationBreaks.mem_gal_compositum_of_mem_decomposition d7 hPv hd hk
  have h2 : (tt b)⁻¹ * tt a ∈ Gal d7.frakKCompositumM := by
    simpa using mul_mem hg h1
  have h3 : (tt b)⁻¹ * tt a ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M) :=
    ArtinGaloisProofs.b1_b23.gal_sup.mpr ⟨hv, ArtinGaloisProofs.b1_b23.gal_anti le_sup_right h2⟩
  exact hab (htt.2.1 b a h3).symm

theorem not_same_c (d9 : I9 d8) {c : AbsGaloisRat} (hc : d9.IsAdaptedConjugation c) {tt : Fin p → AbsGaloisRat}
    (htt : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt)
    {Pv : Ideal Zb} (hPv : Over p Pv) (a b : Fin p) :
    ¬ LieOverSamePlace d7.frakKCompositumM (((tt b)⁻¹ * tt a) • Pv) (c • Pv) := by
  intro hs
  have hv : (tt b)⁻¹ * tt a ∈ Gal (d2.k ⊔ d9.F) := mul_mem (inv_mem (htt.1 b)) (htt.1 a)
  have hvE : (tt b)⁻¹ * tt a ∈ Gal d2.E :=
    ArtinGaloisProofs.b1_b23.gal_anti ((le_sup_left.trans le_sup_left : d2.E ≤ d2.k).trans le_sup_left) hv
  have h1 : LieOverSamePlace d2.E (((tt b)⁻¹ * tt a) • Pv) (c • Pv) := ArtinGaloisProofs.InducedRepresentationBreaks.samePl_mono subfieldE_le_compositum hs
  have h2 : LieOverSamePlace d2.E (((tt b)⁻¹ * tt a) • Pv) Pv := ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul hvE Pv
  have h3 : LieOverSamePlace d2.E Pv (c • Pv) := Eq.trans (Eq.symm h2) h1
  haveI := hPv.1
  obtain ⟨g, hg, e⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F d2.E Pv (c • Pv) h3
  have hd : g⁻¹ * c ∈ DecompositionGroupAt Pv := by
    show (g⁻¹ * c) • Pv = Pv
    rw [mul_smul, e, inv_smul_smul]
  set s := ArtinGalois.Data.sq (-(d2.q1 : ℚ)) with hs_def
  have hsE : s ∈ d2.E := IntermediateField.mem_adjoin_simple_self ℚ _
  have hfix : (g⁻¹ * c) s = s := by
    have := d3.split Pv hPv.1 hPv.2 _ hd 1 s (le_sup_left (b := sqrtF (-(d2.q2 : ℚ))) hsE)
    simpa using this
  have hgs : g s = s := ArtinGaloisProofs.b1_b23.gal_mem.mp hg s hsE
  have hcs : c s = s := by
    calc c s = g ((g⁻¹ * c) s) := by rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
      _ = g s := by rw [hfix]
      _ = s := hgs
  obtain ⟨c', hcc, hcc'⟩ := hc.2.2.1
  have hq : (0 : ℚ) < d2.q1 := by exact_mod_cast d2.prime.1.pos
  have hneg := ArtinGaloisProofs.InducedHodgeTateWeightStep.cc_neg hcc (a := -(d2.q1 : ℚ)) (by linarith)
  have hsk : s ∈ d2.k ⊔ cyc p :=
    (le_sup_left : d2.k ≤ d2.k ⊔ cyc p) ((le_sup_left.trans le_sup_left : d2.E ≤ d2.k) hsE)
  rw [← hcc' s hsk, hcs] at hneg
  have h0 : s = 0 := by
    have : (2 : Qb) * s = 0 := by rw [two_mul]; nth_rewrite 1 [hneg]; exact neg_add_cancel s
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have := ArtinGaloisProofs.InducedHodgeTateWeightStep.sq_sq (-(d2.q1 : ℚ))
  rw [← hs_def, h0, zero_pow two_ne_zero] at this
  have h4 : (-(d2.q1 : ℚ)) = 0 := by
    have := this.symm
    rwa [map_eq_zero_iff _ (algebraMap ℚ Qb).injective] at this
  linarith

end ArtinGaloisProofs.InertiaImageInvariantHom
