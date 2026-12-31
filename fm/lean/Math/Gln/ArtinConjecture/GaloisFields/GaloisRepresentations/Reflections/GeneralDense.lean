import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.GeneralOpen
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.TotallyRealBase

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.ReflectionExistence
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem finiteDimensional_sup_dihedralField (d9 : I9 d8) : FiniteDimensional ℚ (d9.K ⊔ d6.Mt : Fld) := by
  have := ArtinGaloisProofs.B3setup.fd_F d9
  have : FiniteDimensional ℚ d1.L := d1.fdL
  have := ArtinGaloisProofs.B3setup.fd_k d2
  have := ArtinGaloisProofs.LargeFieldExistence.dihedralField_finiteDimensional d6
  have := ArtinGaloisProofs.LargeFieldExistence.fd_cyc p (Fact.out : p.Prime).pos
  show FiniteDimensional ℚ (d1.L ⊔ d2.k ⊔ d9.F ⊔ DworkFamily.St.cyc p ⊔ d6.Mt : Fld)
  infer_instance

theorem c_inv {d9 : I9 d8} {c : AbsGaloisRat} (hc : d9.IsAdaptedConjugation c) {lam : AbsGaloisRat → ℤ_[p]} (h1 : Adm d2.E lam) {h : AbsGaloisRat}
    (hh : h ∈ Gal d2.E) : lam (c * h * c⁻¹) = -lam h := by
  obtain ⟨c', hc', hcc⟩ := hc.2.2.1
  have hu : c'⁻¹ * c ∈ Gal d2.E := gal_mem.mpr fun x hx => by
    have hx' : x ∈ d2.k ⊔ DworkFamily.St.cyc p := (le_sup_left.trans le_sup_left : d2.E ≤ d2.k).trans le_sup_left hx
    show c'⁻¹ (c x) = x
    rw [hcc x hx']
    exact c'.symm_apply_apply x
  have e : c * h * c⁻¹ = c' * ((c'⁻¹ * c) * h * (c'⁻¹ * c)⁻¹) * c'⁻¹ := by group
  rw [e, h1.2.2.1 c' hc' _ (mul_mem (mul_mem hu hh) (inv_mem hu)), lam_conj h1.1 hu hh]

theorem exists_ne_zero_on_open_subgroup (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {c : AbsGaloisRat} (hc : d9.IsAdaptedConjugation c) {lam : AbsGaloisRat → ℤ_[p]} (h1 : Adm d2.E lam)
    (U : Subgroup AbsGaloisRat) (hU : IsOpen (U : Set AbsGaloisRat)) : ∃ u ∈ U ⊓ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), lam u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hEA : d2.E ≤ d9.K ⊔ d6.Mt := (E_le_K d9).trans le_sup_left
  let L : AbsGaloisRat → Ql p := fun x => algebraMap ℚ_[p] (Ql p) (lam x)
  have hl : ∀ a ∈ Gal (d9.K ⊔ d6.Mt), ∀ b ∈ Gal (d9.K ⊔ d6.Mt), L (a * b) = L a + L b := by
    intro a ha b hb
    simp only [L, h1.1 a (gal_anti hEA ha) b (gal_anti hEA hb), PadicInt.coe_add, map_add]
  have hinvF := inv_of_vanish (p := p) (F_le d9) d10.hΩ.1 d10.hΩ.2.2.2.2.1 d10.hΩ.2.1
    (fun g hg h hh => conj_mem_gal_sup_dihedralField d9 hg hh) hl U hU (fun h hh => by simp [L, hcon h hh])
  have hzero : ∀ h ∈ Gal (d9.K ⊔ d6.Mt), lam h = 0 := by
    intro h hh
    have e1 := hinvF c hc.1 h hh
    simp only [L, c_inv hc h1 (gal_anti hEA hh), PadicInt.coe_neg, map_neg] at e1
    have e2 : algebraMap ℚ_[p] (Ql p) (lam h) = 0 := by
      have : (2 : Ql p) * algebraMap ℚ_[p] (Ql p) (lam h) = 0 := by linear_combination -e1
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    rw [map_eq_zero_iff _ (algebraMap ℚ_[p] (Ql p)).injective, PadicInt.coe_eq_zero] at e2
    exact e2
  obtain ⟨k1, hk1, hne1⟩ := h1.2.2.2
  have := finiteDimensional_sup_dihedralField d9
  have hop := IntermediateField.fixingSubgroup_isOpen (d9.K ⊔ d6.Mt)
  have := Subgroup.quotient_finite_of_isOpen (Gal (d9.K ⊔ d6.Mt)) hop
  have := Subgroup.finiteIndex_of_finite_quotient (H := Gal (d9.K ⊔ d6.Mt))
  obtain ⟨n, hn0, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := Gal (d9.K ⊔ d6.Mt)) Subgroup.FiniteIndex.index_ne_zero k1
  have := hzero _ hmem
  rw [lam_pow h1.1 hk1] at this
  rcases mul_eq_zero.mp this with h | h
  · exact hn0.ne' (by exact_mod_cast h)
  · exact hne1 h

theorem gen_dense (R1 : ArtinGalois.BNodes18.AntiCycRank1) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {c : AbsGaloisRat} (hc : d9.IsAdaptedConjugation c)
    (O : Set AbsGaloisRat) (hO : IsOpen O) (hne : ∃ h ∈ O, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω h) :
    ∃ h ∈ O, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω h ∧ General (p := p) d2.E h := by
  obtain ⟨h0, hh0O, hr0⟩ := hne
  by_cases hA : ∃ lam1 : AbsGaloisRat → ℤ_[p], Adm d2.E lam1
  swap
  · exact ⟨h0, hh0O, hr0, fun lam a b c d => absurd ⟨lam, a, b, c, d⟩ hA⟩
  obtain ⟨lam1, h1⟩ := hA
  by_cases hz : lam1 h0 = 0
  swap
  · exact ⟨h0, hh0O, hr0, general_of R1 h1 (E_of_refl hr0) hz⟩
  have hnb : (fun u => h0 * u) ⁻¹' O ∈ nhds (1 : AbsGaloisRat) :=
    (hO.preimage (continuous_const_mul h0)).mem_nhds (by simpa using hh0O)
  obtain ⟨E', hE'fd, hE'⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).mp hnb
  have := hE'fd
  obtain ⟨u, ⟨huE, huA⟩, hu⟩ := exists_ne_zero_on_open_subgroup d9 d10 hc h1 E'.fixingSubgroup E'.fixingSubgroup_isOpen
  obtain ⟨huKM, huΩ⟩ := gal_sup.mp huA
  have huK := (gal_sup.mp huKM).1
  have huMt := (gal_sup.mp huKM).2
  have huF : u ∈ Gal d9.F := gal_anti (F_le d9) huKM
  have hr : Refl d9.F (d9.K ⊔ d10.Ω) d2.ω (h0 * u) := by
    refine ⟨mul_mem hr0.1 huF, mul_mem hr0.2.1 (gal_sup.mpr ⟨huK, huΩ⟩), ?_⟩
    have e : (h0 * u) (ArtinGalois.Data.sq (d2.l1 : ℚ)) = h0 (ArtinGalois.Data.sq (d2.l1 : ℚ)) := by
      show h0 (u _) = _
      rw [gal_mem.mp huMt _ (sqrt_l1_mem_dihedralField d6)]
    have := hr0.2.2
    unfold I2.ω quad at this ⊢
    rw [e]
    exact this
  refine ⟨h0 * u, hE' huE, hr, general_of R1 h1 (E_of_refl hr) ?_⟩
  rw [h1.1 _ (E_of_refl hr0) _ (gal_anti (E_le_K d9) huK), hz, zero_add]
  exact hu

end ArtinGaloisProofs.ReflectionExistence
