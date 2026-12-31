import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.FixedIndex
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ReflectionFixedIndex
open scoped Classical
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem cc_F (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {c' : AbsGaloisRat} (hc' : RegularReciprocity.St.IsComplexConjugationElement c') : c' ∈ Gal d9.F :=
  gal_mem.mpr fun x hx => d10.hΩ.2.2.1 c' hc' x (d10.hΩ.1 hx)

theorem F_le_K (d9 : I9 d8) : d9.F ≤ d9.K :=
  (le_sup_right : d9.F ≤ d1.L ⊔ d2.k ⊔ d9.F).trans le_sup_left

theorem inv_apply_self (g : AbsGaloisRat) (z : Qb) : g⁻¹ (g z) = z := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem G_on_K (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {c' g₀ h : AbsGaloisRat} (hg₀F : g₀ ∈ Gal d9.F)
    (hg₀ : ∀ x ∈ d9.K ⊔ d10.Ω, g₀ x = c' x) (hhK : h ∈ Gal d9.K) {z : Qb} (hz : z ∈ d9.K) :
    (h * g₀) z = c' z ∧ c' z ∈ d9.K := by
  have h1 : g₀ z ∈ d9.K := ArtinGaloisProofs.ReflectionExistence.stab_of_conj
    (fun u hu => by simpa using ArtinGaloisProofs.ReflectionExistence.K_conj d9 (inv_mem hg₀F) hu) hz
  have e : g₀ z = c' z := hg₀ z (le_sup_left (a := d9.K) hz)
  refine ⟨?_, e ▸ h1⟩
  rw [AlgEquiv.mul_apply, gal_mem.mp hhK _ h1, e]

theorem G_facts (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {c' g₀ h : AbsGaloisRat} (hc' : RegularReciprocity.St.IsComplexConjugationElement c') (hg₀F : g₀ ∈ Gal d9.F)
    (hg₀ : ∀ x ∈ d9.K ⊔ d10.Ω, g₀ x = c' x) (hω : d2.ω g₀ = -1) (hh : h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω)) :
    h * g₀ ∈ Gal d9.F ∧ d2.ω (h * g₀) = -1 ∧ d6.c (h * g₀) = d6.c g₀ ∧
    (∀ z ∈ d9.K, (h * g₀) z = c' z) ∧ (h * g₀) * (h * g₀) ∈ Gal (d9.K ⊔ d6.Mt) := by
  obtain ⟨hKMt, -⟩ := gal_sup.mp hh
  obtain ⟨hK, hMt⟩ := gal_sup.mp hKMt
  obtain ⟨hkp, hch, hωh⟩ := (d6.hMt h).mp hMt
  have hg₀kp : g₀ ∈ Gal d2.kp := gal_anti (ArtinGaloisProofs.InducedMonomialMatrix.plusField_le_auxiliaryField d9) hg₀F
  have hGF : h * g₀ ∈ Gal d9.F := mul_mem (gal_anti (F_le_K d9) hK) hg₀F
  have hGω : d2.ω (h * g₀) = -1 := by rw [omega_mul₂, hωh, hω]; norm_num
  have hGK : ∀ z ∈ d9.K, (h * g₀) z = c' z := fun z hz => (G_on_K d9 d10 hg₀F hg₀ hK hz).1
  refine ⟨hGF, hGω, ?_, hGK, gal_sup.mpr ⟨gal_mem.mpr fun z hz => ?_, ?_⟩⟩
  · rw [d6.cocyc _ hkp _ hg₀kp, hch, hωh]; push_cast; ring
  · rw [AlgEquiv.mul_apply, hGK z hz, hGK _ (G_on_K d9 d10 hg₀F hg₀ hK hz).2, ArtinGaloisProofs.ReflectionExistence.cc_invol hc']
  · exact mul_self_mem_gal_dihedralField d6 (gal_anti (ArtinGaloisProofs.InducedMonomialMatrix.plusField_le_auxiliaryField d9) hGF) hGω

theorem cc_agree_k {c1 c2 : AbsGaloisRat} (h1 : RegularReciprocity.St.IsComplexConjugationElement c1) (h2 : RegularReciprocity.St.IsComplexConjugationElement c2) {z : Qb} (hz : z ∈ d2.k) :
    c1 z = c2 z := by
  have hq1 : (-(d2.q1 : ℚ)) < 0 := by have := d2.prime.1.pos; simp; exact_mod_cast this
  have hq2 : (-(d2.q2 : ℚ)) < 0 := by have := d2.prime.2.1.pos; simp; exact_mod_cast this
  have hl : (0 : ℚ) < (d2.l1 : ℚ) * d2.l2 := by
    have := d2.prime.2.2.1.pos; have := d2.prime.2.2.2.pos; positivity
  have hneg : ∀ {a : ℚ}, a < 0 → (c2 * c1) (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := fun ha => by
    rw [AlgEquiv.mul_apply, ArtinGaloisProofs.ReflectionExistence.cc_neg h1 ha, map_neg, ArtinGaloisProofs.ReflectionExistence.cc_neg h2 ha, neg_neg]
  have hmem : c2 * c1 ∈ Gal d2.k := by
    simp only [I2.k, I2.E, gal_sup]
    refine ⟨⟨ArtinGaloisProofs.ReflectionExistence.mem_gal_sqrtField_of_map_sqrt_eq (hneg hq1), ArtinGaloisProofs.ReflectionExistence.mem_gal_sqrtField_of_map_sqrt_eq (hneg hq2)⟩, ArtinGaloisProofs.ReflectionExistence.mem_gal_sqrtField_of_map_sqrt_eq ?_⟩
    rw [AlgEquiv.mul_apply, ArtinGaloisProofs.ReflectionExistence.cc_pos h1 hl, ArtinGaloisProofs.ReflectionExistence.cc_pos h2 hl]
  have e := gal_mem.mp hmem z hz
  rw [AlgEquiv.mul_apply] at e
  have e2 := congrArg c2 e
  rw [ArtinGaloisProofs.ReflectionExistence.cc_invol h2] at e2
  exact e2

theorem inv_conj_mul_mem_gal_sup (d9 : I9 d8) {c c' G : AbsGaloisRat} (hc : d9.IsAdaptedConjugation c) (hc' : RegularReciprocity.St.IsComplexConjugationElement c') (hGF : G ∈ Gal d9.F)
    (hGK : ∀ z ∈ d9.K, G z = c' z) : c⁻¹ * G ∈ Gal (d2.k ⊔ d9.F) := by
  obtain ⟨hcF, -, ⟨c'', hc'', hcc⟩, -⟩ := hc
  refine gal_sup.mpr ⟨gal_mem.mpr fun z hz => ?_, mul_mem (inv_mem hcF) hGF⟩
  rw [AlgEquiv.mul_apply, hGK z (ArtinGaloisProofs.ReflectionExistence.k_le_K d9 hz), cc_agree_k hc' hc'' hz,
    ← hcc z (le_sup_left (b := cyc p) hz), inv_apply_self]

theorem c'invG (d9 : I9 d8) {c' G : AbsGaloisRat} (hGK : ∀ z ∈ d9.K, G z = c' z) : c'⁻¹ * G ∈ Gal d9.K :=
  gal_mem.mpr fun z hz => by rw [AlgEquiv.mul_apply, hGK z hz, inv_apply_self]

theorem w_mem (d9 : I9 d8) {ε G t : AbsGaloisRat} (hεF : ε ∈ Gal d9.F) (hεG : ε⁻¹ * G ∈ Gal (d2.k ⊔ d9.F))
    (ht : t ∈ Gal (d2.k ⊔ d9.F)) : ε⁻¹ * t⁻¹ * G ∈ Gal (d2.k ⊔ d9.F) := by
  have e : ε⁻¹ * t⁻¹ * G = (ε⁻¹ * t⁻¹ * ε⁻¹⁻¹) * (ε⁻¹ * G) := by group
  rw [e]
  refine mul_mem (gal_sup.mpr ⟨k_conj (gal_sup.mp (inv_mem ht)).1, ?_⟩) hεG
  exact mul_mem (mul_mem (inv_mem hεF) (gal_sup.mp (inv_mem ht)).2) (inv_mem (inv_mem hεF))

theorem perm_ex (d9 : I9 d8) {ε G : AbsGaloisRat} (hεF : ε ∈ Gal d9.F) (hεG : ε⁻¹ * G ∈ Gal (d2.k ⊔ d9.F))
    {tt : Fin p → AbsGaloisRat} (htt : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt) (a : Fin p) :
    ∃ b, ε⁻¹ * (tt a)⁻¹ * G * tt b ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M) := by
  obtain ⟨b, hb⟩ := htt.2.2 _ (inv_mem (w_mem d9 hεF hεG (htt.1 a)))
  refine ⟨b, ?_⟩
  have e : ((tt b)⁻¹ * (ε⁻¹ * (tt a)⁻¹ * G)⁻¹)⁻¹ = ε⁻¹ * (tt a)⁻¹ * G * tt b := by group
  exact e ▸ inv_mem hb

theorem fix_iff (d6 : I6 d5) {kf : Fld} {ε G t : AbsGaloisRat} (hεkp : ε ∈ Gal d2.kp) (hcε : d6.c ε = 0)
    (hG : G ∈ Gal d2.kp) (hω : d2.ω G = -1) (ht : t ∈ Gal d2.kp) (hw : ε⁻¹ * t⁻¹ * G * t ∈ Gal kf) :
    ε⁻¹ * t⁻¹ * G * t ∈ Gal (kf ⊔ d6.M) ↔ 2 * d6.c t = d6.c G := by
  have e : ε⁻¹ * t⁻¹ * G * t = ε⁻¹ * (t⁻¹ * G * t) := by group
  have hX : t⁻¹ * G * t ∈ Gal d2.kp := mul_mem (mul_mem (inv_mem ht) hG) ht
  have hc : d6.c (ε⁻¹ * t⁻¹ * G * t) =
      ((d2.ω ε : ℤ) : ZMod p) * (((d2.ω t : ℤ) : ZMod p) * (d6.c G - 2 * d6.c t)) := by
    rw [e, c_left d6 hεkp hcε hX, c_conj d6 ht hG hω]
  constructor
  · intro hm
    have h0 := ((d6.hM _).mp (gal_sup.mp hm).2).2
    rw [hc] at h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 (omega_cast_ne_zero _)
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (omega_cast_ne_zero _)
    · linear_combination -h2
  · intro h2
    refine gal_sup.mpr ⟨hw, (d6.hM _).mpr ⟨?_, ?_⟩⟩
    · rw [e]; exact mul_mem (inv_mem hεkp) hX
    · rw [hc, ← h2]; ring

theorem inv_conj_mem_gal_k_sup_F_sup_M (d9 : I9 d8) {t y : AbsGaloisRat} (ht : t ∈ Gal (d2.k ⊔ d9.F)) (hy : y ∈ Gal (d9.K ⊔ d6.Mt)) :
    t⁻¹ * y * t ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M) := by
  obtain ⟨hK, hMt⟩ := gal_sup.mp hy
  refine gal_sup.mpr ⟨mul_mem (mul_mem (inv_mem ht) (gal_anti (ArtinGaloisProofs.InducedMonomialMatrix.kF_le_K d9) hK)) ht, ?_⟩
  exact gal_anti (ArtinGaloisProofs.LargeFieldExistence.M_le_dihedralField d6) (ArtinGaloisProofs.HodgeTateWeightRelation.inv_conj_mem_gal_dihedralField (gal_anti (ArtinGaloisProofs.InducedMonomialMatrix.kp_le_k_sup_F d9) ht) hMt)

theorem fin_one_units_inv_apply (U : GL (Fin 1) (Ql p)) : (U⁻¹ : GL (Fin 1) (Ql p)).val 0 0 = (U.val 0 0)⁻¹ := by
  have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) (Ql p) => M 0 0) (Units.mul_inv U)
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h
  exact eq_inv_of_mul_eq_one_right h

theorem v_rel (d9 : I9 d8) {c' G y ta tb : AbsGaloisRat} (hc' : RegularReciprocity.St.IsComplexConjugationElement c') (hm : c'⁻¹ * ta⁻¹ * G * tb ∈ Gal d7.frakKCompositumM)
    (htb : tb ∈ Gal (d2.k ⊔ d9.F)) (hy : y ∈ Gal (d9.K ⊔ d6.Mt)) :
    ArtinGaloisProofs.HodgeTateWeightRelation.v d8 ta (G * y * G⁻¹) = (ArtinGaloisProofs.HodgeTateWeightRelation.v d8 tb y)⁻¹ := by
  rw [cc_inv hc'] at hm
  have hu := ArtinGaloisProofs.HodgeTateWeightRelation.inv_conj_mem_gal_kM d9 htb hy
  have e : ta⁻¹ * (G * y * G⁻¹) * ta =
      c' * ((c' * ta⁻¹ * G * tb) * (tb⁻¹ * y * tb) * (c' * ta⁻¹ * G * tb)⁻¹) * c' := by
    have e1 : c' * ((c' * ta⁻¹ * G * tb) * (tb⁻¹ * y * tb) * (c' * ta⁻¹ * G * tb)⁻¹) * c' =
        (c' * c') * (ta⁻¹ * (G * y * G⁻¹) * ta) * (c'⁻¹ * c') := by group
    rw [e1, cc_sq hc', inv_mul_cancel, one_mul, mul_one]
  have hmul : ∀ a ∈ Gal d7.frakKCompositumM, ∀ b ∈ Gal d7.frakKCompositumM,
      (d8.ψ (a * b)).val 0 0 = (d8.ψ a).val 0 0 * (d8.ψ b).val 0 0 := fun a ha b hb => ArtinGaloisProofs.InducedMonomialMatrix.psi_mul ha hb
  have hne : ∀ a ∈ Gal d7.frakKCompositumM, (d8.ψ a).val 0 0 ≠ 0 := fun a _ => ArtinGaloisProofs.InducedMonomialMatrix.psi_ne a
  have hcj := ArtinGaloisProofs.InducedMonomialMatrix.chi_conj (χ := fun u => (d8.ψ u).val 0 0) hmul hne (inv_mem hm) hu
  rw [inv_inv] at hcj
  unfold ArtinGaloisProofs.HodgeTateWeightRelation.v
  rw [e, d8.hψ.2.2.2.1 c' hc' _ (mul_mem (mul_mem hm hu) (inv_mem hm)), fin_one_units_inv_apply]
  exact congrArg _ hcj

theorem aw_conj_eq_neg (d9 : I9 d8) {c G y ta tb : AbsGaloisRat} {Gv : Fld} {Pv : Ideal Zb} {dW : ℕ} {aw : AbsGaloisRat → Fin dW → ℤ_[p]}
    (hW : IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) Gv c Pv dW aw) (hm : c⁻¹ * ta⁻¹ * G * tb ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M))
    (htb : tb ∈ Gal (d2.k ⊔ d9.F)) (hy : y ∈ Gal (d9.K ⊔ d6.Mt)) :
    aw (ta⁻¹ * (G * y * G⁻¹) * ta) = -aw (tb⁻¹ * y * tb) := by
  have hu := inv_conj_mem_gal_k_sup_F_sup_M d9 htb hy
  have e : ta⁻¹ * (G * y * G⁻¹) * ta =
      c * ((c⁻¹ * ta⁻¹ * G * tb) * (tb⁻¹ * y * tb) * (c⁻¹ * ta⁻¹ * G * tb)⁻¹) * c⁻¹ := by group
  rw [e, hW.inv _ (mul_mem (mul_mem hm hu) (inv_mem hm)), ArtinGaloisProofs.ReflectionExistence.additive_on_gal_conj hW.hom hm hu]

theorem norm_two (h7 : 7 ≤ p) : ‖(2 : Ql p)‖ = 1 := by
  have hc : p.Coprime 2 := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd (by norm_num) h; omega
  have e1 : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hc
  have e3 := PadicAlgCl.norm_extends (p := p) ((2 : ℕ) : ℚ_[p])
  have e2 : (((2 : ℕ) : ℚ_[p]) : PadicAlgCl p) = (2 : Ql p) := by
    show algebraMap ℚ_[p] (PadicAlgCl p) ((2 : ℕ) : ℚ_[p]) = 2
    rw [map_natCast]; norm_num
  rw [e2, e1] at e3
  exact e3

theorem v_fix (h7 : 7 ≤ p) (d9 : I9 d8) {c' G t : AbsGaloisRat} (hc' : RegularReciprocity.St.IsComplexConjugationElement c') (hm : c'⁻¹ * t⁻¹ * G * t ∈ Gal d7.frakKCompositumM)
    (ht : t ∈ Gal (d2.k ⊔ d9.F)) (hGG : G * G ∈ Gal (d9.K ⊔ d6.Mt)) : ArtinGaloisProofs.HodgeTateWeightRelation.v d8 t (G * G) = 1 := by
  have hr := v_rel d9 hc' hm ht hGG
  rw [show G * (G * G) * G⁻¹ = G * G by group] at hr
  have hne : ArtinGaloisProofs.HodgeTateWeightRelation.v d8 t (G * G) ≠ 0 := ArtinGaloisProofs.InducedMonomialMatrix.psi_ne _
  have hsq : (ArtinGaloisProofs.HodgeTateWeightRelation.v d8 t (G * G) - 1) * (ArtinGaloisProofs.HodgeTateWeightRelation.v d8 t (G * G) + 1) = 0 := by
    have : ArtinGaloisProofs.HodgeTateWeightRelation.v d8 t (G * G) * ArtinGaloisProofs.HodgeTateWeightRelation.v d8 t (G * G) = 1 := by
      nth_rewrite 2 [hr]; exact mul_inv_cancel₀ hne
    linear_combination this
  rcases mul_eq_zero.mp hsq with h1 | h1
  · exact sub_eq_zero.mp h1
  · have hn := ArtinGaloisProofs.HodgeTateWeightRelation.v_near d9 ht hGG
    rw [eq_neg_of_add_eq_zero_left h1] at hn
    rw [show (-1 : Ql p) - 1 = -2 by ring, norm_neg, norm_two h7] at hn
    exact absurd hn (lt_irrefl _)

theorem aw_conj_sq_eq_zero (d9 : I9 d8) {c G t : AbsGaloisRat} {Gv : Fld} {Pv : Ideal Zb} {dW : ℕ} {aw : AbsGaloisRat → Fin dW → ℤ_[p]}
    (hW : IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) Gv c Pv dW aw) (hm : c⁻¹ * t⁻¹ * G * t ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M))
    (ht : t ∈ Gal (d2.k ⊔ d9.F)) (hGG : G * G ∈ Gal (d9.K ⊔ d6.Mt)) : aw (t⁻¹ * (G * G) * t) = 0 := by
  have hr := aw_conj_eq_neg d9 hW hm ht hGG
  rw [show G * (G * G) * G⁻¹ = G * G by group] at hr
  funext i
  have hi := congrFun hr i
  simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
  have h2 : (2 : ℤ_[p]) * aw (t⁻¹ * (G * G) * t) i = 0 := by linear_combination hi
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h two_ne_zero
  · exact h

end ArtinGaloisProofs.ReflectionFixedIndex
