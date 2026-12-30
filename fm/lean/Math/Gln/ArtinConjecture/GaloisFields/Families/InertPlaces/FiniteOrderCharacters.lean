import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Matrix ArtinGalois.Fam
open scoped Classical Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep IsFrob)
open ArtinGalois.Data (IndRep Cosets)
noncomputable section
namespace ArtinGaloisProofs.DescentMatchAlmostAll
variable {B : Base} {D : Datum B} (A : F0 D)

theorem gal_sup {g : AbsGaloisRat} (x y : Fld) : g ∈ Gal (x ⊔ y) ↔ g ∈ Gal x ∧ g ∈ Gal y := by
  simp only [DworkFamily.St.Gal, IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]

theorem mem_gal_kF_of_mem_gal_K {g : AbsGaloisRat} (hg : g ∈ Gal D.K) : g ∈ Gal D.kF :=
  IntermediateField.fixingSubgroup_antitone (show D.kF ≤ D.K from sup_le D.hEK D.hFK) hg

theorem mem_gal_kF_sup_iff_mem_gal_K_sup {g : AbsGaloisRat} (hg : g ∈ Gal D.K) : g ∈ Gal (D.kF ⊔ A.M) ↔ g ∈ Gal (D.K ⊔ A.M) := by
  simp only [gal_sup, mem_gal_kF_of_mem_gal_K hg, hg, true_and]

theorem cos' : Cosets D.K (D.kF ⊔ A.M) A.t := by
  obtain ⟨h1, h2, h3⟩ := A.cos
  refine ⟨h1, fun a b h => h2 a b ((mem_gal_kF_sup_iff_mem_gal_K_sup A (mul_mem (inv_mem (h1 a)) (h1 b))).mp h), fun g hg => ?_⟩
  obtain ⟨a, ha⟩ := h3 g hg
  exact ⟨a, (mem_gal_kF_sup_iff_mem_gal_K_sup A (mul_mem (inv_mem (h1 a)) hg)).mpr ha⟩

theorem xi_mul {x y : AbsGaloisRat} (hx : x ∈ Gal (D.kF ⊔ A.M)) (hy : y ∈ Gal (D.kF ⊔ A.M)) :
    A.xi (x * y) = A.xi x * A.xi y := by
  simp [F0.xi, A.isW.hom x hx y hy, ofAdd_add]

theorem xi_one : A.xi 1 = 1 := by
  simpa using xi_mul A (one_mem _) (one_mem _)

section II
variable (c : Coef B) (hv : A.ValIn c)

def ent (g : AbsGaloisRat) : A.AxisIwasawaAlgebra c := algebraMap c.O (A.AxisIwasawaAlgebra c) (A.psiIntegral c g) * ArtinSoluble.Iwasawa.of c.O (A.xi g)

include hv in
theorem coe_psiO_eq_entry {g : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) : ((A.psiIntegral c g : c.O) : Ql B.p) = (A.ψ g).val 0 0 := by
  rw [F0.psiIntegral, dif_pos (hv g hg)]

include hv in
theorem ent_mul {x y : AbsGaloisRat} (hx : x ∈ Gal (D.kF ⊔ A.M)) (hy : y ∈ Gal (D.kF ⊔ A.M)) :
    ent A c (x * y) = ent A c x * ent A c y := by
  have h : A.psiIntegral c (x * y) = A.psiIntegral c x * A.psiIntegral c y := by
    refine Subtype.ext ?_
    push_cast
    rw [coe_psiO_eq_entry A c hv hx, coe_psiO_eq_entry A c hv hy, coe_psiO_eq_entry A c hv (mul_mem hx hy), A.rep.1 x hx y hy]
    simp [Matrix.mul_apply]
  rw [ent, ent, ent, h, xi_mul A hx hy, map_mul, map_mul]; ring

include hv in
theorem ent_one : ent A c 1 = 1 := by
  have h : A.psiIntegral c 1 = 1 := by
    refine Subtype.ext ?_
    rw [coe_psiO_eq_entry A c hv (one_mem _)]
    have h := A.rep.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h
    simp [mul_left_cancel (h.symm.trans (mul_one (A.ψ 1)).symm)]
  rw [ent, h, xi_one, map_one, map_one, one_mul]

include hv in
theorem induced_axis_mul_of_mem_gal (g : AbsGaloisRat) {h : AbsGaloisRat} (hh : h ∈ Gal D.K) : A.InducedAxisMatrix c (g * h) = A.InducedAxisMatrix c g * A.InducedAxisMatrix c h := by
  obtain ⟨h1, h2, h3⟩ := cos' A
  ext a d
  obtain ⟨b, hb⟩ := h3 (h * A.t d) (mul_mem hh (h1 d))
  have hb' : (A.t b)⁻¹ * h * A.t d ∈ Gal (D.kF ⊔ A.M) := by rwa [mul_assoc]
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · have e : (A.t a)⁻¹ * (g * h) * A.t d = ((A.t a)⁻¹ * g * A.t b) * ((A.t b)⁻¹ * h * A.t d) := by group
    simp only [F0.InducedAxisMatrix]
    rw [e, Subgroup.mul_mem_cancel_right _ hb', if_pos hb']
    split
    · exact ent_mul A c hv ‹_› hb'
    · rw [zero_mul]
  · intro b' _ ne
    simp only [F0.InducedAxisMatrix]
    rw [if_neg (fun hc : (A.t b')⁻¹ * h * A.t d ∈ Gal (D.kF ⊔ A.M) => ne (h2 b' b ?_)), mul_zero]
    have e : (A.t b')⁻¹ * A.t b = ((A.t b')⁻¹ * h * A.t d) * ((A.t b)⁻¹ * h * A.t d)⁻¹ := by group
    rw [e]; exact mul_mem hc (inv_mem hb')
  · simp

include hv in
theorem induced_axis_one : A.InducedAxisMatrix c 1 = 1 := by
  ext a b
  rcases eq_or_ne a b with rfl | ne
  · have h : (A.t a)⁻¹ * 1 * A.t a = 1 := by group
    simp only [F0.InducedAxisMatrix, h, one_mem, if_true, Matrix.one_apply_eq]
    exact ent_one A c hv
  · simp only [F0.InducedAxisMatrix, mul_one, Matrix.one_apply_ne ne]
    exact if_neg fun h => ne ((cos' A).2.1 a b h)

include hv in
theorem det_unit {g : AbsGaloisRat} (hg : g ∈ Gal D.K) : IsUnit (A.InducedAxisMatrix c g).det := by
  refine IsUnit.of_mul_eq_one (A.InducedAxisMatrix c g⁻¹).det ?_
  rw [← Matrix.det_mul, ← induced_axis_mul_of_mem_gal A c hv g (inv_mem hg), mul_inv_cancel, induced_axis_one A c hv, Matrix.det_one]

variable {η : A.Wax →* (Ql B.p)ˣ} {e : A.AxisIwasawaAlgebra c →+* Ql B.p}

include hv in
theorem induced_axis_map_eq_indRep (he : A.EvI η e) {g : AbsGaloisRat} (hg : g ∈ Gal D.K) :
    (A.InducedAxisMatrix c g).map e = (IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val := by
  let m : Matrix (Fin B.p) (Fin B.p) (Ql B.p) := fun a b => if (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) then
    (A.psiEta η ((A.t a)⁻¹ * g * A.t b)).val 0 0 else 0
  have h : (A.InducedAxisMatrix c g).map e = m := by
    ext a b
    simp only [Matrix.map_apply, F0.InducedAxisMatrix, m]
    split
    · rw [map_mul, he.1, he.2, coe_psiO_eq_entry A c hv ‹_›]
      simp [F0.psiEta, Matrix.mul_apply, Matrix.scalar_apply]
    · exact map_zero e
  have u : IsUnit m := by
    rw [← h]
    refine IsUnit.of_mul_eq_one ((A.InducedAxisMatrix c g⁻¹).map e) ?_
    rw [← Matrix.map_mul, ← induced_axis_mul_of_mem_gal A c hv g (inv_mem hg), mul_inv_cancel, induced_axis_one A c hv,
      Matrix.map_one _ (map_zero e) (map_one e)]
  rw [h]
  unfold IndRep
  dsimp only
  rw [dif_pos (by exact u)]
  rfl

theorem exists_evaluation_of_isOfFinOrder (hc : Continuous fun g => (η g : Ql B.p)) (hf : IsOfFinOrder η) :
    ∃ e : A.AxisIwasawaAlgebra c →+* Ql B.p, A.EvI η e := by
  obtain ⟨m, hm, hη⟩ := hf.exists_pow_eq_one
  have ho : IsOpen ((η.ker : Subgroup A.Wax) : Set A.Wax) := by
    let R : Finset (Ql B.p) := (Polynomial.nthRoots m (1 : Ql B.p)).toFinset.erase 1
    have : ((η.ker : Subgroup A.Wax) : Set A.Wax) = (fun g => (η g : Ql B.p)) ⁻¹' (↑R : Set (Ql B.p))ᶜ := by
      ext g
      have hg : (η g : Ql B.p) ^ m = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hη]; rfl
      simp [R, Polynomial.mem_nthRoots hm, hg, MonoidHom.mem_ker, ← Units.val_eq_one]
    rw [this]
    exact R.finite_toSet.isClosed.isOpen_compl.preimage hc
  let U : OpenSubgroup A.Wax := ⟨η.ker, ho⟩
  let χ : A.Wax ⧸ U.toSubgroup →* Ql B.p :=
    (Units.coeHom _).comp (QuotientGroup.lift U.toSubgroup η le_rfl)
  let i0 : c.O →+* Ql B.p := (Oof B c.Ep).subtype
  let := i0.toAlgebra
  refine ⟨(MonoidAlgebra.lift c.O (Ql B.p) (A.Wax ⧸ U.toSubgroup) χ).toRingHom.comp (ArtinSoluble.Iwasawa.proj U).toRingHom,
    fun o => ?_, fun g => ?_⟩
  · change MonoidAlgebra.lift c.O (Ql B.p) (A.Wax ⧸ U.toSubgroup) χ (ArtinSoluble.Iwasawa.proj U (algebraMap c.O (A.AxisIwasawaAlgebra c) o)) = _
    rw [AlgHom.commutes, AlgHom.commutes]; rfl
  · simp [χ]

end II

theorem arithmetic_of_isOfFinOrder (h0 : AxisWeightMapUnique) {η : A.Wax →* (Ql B.p)ˣ} (hf : IsOfFinOrder η) : A.Ari η := by
  obtain ⟨m, hm, hη⟩ := hf.exists_pow_eq_one
  have hc : Continuous fun g => (η g : Ql B.p) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    let H : Subgroup A.Wax := η.ker
    have hH : IsOpen (H : Set A.Wax) := by
      refine Subgroup.isOpen_of_mem_nhds H (g := 1) ?_
      have hm0 : (m : ℤ_[B.p]) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      let V : Set A.Wax := ⋂ i, (fun x : A.Wax => (Multiplicative.toAdd x) i) ⁻¹' Metric.ball 0 ‖(m : ℤ_[B.p])‖
      have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
        Metric.isOpen_ball.preimage ((continuous_apply i).comp continuous_toAdd)
      refine Filter.mem_of_superset (hV.mem_nhds (Set.mem_iInter.mpr fun i => ?_)) fun x hx => ?_
      · exact Metric.mem_ball_self (norm_pos_iff.mpr hm0)
      · have h : ∀ i, (m : ℤ_[B.p]) ∣ (Multiplicative.toAdd x) i := fun i => by
          have hi : ‖(Multiplicative.toAdd x) i‖ ≤ ‖(m : ℤ_[B.p])‖ := (mem_ball_zero_iff.mp (Set.mem_iInter.mp hx i)).le
          have hq : (m : ℚ_[B.p]) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          refine ⟨⟨((Multiplicative.toAdd x i : ℤ_[B.p]) : ℚ_[B.p]) / m, ?_⟩, Subtype.ext ?_⟩
          · rw [norm_div]; exact div_le_one_of_le₀ (by rw [PadicInt.norm_def, PadicInt.norm_def, PadicInt.coe_natCast] at hi; exact hi) (norm_nonneg _)
          · change ((Multiplicative.toAdd x i : ℤ_[B.p]) : ℚ_[B.p]) = ((m : ℤ_[B.p]) : ℚ_[B.p]) * (_ / _)
            rw [PadicInt.coe_natCast]; exact (mul_div_cancel₀ _ hq).symm
        choose y hy using h
        have : x = (Multiplicative.ofAdd y) ^ m := by
          refine Multiplicative.toAdd.injective (funext fun i => ?_)
          simp [hy i]
        rw [SetLike.mem_coe, MonoidHom.mem_ker, this, map_pow, ← MonoidHom.pow_apply, hη]; rfl
    refine (continuousAt_const (y := (η x : Ql B.p))).congr ?_
    filter_upwards [(hH.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp [H])] with y hy
    have : η (x⁻¹ * y) = 1 := hy
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    rw [this]
  obtain ⟨j, hj, -⟩ := (h0 B D A).1
  refine ⟨hc, j,
    { μ := η.comp j, δ := 1, cμ := hc.comp hj.1, cδ := continuous_const, fδ := IsOfFinOrder.one,
      χ := fun v => (η.comp j).comp ((QuotientGroup.mk' _).comp (MonoidHom.mulSingle (fun v : ↥D.P => (v.1.adicCompletionIntegers D.F)ˣ) v))
      fχ := fun v => isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, MonoidHom.ext fun x => by
        rw [MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, ← MonoidHom.pow_apply, hη]; rfl⟩
      m := 0, m0 := fun _ _ => rfl, eq := fun v x => by simp [atv] }, hj, rfl⟩

theorem mid (D0 : F0 D) : D0.Mid D.K := by
  obtain ⟨g, hg, h1, h2⟩ := D0.onto 1 1 (Or.inl rfl)
  exact ⟨⟨sup_le D.hEK D.hFK, g, hg, h1, h2⟩, le_sup_left⟩

end ArtinGaloisProofs.DescentMatchAlmostAll
