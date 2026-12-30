import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Statement
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.DivisibilityByNorm
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HeckePolysInterpolate
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem isDomain_axisRing {B : Base} {D : Datum B} (A : F0 D) (c : Coef B) : IsDomain (A.AxisIwasawaAlgebra c) := by
  infer_instance

theorem arithmetic_one [CanP] {B : Base} {D : Datum B} (A : F0 D) (c : Coef B) (weightRingProperties₂ : WeightRingProperties) (j : WeightGroup D →* A.Wax)
    (hj : A.IsWeightToAxisArtinMap j) : A.Ari 1 := by
  refine ⟨?_, j, ?_⟩
  · simp only [MonoidHom.one_apply, Units.val_one]; exact continuous_const
  · obtain ⟨χ, hμ, -, -, -⟩ := (weightRingProperties₂ B D c).2.2.2.1 1 1 IsOfFinOrder.one IsOfFinOrder.one
    exact ⟨χ, hj, by rw [hμ, MonoidHom.one_comp]⟩

theorem limitPrimes_noR_eq_empty {B : Base} (D : Datum B) (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1) (n : ℕ) :
    (D.noR K1 h).AuxiliaryPlaceSet₂ n = ∅ := by
  unfold Datum.AuxiliaryPlaceSet₂
  split_ifs
  · rfl
  · exact Set.range_eq_empty _

theorem isOld_of_isForm_zero {B : Base} (D : Datum B) (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1)
    (χ : Arith (D.noR K1 h)) (φ : RamanujanSelberg.G K1 D.N → ℂ) (hf : IsForm 0 χ φ) : IsOld χ φ := by
  refine ⟨hf, Filter.Eventually.of_forall fun n => ?_⟩
  obtain ⟨h1, -, h3, h4, h5, h6, -⟩ := hf
  refine ⟨h1, fun x => ?_, h3, ?_, h5, h6, fun i => i.elim0⟩
  · have : (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x) : Dg (D.noR K1 h)) = 1 := Subsingleton.elim _ _
    rw [this, map_one]
  · intro w hw
    apply h4 w
    rw [limitPrimes_noR_eq_empty] at hw; exact hw

theorem sat_unique {K : Fld} [NumberField K] {n : ℕ} (w : RamanujanSelberg.Pl K) (φ : RamanujanSelberg.G K n → ℂ) (hφ : φ ≠ 0)
    {a a' : Multiset ℂ} (ha : RamanujanSelberg.Sat w φ a) (ha' : RamanujanSelberg.Sat w φ a') : a = a' := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have hπ0 : ((π : K) : w.adicCompletion K) ≠ 0 := by
    intro h0
    have := w.valuedAdicCompletion_eq_valuation' π
    rw [h0, map_zero, hπ] at this
    exact WithZero.coe_ne_zero this.symm
  let ϖ : (w.adicCompletion K)ˣ := Units.mk0 _ hπ0
  have hU : RamanujanSelberg.Unif w ϖ := by
    show Valued.v ((π : K) : w.adicCompletion K) = _
    rw [w.valuedAdicCompletion_eq_valuation' π, hπ]
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := by
    by_contra h
    push_neg at h
    exact hφ (funext h)
  have hq : (0 : ℝ) < RamanujanSelberg.q w := by
    unfold RamanujanSelberg.q
    have : Ideal.absNorm w.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    exact_mod_cast Nat.pos_of_ne_zero this
  have hes : ∀ i ≤ n, a.esymm i = a'.esymm i := fun i hi => by
    have e1 := ha.2.2 ϖ hU i hi g
    have e2 := ha'.2.2 ϖ hU i hi g
    rw [e1, mul_assoc, mul_assoc] at e2
    have hs : ((√(RamanujanSelberg.q w) : ℝ) : ℂ) ^ (i * (n - i)) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 hq).ne')
    exact mul_right_cancel₀ hg (mul_left_cancel₀ hs e2)
  have hc : Multiset.card a = n := ha.1
  have hc' : Multiset.card a' = n := ha'.1
  have hP : (a.map fun t => X - C t).prod = (a'.map fun t => X - C t).prod := by
    ext k
    by_cases hk : k ≤ n
    · rw [Multiset.prod_X_sub_C_coeff a (hc ▸ hk), Multiset.prod_X_sub_C_coeff a' (hc' ▸ hk), hc, hc',
        hes (n - k) (Nat.sub_le n k)]
    · push_neg at hk
      rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · rw [natDegree_multiset_prod_X_sub_C_eq_card, hc']; exact hk
      · rw [natDegree_multiset_prod_X_sub_C_eq_card, hc]; exact hk
  have := congrArg Polynomial.roots hP
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

def sphericalHeckePolynomial (B : Base) {K : Fld} [NumberField K] {n : ℕ} (φ : RamanujanSelberg.G K n → ℂ) (w : RamanujanSelberg.Pl K) : (Ql B.p)[X] :=
  if h : ∃ a, RamanujanSelberg.Sat w φ a then hp B h.choose else 1

theorem sphericalHeckePolynomial_eq (B : Base) {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hφ : φ ≠ 0) {w : RamanujanSelberg.Pl K}
    {a : Multiset ℂ} (ha : RamanujanSelberg.Sat w φ a) : sphericalHeckePolynomial B φ w = hp B a := by
  have h : ∃ a, RamanujanSelberg.Sat w φ a := ⟨a, ha⟩
  rw [sphericalHeckePolynomial, dif_pos h, sat_unique w φ hφ h.choose_spec ha]

theorem sysOf_sphericalHeckePolynomial (B : Base) {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hφ : φ ≠ 0)
    (hs : ArtinGalois.Aut.Sph φ) : SysOf B φ (sphericalHeckePolynomial B φ) :=
  hs.mono fun _ ⟨a, ha⟩ => ⟨a, ha, sphericalHeckePolynomial_eq B hφ ha⟩

theorem nonAb_desc (l8a : L8a) {B : Base} {D : Datum B} (A : F0 D) (K1 : Fld) [NumberField K1] (hR : A.Rot K1)
    (hω : ∀ f ∈ Gal K1, A.ω f = 1) (φ : RamanujanSelberg.G K1 D.N → ℂ) (hd : A.IsDescE 1 K1 φ) (hs : ArtinGalois.Aut.Sph φ) :
    NonAbS B.p (sphericalHeckePolynomial B φ) := by
  apply l8a B D A 1 IsOfFinOrder.one K1 hR
  filter_upwards [hs, hd.2.2] with w hw0 hw
  obtain ⟨a, ha⟩ := hw0
  intro P f hP hf
  have h1 := (hw P f a hP hf ha).2
  have hωf : A.ω f = 1 := hω f hf.1
  simp only [hωf, if_true, pow_one, Multiset.map_id'] at h1
  rw [sphericalHeckePolynomial_eq B hd.1.ne ha]
  exact h1

theorem fib_finite {K K2 : Fld} [NumberField K] [NumberField K2] (hKK : K ≤ K2) (w : RamanujanSelberg.Pl K) :
    {w' : RamanujanSelberg.Pl K2 | PlaceLiesAbove w' w}.Finite := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let ι : K →ₐ[ℚ] K2 := IntermediateField.inclusion hKK
  let y : 𝓞 K2 := ⟨ι x, (x.2.map ι.toRingHom.toIntAlgHom : _)⟩
  have hy0 : y ≠ 0 := by
    intro h
    apply hx0
    have : ((y : K2) : Qb) = 0 := by rw [h]; rfl
    exact RingOfIntegers.ext (Subtype.ext this)
  have hfin := Ideal.finite_factors (R := 𝓞 K2) (I := Ideal.span {y}) (by simpa using hy0)
  refine hfin.subset fun w' hw' => ?_
  obtain ⟨P, -, h2, h1⟩ := hw'
  show w'.asIdeal ∣ Ideal.span {y}
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← h2]
  have hxP : x ∈ P.under (𝓞 K) := by rw [h1]; exact hx
  exact hxP

theorem nonAb_down (l7b : L7b) {B : Base} {K K2 : Fld} [NumberField K] [NumberField K2] (hKK : K ≤ K2)
    (φ1 : RamanujanSelberg.G K B.p → ℂ) (φ2 : RamanujanSelberg.G K2 B.p → ℂ) (hBC : IsCuspidalBaseChange₃ φ1 φ2) (hNA : NonAbS B.p (sphericalHeckePolynomial B φ2)) :
    NonAbS B.p (sphericalHeckePolynomial B φ1) := by
  apply l7b B.p K K2 B.p (sphericalHeckePolynomial B φ1) (sphericalHeckePolynomial B φ2) hKK ?_ hNA
  have hbad : {w : RamanujanSelberg.Pl K | ¬ ∃ a, RamanujanSelberg.Sat w φ1 a}.Finite := Filter.eventually_cofinite.1 hBC.2.2.1
  have hgood : ∀ᶠ w' : RamanujanSelberg.Pl K2 in cofinite, ∀ w, PlaceLiesAbove w' w → ∃ a, RamanujanSelberg.Sat w φ1 a := by
    rw [Filter.eventually_cofinite]
    refine (hbad.biUnion fun w _ => fib_finite hKK w).subset fun w' hw' => ?_
    simp only [Set.mem_setOf_eq, not_forall] at hw'
    obtain ⟨w, hOv, hw⟩ := hw'
    exact Set.mem_biUnion hw hOv
  filter_upwards [hgood, hBC.2.2.2.2] with w' hg hb
  intro w hOD
  obtain ⟨a, ha⟩ := hg w hOD.1
  have := hb w 1 a hOD ha
  simp only [pow_one, Multiset.map_id'] at this
  rw [sphericalHeckePolynomial_eq B hBC.2.1.ne this, sphericalHeckePolynomial_eq B hBC.1.ne ha]

end ArtinGaloisProofs.HeckePolysInterpolate
