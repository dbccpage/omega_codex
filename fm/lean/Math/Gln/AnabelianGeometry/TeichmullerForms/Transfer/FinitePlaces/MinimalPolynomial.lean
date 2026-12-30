import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.PolynomialNorms
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Norms
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.TopForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Spectral
open MvPolynomial
open scoped Pointwise

variable {W : Type} [Field W] {d : ℕ} {v : AbsoluteValue Qbar ℝ} {b : W} {c : ℝ}

theorem isIntegralElem_of_coeff {R S : Type} [CommRing R] [CommRing S] {φ : R →+* W} (ψ : S →+* W)
    {f : Polynomial R} (hf : f.Monic) (hb : f.eval₂ φ b = 0) (h : ∀ i, φ (f.coeff i) ∈ Set.range ψ) :
    ψ.IsIntegralElem b := by
  obtain ⟨g, hg, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := ψ)
    ((Polynomial.lifts_iff_coeff_lifts (f.map φ)).2 (by simpa using h)) (hf.map φ)
  exact ⟨g, hm, by rwa [← Polynomial.eval_map, hg, Polynomial.eval_map]⟩

variable [Algebra Qbar W] {x : Fin d → W}

abbrev base (x : Fin d → W) : IntermediateField Qbar W := .adjoin Qbar (Set.range x)

def toBase (x : Fin d → W) : MvPolynomial (Fin d) Qbar →+* base x :=
  (aeval fun i => (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : base x)).toRingHom

@[simp] theorem coe_toBase (Q : MvPolynomial (Fin d) Qbar) : (toBase x Q : W) = aeval x Q :=
  comp_aeval_apply _ (base x).val Q

theorem algebraMap_comp_toBase : (algebraMap (base x) W).comp (toBase x) = (aeval x).toRingHom :=
  RingHom.ext coe_toBase

theorem exists_eq_div (a : base x) : ∃ P Q, a = toBase x P / toBase x Q := by
  obtain ⟨P, Q, h⟩ := (IntermediateField.mem_adjoin_range_iff Qbar x a).1 a.2
  exact ⟨P, Q, Subtype.ext (by simpa using h)⟩

theorem toBase_injective (C : Coordinates W d) : Function.Injective (toBase C.x) := fun P Q h =>
  C.isTranscendenceBasis.1 (by simpa using congrArg Subtype.val h)

theorem isFractionRing (C : Coordinates W d) :
    @IsFractionRing (MvPolynomial (Fin d) Qbar) _ (base C.x) _ (toBase C.x).toAlgebra := by
  let _ := (toBase C.x).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin d) Qbar) (base C.x)).2 (toBase_injective C)
  exact .of_field _ _ exists_eq_div

theorem mem_regular_iff_isIntegralElem : b ∈ regular x ↔ (aeval (R := Qbar) x).toRingHom.IsIntegralElem b :=
  ⟨fun ⟨f, hf, h⟩ => isIntegralElem_of_coeff _ hf h fun i =>
      (Algebra.adjoin_range_eq_range_aeval Qbar x).le (f.coeff i).2,
    fun ⟨_, hf, h⟩ => isIntegralElem_of_coeff _ hf h fun _ =>
      ⟨⟨_, (Algebra.adjoin_range_eq_range_aeval Qbar x).ge ⟨_, rfl⟩⟩, rfl⟩⟩

theorem aeval_mem_regular (Q : MvPolynomial (Fin d) Qbar) : aeval x Q ∈ regular x :=
  mem_regular_iff_isIntegralElem.2 ((aeval (R := Qbar) x).toRingHom.isIntegralElem_map (x := Q))

theorem mem_regular_iff_points : b ∈ regular x ↔ ∀ z : Point W, (∀ i, x i ∈ z.ring) → b ∈ z.ring :=
  (Point.isIntegral_iff (Set.finite_range x)).trans (by simp only [Set.range_subset_iff]; rfl)

theorem exists_mul_mem_regular (C : Coordinates W d) (b : W) :
    ∃ Q : MvPolynomial (Fin d) Qbar, Q ≠ 0 ∧ aeval C.x Q * b ∈ regular C.x := by
  obtain ⟨a, ha, h⟩ := (C.isTranscendenceBasis.isAlgebraic.isAlgebraic b).exists_integral_multiple
  obtain ⟨Q, hQ : aeval C.x Q = a⟩ := (Algebra.adjoin_range_eq_range_aeval Qbar C.x).le a.2
  exact ⟨Q, fun h0 => ha (Subtype.ext (by simp [← hQ, h0])), by rw [hQ]; exact h⟩

variable {u : AbsoluteValue (MvPolynomial (Fin d) Qbar) ℝ}

theorem exists_base (C : Coordinates W d) (hu : IsNonarchimedean u) : ∃ k, Extends (toBase C.x) u k ∧
    ∀ w, Extends (aeval C.x) u w ↔ Extends (algebraMap (base C.x) W) k w := by
  let _ := (toBase C.x).toAlgebra
  have := isFractionRing C
  obtain ⟨k, hk : Extends (toBase C.x) u k⟩ := exists_extends_fractionRing hu (base C.x)
  refine ⟨k, hk, fun w => and_congr_right fun _ => ⟨fun h a => ?_, fun h Q => ?_⟩⟩
  · obtain ⟨P, Q, rfl⟩ := exists_eq_div a
    simp [h, hk.2]
  · simpa [hk.2] using h (toBase C.x Q)

theorem exists_extends_aeval (C : Coordinates W d) (hu : IsNonarchimedean u) :
    ∃ w, Extends (aeval C.x) u w := by
  obtain ⟨k, hk, h⟩ := exists_base C hu
  have := C.isAlgebraic
  simpa only [h] using exists_extends hk.1 W

theorem isGauss_iff (hv : IsNonarchimedean v) {w : AbsoluteValue W ℝ} :
    IsGauss v x w ↔ Extends (aeval x) (gaussAbs hv) w := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

structure IsMinimal (C : Coordinates W d) (b : W) (f : Polynomial (MvPolynomial (Fin d) Qbar)) : Prop where
  monic : f.Monic
  map_eq : f.map (toBase C.x) = minpoly (base C.x) b

theorem exists_isMinimal (C : Coordinates W d) (hb : b ∈ regular C.x) : ∃ f, IsMinimal C b f := by
  let _ := (toBase C.x).toAlgebra
  let _ := (aeval (R := Qbar) C.x).toRingHom.toAlgebra
  have := isFractionRing C
  have : IsScalarTower (MvPolynomial (Fin d) Qbar) (base C.x) W := .of_algebraMap_eq' algebraMap_comp_toBase.symm
  have h : IsIntegral (MvPolynomial (Fin d) Qbar) b := mem_regular_iff_isIntegralElem.1 hb
  exact ⟨_, minpoly.monic h, (minpoly.isIntegrallyClosed_eq_field_fractions' (base C.x) h).symm⟩

namespace IsMinimal
variable {C : Coordinates W d} {f : Polynomial (MvPolynomial (Fin d) Qbar)} (hf : IsMinimal C b f)
include hf

theorem dvd_iff {g : Polynomial (MvPolynomial (Fin d) Qbar)} : f ∣ g ↔ g.eval₂ (aeval C.x).toRingHom b = 0 := by
  rw [← Polynomial.map_dvd_map _ (toBase_injective C) hf.monic, hf.map_eq, minpoly.dvd_iff,
    Polynomial.aeval_def, Polynomial.eval₂_map, algebraMap_comp_toBase]

theorem eval₂ : f.eval₂ (aeval C.x).toRingHom b = 0 := hf.dvd_iff.1 dvd_rfl

theorem natDegree_eq : f.natDegree = (minpoly (base C.x) b).natDegree := by
  rw [← hf.map_eq, hf.monic.natDegree_map]

theorem le_iff (hu : IsNonarchimedean u) (hc : 0 ≤ c) :
    (∀ w, Extends (aeval C.x) u w → w b ≤ c) ↔ ∀ i, u (f.coeff i) ≤ c ^ (f.natDegree - i) := by
  refine ⟨fun h i => ?_, fun h w hw => root_le hw.1 hc hf.monic hf.eval₂ fun i => (hw.2 _).trans_le (h i)⟩
  obtain ⟨k, hk, he⟩ := exists_base C hu
  have := C.isAlgebraic
  rw [hf.natDegree_eq, ← hk.2, ← Polynomial.coeff_map, hf.map_eq]
  exact coeff_minpoly_le hk.1 (fun w hw => h w ((he w).2 hw)) i

theorem gaussLE_iff (hv : IsNonarchimedean v) (hc : 0 ≤ c) :
    GaussLE v C.x c b ↔ ∀ i, gaussNorm v (f.coeff i) ≤ c ^ (f.natDegree - i) := by
  simpa only [GaussLE, isGauss_iff hv, gaussAbs_apply] using hf.le_iff (isNonarchimedean_gaussAbs hv) hc

omit hf in
theorem value_eval₂ {z : Point W} (hz : ∀ i, C.x i ∈ z.ring) (hb : b ∈ z.ring)
    (g : Polynomial (MvPolynomial (Fin d) Qbar)) :
    z (g.eval₂ (aeval C.x).toRingHom b) = g.eval₂ (eval fun i => z (C.x i)) (z b) := by
  simp only [Polynomial.eval₂_eq_sum_range, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [z.value_sum _ fun i _ => mul_mem (z.aeval_mem hz _) (pow_mem hb _)]
  simp only [z.value_mul (z.aeval_mem hz _) (pow_mem hb _), z.value_aeval hz, z.value_pow]

theorem exists_point {a : Fin d → Qbar} {β : Qbar} (h : f.eval₂ (eval a) β = 0) :
    ∃ z : Point W, (∀ i, C.x i ∈ z.ring ∧ z (C.x i) = a i) ∧ z b = β := by
  let φ := Polynomial.aevalTower (aeval (R := Qbar) C.x) b
  let ψ := Polynomial.aevalTower (aeval (R := Qbar) a) β
  have hk : RingHom.ker φ.rangeRestrict.toRingHom ≤ RingHom.ker ψ.toRingHom := fun g hg =>
    Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (hf.dvd_iff.2 (congrArg Subtype.val hg)) h
  obtain ⟨z, hz, he⟩ := Point.exists_of_algHom φ.range
    (φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ψ hk)
  have H (g) : φ g ∈ z.ring ∧ z (φ g) = ψ g :=
    ⟨hz ⟨g, rfl⟩, (he (φ.rangeRestrict g)).trans (AlgHom.liftOfSurjective_apply ..)⟩
  exact ⟨z, fun i => by simpa [φ, ψ] using H (.C (X i)), by simpa [φ, ψ] using (H .X).2⟩

theorem eval_coeff_le (hv : IsNonarchimedean v) {a : Fin d → Qbar}
    (h : ∀ z : Point W, (∀ i, C.x i ∈ z.ring ∧ z (C.x i) = a i) → v (z b) ≤ c) :
    0 ≤ c ∧ ∀ i, v (eval a (f.coeff i)) ≤ c ^ (f.natDegree - i) := by
  have H (β) (hβ : f.eval₂ (eval a) β = 0) : v β ≤ c := by
    obtain ⟨z, hz, rfl⟩ := hf.exists_point hβ
    exact h z hz
  have := C.isAlgebraic
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (f.map (eval a)) (Polynomial.natDegree_pos_iff_degree_pos.1 (by
    rw [hf.monic.natDegree_map, hf.natDegree_eq]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral b))).ne'
  have hc := (v.nonneg _).trans (H β (by rwa [← Polynomial.eval_map]))
  exact ⟨hc, coeff_le hv hc hf.monic H⟩

end IsMinimal

theorem eventually_le (C : Coordinates W d) (hu : IsNonarchimedean u) (b : W) :
    ∀ᶠ c in Filter.atTop, ∀ w, Extends (aeval C.x) u w → w b ≤ c := by
  obtain ⟨k, -, he⟩ := exists_base C hu
  have := C.isAlgebraic
  filter_upwards [Filter.eventually_ge_atTop 1,
    (Filter.eventually_all_finset (.range (minpoly (base C.x) b).natDegree)).2 fun i _ =>
      Filter.eventually_ge_atTop (k ((minpoly (base C.x) b).coeff i))] with c h1 hc w hw
  refine le_of_equation hw.1 (zero_le_one.trans h1) (fun i hi => ?_)
    (equation_of_monic (φ := algebraMap _ W) (minpoly.monic (Algebra.IsIntegral.isIntegral b))
      (minpoly.aeval (base C.x) b))
  rw [w.map_neg, ((he w).1 hw).2]
  exact (hc i (Finset.mem_range.2 hi)).trans (le_self_pow₀ h1 (by omega))

theorem isLinearSystem (C : Coordinates W d) : IsLinearSystem ⊤ (insert 1 (Set.range C.x)) :=
  ⟨(Set.finite_range _).insert _, Set.insert_nonempty _ _,
    by simpa using C.isTranscendenceBasis.1.ne_zero, fun _ _ => trivial⟩

theorem dominated_aeval (hv : IsNonarchimedean v) {Q : MvPolynomial (Fin d) Qbar} {j : ℕ}
    (hj : Q.totalDegree ≤ j) (hc : gaussNorm v Q ≤ c) :
    Dominated v (insert 1 (Set.range x) ^ j) c (aeval x Q) := by
  rw [aeval_def, eval₂_eq]
  refine .sum_of_isNonarchimedean hv (Set.insert_nonempty _ _).pow (gaussNorm_nonneg.trans hc) _ fun α hα => ?_
  rw [← Algebra.smul_def]
  refine ((Dominated.of_mem ?_).smul _).mono (by simpa using (le_gaussNorm α).trans hc)
  refine Set.pow_subset_pow_right (Set.mem_insert _ _) ((le_totalDegree hα).trans hj) ?_
  rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Set.finsetProd_mem_finsetProd _ _ _ fun i _ => Set.pow_mem_pow (.inr ⟨i, rfl⟩)

theorem IsMinimal.dominated {C : Coordinates W d} {f : Polynomial (MvPolynomial (Fin d) Qbar)}
    (hf : IsMinimal C b f) (hv : IsNonarchimedean v) (hc : 0 ≤ c) {j : ℕ}
    (hj : ∀ i, (f.coeff i).totalDegree ≤ j * (f.natDegree - i))
    (h : ∀ i, gaussNorm v (f.coeff i) ≤ c ^ (f.natDegree - i)) :
    Dominated v (insert 1 (Set.range C.x) ^ j) c b :=
  (dominated_of_equation ((isLinearSystem C).pow j) hc
    (fun i _ => by rw [← pow_mul]; exact (dominated_aeval hv (hj i) (h i)).neg)
    (equation_of_monic hf.monic hf.eval₂)).2 hv

theorem exists_aeval_of_mem_pow {j : ℕ} (h : b ∈ insert 1 (Set.range x) ^ j) :
    ∃ α : Fin d →₀ ℕ, α.degree ≤ j ∧ aeval x (monomial α (1 : Qbar)) = b := by
  induction j generalizing b with
  | zero => exact ⟨0, by simp, by simpa [eq_comm] using h⟩
  | succ j ih =>
    rw [pow_succ] at h
    obtain ⟨a, ha, s, hs, rfl⟩ := h
    obtain ⟨α, hα, rfl⟩ := ih ha
    obtain rfl | ⟨i, rfl⟩ := hs
    · exact ⟨α, by omega, by simp⟩
    · exact ⟨α + .single i 1, by simpa, by rw [monomial_add_single]; simp⟩

theorem mem_regular_of_mem_degreeLE {j : ℕ} (hb : b ∈ degreeLE x j) : b ∈ regular x :=
  mem_regular_iff_points.2 fun z hz => by
    obtain ⟨s, hs, h, hh, rfl⟩ := ((mem_sections (Set.insert_nonempty _ _).pow).1 hb).2 z
    obtain ⟨α, -, rfl⟩ := exists_aeval_of_mem_pow hs
    exact mul_mem hh (z.aeval_mem hz _)

theorem le_of_mem_degreeLE {j : ℕ} (hb : b ∈ degreeLE x j) {w : AbsoluteValue W ℝ}
    (hw : Extends (aeval (R := Qbar) x) degreeAbs w) : w b ≤ 2 ^ j := by
  have hfin (n : ℕ) : (insert 1 (Set.range x) ^ n).Finite := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact ih.mul ((Set.finite_range _).insert _)
  obtain ⟨n, a, ha, h⟩ := exists_equation_of_mem_sections (hfin j) hb
  refine le_of_equation hw.1 (by positivity) (fun i hi => ?_) h
  have : Submodule.span Qbar ((insert 1 (Set.range x) ^ j) ^ (n - i)) ≤
      (restrictTotalDegree (Fin d) Qbar (j * (n - i))).map (aeval x).toLinearMap := by
    rw [← pow_mul, Submodule.span_le]
    intro s hs
    obtain ⟨α, hα, rfl⟩ := exists_aeval_of_mem_pow hs
    exact ⟨_, (mem_restrictTotalDegree ..).2 ((totalDegree_monomial_le _ _).trans hα), rfl⟩
  obtain ⟨Q, hQ, he : aeval x Q = a i⟩ := this (ha i hi)
  rw [← he, hw.2, ← pow_mul, degreeAbs_le_iff]
  exact (mem_restrictTotalDegree ..).1 hQ

theorem IsMinimal.degree_iff {C : Coordinates W d} {f : Polynomial (MvPolynomial (Fin d) Qbar)}
    (hf : IsMinimal C b f) {j : ℕ} : (∀ w, Extends (aeval (R := Qbar) C.x) degreeAbs w → w b ≤ 2 ^ j) ↔
      ∀ i, (f.coeff i).totalDegree ≤ j * (f.natDegree - i) := by
  rw [hf.le_iff isNonarchimedean_degreeAbs (by positivity)]
  simp only [← pow_mul, degreeAbs_le_iff]

theorem mem_degreeLE_iff (C : Coordinates W d) {j : ℕ} : b ∈ degreeLE C.x j ↔
    b ∈ regular C.x ∧ ∀ w, Extends (aeval (R := Qbar) C.x) degreeAbs w → w b ≤ 2 ^ j := by
  classical
  refine ⟨fun h => ⟨mem_regular_of_mem_degreeLE h, fun _ => le_of_mem_degreeLE h⟩, fun ⟨hb, h⟩ => ?_⟩
  obtain ⟨f, hf⟩ := exists_isMinimal C hb
  refine (hf.dominated isNonarchimedean_trivial zero_le_one (hf.degree_iff.1 h) fun i =>
    gaussNorm_le_iff.2 fun α => ?_).mem_sections trivial
  by_cases h : (f.coeff i).coeff α = 0 <;> simp [h]

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Spectral
