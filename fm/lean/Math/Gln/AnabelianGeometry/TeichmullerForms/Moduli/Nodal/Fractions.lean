import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Coordinate
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.CoverBasic

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Rigidity WithZero Series Polynomial Nodal Nodal.Point

namespace Nodal

section generators
variable {A G : Type} [CommRing A] [Group G] [Fintype G] {n : ℕ} (W : Cover G n A)

theorem exists_generators : ∃ (r : ℕ) (e f : Fin r → Series G n A), (∀ l, e l ∈ W.ring) ∧ (∀ l, f l ∈ W.dualizing) ∧
    (∀ w ∈ W.ring, w = ∑ l, poly (tracePoly (f l * w)) * e l) ∧
    (∀ h ∈ W.dualizing, h = ∑ l, poly (tracePoly (h * e l)) * f l) ∧ ∑ l, e l * f l = 1 := by
  classical
  obtain ⟨r, e, f, he, hf, H⟩ := W.exists_dual_generators
  refine ⟨r, e, f, he, hf, fun w hw => ext_sheet fun i => ?_, fun h hh => ext_sheet fun i => ?_,
    ext_sheet fun i => by simp [H]⟩
  · simp only [← Covers.sheetTrace_dualizing (Covers.dualizing_mul (hf _) hw), map_sum, map_mul, sheet_sheetTrace, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [← mul_rotate (sheet i (e _)), ← Finset.sum_mul, H]
  · simp only [← Covers.sheetTrace_dualizing (Covers.dualizing_mul hh (he _)), map_sum, map_mul, sheet_sheetTrace, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [mul_assoc, ← Finset.mul_sum, H]

theorem ring_le_fractions : W.ring ≤ W.fractions := fun _ h => ⟨1, monic_one, by simpa⟩

end generators

open IntermediateField in
theorem IsFunctionRing.of_generators {k E : Type} [Field k] [CommRing E] [Algebra k E] [IsReduced E] {x : E} {r : ℕ}
    (hx : ∀ p : k[X], p ≠ 0 → IsUnit (aeval x p)) (e : Fin r → E)
    (h : ∀ f, ∃ p : k[X], p ≠ 0 ∧ ∃ q : Fin r → k[X], aeval x p * f = ∑ l, aeval x (q l) * e l) :
    IsFunctionRing k E := by
  have : IsArtinianRing E := by
    let : Algebra (RatFunc k) E := (IsLocalization.lift (M := nonZeroDivisors k[X]) (g := (aeval x).toRingHom)
      fun p => hx _ (nonZeroDivisors.coe_ne_zero p)).toAlgebra
    have H (p : k[X]) (f : E) : aeval x p * f = algebraMap _ (RatFunc k) p • f := by
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    have : Module.Finite (RatFunc k) E := .of_surjective (Fintype.linearCombination _ e) fun f => by
      obtain ⟨p, hp, q, hq⟩ := h f
      refine (Submodule.smul_mem_iff (LinearMap.range _) (RatFunc.algebraMap_ne_zero hp)).1 ⟨fun l => algebraMap _ _ (q l), ?_⟩
      simp only [Fintype.linearCombination_apply, ← H, hq]
    exact .of_finite (RatFunc k) E
  refine ⟨.of_injective (fun c => (⟨c.ideal, c.isMaximal⟩ : MaximalSpectrum E)) fun _ _ h => Component.ext (by simpa using h),
    fun c => ?_, fun f hf => (nilpotent_iff_mem_prime.2 fun I _ => (Component.mem_ideal _).2 (hf ⟨I⟩)).eq_zero⟩
  suffices ∀ (K : Type) [Field K] [Algebra k K] (π : E →ₐ[k] K), Function.Surjective π → IsFunctionField k K from
    this _ _ c.restrict_surjective
  intro K _ _ π hπ
  have h₀ (p : k[X]) (hp : p ≠ 0) := ((hx p hp).map π).ne_zero
  have H (p : k[X]) : π (aeval x p) ∈ k⟮π x⟯ := by
    rw [← aeval_algHom_apply]; exact algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _)
  refine ⟨π x, fun ⟨p, hp, e⟩ => h₀ p hp (by rwa [← aeval_algHom_apply]),
    Module.Finite.of_surjective (Fintype.linearCombination _ fun l => π (e l)) <|
      hπ.forall.2 fun f => ?_⟩
  obtain ⟨p, hp, q, hq⟩ := h f
  refine (Submodule.smul_mem_iff (LinearMap.range _) (s := (⟨_, H p⟩ : k⟮π x⟯))
    fun e => h₀ p hp (congrArg Subtype.val e)).1 ⟨fun l => ⟨_, H (q l)⟩, ?_⟩
  simpa [Fintype.linearCombination_apply, IntermediateField.smul_def] using congrArg π hq.symm

end Nodal

variable {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  {G : Type} [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E] {n g : ℕ}

instance instIsFunctionRingSubtypeSeriesMemSubalgebraFractions (W : Cover G n k) : IsFunctionRing k W.fractions := by
  have : IsReduced (Series G n k) := isReduced_of_injective Series.mk.symm Series.mk.symm.injective
  have : IsReduced W.fractions := isReduced_of_injective W.fractions.val Subtype.val_injective
  obtain ⟨r, e, f, he, -, H, -⟩ := exists_generators W
  refine .of_generators (x := ⟨coord, Nodal.ring_le_fractions W W.coord_mem⟩) (fun p hp => ?_)
    (fun l => ⟨_, Nodal.ring_le_fractions W (he l)⟩) fun ⟨w, p, hp, hw⟩ =>
      ⟨p, hp.ne_zero, fun l => tracePoly (f l * (poly p * w)), Subtype.ext (by simpa using H _ hw)⟩
  have hm := monic_mul_leadingCoeff_inv hp
  obtain ⟨u, hu⟩ := (isUnit_poly (G := G) (n := n) hm).exists_right_inv
  exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right p (C p.leadingCoeff⁻¹))) <|
    .of_mul_eq_one ⟨u, _, hm, hu ▸ W.ring.one_mem⟩ (Subtype.ext (by simpa using hu))

theorem Nodal.exists_isExpansion (φ : E →+* LaurentSeries k) (hk : ∀ a, φ (algebraMap k E a) = HahnSeries.C a) {x : E}
    (hx : φ x = HahnSeries.single (-1) 1) : ∃ P : Point k E, P.IsExpansion φ := by
  obtain ⟨c, -, hc⟩ := ((RingHom.ker_isPrime φ).inf_le' (s := .univ) (f := fun c : Component k E => c.ideal)).1
    fun f hf => by rw [IsFunctionRing.eq_zero (k := k) f (by simpa [Component.mem_ideal] using hf)]; exact zero_mem _
  obtain ⟨ψ, rfl⟩ : ∃ ψ : c.F →+* LaurentSeries k, ψ.comp (c.restrict : E →+* _) = φ := ⟨Ideal.Quotient.lift _ φ hc, rfl⟩
  replace hk (a) : ψ (algebraMap k _ a) = HahnSeries.C a := by simpa using hk a
  replace hx : (ψ (c.restrict x)).order = -1 := (congrArg _ hx).trans (HahnSeries.order_single one_ne_zero)
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring c.F, ∀ f, f ∈ V ↔ 0 ≤ (ψ f).order :=
    ⟨(Valued.v.valuationSubring).comap ψ, fun f =>
      (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 0)).trans laurent_order_nonneg_iff.symm⟩
  let v : Place k c.F := ⟨V, fun h => by simpa [h, hx] using hV (c.restrict x), fun a => by
    rw [hV, hk, HahnSeries.order_C]⟩
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have H := v.order_map ψ (fun f => (hV f).1) ht
  have : (ψ t).order = 1 := Int.eq_one_of_mul_eq_one_left (a := -v.ord (c.restrict x))
    ((hV t).1 (v.ord_nonneg_iff.1 (by omega))) (by rw [neg_mul, ← H, hx]; rfl)
  exact ⟨⟨c, v⟩, isExpansion_comp (P := ⟨c, v⟩) hk fun f => by rw [H, this, mul_one]⟩

theorem Nodal.Point.valuation_aeval_pole {P : Point k E} {x : E} {m : ℤ} (hx : P.valuation x = exp m) (hm : 0 < m)
    {p : k[X]} (hp : p ≠ 0) : P.valuation (aeval x p) = exp (p.natDegree * m) := by
  rw [← valuation_pow hx, valuation_apply, ← aeval_algHom_apply, map_pow]
  exact valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X (v := P.place.valuation) _
    ((exp_lt_exp.2 hm).trans_eq hx.symm) hp

theorem Cover.exists_coordinate (W : Cover G n k) (φ : E →ₐ[k] Series G n k) (hφ : Function.Injective φ)
    (hG : ∀ (γ : G) f, φ (γ • f) = γ • φ f) (hW : φ.range = W.fractions) :
    ∃ j : Coordinate k G n E, j.expand = φ := by
  classical
  have lift {w} (hw : w ∈ W.ring) : ∃ f, φ f = w := hW.ge (Nodal.ring_le_fractions W hw)
  obtain ⟨x, hx⟩ := lift W.coord_mem
  choose p hp using fun i => exists_isExpansion ((sheet i).comp φ.toRingHom) (by simp) (x := x) (by simp [hx])
  replace hp (i f m) : f ∈ (p i).stalk m ↔ ∀ l < -m, Series.coeff i l (φ f) = 0 := (hp i).mem_stalk f m
  refine ⟨⟨x, φ, ⟨p, fun i i' h => ?_⟩, hφ, hx, hG, hp, fun P hP => ?_⟩, rfl⟩
  · obtain ⟨ρ, m, h₁, -, h₂⟩ := W.exists_projection
    obtain ⟨f, hf⟩ := lift (h₁.map_mem (monomialAt i' (-m - 1)))
    have H (i l) (hl : l < -m) := h₂ (monomialAt i' (-m - 1)) i l hl
    simp only [← hf, map_sub, sub_eq_zero, coeff_monomialAt] at H
    by_contra e
    simpa [← H] using (hp i' f m).1 (h ▸ (hp i f m).2 fun l hl => by simp [← H _ _ hl, e]) (-m - 1)
  by_contra! hn
  obtain ⟨r, e, d, he, -, H, -⟩ := exists_generators W
  choose e' he' using fun l => lift (he l)
  obtain ⟨N, hN⟩ := exists_forall_mem_degreeLE d
  choose b hb using fun l => P.exists_mem_stalk (e' l)
  obtain ⟨B, hB⟩ := Finite.exists_le b
  obtain ⟨m, hm, hv⟩ := exists_valuation_eq hP
  obtain ⟨f, hf⟩ := Nodal.exists_approximation (insert P (Finset.univ.image p)) 0 (Pi.single P (N * m + B + 1))
  have hf₀ : φ f ∈ degreeLE G n k 0 := fun i => (hp ..).1 (mem_of_valuation (by
    simpa [show p i ≠ P from hn i] using hf (p i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  replace hf := hf P (by simp)
  rw [Pi.zero_apply, sub_zero, Pi.single_eq_same] at hf
  obtain ⟨q, hq, hw⟩ : φ f ∈ W.fractions := hW.le ⟨f, rfl⟩
  suffices aeval x q * f ∈ P.stalk ((q.natDegree + N) * m + B) by
    rw [mem_iff_le (valuation_mul (valuation_aeval_pole hv hm hq.ne_zero) hf rfl)] at this
    linarith
  rw [show aeval x q * f = ∑ l, aeval x (tracePoly (d l * (poly q * φ f))) * e' l from
    hφ (by simpa only [map_mul, map_sum, ← aeval_algHom_apply, hx, he'] using H _ hw)]
  refine sum_mem fun l _ => ?_
  by_cases h₀ : tracePoly (d l * (poly q * φ f)) = 0
  · simp [h₀]
  refine Point.mul_mem (valuation_aeval_pole hv hm h₀).le (hb l) ?_
  gcongr
  · norm_cast
    refine natDegree_le_iff_coeff_eq_zero.2 fun a ha => (coeff_tracePoly ..).trans (Finset.sum_eq_zero fun i _ => ?_)
    exact mul_mem_degreeLE (hN l) (mul_mem_degreeLE (poly_mem_degreeLE q) hf₀) i _ (by omega)
  · exact hB l

namespace Nodal.Coordinate
variable (j : Coordinate k G n E)

theorem mem_stalk_of_mem_ring {W : Cover G n k} {f : E} (hf : j.expand f ∈ W.ring) {P : Point k E}
    (hP : j.x ∈ P.stalk 0) : f ∈ P.stalk 0 := by
  obtain ⟨p, hp, H⟩ := W.exists_charpoly hf
  refine (Valuation.integer.integers P.valuation).mem_of_integral
    ⟨p.map ((aeval j.x).toRingHom.codRestrict _ (aeval_mem hP)), hp.map _, j.injective (ext_sheet fun i => ?_)⟩
  have := congrArg (Polynomial.eval (sheet i (j.expand f))) H
  rw [eval_map, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at this
  rw [map_zero, map_zero, ← this, eval₂_map]
  refine (hom_eval₂ p _ ((sheet i).comp j.expand.toRingHom) f).trans ?_
  congr 1
  exact RingHom.ext fun q => (congrArg (sheet i) (j.expand_aeval q)).trans (sheet_poly i q)

variable {W : Cover G n k}

theorem mem_dualizing_of_mem_stalk (hj : j.expand.range = W.fractions) {f : E}
    (hf : ∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ P.stalk (P.ordDiff j.x)) : j.expand f ∈ W.dualizing := fun w hw => by
  obtain ⟨w, rfl⟩ : ∃ f, j.expand f = w := hj.ge (Nodal.ring_le_fractions W hw)
  rw [← map_mul]
  exact j.residue_eq_zero fun P hP => Point.mul_mem (hf P hP) (j.mem_stalk_of_mem_ring hw hP)

theorem exists_conductor (hj : j.expand.range = W.fractions) : ∃ p : k[X], p ≠ 0 ∧
    ∀ f, (∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ P.stalk 0) → poly p * j.expand f ∈ W.ring := by
  classical
  obtain ⟨r, e, d, -, hd, -, H, -⟩ := exists_generators W
  choose p hp hw using fun l => show ∃ p : k[X], _ from W.dualizing_le_fractions (hd l)
  refine ⟨∏ l, p l, (monic_prod_of_monic _ _ fun l _ => hp l).ne_zero, fun f hf => W.mem_ring_iff.2 fun h hh => ?_⟩
  rw [← mul_assoc, mul_comm]
  refine j.mem_dualizing_of_mem_stalk hj (fun P hP => mem_of_le (hf P hP) (ordDiff_nonneg j.isNonconstant hP)) _ ?_
  rw [H h hh, Finset.sum_mul]
  refine sum_mem fun l hl => ?_
  rw [← Finset.mul_prod_erase _ _ hl, map_mul poly, mul_assoc, ← mul_assoc (d l), mul_comm (d l)]
  exact W.ring.mul_mem (W.poly_mem _) (W.ring.mul_mem (hw l) (W.poly_mem _))

end Nodal.Coordinate
end MainClauses.AnabelianReciprocity.Forms.Moduli
