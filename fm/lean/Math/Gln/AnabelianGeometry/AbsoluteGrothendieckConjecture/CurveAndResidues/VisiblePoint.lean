import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.ConjugatePoints
import Gln.ForMathlib.Compatibility.MemLp

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
  {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH}
  {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}

theorem eval2_prod_linear_form {R S : Type*} [CommRing R] [CommRing S] {Z : Type*} [Fintype Z] {n : ℕ}
    (f : R →+* S) (v : Z → Fin (n + 1) → R) (g : Fin (n + 1) → S) :
    eval₂ f g (∏ z, ∑ j, X j * C (v z j) : MvPolynomial (Fin (n + 1)) R) =
      ∏ z, ∑ j, g j * f (v z j) := by
  simp [eval₂_prod, eval₂_sum, eval₂_mul, eval₂_X, eval₂_C]

def hyperplaneGenericPoint {S : Type*} [CommRing S] {n : ℕ} (v : Fin (n + 1) → S) :
    Fin (n + 1) → MvPolynomial (Fin n) S :=
  Fin.cases (-∑ l : Fin n, X l * C (v l.succ)) (fun l => X l)

theorem hyperplaneGenericPoint_map {S T : Type*} [CommRing S] [CommRing T] {n : ℕ} (f : S →+* T)
    (v : Fin (n + 1) → S) (j : Fin (n + 1)) :
    map f (hyperplaneGenericPoint v j) = hyperplaneGenericPoint (fun i => f (v i)) j := by
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [hyperplaneGenericPoint, map_neg, map_sum, map_mul, map_X, map_C]
  · simp [hyperplaneGenericPoint, map_X]

theorem hyperplaneGenericPoint_sum {S T : Type*} [CommRing S] [CommRing T] {n : ℕ} (f : S →+* T)
    (v : Fin (n + 1) → S) (w : Fin (n + 1) → T) (hw : w 0 = 1) :
    ∑ j, map f (hyperplaneGenericPoint v j) * C (w j) = ∑ l : Fin n, X l * C (w l.succ - f (v l.succ)) := by
  rw [Fin.sum_univ_succ]
  simp only [hyperplaneGenericPoint, Fin.cases_zero, Fin.cases_succ, hw, map_one, mul_one, map_neg, map_sum,
    map_mul, map_X, map_C, map_sub, mul_sub, Finset.sum_sub_distrib]
  ring

theorem conjugate_eq_visible_point (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) {Ω : Type} [Field Ω]
    [Algebra HH Ω] (y : Y) (q : Fin (d + 1) → Ω) (hq0 : q 0 = 1)
    (hθ : ∑ j, algebraMap HH Ω (extensionVar K d HH j) * q j = 0)
    (σ : thetaPointCoordSubfield K d HH u y →+* Ω)
    (hσι : ∀ r, σ ⟨ratFuncToExtension K d HH r, ι_mem_Ω y r⟩ = algebraMap HH Ω (ratFuncToExtension K d HH r))
    (hσu : ∀ j, σ ⟨u y j, u_mem_Ω y j⟩ = q j) :
    ∃ y', ∀ j, q j = algebraMap HH Ω (u y' j) := by
  classical
  set Φ : MvPolynomial (Fin (d + 1)) HH := ∏ z, ∑ j, X j * C (u z j) with hΦ
  have hcoef : ∀ m, ∃ r, Φ.coeff m = ratFuncToExtension K d HH r := fun m =>
    exists_rationalFunction_eq_coeff_prod_linear_forms hK D' u M x (isMomentData_of_isHyperplaneMomentData h) m
  obtain ⟨Φ', hΦ'⟩ : Φ ∈ Set.range (MvPolynomial.map (thetaPointCoordSubfield K d HH u y).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := CompatibilityTheory.MvPolynomial.mem_coeffs_iff.mp hc
    obtain ⟨r, hr⟩ := hcoef m
    exact ⟨⟨_, ι_mem_Ω (u := u) y r⟩, by simp [hr]⟩
  let v : Fin (d + 1) → thetaPointCoordSubfield K d HH u y := fun j => ⟨u y j, u_mem_Ω y j⟩
  have hA : eval₂ C (hyperplaneGenericPoint v) Φ' = 0 := by
    apply MvPolynomial.map_injective (thetaPointCoordSubfield K d HH u y).subtype (thetaPointCoordSubfield K d HH u y).subtype_injective
    rw [map_zero, show MvPolynomial.map (thetaPointCoordSubfield K d HH u y).subtype (eval₂ C (hyperplaneGenericPoint v) Φ') =
      (MvPolynomial.map (thetaPointCoordSubfield K d HH u y).subtype : MvPolynomial (Fin d) (thetaPointCoordSubfield K d HH u y) →+* _) (eval₂ C (hyperplaneGenericPoint v) Φ') from rfl,
      eval₂_comp_left, map_comp_C, ← eval₂_map, hΦ', hΦ, eval2_prod_linear_form]
    refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
    have := hyperplaneGenericPoint_sum (n := d) (thetaPointCoordSubfield K d HH u y).subtype v (fun j => u y j) (h.2.2.1 y)
    simp only [Function.comp_apply]
    rw [this]
    simp [v]
  have hB : eval₂ (C.comp σ) (hyperplaneGenericPoint q) Φ' = 0 := by
    have := congrArg (MvPolynomial.map σ) hA
    rw [map_zero, show MvPolynomial.map σ (eval₂ C (hyperplaneGenericPoint v) Φ') =
      (MvPolynomial.map σ : MvPolynomial (Fin d) (thetaPointCoordSubfield K d HH u y) →+* _) (eval₂ C (hyperplaneGenericPoint v) Φ') from rfl,
      eval₂_comp_left, map_comp_C] at this
    convert this using 2
    funext j
    simp only [Function.comp_apply, hyperplaneGenericPoint_map]
    congr 1
    funext i
    exact (hσu i).symm
  have hC : eval₂ (C.comp (algebraMap HH Ω)) (hyperplaneGenericPoint q) Φ = 0 := by
    rw [← hB, ← hΦ', eval₂_map, CompatibilityTheory.MvPolynomial.eval₂_eq, CompatibilityTheory.MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    congr 1
    simp only [RingHom.coe_comp, Function.comp_apply]
    congr 1
    obtain ⟨r, hr⟩ := hcoef m
    have hm : Φ'.coeff m = ⟨ratFuncToExtension K d HH r, ι_mem_Ω y r⟩ := by
      apply Subtype.ext
      have := congrArg (fun p => p.coeff m) hΦ'
      simp only [CompatibilityTheory.MvPolynomial.coeff_map] at this
      simpa [hr] using this
    rw [hm, hσι]
    rfl
  rw [hΦ, eval2_prod_linear_form, Finset.prod_eq_zero_iff] at hC
  obtain ⟨y', -, hy'⟩ := hC
  refine ⟨y', fun j => ?_⟩
  have hs := hyperplaneGenericPoint_sum (n := d) (RingHom.id Ω) q (fun i => algebraMap HH Ω (u y' i))
    (by simp [h.2.2.1 y'])
  simp only [MvPolynomial.map_id] at hs
  simp only [RingHom.coe_comp, Function.comp_apply] at hy'
  rw [hs] at hy'
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [hq0, h.2.2.1 y']
  · have := congrArg (MvPolynomial.eval (Pi.single l 1)) hy'
    simp [map_sum, Pi.single_apply] at this
    exact (sub_eq_zero.mp this).symm

end
