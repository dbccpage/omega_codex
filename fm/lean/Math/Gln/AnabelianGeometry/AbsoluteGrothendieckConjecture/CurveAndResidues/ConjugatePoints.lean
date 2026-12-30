import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.GenericPoints
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Constants

open MvPolynomial

noncomputable section

section GenericHyperplaneConjugate

def hyperplaneSubstHom (k : Type*) [Field k] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) k) →+*
      MvPolynomial (Fin n) (MvPolynomial (Fin (n + 1)) k) :=
  eval₂Hom (eval₂Hom ((C : MvPolynomial (Fin (n + 1)) k →+*
      MvPolynomial (Fin n) (MvPolynomial (Fin (n + 1)) k)).comp C)
      (Fin.cases (-∑ l : Fin n, X l * C (X l.succ)) (fun l => X l)))
    (fun j => C (X j))

theorem hyperplaneSubstHom_inner {k L : Type*} [Field k] [CommRing L] {n : ℕ} (κ : k →+* L)
    (θ v : Fin (n + 1) → L) (hθ : θ 0 = -∑ l : Fin n, θ l.succ * v l.succ) :
    eval₂Hom κ θ = (eval₂Hom (eval₂Hom κ v) (fun l => θ l.succ)).comp
      (eval₂Hom ((C : MvPolynomial (Fin (n + 1)) k →+*
        MvPolynomial (Fin n) (MvPolynomial (Fin (n + 1)) k)).comp C)
        (Fin.cases (-∑ l : Fin n, X l * C (X l.succ)) (fun l => X l))) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
  · intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [hθ]
    · simp

theorem hyperplaneSubstHom_eval {k L : Type*} [Field k] [CommRing L] {n : ℕ} (κ : k →+* L)
    (θ v : Fin (n + 1) → L) (hθ : θ 0 = -∑ l : Fin n, θ l.succ * v l.succ)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) k)) :
    eval₂ (eval₂Hom κ θ) v P =
      eval₂ (eval₂Hom κ v) (fun l => θ l.succ) (hyperplaneSubstHom k n P) := by
  have e : (eval₂Hom (eval₂Hom κ θ) v :
      MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) k) →+* L) =
      (eval₂Hom (eval₂Hom κ v) (fun l => θ l.succ)).comp (hyperplaneSubstHom k n) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, hyperplaneSubstHom, eval₂Hom_C]
      exact RingHom.congr_fun (hyperplaneSubstHom_inner κ θ v hθ) r
    · intro j
      simp [hyperplaneSubstHom]
  exact RingHom.congr_fun e P

theorem exists_hom_aeval_range_of_ker_le {k L Ω : Type*} [Field k] [Field L] [Field Ω] [Algebra k L] {n : ℕ}
    (v : Fin n → L) (τ : k →+* Ω) (q : Fin n → Ω)
    (hker : ∀ P : MvPolynomial (Fin n) k, aeval v P = 0 → eval₂ τ q P = 0) :
    ∃ σA : (aeval (R := k) v).range →+* Ω,
      ∀ P, σA ⟨aeval v P, AlgHom.mem_range_self _ P⟩ = eval₂ τ q P := by
  let f : MvPolynomial (Fin n) k →+* (aeval (R := k) v).range := (aeval v).rangeRestrict.toRingHom
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  refine ⟨f.liftOfRightInverse (Function.surjInv hf) (Function.rightInverse_surjInv hf)
    ⟨eval₂Hom τ q, ?_⟩, fun P => ?_⟩
  · intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    exact hker P (congrArg Subtype.val hP)
  · exact f.liftOfRightInverse_comp_apply _ _ _ P

theorem closure_le_alg {k L : Type*} [Field k] [Field L] [Algebra k L]
    (A : Subalgebra k L) (G : Set L) (hG : G ⊆ A) (halg : ∀ z ∈ A, IsAlgebraic k z) :
    ∀ z ∈ Subfield.closure G, z ∈ A := by
  let SA : Subfield L :=
    { A.toSubring with
      inv_mem' := fun z hz => A.inv_mem_of_algebraic (x := ⟨z, hz⟩) (halg z hz) }
  exact fun z hz => (Subfield.closure_le (t := SA)).mpr hG hz

end GenericHyperplaneConjugate

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
  {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH}
  {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}

theorem evalF_mem (y : Y) (p : MvPolynomial (Fin (d + 1)) K) :
    eval₂ (extensionConstHom K d HH) (u y) p ∈ pointCoordSubfield K d HH u y :=
  eval₂_mem (fun _ _ => κ_mem_F y _) (fun j => u_mem_F y j)

theorem eval_eq_zero_transfer_theta_succ (h : isHyperplaneMomentData K d HH D' u M x) {Ω : Type} [Field Ω] [Algebra HH Ω] (y : Y)
    (q : Fin (d + 1) → Ω)
    (hk : ∀ P : MvPolynomial (Fin (d + 1)) K, eval₂ (extensionConstHom K d HH) (u y) P = 0 →
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) q P = 0)
    (R : MvPolynomial (Fin d) (MvPolynomial (Fin (d + 1)) K))
    (hR : eval₂ (eval₂Hom (extensionConstHom K d HH) (u y)) (fun l => extensionVar K d HH l.succ) R = 0) :
    eval₂ (eval₂Hom ((algebraMap HH Ω).comp (extensionConstHom K d HH)) q)
      (fun l => algebraMap HH Ω (extensionVar K d HH l.succ)) R = 0 := by
  let ρ : MvPolynomial (Fin (d + 1)) K →+* pointCoordSubfield K d HH u y :=
    (eval₂Hom (extensionConstHom K d HH) (u y)).codRestrict _ (evalF_mem y)
  have hρ : (pointCoordSubfield K d HH u y).subtype.comp ρ = eval₂Hom (extensionConstHom K d HH) (u y) :=
    RingHom.ext fun _ => rfl
  have h0 : R.map ρ = 0 := by
    apply θ'_indep h y
    rw [eval₂_map, hρ]
    exact hR
  have hc : ∀ m, eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) q (R.coeff m) = 0 := by
    intro m
    apply hk
    have e := congrArg (coeff m) h0
    rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero] at e
    exact congrArg Subtype.val e
  have h1 : R.map (eval₂Hom ((algebraMap HH Ω).comp (extensionConstHom K d HH)) q) = 0 := by
    ext m
    rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero]
    exact hc m
  have e := eval₂_map (eval₂Hom ((algebraMap HH Ω).comp (extensionConstHom K d HH)) q)
    (fun l => algebraMap HH Ω (extensionVar K d HH l.succ)) (RingHom.id Ω) R
  rw [h1, eval₂_zero, RingHom.id_comp] at e
  exact e.symm

theorem eval_eq_zero_transfer_theta_poly (h : isHyperplaneMomentData K d HH D' u M x) {Ω : Type} [Field Ω] [Algebra HH Ω] (y : Y)
    (q : Fin (d + 1) → Ω) (hq0 : q 0 = 1)
    (hθ : ∑ j, algebraMap HH Ω (extensionVar K d HH j) * q j = 0)
    (hk : ∀ P : MvPolynomial (Fin (d + 1)) K, eval₂ (extensionConstHom K d HH) (u y) P = 0 →
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) q P = 0)
    (P : MvPolynomial (Fin (d + 1)) (MvPolynomial (Fin (d + 1)) K))
    (hP : eval₂ (eval₂Hom (extensionConstHom K d HH) (extensionVar K d HH)) (u y) P = 0) :
    eval₂ (eval₂Hom ((algebraMap HH Ω).comp (extensionConstHom K d HH))
      (fun j => algebraMap HH Ω (extensionVar K d HH j))) q P = 0 := by
  have hθΩ : algebraMap HH Ω (extensionVar K d HH 0) =
      -∑ l : Fin d, algebraMap HH Ω (extensionVar K d HH l.succ) * q l.succ := by
    rw [Fin.sum_univ_succ, hq0, mul_one] at hθ
    linear_combination hθ
  rw [hyperplaneSubstHom_eval _ _ _ (extensionVar_zero_eq_neg_sum h y)] at hP
  rw [hyperplaneSubstHom_eval _ _ _ hθΩ]
  exact eval_eq_zero_transfer_theta_succ h y q hk _ hP

theorem rational_embedding_comp_algebraMap_eq_eval2Hom :
    (ratFuncToExtension K d HH).comp (algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d)) =
      eval₂Hom (extensionConstHom K d HH) (extensionVar K d HH) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, coe_eval₂Hom, eval₂_C, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
    rfl
  · intro j
    rw [RingHom.comp_apply, coe_eval₂Hom, eval₂_X]
    rfl

theorem eval_eq_zero_transfer_ratFunc (h : isHyperplaneMomentData K d HH D' u M x) {Ω : Type} [Field Ω] [Algebra HH Ω] (y : Y)
    (q : Fin (d + 1) → Ω) (hq0 : q 0 = 1)
    (hθ : ∑ j, algebraMap HH Ω (extensionVar K d HH j) * q j = 0)
    (hk : ∀ P : MvPolynomial (Fin (d + 1)) K, eval₂ (extensionConstHom K d HH) (u y) P = 0 →
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) q P = 0)
    (P : MvPolynomial (Fin (d + 1)) (MvRationalFunctionField K d))
    (hP : eval₂ (ratFuncToExtension K d HH) (u y) P = 0) :
    eval₂ ((algebraMap HH Ω).comp (ratFuncToExtension K d HH)) q P = 0 := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (Fin (d + 1)) K)) P.coeffs
  set a : MvRationalFunctionField K d := algebraMap _ (MvRationalFunctionField K d) (b : MvPolynomial (Fin (d + 1)) K) with ha
  have hmem : C a * P ∈ Set.range (MvPolynomial.map
      (algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d))) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, hm, rfl⟩ := (mem_coeffs_iff).mp hc
    rw [coeff_C_mul]
    have hm' : m ∈ P.support := by
      rw [mem_support_iff] at hm ⊢
      rw [coeff_C_mul] at hm
      exact right_ne_zero_of_mul hm
    obtain ⟨z, hz⟩ := hb _ (coeff_mem_coeffs _ (mem_support_iff.mp hm'))
    refine ⟨z, ?_⟩
    rw [hz, Algebra.smul_def]
  obtain ⟨P'', hP''⟩ := hmem
  have hane : a ≠ 0 := by
    rw [ha]
    exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)
  have e1 : eval₂ (eval₂Hom (extensionConstHom K d HH) (extensionVar K d HH)) (u y) P'' = 0 := by
    rw [← rational_embedding_comp_algebraMap_eq_eval2Hom, ← eval₂_map, hP'', eval₂_mul, eval₂_C, hP, mul_zero]
  have e2 := eval_eq_zero_transfer_theta_poly h y q hq0 hθ hk P'' e1
  have e3 : eval₂ ((algebraMap HH Ω).comp (ratFuncToExtension K d HH)) q (C a * P) = 0 := by
    rw [← hP'', eval₂_map, RingHom.comp_assoc, rational_embedding_comp_algebraMap_eq_eval2Hom, comp_eval₂Hom]
    exact e2
  rw [eval₂_mul, eval₂_C] at e3
  refine (mul_eq_zero.mp e3).resolve_left ?_
  exact (map_ne_zero _).mpr hane

abbrev thetaFieldRange (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] : Subfield HH :=
  (ratFuncToExtension K d HH).fieldRange

theorem eval_eq_zero_transfer_thetaFieldRange (h : isHyperplaneMomentData K d HH D' u M x) {Ω : Type} [Field Ω] [Algebra HH Ω] (y : Y)
    (q : Fin (d + 1) → Ω) (hq0 : q 0 = 1)
    (hθ : ∑ j, algebraMap HH Ω (extensionVar K d HH j) * q j = 0)
    (hk : ∀ P : MvPolynomial (Fin (d + 1)) K, eval₂ (extensionConstHom K d HH) (u y) P = 0 →
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) q P = 0)
    (P : MvPolynomial (Fin (d + 1)) (thetaFieldRange K d HH))
    (hP : aeval (u y) P = 0) :
    eval₂ ((algebraMap HH Ω).comp (thetaFieldRange K d HH).subtype) q P = 0 := by
  let e := (ratFuncToExtension K d HH).rangeRestrictFieldEquiv
  have he : (ratFuncToExtension K d HH).comp (e.symm : thetaFieldRange K d HH →+* MvRationalFunctionField K d) =
      (thetaFieldRange K d HH).subtype := by
    refine RingHom.ext fun c => ?_
    have h1 : ((e (e.symm c) : thetaFieldRange K d HH) : HH) = ratFuncToExtension K d HH (e.symm c) := rfl
    show ratFuncToExtension K d HH (e.symm c) = (c : HH)
    rw [← h1, RingEquiv.apply_symm_apply]
  have hP' : eval₂ (ratFuncToExtension K d HH) (u y) (P.map (e.symm : thetaFieldRange K d HH →+* MvRationalFunctionField K d)) = 0 := by
    rw [eval₂_map, he]
    exact hP
  have := eval_eq_zero_transfer_ratFunc h y q hq0 hθ hk _ hP'
  rwa [eval₂_map, RingHom.comp_assoc, he] at this


theorem exists_ringHom_map_point_to_hyperplane_point (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) {Ω : Type} [Field Ω]
    [Algebra HH Ω] (y : Y) (q : Fin (d + 1) → Ω) (hq0 : q 0 = 1)
    (hθ : ∑ j, algebraMap HH Ω (extensionVar K d HH j) * q j = 0)
    (hk : ∀ P : MvPolynomial (Fin (d + 1)) K,
      (eval₂ (extensionConstHom K d HH) (u y) P = 0 ↔
        eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) q P = 0)) :
    ∃ σ : thetaPointCoordSubfield K d HH u y →+* Ω,
      (∀ r, σ ⟨ratFuncToExtension K d HH r, ι_mem_Ω y r⟩ = algebraMap HH Ω (ratFuncToExtension K d HH r)) ∧
      ∀ j, σ ⟨u y j, u_mem_Ω y j⟩ = q j := by
  classical
  have hk' : ∀ P : MvPolynomial (Fin (d + 1)) K, eval₂ (extensionConstHom K d HH) (u y) P = 0 →
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) q P = 0 := fun P => (hk P).mp
  obtain ⟨σA, hσA⟩ := exists_hom_aeval_range_of_ker_le (k := thetaFieldRange K d HH) (u y)
    ((algebraMap HH Ω).comp (thetaFieldRange K d HH).subtype) q
    (fun P hP => eval_eq_zero_transfer_thetaFieldRange h y q hq0 hθ hk' P hP)
  have hAΩ : ∀ z ∈ (aeval (R := thetaFieldRange K d HH) (u y)).range, z ∈ thetaPointCoordSubfield K d HH u y := by
    rintro _ ⟨P, rfl⟩
    refine eval₂_mem (fun m _ => ?_) (fun j => u_mem_Ω y j)
    obtain ⟨r, hr⟩ := (P.coeff m).2
    show ((P.coeff m : thetaFieldRange K d HH) : HH) ∈ _
    rw [← hr]
    exact ι_mem_Ω y r
  have hle : ∀ z ∈ thetaPointCoordSubfield K d HH u y, z ∈ (aeval (R := thetaFieldRange K d HH) (u y)).range := by
    refine closure_le_alg _ _ ?_ (fun z hz => curveAndResidues_lemma8 hK h y z (hAΩ z hz))
    rintro _ (⟨r, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨C ⟨ratFuncToExtension K d HH r, r, rfl⟩, ?_⟩
      show aeval (u y) (C _) = _
      rw [aeval_C]
      rfl
    · exact ⟨X j, aeval_X _ _⟩
  refine ⟨{ toFun := fun z => σA ⟨z.1, hle z.1 z.2⟩
            map_one' := σA.map_one
            map_mul' := fun a b => σA.map_mul ⟨a.1, hle a.1 a.2⟩ ⟨b.1, hle b.1 b.2⟩
            map_zero' := σA.map_zero
            map_add' := fun a b => σA.map_add ⟨a.1, hle a.1 a.2⟩ ⟨b.1, hle b.1 b.2⟩ }, ?_, ?_⟩
  · intro r
    show σA ⟨ratFuncToExtension K d HH r, _⟩ = _
    have hr : ratFuncToExtension K d HH r ∈ thetaFieldRange K d HH := ⟨r, rfl⟩
    have e : (⟨ratFuncToExtension K d HH r, hle _ (ι_mem_Ω y r)⟩ :
        (aeval (R := thetaFieldRange K d HH) (u y)).range) =
        ⟨aeval (u y) (C (⟨_, hr⟩ : thetaFieldRange K d HH)), AlgHom.mem_range_self _ _⟩ := by
      apply Subtype.ext
      show ratFuncToExtension K d HH r = aeval (u y) (C (⟨_, hr⟩ : thetaFieldRange K d HH))
      rw [aeval_C, Subfield.algebraMap_ofSubfield]
      rfl
    rw [e, hσA, eval₂_C]
    rfl
  · intro j
    show σA ⟨u y j, _⟩ = _
    have e : (⟨u y j, hle _ (u_mem_Ω y j)⟩ : (aeval (R := thetaFieldRange K d HH) (u y)).range) =
        ⟨aeval (u y) (X j), AlgHom.mem_range_self _ _⟩ :=
      Subtype.ext (show u y j = aeval (u y) (X j : MvPolynomial (Fin (d + 1)) (thetaFieldRange K d HH)) from
        (aeval_X (R := thetaFieldRange K d HH) (u y) j).symm)
    rw [e, hσA, eval₂_X]

theorem derivation_eval2_subtype {L : Type*} [Field L] (k : Subfield L) (D : Derivation ℤ L L)
    (p : Polynomial k) (z : L) :
    D (Polynomial.eval₂ k.subtype z p) = (p.sum fun n c => D (c : L) * z ^ n) +
      Polynomial.eval₂ k.subtype z (Polynomial.derivative p) * D z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.sum_add_index _ _ _
      (fun n => by simp) (fun n a b => by simp [add_mul]), Polynomial.derivative_add,
      Polynomial.eval₂_add]
    ring
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, Polynomial.sum_monomial_index _ _ (by simp),
      Polynomial.derivative_monomial, Polynomial.eval₂_monomial, Derivation.leibniz,
      Derivation.leibniz_pow]
    simp only [smul_eq_mul, Subfield.subtype_apply, nsmul_eq_mul]
    push_cast
    ring

theorem emb_der {L : Type*} [Field L] [CharZero L] (k F : Subfield L) (hkF : k ≤ F)
    (σ : F →+* L) (hσk : ∀ c (hc : c ∈ k), σ ⟨c, hkF hc⟩ = c) (D : Derivation ℤ L L)
    (hDk : ∀ c ∈ k, D c ∈ k) (z : F) (hDz : D z ∈ F) (halg : IsAlgebraic k (z : L)) :
    σ ⟨D z, hDz⟩ = D (σ z) := by
  classical
  set p := minpoly k (z : L) with hp
  have hint : IsIntegral k (z : L) := halg.isIntegral
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have hroot : Polynomial.eval₂ k.subtype (z : L) p = 0 := by
    have := minpoly.aeval k (z : L)
    rwa [Polynomial.aeval_def] at this
  set ι : k →+* F := Subfield.inclusion hkF with hι
  have hσι : σ.comp ι = k.subtype := RingHom.ext fun c => hσk c c.2
  have hFι : F.subtype.comp ι = k.subtype := RingHom.ext fun c => rfl
  have hσval : ∀ q : Polynomial k,
      σ (Polynomial.eval₂ ι z q) = Polynomial.eval₂ k.subtype (σ z) q := by
    intro q
    rw [Polynomial.hom_eval₂, hσι]
  have hroot' : Polynomial.eval₂ k.subtype (σ z) p = 0 := by
    rw [← hσval]
    have : Polynomial.eval₂ ι z p = 0 := by
      apply Subtype.ext
      show F.subtype (Polynomial.eval₂ ι z p) = 0
      rw [Polynomial.hom_eval₂, hFι]
      exact hroot
    rw [this, map_zero]
  have hne' : Polynomial.eval₂ k.subtype (σ z) (Polynomial.derivative p) ≠ 0 := by
    have := hsep.aeval_derivative_ne_zero (x := σ z) (by rwa [Polynomial.aeval_def])
    rwa [Polynomial.aeval_def] at this
  have hcoefF : ∀ n, D ((p.coeff n : k) : L) ∈ F := fun n => hkF (hDk _ (p.coeff n).2)
  have hsumF : (p.sum fun n c => D (c : L) * (z : L) ^ n) ∈ F := by
    rw [Polynomial.sum_def]
    exact F.sum_mem fun n _ => F.mul_mem (hcoefF n) (F.pow_mem z.2 n)
  have hsumσ : σ ⟨_, hsumF⟩ = p.sum fun n c => D (c : L) * (σ z) ^ n := by
    have : (⟨_, hsumF⟩ : F) = ∑ n ∈ p.support, ⟨D ((p.coeff n : k) : L), hcoefF n⟩ * z ^ n := by
      apply Subtype.ext
      simp [Polynomial.sum_def]
    rw [this, map_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, hσk _ (hDk _ (p.coeff n).2)]
  have e1 := derivation_eval2_subtype k D p (z : L)
  rw [hroot, map_zero] at e1
  have e2 := derivation_eval2_subtype k D p (σ z)
  rw [hroot', map_zero] at e2
  have hderF : Polynomial.eval₂ k.subtype (z : L) (Polynomial.derivative p) ∈ F := by
    rw [show Polynomial.eval₂ k.subtype (z : L) (Polynomial.derivative p) =
      F.subtype (Polynomial.eval₂ ι z (Polynomial.derivative p)) by rw [Polynomial.hom_eval₂, hFι]; rfl]
    exact (Polynomial.eval₂ ι z _).2
  have eF : (0 : F) = ⟨_, hsumF⟩ + ⟨_, hderF⟩ * ⟨D z, hDz⟩ := by
    apply Subtype.ext
    simpa using e1
  have eσ := congrArg σ eF
  rw [map_zero, map_add, map_mul, hsumσ] at eσ
  have hd : σ ⟨_, hderF⟩ = Polynomial.eval₂ k.subtype (σ z) (Polynomial.derivative p) := by
    rw [← hσval]
    congr 1
    apply Subtype.ext
    show _ = F.subtype (Polynomial.eval₂ ι z _)
    rw [Polynomial.hom_eval₂, hFι]
    rfl
  rw [hd] at eσ
  apply mul_left_cancel₀ hne'
  linear_combination e2 - eσ

theorem emb_D' (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) (y y' : Y)
    (σ : thetaPointCoordSubfield K d HH u y →+* HH)
    (hσι : ∀ r, σ ⟨ratFuncToExtension K d HH r, ι_mem_Ω y r⟩ = ratFuncToExtension K d HH r)
    (hσu : ∀ j, σ ⟨u y j, u_mem_Ω y j⟩ = u y' j) (i : Fin (d + 1))
    (z : thetaPointCoordSubfield K d HH u y) :
    σ ⟨D' i z, D'_mem hK h y i z z.2⟩ = D' i (σ z) := by
  haveI : CharZero (GaussCompletion K d) :=
    (RingHom.charZero_iff (gaussCompletionConst K d).injective).mp inferInstance
  haveI : CharZero HH := (RingHom.charZero_iff (algebraMap (GaussCompletion K d) HH).injective).mp inferInstance
  have hk : ∀ c ∈ (ratFuncToExtension K d HH).fieldRange, c ∈ thetaPointCoordSubfield K d HH u y := by
    rintro _ ⟨r, rfl⟩
    exact ι_mem_Ω y r
  have hDk : ∀ c ∈ (ratFuncToExtension K d HH).fieldRange, D' i c ∈ (ratFuncToExtension K d HH).fieldRange := by
    rintro _ ⟨r, rfl⟩
    obtain ⟨g, hg⟩ := gaussCompletionPderiv_ι (K := K) i r
    refine ⟨g, ?_⟩
    show ratFuncToExtension K d HH g = D' i (algebraMap _ HH (toGaussCompletion K d r))
    rw [h.1, hg]
    rfl
  exact emb_der _ _ hk σ (by rintro _ ⟨r, rfl⟩; exact hσι r) (D' i) hDk z _
    (curveAndResidues_lemma8 hK h y z z.2)

end
