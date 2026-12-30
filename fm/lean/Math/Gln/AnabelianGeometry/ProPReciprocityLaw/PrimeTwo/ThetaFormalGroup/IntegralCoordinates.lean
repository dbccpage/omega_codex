import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Restriction
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Smooth

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model
open MvPolynomial Module IsLocalRing ProP.Family Reduction.Fock Sections
open scoped Matrix
open ProP.Count (Mat)
open Charts (integers)

variable {ι : ℂ ≃+* ℂ_[2]} {d g k n : ℕ} {Ω : Mat g ℂ} {κ : Type} {w : κ → (Fin (g + g) → ℂ) → ℂ}

namespace Sections

theorem exists_interpolation [Fintype κ] (p : κ → Fin d → ℚ) (S : Finset κ) (V : Submodule ℂ ((Fin d → ℂ) → ℂ))
    (zero : ∀ f ∈ V, SupLE ι 0 f → f = 0)
    (test : ∀ f ∈ V, ∀ C ≥ 0, (∀ j ∈ S, ‖ι (f (toComplex (p j)))‖ ≤ C) → SupLE ι C f) :
    ∃ e : κ → _, (∀ i, e i ∈ V ∧ SupLE ι 1 (e i)) ∧ ∀ f ∈ V, ∑ i, f (toComplex (p i)) • e i = f := by
  classical
  have nil : SupLE (d := d) ι 1 0 := fun _ => by simp
  induction S using Finset.eraseInduction generalizing V with | _ S ih
  by_cases! triv : ∀ f ∈ V, ∀ j ∈ S, ‖ι (f (toComplex (p j)))‖ ≤ 0
  · exact ⟨0, fun _ => ⟨zero_mem _, nil⟩, fun f hf => by simp [zero f hf (test f hf 0 le_rfl (triv f hf))]⟩
  obtain ⟨u, hu, iu, j, hj, one⟩ : ∃ u ∈ V, SupLE ι 1 u ∧ ∃ j ∈ S, u (toComplex (p j)) = 1 := by
    obtain ⟨f, hf, i, hi, pos⟩ := triv
    obtain ⟨j, hj, max⟩ := S.exists_max_image (fun j => ‖ι (f (toComplex (p j)))‖) ⟨i, hi⟩
    exact ⟨_, V.smul_mem (f (toComplex (p j)))⁻¹ hf, fun x => by
      simpa using inv_mul_le_one_of_le₀ (test f hf _ (norm_nonneg _) max x) (norm_nonneg _), j, hj,
      inv_mul_cancel₀ (by simpa using pos.trans_le (max i hi))⟩
  obtain ⟨e, he, H⟩ := ih j hj (V ⊓ LinearMap.ker (.proj (toComplex (p j)))) (fun f hf => zero f hf.1)
    fun f ⟨hf, (h₀ : f _ = 0)⟩ C hC le => test f hf C hC fun i hi => by
      obtain rfl | ne := eq_or_ne i j
      exacts [by simpa [h₀], le i (Finset.mem_erase.2 ⟨ne, hi⟩)]
  refine ⟨fun i => e i + if i = j then u - ∑ i, u (toComplex (p i)) • e i else 0, fun i => ?_, fun f hf => ?_⟩
  · refine And.imp (add_mem (he i).1.1) (he i).2.add ?_
    split_ifs
    exacts [⟨sub_mem hu (sum_mem fun i _ => V.smul_mem _ (he i).1.1),
      iu.sub (Finset.sum_induction _ _ (fun _ _ => .add) nil fun i _ => (he i).2.smul (iu _))⟩, ⟨zero_mem _, nil⟩]
  · have := H (f - f (toComplex (p j)) • u) ⟨sub_mem hf (V.smul_mem _ hu), by simp [one]⟩
    simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc, Finset.sum_sub_distrib, ← Finset.smul_sum] at this
    simp only [smul_add, Finset.sum_add_distrib, smul_ite, smul_zero, Fintype.sum_ite_eq']
    linear_combination (norm := module) this

theorem restrict_mem_lattice {f} (hf : f ∈ ofDegree Ω k) (h : SupLE ι 1 f) : restrict f ∈ lattice ι Ω (k * 16) 0 :=
  ⟨isTheta_restrict hf, restrict_mem_integralFunctions.2 h⟩

theorem restrict_aeval (P : MvPolynomial κ (integers ι)) :
    restrict (aeval w P) = aeval (fun i => restrict (w i)) P :=
  comp_aeval_apply w (restrict.restrictScalars (integers ι)) P

theorem aeval_mem_ofDegree (hw : ∀ i, w i ∈ ofDegree Ω 1) {P : MvPolynomial κ (integers ι)}
    (hP : P.IsHomogeneous n) : aeval w P ∈ ofDegree Ω n := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun d hd => ?_
  rw [← Algebra.smul_def, hP.degree_eq_sum_deg_support hd, ofDegree, Finset.sum_smul]
  exact Submodule.smul_of_tower_mem _ _ (SetLike.prod_mem_graded _ _ _ fun i _ => pow_mem_ofDegree (hw i) _)

theorem hasFDerivAt_aeval [Fintype κ] (hw : ∀ i, DifferentiableAt ℂ (w i) 0) (P : MvPolynomial κ (integers ι)) :
    HasFDerivAt (aeval w P) (∑ i, aeval w (pderiv i P) 0 • fderiv ℂ (w i) 0) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa using! hasFDerivAt_const (𝕜 := ℂ) (c : ℂ) (0 : Fin (g + g) → ℂ)
  | add P Q hP hQ => simpa [add_smul, Finset.sum_add_distrib] using hP.add hQ
  | mul_X P j hP =>
    simpa [add_smul, Finset.sum_add_distrib, Pi.single_apply, apply_ite (aeval w), ite_apply, Finset.smul_sum,
      mul_smul] using hP.mul (hw j).hasFDerivAt

variable (hΩ : IsPeriodMatrix Ω) (good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω)
include hΩ

theorem exists_form_of_unit {F x} (hF : F ∈ lattice ι Ω 16 0) (unit : F ∈ unitsAt ι ((4⁻¹ : ℚ) • x)) :
    ∃ s, SupLE ι 1 (thetaForm Ω s) ∧ thetaForm Ω s (toComplex x) = 1 ∧ ∃ c : ℂ, restrict (thetaForm Ω s) = c • F := by
  obtain ⟨s, rfl⟩ := exists_restrict_eq hΩ hF.1
  rw [mem_unitsAt, restrict_quarter] at unit
  use (thetaForm Ω s (toComplex x))⁻¹ • s
  rw [LinearMap.map_smul]
  exact ⟨(restrict_mem_integralFunctions.1 hF.2).smul (by simp [unit]),
    inv_mul_cancel₀ fun zero => by simp [zero] at unit, _, map_smul ..⟩

include good

theorem exists_lagrange_interpolation_at_torsion (k l : ℕ) [hl : Fact l.Prime] (odd : l ≠ 2) :
    ∃ (n a : ℕ) (t : Fin n → Fin (g + g) → ℤ_[l]) (e : Fin n → (Fin (g + g) → ℂ) → ℂ),
      (∀ i, e i ∈ ofDegree Ω k ∧ SupLE ι 1 (e i)) ∧ ∀ f ∈ ofDegree Ω k, ∑ i, f (labelPoint a (t i)) • e i = f := by
  replace odd := hl.out.odd_of_ne_two odd
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (2 * (k * 8) + 3) hl.out.one_lt
  obtain ⟨n, ⟨E⟩⟩ := Finite.exists_equiv_fin (Fin (g + g) → ZMod (l ^ (a * 2)))
  refine ⟨n, a * 2, fun j i => (E.symm j i).val, exists_interpolation _ .univ _
    (fun f hf h => eq_zero_of_torsion hΩ hf fun x => by simpa using h x) fun f hf C _ le x => ?_⟩
  obtain ⟨t, ht⟩ := exists_norm_le hΩ good (show k * 16 = 2 * (k * 8) by ring ▸ isTheta_restrict hf)
    (odd.pow (n := a)) (ha.le.trans (Nat.le_self_pow two_ne_zero _)) ((4⁻¹ : ℚ) • x)
  obtain ⟨r, hr⟩ := odd.pow (n := a * 2)
  let j := E fun i => ((-r * t i : ℤ) : ZMod _)
  obtain ⟨c, hc, H⟩ := exists_unit_of_label ι (k • riemannForm ℤ g) (a := a * 2)
    (t := fun i => ((E.symm j i).val : ℤ_[l])) (m := fun i => -r * t i) fun i => by
      rw [map_natCast, ZMod.natCast_zmod_val, E.symm_apply_apply]
  obtain ⟨c', hc', H'⟩ := exists_unit_of_period ι (k • riemannForm ℤ g)
    (x := fun i => 8 * (-r * t i : ℤ) / l ^ (a * 2)) (y := (4 : ℚ) • (((l ^ a : ℕ) : ℚ) ^ 2)⁻¹ • (Int.cast ∘ t)) t
    fun i => by
      simp [← pow_mul, show (l : ℚ) ^ (a * 2) = 2 * r + 1 from mod_cast hr]
      field_simp
      ring
  have : ‖ι (f (labelPoint _ _))‖ ≤ C := le j (Finset.mem_univ _)
  rw [H Ω f hf, H' Ω f hf, map_mul, map_mul, norm_mul, norm_mul, hc, hc', one_mul, one_mul] at this
  rw [restrict_quarter, restrict_toReal] at ht
  exact ht.trans this

theorem generators : ∃ (n : ℕ) (s : Fin n → Quarter g → ℂ), Generates ι Ω fun i => thetaForm Ω (s i) := by
  obtain ⟨n, a, t, e, he, H⟩ := exists_lagrange_interpolation_at_torsion hΩ good 1 3 (by decide)
  choose s hs using fun i => (formsAreBasis g Ω hΩ).2.ge (he i).1
  refine ⟨n, s, funext hs ▸ fun f => ⟨fun hf => ?_, fun ⟨hf, int⟩ =>
    (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨_, int _⟩, H f hf⟩⟩⟩
  induction hf using Submodule.span_induction with
  | mem _ h => exact h.elim fun i hi => hi ▸ he i
  | zero => exact ⟨zero_mem _, fun _ => by simp⟩
  | add _ _ _ _ h k => exact ⟨add_mem h.1 k.1, h.2.add k.2⟩
  | smul c _ _ h => exact ⟨Submodule.smul_of_tower_mem _ c h.1, h.2.smul c.2⟩

theorem exists_even : ∃ s, SupLE ι 1 (thetaForm Ω s) ∧ thetaForm Ω s 0 = 1 ∧ (thetaForm Ω s).Even := by
  obtain ⟨u, hu, unit, even⟩ := exists_even_unit hΩ good
  obtain ⟨s, int, one, c, hc⟩ := exists_form_of_unit hΩ (x := 0)
    (mem_lattice_of_eq (pow_mem_lattice hu 8) rfl (smul_zero _)) (by simpa using pow_mem unit 8)
  have neg : (fun x => thetaForm Ω s (-x)) ∈ ofDegree Ω 1 := by
    simpa [ofDegree, Matrix.map_neg, Matrix.neg_mulVec] using
      pullback_mem (Ω' := Ω) (φ := -1) (thetaForm_mem hΩ s) ⟨-1, by simp [Matrix.map_neg]⟩
  refine ⟨s, int, by simpa using one, congrFun (sub_eq_zero.1
    (eq_zero_of_torsion hΩ (sub_mem neg (thetaForm_mem hΩ s)) fun x => ?_))⟩
  rw [Pi.sub_apply, ← map_neg, ← restrict_quarter (f := thetaForm Ω s), ← restrict_quarter (f := thetaForm Ω s), hc]
  simp [even _]

variable (hw : Generates ι Ω w)
include hw

omit hΩ good in
theorem generator_mem (i) : w i ∈ ofDegree Ω 1 ∧ SupLE ι 1 (w i) := (hw _).1 (Submodule.subset_span ⟨i, rfl⟩)

theorem embeds : GeneratesIntegralThetaFunctions ι Ω fun i => restrict (w i) := by
  refine ⟨hΩ, good, le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    (generator_mem hw i).elim restrict_mem_lattice)) fun F hF => ?_⟩
  obtain ⟨s, rfl⟩ := exists_restrict_eq hΩ hF.1
  rw [Set.range_comp']
  exact Submodule.apply_mem_span_image_of_mem_span (restrict.toLinearMap.restrictScalars (integers ι))
    ((hw _).2 ⟨thetaForm_mem hΩ s, restrict_mem_integralFunctions.1 hF.2⟩)

theorem generation (k) (f) (hf : f ∈ ofDegree Ω k) (int : SupLE ι 1 f) :
    ∃ (n : ℕ) (P Q : MvPolynomial κ (integers ι)), P.IsHomogeneous (n + k) ∧ Q.IsHomogeneous n ∧
      aeval w Q 0 = 1 ∧ aeval w Q * f = aeval w P := by
  obtain ⟨n, Q, P, hQ, unit, hP⟩ := (embeds hΩ good hw).exists_forms (fun _ : Unit => restrict_mem_lattice hf int) 0
  have mem (i) := (generator_mem hw i).1
  rw [mem_unitsAt, ← restrict_aeval, restrict_origin] at unit
  have eq := eq_of_restrict_eq hΩ (mul_mem_ofDegree (aeval_mem_ofDegree mem hQ) hf) (aeval_mem_ofDegree mem (hP ()).1)
    (by rw [map_mul, restrict_aeval, restrict_aeval, (hP ()).2])
  let c : integers ι := ⟨(aeval w Q 0)⁻¹, show ‖ι _‖ ≤ 1 by simp [unit]⟩
  refine ⟨n, _, _, (hP ()).1.C_mul c, hQ.C_mul c, ?_, by rw [map_mul, map_mul, mul_assoc, eq]⟩
  rw [map_mul, aeval_C]
  exact inv_mul_cancel₀ fun zero => by simp [zero] at unit

theorem difference (x y) (c : ℂ) (H : ∀ i, ‖ι (w i (toComplex x) - c * w i (toComplex y))‖ < 1) :
    ReducesToZero ι Ω (x - y) := fun s int zero => by
  have h := embeds hΩ good hw
  simp only [← restrict_quarter (f := w _)] at H
  rw [← restrict_quarter (f := thetaForm Ω s), smul_sub, sub_eq_add_neg]
  generalize (4⁻¹ : ℚ) • x = x, (4⁻¹ : ℚ) • y = y at H ⊢
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.reduce_ne_zero y)
  lift c to integers ι using show ‖ι c‖ ≤ 1 by
    have : ‖ι _‖ ≤ 1 := sub_mem (h.value x i).2 (H i).le
    rwa [GeneratesIntegralThetaFunctions.value, sub_sub_cancel, map_mul, norm_mul,
      show ‖ι (restrict (w i) (toReal y))‖ = 1 from (Charts.residue_ne_zero ι).1 hi, mul_one] at this
  have same : h.reduce x = residue _ c • h.reduce y := funext fun i =>
    sub_eq_zero.1 ((Charts.residue_eq_zero ι (x := h.value x i - c * h.value y i)).2 (H i))
  obtain ⟨u, hu, uu⟩ := exists_unit_sixteen x hΩ good ((16 : ℚ) • y)
  obtain ⟨n, Q, P, -, uQ, hP⟩ := h.exists_forms (k := 2) (fun _ : Unit => mem_lattice_of_eq
    (mul_mem_lattice hu (weyl_mem_lattice (restrict_mem_lattice (thetaForm_mem hΩ s) int) (-y))) rfl (by simp)) x
  have at_y : eval (h.value y) (P ()) = 0 := Subtype.ext <| by
    rw [h.coe_eval, (hP ()).2, Pi.mul_apply, Pi.mul_apply, weyl_apply, ← map_add, add_neg_cancel, restrict_origin]
    simp [zero]
  have := Homogeneous.eval_smul ((hP ()).1.map (residue _)) (residue _ c) (h.reduce y)
  rwa [← same, h.eval_reduce, h.eval_reduce, at_y, map_zero, mul_zero, Charts.residue_eq_zero, h.coe_eval, (hP ()).2,
    ← mul_assoc, Pi.mul_apply, ι.map_mul, norm_mul, mem_unitsAt.1 (mul_mem uQ uu), one_mul, norm_weyl] at this

theorem jacobian (imm : LefschetzImmersionAtOrigin₂) [Fintype κ] (c : κ → ℂ) (hc : ∀ i, ‖ι (c i)‖ ≤ 1)
    (value : (∑ i, c i • w i) 0 = 0) (deriv : fderiv ℂ (∑ i, c i • w i) 0 = 0) :
    ∃ (n : ℕ) (P : MvPolynomial κ (integers ι)), P.IsHomogeneous n ∧ aeval w P = 0 ∧
      ∀ i, aeval w (pderiv i P) 0 = c i := by
  classical
  have h := embeds hΩ good hw
  have mem (i) := (generator_mem hw i).1
  have diff (i) := ((mem i).1 0).differentiableAt
  have sum (c : κ → ℂ) := (HasFDerivAt.sum (u := .univ) fun i _ => (diff i).hasFDerivAt.const_smul (c i)).fderiv
  have origin (P) : (eval (h.value 0) P : ℂ) = aeval w P 0 := by rw [h.coe_eval, ← restrict_aeval, restrict_origin]
  have lift {n} {P : MvPolynomial κ (integers ι)} (hP : P.IsHomogeneous n)
      (zero : aeval (fun i => restrict (w i)) P = 0) : aeval w P = 0 :=
    eq_of_restrict_eq hΩ (aeval_mem_ofDegree mem hP) (zero_mem _) (by rw [restrict_aeval, zero, map_zero])
  let A : Matrix (Option (Fin g)) κ ℂ :=
    .of fun j i => j.elim (w i 0) fun a => fderiv ℂ (w i) 0 (Pi.single (Fin.natAdd g a) 1)
  have ker (c : κ → ℂ) (h₀ : ∑ i, c i * w i 0 = 0) (h₁ : ∑ i, c i • fderiv ℂ (w i) 0 = 0) :
      c ∈ LinearMap.ker A.mulVecLin := funext fun j => (dotProduct_comm ..).trans <| by
    obtain _ | a := j
    exacts [h₀, by simpa [A, dotProduct] using congr($h₁ (Pi.single (Fin.natAdd g a) 1))]
  have li : LinearIndependent ℂ A.row := Fintype.linearIndependent_iff.2 fun b hb => by
    let v : Fin (g + g) → ℂ := ∑ a, b (some a) • Pi.single (Fin.natAdd g a) 1
    have each (i) : fderiv ℂ (w i) 0 v = -b none * w i 0 := by
      simpa [v, A, eq_neg_iff_add_eq_zero, add_comm] using congrFun hb i
    have all (s) : fderiv ℂ (thetaForm Ω s) 0 v = -b none * thetaForm Ω s 0 := by
      obtain ⟨n, a, t, e, he, H⟩ := exists_lagrange_interpolation_at_torsion hΩ good 1 3 (by decide)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := w) (x := thetaForm Ω s)).1
        (H _ (thetaForm_mem hΩ s) ▸ sum_mem fun i _ =>
          Submodule.smul_mem _ _ (Submodule.span_subset_span _ ℂ _ ((hw _).2 (he i))))
      simp [← hc, sum, each, Finset.mul_sum, mul_left_comm]
    have some (a) : b (some a) = 0 := by
      simpa [v, Matrix.mulVec_sum, Matrix.mulVec_smul, periods, Pi.single_apply, -Fin.natAdd_eq_addNat] using
        congrFun (imm g Ω v _ hΩ all) a
    obtain ⟨s, -, one, -⟩ := exists_even hΩ good
    exact Option.forall.2 ⟨by simpa [v, some, one] using all s, some⟩
  have dim : A.rank + _ = _ := A.mulVecLin.finrank_range_add_finrank_ker
  obtain ⟨n, P, hP, zero, H⟩ := h.mem_equationGradients_jacobian_criterion (c := fun i => ⟨c i, hc i⟩) (LinearMap.ker A.mulVecLin)
    (by simpa [li.rank_matrix, add_comm] using dim.le) (fun b ⟨n, P, hP, zero, H⟩ => by
      simp only [← H, origin]
      refine ker _ ?_ ((hasFDerivAt_aeval diff P).fderiv.symm.trans (by simp [lift hP zero]))
      simpa [lift hP zero, mul_comm] using congrArg (aeval w · 0) hP.sum_X_mul_pderiv)
    (ker c (by simpa using value) (sum c ▸ deriv))
  exact ⟨n, P, hP, lift hP zero, fun i => by rw [← origin, H]⟩

end Sections

theorem coordinatesExist_of (ι : ℂ ≃+* ℂ_[2]) (imm : LefschetzImmersionAtOrigin₂) : CoordinatesExist ι := fun _ _ hΩ good =>
  { interpolation := exists_lagrange_interpolation_at_torsion hΩ good
    generators := generators hΩ good
    unit x :=
      let ⟨_, hu, unit⟩ := exists_unit_sixteen ((4⁻¹ : ℚ) • x) hΩ good 0
      (exists_form_of_unit hΩ hu unit).imp fun _ h => ⟨h.1, h.2.1⟩
    even := exists_even hΩ good
    generation _ _ := generation hΩ good
    jacobian _ _ _ hw := jacobian hΩ good hw imm
    difference _ _ := difference hΩ good }

end MainClauses.AnabelianReciprocity.ProP.Two.Model
