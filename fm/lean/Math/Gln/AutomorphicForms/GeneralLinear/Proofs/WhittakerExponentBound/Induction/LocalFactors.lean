import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.InducedParameters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionLocalFactors
open GeneralLinearForms.DirichletAnalysis GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.GammaMultiplicativity

lemma roots_prod (f : ℕ) (hf : 0 < f) (z X : ℂ) :
    ((Polynomial.nthRoots f z).map fun y => 1 - y * X).prod = 1 - z * X ^ f := by
  have hm : (Polynomial.X ^ f - Polynomial.C z : ℂ[X]).Monic := Polynomial.monic_X_pow_sub_C z hf.ne'
  have hd : (Polynomial.X ^ f - Polynomial.C z : ℂ[X]).natDegree = f := Polynomial.natDegree_X_pow_sub_C
  have hs : (Polynomial.X ^ f - Polynomial.C z : ℂ[X]).Splits := IsAlgClosed.splits _
  have hc : Multiset.card (Polynomial.nthRoots f z) = f := by
    unfold Polynomial.nthRoots
    rw [← hs.natDegree_eq_card_roots, hd]
  have hp : (Polynomial.X ^ f - Polynomial.C z : ℂ[X]) = ((Polynomial.nthRoots f z).map fun a => Polynomial.X - Polynomial.C a).prod := by
    unfold Polynomial.nthRoots
    exact hs.eq_prod_roots_of_monic hm
  by_cases hX : X = 0
  · subst hX
    simp [hf.ne']
  · have h1 := congrArg (Polynomial.eval X⁻¹) hp
    rw [Polynomial.eval_multiset_prod, Multiset.map_map] at h1
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Function.comp_def] at h1
    have h2 : ((Polynomial.nthRoots f z).map fun y => 1 - y * X).prod
        = X ^ f * ((Polynomial.nthRoots f z).map fun y => X⁻¹ - y).prod := by
      have gen : ∀ m : Multiset ℂ, (m.map fun y => 1 - y * X).prod = X ^ Multiset.card m * (m.map fun y => X⁻¹ - y).prod := by
        intro m
        induction m using Multiset.induction_on with
        | empty => simp
        | cons y m ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
          have : 1 - y * X = X * (X⁻¹ - y) := by rw [mul_sub, mul_inv_cancel₀ hX]; ring
          rw [this]; ring
      rw [gen, hc]
    rw [h2, ← h1, mul_sub, ← mul_pow, mul_inv_cancel₀ hX, one_pow]
    ring

lemma eul_add (a b : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (a + b) X = eulerFactorPolynomial a X * eulerFactorPolynomial b X := by
  unfold eulerFactorPolynomial; rw [Multiset.map_add, Multiset.prod_add]

lemma eul_sum {ι : Type} (T : Finset ι) (F : ι → Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (∑ i ∈ T, F i) X = ∏ i ∈ T, eulerFactorPolynomial (F i) X := by
  induction T using Finset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eul_add, ih]

lemma eul_bind (f : ℕ) (hf : 0 < f) (a : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (a.bind (Polynomial.nthRoots f)) X = eulerFactorPolynomial a (X ^ f) := by
  induction a using Multiset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | cons z a ih =>
    rw [Multiset.cons_bind, eul_add, ih]
    unfold eulerFactorPolynomial
    rw [roots_prod f hf, Multiset.map_cons, Multiset.prod_cons]

lemma q_pow_cpow_neg {k : Type} [Field k] [NumberField k] (v : Pl k) (n : ℕ) (s : ℂ) : ((((q v ^ n : ℝ)) : ℂ)) ^ (-s) = qs v s ^ n := by
  unfold qs q
  push_cast
  rw [← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → WhittakerExponentBound.St_cL := by
  intro _ hup k K _ _ _ _ _ S S' b e s L hov hL
  unfold LR at hL ⊢
  let g : {w : Pl K // w ∉ S'} → {v : Pl k // v ∉ S} :=
    fun w => ⟨w.1.under (𝓞 k), fun h => w.2 ((hov w.1).mpr h)⟩
  have h1 := (Equiv.hasProd_iff (Equiv.sigmaFiberEquiv g)).mpr hL
  refine h1.sigma fun v => ?_
  show HasProd (fun c : {x // g x = v} => (eulerFactorPolynomial (b c.1.1) (characterBaseChange K e c.1.1 * qs c.1.1 s))⁻¹) _
  obtain ⟨T, hT⟩ := (hup k K).1 {v.1}
  have hT' : ∀ w : Pl K, w ∈ T ↔ w.under (𝓞 k) = v.1 := fun w => by rw [hT w, Finset.mem_singleton]
  have hnS : ∀ w : Pl K, w.under (𝓞 k) = v.1 → w ∉ S' := fun w hw h => v.2 (hw ▸ (hov w).mp h)
  let E : {x // g x = v} ≃ {w // w ∈ T} :=
    { toFun := fun c => ⟨c.1.1, (hT' _).mpr (congrArg Subtype.val c.2)⟩
      invFun := fun w => ⟨⟨w.1, hnS _ ((hT' _).mp w.2)⟩, Subtype.ext ((hT' _).mp w.2)⟩
      left_inv := fun c => rfl
      right_inv := fun w => rfl }
  have h2 : HasProd (fun w : {w // w ∈ T} => (eulerFactorPolynomial (b w.1) (characterBaseChange K e w.1 * qs w.1 s))⁻¹)
      (∏ w ∈ T, (eulerFactorPolynomial (b w) (characterBaseChange K e w * qs w s))⁻¹) := by
    rw [← Finset.prod_coe_sort T]
    exact hasProd_fintype _
  have h3 := (Equiv.hasProd_iff E).mpr h2
  suffices hv : (eulerFactorPolynomial (ind K b v.1) (e v.1 * qs v.1 s))⁻¹ = ∏ w ∈ T, (eulerFactorPolynomial (b w) (characterBaseChange K e w * qs w s))⁻¹ by
    rw [hv]; exact h3
  have hset : {w : Pl K | w.under (𝓞 k) = v.1} = (T : Set (Pl K)) := by
    ext w; simp [hT']
  unfold ind
  rw [hset, finsum_mem_coe_finset, eul_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hw' := (hT' w).mp hw
  obtain ⟨hf, hq⟩ := (hup k K).2.2 w
  rw [eul_bind _ hf]
  congr 2
  unfold characterBaseChange
  have : qs w s = qs (w.under (𝓞 k)) s ^ w.asIdeal.inertiaDeg (𝓞 k) := by
    rw [← q_pow_cpow_neg]; unfold qs; rw [hq]
  rw [this, hw', mul_pow]

end GeneralLinearForms.Proofs₂.InductionLocalFactors
