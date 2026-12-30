import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedSections.BigCellSection
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.LaurentPolynomials
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.LocalIdentification
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerFunctionalUniqueness₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter GeneralLinearForms.Proofs₂.RationalSeriesExtension

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem lp_congr {f g : (Fin n → ℂ) → ℂ} (hf : LPf f) (h : ∀ β ∈ Tor n, g β = f β) : LPf g := by
  obtain ⟨p, N, hp⟩ := hf
  exact ⟨p, N, fun β hβ => by rw [h β hβ, hp β hβ]⟩

theorem lp_prod {ι : Type} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℂ) (h : ∀ i ∈ s, LPf (f i)) : LPf fun β => ∏ i ∈ s, f i β := by
  induction s using Finset.induction_on with
  | empty => simpa using lp_const (n := n) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact lp_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem lp_zpow (i : Fin n) (m : ℤ) : LPf fun β : Fin n → ℂ => β i ^ m := by
  obtain ⟨N, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact ⟨MvPolynomial.X i ^ N, 0, fun β _ => by simp⟩
  · refine ⟨(∏ j ∈ Finset.univ.erase i, MvPolynomial.X j) ^ N, N, fun β hβ => ?_⟩
    have h0 : β i ≠ 0 := hβ i
    show β i ^ (-(N : ℤ)) * _ = _
    rw [← Finset.mul_prod_erase Finset.univ β (Finset.mem_univ i), mul_pow, _root_.zpow_neg, zpow_natCast, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
    simp [map_prod]

theorem unramifiedCharacter_apply (hq : NumberFieldPlaces.St_q1) (v : Pl k) (β : Fin n → ℂ) (i : Fin n) (t : (v.adicCompletion k)ˣ) (j : ℤ) (h : ‖t.val‖ = q v ^ (-j)) :
    IwahoriForms.chU v (List.ofFn β) i.val t = β i ^ j := by
  have h2 : (2 : ℝ) ≤ q v := (hq k).1 v
  have hl : Real.log (q v) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have e : (-Real.log ‖t.val‖ / Real.log (q v) : ℝ) = j := by
    rw [h, Real.log_zpow]; push_cast; field_simp
  have e2 : (List.ofFn β).getD i.val 1 = β i := by
    rw [List.getD_eq_getElem _ _ (by simp)]; simp
  unfold IwahoriForms.chU
  rw [e, e2]; push_cast; exact Complex.cpow_intCast _ _

theorem notMem0 {β : Fin n → ℂ} (hβ : β ∈ Tor n) : (0 : ℂ) ∉ List.ofFn β := by
  intro h
  obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 h
  exact hβ i hi

theorem val (hbas : AdelicAnalysis.St_bas) (hq : NumberFieldPlaces.St_q1) (hnrE : UnipotentSubgroupsCompact) (he0 : St_e0) (v : Pl k) (t₁ : v.adicCompletion k) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ)
    (ht0 : t₁ ≠ 0) (ht : ‖t₁‖ < 1) (h1 : IsTrivialOnOneUnits v t₁ (fun i t => ξ i t)) (h : GL (Fin n) (v.adicCompletion k)) :
    LPf fun β : Fin n → ℂ => E0 v t₁ (chX v ξ (List.ofFn β)) h := by
  obtain ⟨U, hU, -⟩ := (hnrE k v n).2 t₁ ht.le
  have key : ∀ β ∈ Tor n, OpenCellSection v (chX v ξ (List.ofFn β)) U (E0 v t₁ (chX v ξ (List.ofFn β))) := fun β hβ => by
    obtain ⟨⟨U', hU', hCT⟩, -⟩ := e0Spec (n := n) hnrE he0 v t₁ ht0 ht _ (torusChar_multiplicative v ξ _ (notMem0 hβ)) (torusChar_trivial_on_congruence hbas v ξ _ t₁ ht h1)
    have : U' = U := Subgroup.ext fun y => (hU' y).trans (hU y).symm
    exact this ▸ hCT
  by_cases hc : InC v (U : Set (GL (Fin n) (v.adicCompletion k))) h
  · obtain ⟨y, t, y', hy', hy, rfl⟩ := hc
    choose j hj using fun i : Fin n => GeneralLinearForms.Proofs₂.LocalGaussSumMatrix.exists_norm_eq_residueCard_zpow (hbas k) v (t i).val (t i).ne_zero
    refine lp_congr (lp_prod Finset.univ (fun i β => (ξ i.val (t i) * β i ^ (j i)) * ((‖((t i : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ))
      fun i _ => lp_mul (lp_mul (lp_const _) (lp_zpow i _)) (lp_const _)) fun β hβ => ?_
    have hk := key β hβ
    rw [mul_assoc, hk.ind y t _ hy, hk.one y' hy', mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [chX, unramifiedCharacter_apply hq v β i (t i) (j i) (hj i)]
  · refine lp_congr (lp_const 0) fun β hβ => ?_
    by_contra h0
    exact hc ((key β hβ).sup h h0)

end GeneralLinearForms.Proofs₂.WhittakerFunctionalUniqueness₂
