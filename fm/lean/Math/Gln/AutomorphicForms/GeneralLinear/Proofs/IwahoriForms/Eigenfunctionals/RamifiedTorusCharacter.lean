import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TrivialCharacters
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.RamifiedTorusCharacter
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground

section xi
variable {k : Type} [Field k] [NumberField k] (v : Pl k)
def xi (hq : 1 < q v) (z : ℂ) (hz : z ≠ 0) (c : ℝ) : (v.adicCompletion k)ˣ →* ℂ where
  toFun t := z ^ ((-Real.log ‖t.val‖ / Real.log (q v) : ℝ) : ℂ) * ((‖t.val‖ ^ c : ℝ) : ℂ)
  map_one' := by simp
  map_mul' t t' := by
    have h1 : ‖t.val‖ ≠ 0 := norm_ne_zero_iff.2 t.ne_zero
    have h2 : ‖t'.val‖ ≠ 0 := norm_ne_zero_iff.2 t'.ne_zero
    rw [Units.val_mul, norm_mul, Real.log_mul h1 h2, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    have : ((-(Real.log ‖t.val‖ + Real.log ‖t'.val‖) / Real.log (q v) : ℝ) : ℂ) = ((-Real.log ‖t.val‖ / Real.log (q v) : ℝ) : ℂ) + ((-Real.log ‖t'.val‖ / Real.log (q v) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add]; congr 1; ring
    rw [this, Complex.cpow_add _ _ hz]; push_cast; ring
theorem xi_unit (hq : 1 < q v) (z : ℂ) (hz : z ≠ 0) (c : ℝ) (t : (v.adicCompletion k)ˣ) (ht : ‖t.val‖ = 1) : xi v hq z hz c t = 1 := by
  show z ^ ((-Real.log ‖t.val‖ / Real.log (q v) : ℝ) : ℂ) * ((‖t.val‖ ^ c : ℝ) : ℂ) = 1
  rw [ht]; simp
theorem xi_pi (hq : 1 < q v) (z : ℂ) (hz : z ≠ 0) (c : ℝ) (t : (v.adicCompletion k)ˣ) (ht : ‖t.val‖ = q v ^ (-1 : ℤ)) : xi v hq z hz c t = z * ((q v ^ (-c) : ℝ) : ℂ) := by
  have h0 : 0 < q v := by linarith
  show z ^ ((-Real.log ‖t.val‖ / Real.log (q v) : ℝ) : ℂ) * ((‖t.val‖ ^ c : ℝ) : ℂ) = _
  rw [ht, Real.log_zpow]
  have hl : Real.log (q v) ≠ 0 := (Real.log_pos hq).ne'
  have e1 : -(((-1 : ℤ) : ℝ) * Real.log (q v)) / Real.log (q v) = 1 := by push_cast; field_simp
  have e2 : (q v ^ (-1 : ℤ)) ^ c = q v ^ (-c) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
  rw [e1, e2]; simp
end xi
section more
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
theorem partialDiagonal_zero_eq_one (t : Rˣ) : (blockScalarDiagonal 0 t : GL (Fin n) R) = 1 := by
  refine Units.ext ?_
  show (diagonal fun c : Fin n => if c.val < 0 then (t : R) else 1) = 1
  rw [← diagonal_one]; congr 1
end more

section dgs
open GeneralLinearForms.SymmetricFunctions Matrix
variable {R : Type} [CommRing R] {n : ℕ}
theorem diagonalUnits_map_mul (t t' : Fin n → Rˣ) : dg (t * t') = dg t * dg t' := by
  refine Units.ext ?_
  show (diagonal fun i => (((t * t') i : Rˣ) : R)) = (diagonal fun i => ((t i : Rˣ) : R)) * diagonal fun i => ((t' i : Rˣ) : R)
  rw [diagonal_mul_diagonal]; rfl
theorem diagonalUnits_map_one : (dg (1 : Fin n → Rˣ) : GL (Fin n) R) = 1 := by
  refine Units.ext ?_
  show (diagonal fun i => (((1 : Fin n → Rˣ) i : Rˣ) : R)) = 1
  simp
theorem diagonal_mulSingle_mul_partialDiagonal_eq_succ (i : Fin n) (ϖ : Rˣ) : dg (Pi.mulSingle i ϖ) * blockScalarDiagonal i.val ϖ = (blockScalarDiagonal (i.val + 1) ϖ : GL (Fin n) R) := by
  refine Units.ext ?_
  show (diagonal fun a => (((Pi.mulSingle i ϖ : Fin n → Rˣ) a : Rˣ) : R)) * (diagonal fun a : Fin n => if a.val < i.val then (ϖ : R) else 1) = diagonal fun a : Fin n => if a.val < i.val + 1 then (ϖ : R) else 1
  rw [diagonal_mul_diagonal]; congr 1; funext a
  by_cases h : a = i
  · subst h; simp
  · rw [Pi.mulSingle_eq_of_ne h]
    have h' : a.val ≠ i.val := fun e => h (Fin.ext e)
    by_cases h2 : a.val < i.val
    · rw [if_pos h2, if_pos (by omega)]; simp
    · rw [if_neg h2, if_neg (by omega)]; simp
end dgs

theorem sq_id (Q : ℝ) (hQ : 0 < Q) (m : ℕ) : √Q ^ m / Q ^ m = Q ^ (-(m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Q ^ (1 / 2 : ℝ)), ← Real.rpow_mul hQ.le, ← Real.rpow_natCast Q, ← Real.rpow_sub hQ]
  congr 1; ring

open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.LocalZetaFunction Matrix in
theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → PrincipalSeriesOfTorusActions := by
  intro hq _ _ hbas _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k _ _ v ϖ t₀ n L F hLab hlen hne hN hT hD
  have hϖ : Unif v ϖ := hLab.1
  have hq1 : 1 < q v := by have := (hq k).1 v; linarith
  have hq0 : 0 < q v := by linarith
  set α : List ℂ := L.map Prod.snd with hα
  have hlenα : α.length = n := by rw [hα, List.length_map, hlen]
  have h0 : (0 : ℂ) ∉ α := fun h => by
    obtain ⟨x, hx, hx0⟩ := List.mem_map.1 h
    exact hne x hx hx0
  have hz : ∀ i : ℕ, α.getD i 1 ≠ 0 := fun i => by
    by_cases hi : i < α.length
    · rw [List.getD_eq_getElem _ _ hi]; exact fun h => h0 (h ▸ List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact one_ne_zero
  let XH : (Fin n → (v.adicCompletion k)ˣ) →* ℂ :=
    { toFun := fun t => ∏ i : Fin n, (cx v (L.getD i.val (1, 1)).1.1 (t i) * xi v hq1 (α.getD i 1) (hz i) (((n : ℝ) - 1) / 2 - i.val) (t i))
      map_one' := by simp
      map_mul' := fun t t' => by
        simp only [Pi.mul_apply, map_mul, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by ring }
  let S : Subgroup (Fin n → (v.adicCompletion k)ˣ) :=
    { carrier := {t | ∀ g, F (dg t * g) = XH t * F g}
      one_mem' := fun g => by rw [diagonalUnits_map_one, one_mul, map_one, one_mul]
      mul_mem' := fun {t t'} h h' g => by rw [diagonalUnits_map_mul, mul_assoc, h, h', map_mul, mul_assoc]
      inv_mem' := fun {t} h g => by
        have h1 := h (dg t⁻¹ * g)
        rw [← mul_assoc, ← diagonalUnits_map_mul, mul_inv_cancel, diagonalUnits_map_one, one_mul] at h1
        have h2 : XH t⁻¹ * XH t = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        rw [h1, ← mul_assoc, h2, one_mul] }
  have hunit : ∀ t : Fin n → (v.adicCompletion k)ˣ, (∀ i, ‖(t i : v.adicCompletion k)‖ = 1) → t ∈ S := fun t ht g => by
    have : XH t = ∏ a : Fin n, (((L.getD a.val (1, 1)).1.1 (t a) : ℂˣ) : ℂ) := by
      show ∏ i : Fin n, (cx v (L.getD i.val (1, 1)).1.1 (t i) * xi v hq1 (α.getD i 1) (hz i) (((n : ℝ) - 1) / 2 - i.val) (t i)) = _
      exact Finset.prod_congr rfl fun i _ => by rw [xi_unit v hq1 _ _ _ _ (ht i), mul_one]; rfl
    rw [hT t g ht, this]
  have nϖ : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := (((hbas k).nrm v ϖ.val).2.1 1).1 hϖ
  have HC : ∀ i ≤ n, ∀ g, F (blockScalarDiagonal i ϖ * g) = ((α.take i).prod * ((q v ^ (-((i : ℝ) * ((n : ℝ) - i)) / 2) : ℝ) : ℂ)) * F g := by
    intro i hi g
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [partialDiagonal_zero_eq_one, one_mul]; simp
    · have h1 := hD i hpos hi g
      have hqc : ((q v : ℂ)) ^ (i * (n - i)) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hq0.ne')
      have e := sq_id (q v) hq0 (i * (n - i))
      have ec : ((i * (n - i) : ℕ) : ℝ) = (i : ℝ) * ((n : ℝ) - i) := by rw [Nat.cast_mul, Nat.cast_sub hi]
      rw [ec] at e
      rw [← e]
      push_cast
      field_simp
      rw [mul_comm] at h1
      push_cast at h1
      linear_combination h1
  have hsingle : ∀ i : Fin n, Pi.mulSingle i ϖ ∈ S := fun i g => by
    have hX : XH (Pi.mulSingle i ϖ) = α.getD i 1 * ((q v ^ (-(((n : ℝ) - 1) / 2 - i.val)) : ℝ) : ℂ) := by
      show ∏ j : Fin n, (cx v (L.getD j.val (1, 1)).1.1 ((Pi.mulSingle i ϖ : Fin n → (v.adicCompletion k)ˣ) j) * xi v hq1 (α.getD j 1) (hz j) (((n : ℝ) - 1) / 2 - j.val) ((Pi.mulSingle i ϖ : Fin n → (v.adicCompletion k)ˣ) j)) = _
      rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj, map_one, map_one, one_mul]) (fun h => absurd (Finset.mem_univ _) h), Pi.mulSingle_eq_same, xi_pi v hq1 _ _ _ _ nϖ]
      have : cx v (L.getD i.val (1, 1)).1.1 ϖ = 1 := by
        show (((L.getD i.val (1, 1)).1.1 ϖ : ℂˣ) : ℂ) = 1
        rw [(L.getD i.val (1, 1)).1.2.1]; rfl
      rw [this, one_mul]
    have e1 : dg (Pi.mulSingle i ϖ) * g = blockScalarDiagonal (i.val + 1) ϖ * ((blockScalarDiagonal i.val ϖ)⁻¹ * g) := by rw [← diagonal_mulSingle_mul_partialDiagonal_eq_succ]; group
    have e2 : g = blockScalarDiagonal i.val ϖ * ((blockScalarDiagonal i.val ϖ)⁻¹ * g) := by group
    have a1 := HC (i.val + 1) i.isLt ((blockScalarDiagonal i.val ϖ)⁻¹ * g)
    have a2 := HC i.val i.isLt.le ((blockScalarDiagonal i.val ϖ)⁻¹ * g)
    rw [← e2] at a2
    rw [e1, a1, a2, hX, List.prod_take_succ _ _ (by rw [hlenα]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [hlenα]; exact i.isLt)]
    have er : q v ^ (-(((i.val + 1 : ℕ) : ℝ) * ((n : ℝ) - ((i.val + 1 : ℕ) : ℝ))) / 2) = q v ^ (-(((n : ℝ) - 1) / 2 - i.val)) * q v ^ (-((i.val : ℝ) * ((n : ℝ) - i.val)) / 2) := by
      rw [← Real.rpow_add hq0]; congr 1; push_cast; ring
    rw [er]; push_cast; ring
  have hall : ∀ t : Fin n → (v.adicCompletion k)ˣ, t ∈ S := fun t => by
    have hv : ∀ i, Valued.v (t i).val = WithZero.exp (-(-WithZero.log (Valued.v (t i).val))) := fun i => by
      rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 (t i).ne_zero)]
    have e : t = (fun i => t i * ϖ ^ (WithZero.log (Valued.v (t i).val))) * ∏ i, Pi.mulSingle i (ϖ ^ (-WithZero.log (Valued.v (t i).val))) := by
      rw [Finset.univ_prod_mulSingle]; funext i; simp
    rw [e]
    refine S.mul_mem (hunit _ fun i => ?_) (S.prod_mem fun i _ => ?_)
    · have : Valued.v (t i * ϖ ^ (WithZero.log (Valued.v (t i).val))).val = WithZero.exp (-(0 : ℤ)) := by
        rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul]
        conv_lhs => rw [hv i]
        rw [← WithZero.exp_add]; simp
      simpa using (((hbas k).nrm v _).2.1 0).1 this
    · have : (Pi.mulSingle i (ϖ ^ (-WithZero.log (Valued.v (t i).val))) : Fin n → (v.adicCompletion k)ˣ) = (Pi.mulSingle i ϖ) ^ (-WithZero.log (Valued.v (t i).val)) :=
        (MonoidHom.mulSingle (fun _ : Fin n => (v.adicCompletion k)ˣ) i).map_zpow ϖ _
      rw [this]; exact S.zpow_mem (hsingle i) _
  intro y t g hy
  rw [mul_assoc, hN y _ hy, hall t g]
  congr 1
  show ∏ i : Fin n, (cx v (L.getD i.val (1, 1)).1.1 (t i) * xi v hq1 (α.getD i 1) (hz i) (((n : ℝ) - 1) / 2 - i.val) (t i)) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  show cx v (L.getD i.val (1, 1)).1.1 (t i) * (α.getD i 1 ^ ((-Real.log ‖(t i).val‖ / Real.log (q v) : ℝ) : ℂ) * ((‖(t i).val‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)) =
    cx v (L.getD i.val (1, 1)).1.1 (t i) * α.getD i 1 ^ ((-Real.log ‖(t i).val‖ / Real.log (q v) : ℝ) : ℂ) * ((‖(t i).val‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)
  rw [mul_assoc]

end GeneralLinearForms.Proofs₂.RamifiedTorusCharacter
