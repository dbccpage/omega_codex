import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.GodementJacquetShells
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.GelfandGraevDual

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.GodementJacquet (Mx ex0 muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalBijection (Irr)
open GeneralLinearForms.Pairs (Place Left IsWhittaker translates model)
open GeneralLinearForms.Pairs
open GeneralLinearForms.SymmetricFunctions (twoRhoPairing dg)
open GeneralLinearForms.Main.Top

namespace ShellInnerProducts
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} (L : Place v)

theorem cell_flip (A : GLv v m → ℂ) (l : Fin m → ℤ) : cell L.μ L.ϖ (fun h => A (weylUnit _ m.zero_le * transposeInverse₃ h)) l = cell L.μ L.ϖ A fun i => -l i.rev := by
  obtain ⟨_, _, P, _, _, _, _, H⟩ := exists_mean L m
  have : CompactSpace (KO v m) := isCompact_iff_compactSpace.1 isCompact_integralGL₇
  have : IsFiniteMeasureOnCompacts P := ⟨fun _ _ => measure_lt_top _ _⟩
  have : LocallyCompactSpace (KO v m) := isCompact_univ.locallyCompactSpace_of_mem_nhds_of_group (x := 1) univ_mem
  have : P.IsHaarMeasure := ⟨⟩
  have c : Continuous fun κ : KO v m => (⟨transposeInverse₃ κ.1, transposeInv_mem_KO κ.2⟩ : KO v m) := (LocalBijection.continuous_transposeInv.comp continuous_subtype_val).subtype_mk _
  let T : KO v m ≃ₜ* KO v m := ⟨⟨⟨_, _, fun _ => rfl, fun _ => rfl⟩, fun a b => Subtype.ext (transposeInv_mul a.1 b.1)⟩, c, c⟩
  have := T.isHaarMeasure_map P
  rw [H, H, ← integral_mul_left_eq_self (μ := P) (fun κ => A (_ * κ.1)) ⟨_, weylUnit_mem_KO m.zero_le⟩]
  congr 1
  · rw [twoRhoPairing, twoRhoPairing, ← Equiv.sum_comp Fin.revPerm]
    congr 2 with i
    simp [Fin.val_rev, Nat.cast_sub (show i.val + 1 ≤ m from i.2)]; ring
  · rw [Measure.isHaarMeasure_eq_of_isProbabilityMeasure P (P.map T)]
    refine (T.toHomeomorph.measurableEmbedding.integral_map _).trans ?_
    rw [← Measure.isHaarMeasure_eq_of_isProbabilityMeasure P (P.map T)]
    simp only [transposeInv_mul, transposeInv_diag, ← mul_assoc, weylUnit_mul_diag, Subgroup.coe_mul, _root_.zpow_neg]
    rfl
theorem hasSum_flip {A : GLv v m → ℂ} {o} (ho : o ∈ KO v m) {z} : HasSum (cell L.μ L.ϖ fun h => A (weylUnit _ m.zero_le * transposeInverse₃ h * o)) z ↔ HasSum (cell L.μ L.ϖ A) z := by
  rw [funext (cell_flip L fun h => A (h * o)), funext (cell_right L A ho)]
  exact (Function.Involutive.toPerm (fun (l : Fin m → ℤ) i => -l i.rev) fun l => by simp).hasSum_iff (f := cell L.μ L.ϖ A)
theorem hasSum_shells {A B : GLv v m → ℂ} {X z : ℂ} (h : HasSum (cell L.μ L.ϖ fun g => X ^ degree g * (A g * B g)) z) :
    HasSum (fun k => total L ({g | degree g = k}.indicator A * B) * X ^ k) z := by
  convert h.tsum_fiberwise fun l => ∑ i, l i using 2 with k
  rw [mul_comm, ← total_smul, tsum_subtype]
  refine tsum_congr fun l => ?_
  by_cases e : ∑ i, l i = k
  · rw [Set.indicator_of_mem (by exact e)]
    exact cell_congr L fun κ hκ => by simp [degree_cell L hκ, e]
  · rw [Set.indicator_of_notMem (by exact e), cell_const L (a := 0) fun κ hκ => by simp [degree_cell L hκ, e], mul_zero]

theorem weyl_mul (le : m ≤ n) (g : GLv v n) (i k : Fin n) : (weylUnit _ le * g).val i k = g.val ⟨if i.val < m then i else n + m - 1 - i, by split_ifs <;> omega⟩ k := by
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single ⟨if i.val < m then i else n + m - 1 - i, by split_ifs <;> omega⟩ (fun j _ e => ?_) (by simp)] <;>
    simp only [weylUnit, partialLongWeylElement, of_apply, ne_eq, Fin.ext_iff] at * <;> split_ifs at * <;> first | omega | simp
theorem mul_weyl (le : m ≤ n) (g : GLv v n) (i k : Fin n) : (g * weylUnit _ le).val i k = g.val i ⟨if k.val < m then k else n + m - 1 - k, by split_ifs <;> omega⟩ := by
  refine .trans ?_ (weyl_mul le (transposeInverse₃ g⁻¹) k i)
  rw [← transpose_apply (g * _).val, Units.val_mul, transpose_mul]
  exact congrArg (fun w : Matrix (Fin n) (Fin n) (kv v) => (w * g.valᵀ) k i) (weyl_transpose n m)
theorem cycle_eq (le : m ≤ n) : (signedCycle n ^ m : GLv v n) = weylUnit _ n.zero_le * (weylUnit _ le * up le (weylUnit (kv v) m.zero_le * (-1) ^ (n - 1))) := Units.ext <| Matrix.ext fun i k => by
  have : ((-1) ^ (n - 1) : GLv v m).val = (-1 : kv v) ^ (n - 1) • 1 := by obtain h | h := Nat.even_or_odd (n - 1) <;> simp [h.neg_one_pow]
  simp only [cycle_pow_apply le, weyl_mul, up_apply, this, Matrix.smul_apply, one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem rowIntegral_sharp (lt : m < n) (W : GLv v n → ℂ) (h : GLv v m) : rowIntegral L.μ (sharp m W) h =
    ∫ y, W (signedCycle n ^ m * spot n 0 (weylUnit _ m.zero_le * transposeInverse₃ h * (-1) ^ (n - 1)) * put n 0 (m + 1) y) ∂muM L.μ m (n - 1 - m) := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := L.self.haar
  have ng (F : (Fin m → Fin (n - 1 - m) → kv v) → ℂ) : ∫ y, F (-y) ∂muM L.μ _ _ = ∫ y, F y ∂muM L.μ _ _ := by simpa [absDet, det_neg] using integral_left L (-1) F
  have lin := (s_GodementJacquet_St_lin _ _ _ _ (s_GodementJacquet_St_lcF2 K v L.μ L.self.haar)).2
  let σ : Fin (n - 1 - m) ≃ Fin (n - m - 1) := Fin.revPerm.trans (finCongr (by omega))
  rw [← ng, ← (lin _ _).2.1.integral_comp (MeasurableEquiv.measurableEmbedding ⟨⟨_, _, fun _ => rfl, fun _ => rfl⟩, (lin _ _).2.1.measurable, (lin _ _).2.1.measurable⟩),
    rowIntegral_eq _ lt.le]
  refine .trans ?_ ((measurePreserving_piCongrLeft (fun _ => Measure.pi fun _ => L.μ) σ).symm.integral_comp' _)
  congr 1 with x
  have : transposeInverse₃ (rows lt.le x) * weylUnit _ lt.le = weylUnit _ lt.le * put n 0 (m + 1) (-fun a b => x (σ b) a) := Units.ext <| Matrix.ext fun i k => by
    rw [weyl_mul, mul_weyl, offDiagBlock_apply (by omega)]
    show block n 1 (-x) _ i = _
    by_cases a : i.val < m <;> by_cases b : k.val < m <;> simp only [block, Units.val_one, one_apply, Fin.ext_iff, Pi.neg_apply, a, b, ↓reduceIte, ↓reduceDIte] <;> split_ifs <;>
      first | omega | rfl | (refine .trans ?_ (dite_eq_left (by omega)).symm; congr 2; ext; simp [σ]; omega)
  have e : (weylUnit (kv v) m.zero_le * (-1) ^ (n - 1)) * (weylUnit _ m.zero_le * transposeInverse₃ h * (-1) ^ (n - 1)) = transposeInverse₃ h := by
    obtain h | h := Nat.even_or_odd (n - 1) <;> simp [h.neg_one_pow, ← mul_assoc, weylUnit_mul_self]
  rw [sharp_eq lt.le, transposeInv_mul, transposeInv_blockEmbedding, mul_assoc, mul_assoc, this, cycle_eq lt.le, spot_zero lt.le, ← mul_assoc (up _ _), ← weylUnit_up, mul_assoc _ _ (up _ _), mul_assoc _ (up _ _) (up _ _),
    ← map_mul, e, ← mul_assoc]
  rfl
theorem power_eq (A : GLv v m → ℂ) (s : ℂ) (h) : power n A s h = qs v (s - (n - m) / 2) ^ degree h * A h := by
  rw [power, norm_det, EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_int_mul, Real.log_zpow, mul_comm]; congr 2; push_cast; ring

variable [AdeleTopologyProperties K] {L} (lt : m < n) (d : Datum v n m) (x : ℝ) {s : ℂ}
include lt
theorem shells_near (h : Converges L.μ L.ϖ n (d.left lt.le)) (hs : 0 < (s + x).re) :
    HasSum (fun k => total L ({g | degree g = k}.indicator (near L m m d.W) * fun g => absDet g x * d.W' g) * qs v s ^ k) (zeta L.μ L.ϖ n (d.left lt.le) (s + x)) := by
  unfold zeta
  refine hasSum_shells L ?_
  convert (LocalBijection.Zeta.summable h hs).of_norm.hasSum with g
  rw [power_eq, LocalBijection.left_of_lt lt, near, integral_empty L (.inl m.sub_self), elementaryBlock_zero (by omega), spot_zero lt.le, absDet_eq_residueCpow_zpow_degree, absDet_eq_residueCpow_zpow_degree,
    show s + x - (n - m) / 2 = s + ((-((n : ℝ) - m) / 2 : ℝ) + x) by push_cast; ring]
  simp only [residueCpow_add, mul_zpow, mul_one]; ring
theorem shells_far {ε : ℂ} (c : ∀ g, d.W' (g * (-1) ^ (n - 1)) = ε * d.W' g) (h : Converges L.μ L.ϖ n (d.right L.μ L.ψ)) (hs : 0 < (1 - (s + x)).re) :
    HasSum (fun k => total L ({g | degree g = k}.indicator (far L m m d.W) * fun g => absDet g x * d.W' g) * qs v s ^ k) (ε * zeta L.μ L.ϖ n (d.right L.μ L.ψ) (1 - (s + x))) := by
  have o : ((-1) ^ (n - 1) : GLv v m) ∈ KO v m := pow_mem (mem_integralGL_iff_norm_inv_le_one.2 fun i k => by simpa using entry_one i k) _
  unfold zeta
  refine hasSum_shells L ((hasSum_flip L (A := fun g => qs v s ^ degree g * _) o).1 ?_)
  convert (LocalBijection.Zeta.summable h hs).of_norm.hasSum.mul_left ε using 2 with l
  rw [← cell_smul]
  congr with g
  have : degree (weylUnit _ m.zero_le * transposeInverse₃ g * (-1) ^ (n - 1)) = -degree g := by
    rw [degree_mul, degree_mul, degree_eq_zero_of_mem_maximalCompact o, degree_eq_zero_of_mem_maximalCompact (weylUnit_mem_KO _), ← degree_inv, zero_add, add_zero]
    exact congrArg (fun z => -WithZero.log (Valued.v z)) (det_transpose _)
  rw [power_eq, Datum.right, rowIntegral_sharp L lt, far, c, absDet_eq_residueCpow_zpow_degree, absDet_eq_residueCpow_zpow_degree, this, sharp_eq le_rfl, weylUnit_self, ite_eq_right lt.ne,
    show 1 - (s + x) - (n - m) / 2 = -(s + (((((n : ℝ) - m) / 2 - 1 : ℝ) : ℂ) + x)) by push_cast; ring, qs_neg_eq_inv]
  simp only [residueCpow_add, mul_zpow, mul_one, _root_.inv_zpow']; ring
end ShellInnerProducts

end GeneralLinearForms.Deligne
