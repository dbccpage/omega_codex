import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerSupport.LastRowFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.GaugeVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.Adelic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSupportGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

theorem ent_mul {E : Type} [NormedRing E] {m : ℕ} {A B : Matrix (Fin m) (Fin m) E} {a b : ℝ} (a0 : 0 ≤ a) (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j) :
    ‖(A * B) i j‖ ≤ m * (a * b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => (norm_mul_le _ _).trans
    (mul_le_mul (hA i l) (hB l j) (norm_nonneg _) a0)).trans_eq ?_)
  simp

variable {k : Type} [Field k] [NumberField k] {m : ℕ}
def HasBoundedEntriesAndInverse (b : ℝ) (g : GL (Fin m) (EE k)) : Prop := ∀ i j, ‖g.val i j‖ ≤ b ∧ ‖g.inv i j‖ ≤ b
theorem hasBoundedEntriesAndInverse_mul {a b : ℝ} {g h : GL (Fin m) (EE k)} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hg : HasBoundedEntriesAndInverse a g) (hh : HasBoundedEntriesAndInverse b h) : HasBoundedEntriesAndInverse (m * (a * b)) (g * h) := fun i j =>
  ⟨ent_mul a0 (fun i j => (hg i j).1) (fun i j => (hh i j).1) i j, by
    rw [Units.inv_eq_val_inv, _root_.mul_inv_rev, Units.val_mul, mul_comm a b]
    exact ent_mul b0 (fun i j => (hh i j).2) (fun i j => (hg i j).2) i j⟩
theorem pb_inv {a : ℝ} {g : GL (Fin m) (EE k)} (hg : HasBoundedEntriesAndInverse a g) : HasBoundedEntriesAndInverse a g⁻¹ := fun i j => ⟨(hg i j).2, (hg i j).1⟩

theorem exists_Pb_archComponent_of_isCompact (A : AdeleComponentProperties k) {C : Set (G k m)} (hC : IsCompact C) : ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ C, HasBoundedEntriesAndInverse b (glInfiniteComponent x) := by
  have c1 : ∀ i j, Continuous fun x : G k m => ‖pinf (x.val i j)‖ := fun i j =>
    (A.cont.1.comp (Units.continuous_val.matrix_elem i j)).norm
  have c2 : ∀ i j, Continuous fun x : G k m => ‖pinf (x.inv i j)‖ := fun i j =>
    (A.cont.1.comp ((Units.continuous_val.comp continuous_inv).matrix_elem i j)).norm
  have cf : Continuous fun x : G k m => ∑ i, ∑ j, (‖pinf (x.val i j)‖ + ‖pinf (x.inv i j)‖) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (c1 i j).add (c2 i j)
  obtain ⟨b, hb⟩ := hC.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨|b|, abs_nonneg _, fun x hx i j => ?_⟩
  have h1 : ‖pinf (x.val i j)‖ + ‖pinf (x.inv i j)‖ ≤ ∑ i, ∑ j, (‖pinf (x.val i j)‖ + ‖pinf (x.inv i j)‖) :=
    (Finset.single_le_sum (f := fun j => ‖pinf (x.val i j)‖ + ‖pinf (x.inv i j)‖) (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (‖pinf (x.val i j)‖ + ‖pinf (x.inv i j)‖))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))
  have h2 := ((le_abs_self _).trans (hb x hx)).trans (le_abs_self b)
  have p1 := norm_nonneg (pinf (x.val i j))
  have p2 := norm_nonneg (pinf (x.inv i j))
  exact ⟨show ‖pinf (x.val i j)‖ ≤ _ by linarith, show ‖pinf (x.inv i j)‖ ≤ _ by linarith⟩

theorem inf_bd (A : AdeleComponentProperties k) (hm : St_mat) {S : Finset (Pl k)} {aw : G k m → ℂ}
    (cpt : ∃ C : Set (G k m), IsCompact C ∧ ∀ h, OnI S h → aw h ≠ 0 → ∃ n, ∃ x ∈ C, Uni n ∧ h = n * x) (h₁ : G k m) (C₀ : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (y o hS : G k m) t, Uni y → HasBoundedEntriesAndInverse C₀ (glInfiniteComponent o) → glInfiniteComponent hS = glInfiniteComponent (y * dg t * o) → OnI S (hS * h₁) →
      aw (hS * h₁) ≠ 0 → ∀ i, ‖pinf (rt t i).val‖ ≤ R := by
  obtain ⟨C, hC, h⟩ := cpt
  obtain ⟨bx, x0, hx⟩ := exists_Pb_archComponent_of_isCompact A hC
  obtain ⟨bh, h0, hh⟩ := exists_Pb_archComponent_of_isCompact A (isCompact_singleton (x := h₁))
  have hh := hh h₁ rfl
  set R₁ : ℝ := m * (m * (bx * bh) * |C₀|) with hR
  have R0 : 0 ≤ R₁ := by positivity
  refine ⟨R₁ * (R₁ + 1), by positivity, fun y o hS t hy ho e on ne i => ?_⟩
  obtain ⟨n, x, xC, hn, e2⟩ := h _ on ne
  have M := hm (Ad k) m
  have ME := hm (EE k) m
  have uy : Uni (glInfiniteComponent y) := (ME.z0 _).2.1.2 (((M.map _ pinf).2.2.2 y).2.2.2 0 ((M.z0 _).2.1.1 hy))
  have un : Uni (glInfiniteComponent n) := (ME.z0 _).2.1.2 (((M.map _ pinf).2.2.2 n).2.2.2 0 ((M.z0 _).2.1.1 hn))
  have u : Uni ((glInfiniteComponent n)⁻¹ * glInfiniteComponent y) := TestFunctionGauge.uni_mul hm _ _ (TestFunctionGauge.uni_inv hm _ un) uy
  have ho' : HasBoundedEntriesAndInverse |C₀| (glInfiniteComponent o) := fun i j => ⟨(ho i j).1.trans (le_abs_self _), (ho i j).2.trans (le_abs_self _)⟩
  have Z : HasBoundedEntriesAndInverse R₁ (glInfiniteComponent x * (glInfiniteComponent h₁)⁻¹ * (glInfiniteComponent o)⁻¹) := hasBoundedEntriesAndInverse_mul (by positivity) (abs_nonneg _) (hasBoundedEntriesAndInverse_mul x0 h0 (hx x xC) (pb_inv hh)) (pb_inv ho')
  have e3 : glInfiniteComponent x * (glInfiniteComponent h₁)⁻¹ * (glInfiniteComponent o)⁻¹ = (glInfiniteComponent n)⁻¹ * glInfiniteComponent y * dg fun i => Units.map (pinf (k := k)).toMonoidHom (t i) := by
    have := congrArg glInfiniteComponent e2
    rw [map_mul, map_mul, e, map_mul, map_mul, show glInfiniteComponent (dg t) = _ from (M.map _ pinf).2.2.1 t] at this
    rw [show glInfiniteComponent x = (glInfiniteComponent n)⁻¹ * (glInfiniteComponent n * glInfiniteComponent x) by rw [inv_mul_cancel_left], ← this]
    group
  rw [e3] at Z
  have t1 : ∀ i, ‖pinf (t i).val‖ ≤ R₁ := fun i => by
    have := (Z i i).1
    rwa [TestFunctionGauge.diag_val _ _ u] at this
  have t2 : ∀ i, ‖pinf ((t i)⁻¹).val‖ ≤ R₁ := fun i => by
    have := (Z i i).2
    rwa [TestFunctionGauge.diag_inv hm _ _ u, ← map_inv] at this
  rw [rt, Units.val_mul, map_mul]
  refine (norm_mul_le _ _).trans (mul_le_mul (t1 i) ?_ (norm_nonneg _) R0)
  split_ifs with hi
  · exact (t2 _).trans (by linarith)
  · rw [inv_one, Units.val_one, map_one]
    exact GeneralLinearForms.GodementJacquet.AdelicHeight.norm_one_mixedSpace_le.trans (by linarith)

theorem exists_norm_aw_le_of_onI [AdeleTopologyProperties k] (hp : St_psi) (hC : EisensteinSums.MirabolicCoefficientProperties) (M : MatApi (Ad k) (m + 1)) (M' : MatApi (Ad k) m) {c : k} {F Θ : G k (m + 1) → ℂ} (cF : Continuous F)
    (iF : IsInvariantRationalUnipotentFromRow (m + 1) F) {S : Finset (Pl k)} {aw : G k m → ℂ}
    (hw : ∀ h y, OnI S h → Ofs S y → glInfiniteComponent y = 1 → co c 0 F (uh h * y) = aw h * co c 0 Θ y)
    (cpt : ∃ C : Set (G k m), IsCompact C ∧ ∀ h, OnI S h → aw h ≠ 0 → ∃ n, ∃ x ∈ C, Uni n ∧ h = n * x)
    {ys : G k (m + 1)} (y1 : Ofs S ys) (y2 : glInfiniteComponent ys = 1) (y3 : co c 0 Θ ys ≠ 0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ h, OnI S h → ‖aw h‖ ≤ K := by
  obtain ⟨C, cC, h⟩ := cpt
  obtain ⟨b, hb⟩ := cC.exists_bound_of_continuousOn (continuous_translatedWhittakerRestriction hC c cF iF ys).continuousOn
  have p : 0 < ‖co c 0 Θ ys‖ := norm_pos_iff.2 y3
  refine ⟨|b| / ‖co c 0 Θ ys‖, by positivity, fun x hx => ?_⟩
  by_cases ne : aw x = 0
  · rw [ne, norm_zero]; positivity
  obtain ⟨n, z, zC, hn, e⟩ := h x hx ne
  rw [le_div_iff₀ p, ← norm_mul, ← hw x ys hx y1 y2, e, map_mul, mul_assoc, co_ne hC M c cF iF _ _ (unipotent_adelicBlockEmbed M M' hn), norm_mul, (hp k).2.1, one_mul]
  exact (hb z zC).trans (le_abs_self b)

end GeneralLinearForms.Proofs₂.WhittakerSupportGauge
