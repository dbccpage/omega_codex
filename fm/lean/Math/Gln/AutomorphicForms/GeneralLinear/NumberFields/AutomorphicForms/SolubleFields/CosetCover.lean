import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)

namespace Cell
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂
open scoped Matrix.Norms.Operator
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem finite_adelic_iwasawa_decomposition₂ (o : G k r) (h : glInfiniteComponent o = 1) : ∃ (y : G k r) (t : Fin r → (Ad k)ˣ) (κ : G k r), Uni y ∧ glInfiniteComponent y = 1 ∧ (∀ i, pinf (t i).val = 1) ∧
    Near Set.univ 0 1 κ ∧ o = y * (dg t * κ) := by
  have B := Main.Top.s_converseTheoremPreliminaries_St_base
  have C := B.cmp k r
  obtain ⟨δ, ϖ, hL⟩ := Main.Top.existsLocalLevelsAndUniformisers_holds k
  have fi : {v | gv v o ∉ KO v r}.Finite := C.ae o
  obtain ⟨t, κ, p1, p2, p3, p4⟩ := WeightSupportFiniteClasses.loc_o B Main.Top.everyPlace_iwa_holds ϖ (fun v => (hL v).2) fi.toFinset o
  obtain ⟨y, σ, q1, q2, q3, q4⟩ := WeightSupportFiniteClasses.core B fi.toFinset 1 ⟨by simp, fun v => by simp, fun v _ => by simp⟩ (x := o) (y₀ := 1) (z := o)
    p1 p2 p3 p4 (mem_of_mem_nhds (OpenFinitePart.nb C 1 o) :) WeightSupportFiniteClasses.uni_one (fun v _ => by rw [one_mul]) h
    fun v hv => ⟨1, WeightSupportFiniteClasses.uni_one, by simpa using hv⟩
  refine ⟨y, t, κ * σ, q1, q2, p1, ?_, by rw [← mul_assoc (dg t), ← mul_assoc]; exact q4⟩
  simpa using EulerFactorisationIwasawaSplitting.near_K (B.bas k) C ∅ (κ * σ)
    (by rw [map_mul, ZetaIntegralClassDecomposition.nr0 p2, ZetaIntegralClassDecomposition.nr0 q3, one_mul])
    (fun v => by rw [map_mul]; exact mul_mem (p2.2.2 v).1 (q3.2.2 v).1) (by simp)

theorem cover (C : AdelicGLComponentProperties k r) {X : Subgroup (G k r)} (hX : IsCompact (X : Set (G k r))) (h0 : ∀ y ∈ X, glInfiniteComponent y = 1) (M : (Ad k)ˣ) :
    ∃ (N : ℕ) (o : Fin N → G k r), (∀ j, o j ∈ X) ∧ ∀ κ ∈ X, ∃ j, Near Set.univ 0 M ((o j)⁻¹ * κ) := by
  obtain ⟨s, hs, hc⟩ := hX.elim_nhds_subcover (fun o => {g : G k r | Near Set.univ (1 / 2) M (o⁻¹ * g)}) fun o _ => OpenFinitePart.nb C M o
  refine ⟨s.card, fun j => (s.equivFin.symm j).val, fun j => hs _ (s.equivFin.symm j).2, fun κ hκ => ?_⟩
  obtain ⟨o, ho, hx⟩ := Set.mem_iUnion₂.1 (hc hκ)
  refine ⟨s.equivFin ⟨o, ho⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact ⟨by rw [h0 _ (mul_mem (inv_mem (hs o ho)) hκ)]; simp, hx.2⟩
end Cell

open GeneralLinearForms.Proofs₂.OpenFinitePart GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition in
theorem s_cell {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] (E : Setting k) (r : ℕ) : St_cell E r := by
  intro ν X x M hν hX h0 hM hN hx
  have hb := Main.Top.s_converseTheoremPreliminaries_St_base
  have hc := hb.cmp k r
  have hm := hb.mat (Ad k) r
  obtain ⟨c₀, c0, hC⟩ := Main.Top.s_ArchimedeanConverse_integralOverOneUnipotentClass k ℂ _ E.A E.μ E.dual.1 r ν M hν hM
  obtain ⟨N, o, ho, cov⟩ := Cell.cover hc hX h0 M
  choose y t κ hy hy0 ht hκ e using fun j => Cell.finite_adelic_iwasawa_decomposition₂ (x * o j) (by rw [map_mul, hx, h0 _ (ho j), one_mul])
  have hz : ∀ j, glInfiniteComponent (dg (t j) * κ j) = 1 := fun j => by rw [map_mul, infComponent_diagonalGL_eq_one hb.mat _ (ht j), nr0 (hκ j), one_mul]
  refine ⟨∑ j, (if ∃ i < j, D M (dg (t i) * κ i) = D M (dg (t j) * κ j) then 0 else 1) * (c₀ * Real.exp (-∑ i : Fin r, ((r : ℝ) - 1 - 2 * i.val) * ln (t j i))),
    Finset.sum_pos' (fun j _ => by split_ifs <;> positivity) ?_, fun F B Ψ hF hZ hs hv hΨ => ?_⟩
  · obtain ⟨j, -⟩ := cov 1 X.one_mem
    refine ⟨⟨0, j.pos⟩, Finset.mem_univ _, ?_⟩
    rw [ite_eq_right (by rintro ⟨i, hi, -⟩; exact Nat.not_lt_zero _ hi)]
    positivity
  have val : ∀ j g σ, Near Set.univ 0 M σ → F (jE g * (dg (t j) * κ j) * σ) = B * ∏ w, Ψ w (E.A.gI w g) := fun j g σ hσ => by
    rw [← hv g _ (mul_mem (ho j) (hN σ hσ)), ← mul_assoc (jE g * x), mul_assoc (jE g) x, e, ← mul_assoc (jE g) (y j), arch_embedding_comm_of_infinite_part_eq_one hc g _ (hy0 j),
      mul_assoc (y j), mul_assoc (y j), hZ _ _ ((hm.z0 _).2.1.1 (hy j))]
  have su : ∀ g, F g ≠ 0 → ∃ j, fin g ∈ D M (dg (t j) * κ j) := fun g hg => by
    obtain ⟨u, a, b, hb', hu, rfl⟩ := hs g hg
    obtain ⟨j, hj⟩ := cov b hb'
    refine ⟨j, fin u * y j, _, Proofs₂.LogDeterminantNearIdentity.uni_mul hm _ _ (uni_fin (hb.bas k) hc u hu) (hy j),
      by rw [map_mul, ginf_fin_eq_one hc, hy0, one_mul], hj, ?_⟩
    rw [fin_mul hc, fin_mul hc, fin_mul hc, finite_part_arch_embedding hc, fin_id hc x hx, fin_id hc b (h0 b hb'), mul_assoc (fin u) (y j), ← e]
    group
  have each := fun j => hC (t j) (κ j) B Ψ ((FinitePartPreimage (D M (dg (t j) * κ j))).indicator F) (ht j) (hκ j)
    (hF.indicator (isOpen_Ct hc M _ (D_right hc M _)).measurableSet) (zGk (hb.bas k) hc hb.mat M _ F hZ) (fun g hg => sGk hc M _ g (Set.mem_of_indicator_ne_zero hg))
    (fun g σ hσ => by rw [Set.indicator_of_mem (mGk hc M _ (hz j) g σ hσ), val j g σ hσ]) hΨ
  rw [funext (hsum hc hb.mat M (fun j => dg (t j) * κ j) F su), integral_finsetSum _ (fun j _ => (each j).1.const_mul _), ofReal_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (each j).2, Proofs₂.ZetaIntegralClassDecomposition.ee, ofReal_mul, ofReal_mul]
  split_ifs
  · simp
  · rw [ofReal_one]; ring

end GeneralLinearForms.OneLevel
