import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.ColumnDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.CubicDivisibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.AdaptedBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.Res AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf PowerSeries Matrix
noncomputable section

theorem gaussLineGradedMatrixImplication_holds (p : ℕ) [Fact p.Prime] : GaussLineGradedMatrixImplication p := by
  intro hL1 hSt hS hD hE0 hE1 hPj h R f n act N U T δ ρ lam H g G c β ζ hc0 hcw hci hβ hζ
  let M := H.dat
  let b : Fin 0 → Fin h → ℂ_[p] := Fin.elim0
  have hind : LinearIndependent ℂ_[p] (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) b) := by
    have := hci.comp (Equiv.sumEmpty {k : Fin g // c k ≠ 0} (Fin 0)) (Equiv.injective _)
    convert this using 1
    funext z
    rcases z with z | z
    exacts [rfl, z.elim0]
  have hT : M.Tan G.io (M.bt G c b) (Fin.cons 1 0) := pt_tan M ⟨hc0, hcw, fun i => i.elim0, hind⟩
  let bt : Fin (0 + 1) → (Fin h → ℤ_[p]) → G.CC := M.bt G c b
  have e0 : β = bt 0 := hβ
  clear hβ
  subst e0
  have hN : IsNonzeroWeightOneForm G.io N (bt 0) := ⟨G.io_norm, (hT.2.2 0).2.1, (hT.2.2 0).1, fun l => by
    have := (hT.2.2 0).2.2 l
    simp only [Fin.cons_zero, Int.cast_one, one_mul] at this
    exact this⟩
  obtain ⟨hio, hβ, -, hβN⟩ := id hN
  have hc := e1_cl hio hβ
  have ioF : ∀ a, G.io a ∈ G.FF := fun a => by
    show _ ∈ (G.FF : Set G.CC)
    rw [G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Or.inl ((G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩)))
  have θF : ∀ k, G.θ k ∈ G.FF := fun k => by
    show _ ∈ (G.FF : Set G.CC)
    rw [G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Or.inr ⟨k, rfl⟩))
  obtain ⟨T', e, hP⟩ := hPj h R f n act N U T δ ρ lam H G.CC G.io G.FF _ ζ hN hζ ioF
    fun a => show ∑ k, G.θ k * G.io (form (c k) a) ∈ G.FF from sum_mem fun k _ => mul_mem (θF k) (ioF _)
  let L := leafModule p M lam ζ G.io (M.bt G c b)
  have hlam : onL G.io bt (OpenSubgroupModule.lg p lam) = 0 := by
    rw [OpenSubgroupModule.lg, leafRestriction_sum_log, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    refine mul_eq_zero_of_left ?_ _
    have h2 : ∀ l, ∑ j, G.io (lam j) * G.io (N j l) = 0 := fun l => by
      have := congrArg G.io (congrFun H.lam_N l)
      simpa only [Matrix.vecMul, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] using this
    have h3 : ∑ j, G.io (lam j) * bt 0 (Pi.single j 1) = 0 :=
      calc ∑ j, G.io (lam j) * bt 0 (Pi.single j 1)
        = ∑ j, G.io (lam j) * ∑ l, G.io (N j l) * bt 0 (Pi.single l 1) :=
          Finset.sum_congr rfl fun j _ => by rw [hβN]
        _ = ∑ l, (∑ j, G.io (lam j) * G.io (N j l)) * bt 0 (Pi.single l 1) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        _ = 0 := by simp only [h2, zero_mul, Finset.sum_const_zero]
    rw [h3, map_zero]
  have eT : ∀ i j : Fin R, L.T i j = oneVariableSeriesEquiv G.CC (T.map (res p G.io (bt 0) ζ) i j) := fun i j => by
    show onL G.io bt (shift p ζ (T i j)) + (Matrix.diagonal fun _ : Fin R => onL G.io bt (OpenSubgroupModule.lg p lam)) i j = _
    rw [hlam, Matrix.diagonal_zero, Matrix.zero_apply, add_zero]
    exact (oneVariableSeriesEquiv_restriction _ _ _).symm
  have ed : ∀ i : Fin R, L.d i = oneVariableSeriesEquiv G.CC (dL G.io (bt 0) ζ δ i) := fun i => by
    show onL G.io bt (iwasawaShiftRingHom hζ (th p (δ i) - 1)) = _
    rw [dL, map_sub, map_sub, map_one, map_one, onL_sub, onL_one, TransportRankOne.res, oneVariableSeriesEquiv_restriction, iA_eq_zA]
    rfl
  have eρ : ∀ (k : Fin f) (i : Fin R), L.ρ k i = oneVariableSeriesEquiv G.CC (cuspVectorOnLine G.io (bt 0) ζ ρ k i) := fun k i => by
    rw [cuspVectorOnLine, TransportRankOne.res, oneVariableSeriesEquiv_restriction, iA_eq_zA]
    rfl
  have hd : ∀ k : Fin f, dL G.io (bt 0) ζ δ ⬝ᵥ cuspVectorOnLine G.io (bt 0) ζ ρ k = 0 := fun k =>
    (oneVariableSeriesEquiv G.CC).injective (by
      simp only [dotProduct, map_sum, map_mul, map_zero, ← ed, ← eρ]
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans ((leafCompatibility_lfF_shift M hT hζ).d_ρ k))
  have hLin : LeafAlmostInvariantDescent.Lin G.io L.β := ⟨hio, fun i => ⟨(hT.2.2 i).1, (hT.2.2 i).2.1⟩⟩
  have hA := hS M lam ζ g 0 G c b (hL1 h R f n act N U T δ ρ lam H) hζ H.lam_N H.N2 H.lam_fix hc0 hcw
    (fun i => i.elim0) hind (fun _ _ i => i.elim0) (Or.inl rfl)
  obtain ⟨x, u, hs⟩ := e1_split hE1 hio hβ hc hP fun r0 => by
    obtain ⟨s, h1, h2, h3, h4⟩ := (W71.Fn.fn_ind G.CC G.io h _ hio hβ).1 r0
    refine ⟨s, h2, h1, fun c' g' a1 a2 a3 => ?_⟩
    obtain ⟨v, v0, hv⟩ := e1_iter hc hP (e1_cube hSt H hN hζ hP hd) a1 a2 a3
    rw [← v0]
    exact e1_comb hD hE0 L hLin rfl eT ed eρ (fun i j => e1_res_hol hio hβ hζ fun r hr => H.T_hol r hr i j)
      (holomorphic_boundary_on_line hio hβ hζ) hP hd hA hv hc h2 fun i => by
        rw [Subsingleton.elim (α := Fin 1) i 0]
        exact ⟨h2, h3, h4⟩
  obtain ⟨x', u', i0, hs', h1, h2, h3⟩ := e1_norm hc (W71.Fn.fn_fun G.CC G.io h _ hio hβ).2.2.2.2.2.2.1
    (e1_d_Th hP hd) (by
      obtain ⟨-, w0, -, -, h1, -⟩ := hP.rest
      exact ⟨w0, h1 ▸ X_ne_zero⟩) (holomorphic_boundary_on_line hio hβ hζ) hs
  exact ⟨T', hP.inF, fun v hv => (hP.sat v hv).1, fun v hv => (hP.ker v hv).1, fun v => (hP.quo v).1, hP.val,
    x', u', i0, splittingProperty_of_discFunctionProperties W71.Fn.fn_fun G.CC G.io h R _ T' x' u' hio hβ hs', h1, h2, h3⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
