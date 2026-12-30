import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.EigensectionsModuloSubmodule.SolutionIsEigensectionKey

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m q : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
  {ws : Fin R → Fin R → PowerSeries CC}
  {E : Matrix (Fin R) (Fin m) (PowerSeries CC)} {W : Matrix (Fin R) (Fin q) (PowerSeries CC)}
  {La : Matrix (Fin m) (Fin R) (PowerSeries CC)} {La' : Matrix (Fin q) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)}
local notation "s" => (PowerSeries.X : PowerSeries CC)
local notation "∂" => PowerSeries.derivative (R := CC)

theorem eq_zero_of_column_mulVec_eq_zero (hI : Inv2 E W La La' g) (k : Fin q → PowerSeries CC) (hk : W.mulVec k = 0) : k = 0 := by
  have := congrArg La'.mulVec hk
  rw [Matrix.mulVec_mulVec, hI.2.2.2.2, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact (smul_eq_zero.1 this).resolve_left hI.1

theorem left_inverses_mulVec_add (hI : Inv2 E W La La' g) (f : Fin m → PowerSeries CC) (k : Fin q → PowerSeries CC) :
    La.mulVec (E.mulVec f + W.mulVec k) = g • f ∧ La'.mulVec (E.mulVec f + W.mulVec k) = g • k := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add, and_self]

theorem sc_sat (hI : Inv2 E W La La' g) {g' : PowerSeries CC} (hg' : g' ≠ 0) {v : Fin R → PowerSeries CC}
    {f : Fin m → PowerSeries CC} {k : Fin q → PowerSeries CC} (hv : g' • v = E.mulVec f + W.mulVec k) :
    g • v = E.mulVec (La.mulVec v) + W.mulVec (La'.mulVec v) := by
  have h1 : g' • La.mulVec v = g • f := by rw [← Matrix.mulVec_smul, hv, (left_inverses_mulVec_add hI f k).1]
  have h2 : g' • La'.mulVec v = g • k := by rw [← Matrix.mulVec_smul, hv, (left_inverses_mulVec_add hI f k).2]
  apply smul_right_injective _ hg'
  show g' • g • v = g' • (E.mulVec (La.mulVec v) + W.mulVec (La'.mulVec v))
  rw [smul_add, ← Matrix.mulVec_smul E, ← Matrix.mulVec_smul W, h1, h2, smul_comm, hv, smul_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul]

theorem sc_Th_E (hS : IsSubconnectionModEigensections p β T E W La La' g Γ) (f : Fin m → PowerSeries CC) (k : Fin q → PowerSeries CC) :
    ∃ k', g • ThetaConnection T (E.mulVec f + W.mulVec k) =
      E.mulVec ((g * s) • (fun j => ∂ (f j)) + s • Γ.mulVec f) + W.mulVec k' := by
  obtain ⟨-, -, -, -, -, -, hW, hE⟩ := hS
  choose a ha using hW
  refine ⟨∑ j, f j • La'.mulVec (ThetaConnection T fun r => E r j) +
    g • fun i => s * ∂ (k i) + (1 + PowerSeries.C (a i) * s) * k i, ?_⟩
  rw [sc_Th_add, smul_add, Matrix.mulVec_add W, ← add_assoc, Matrix.mulVec_smul W, sc_mv W k, sc_comb ha, ← sc_mv]
  congr 1
  rw [sc_mv E f, Th_finset_sum, Finset.smul_sum, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_sum, sc_mv E, sc_mv (E * Γ), Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Th_smul_leibniz, smul_add, smul_comm g (f j), hE j, Matrix.mulVec_smul]
  funext r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem smul_theta_eq_decomposition (hS : IsSubconnectionModEigensections p β T E W La La' g Γ) {v : Fin R → PowerSeries CC}
    (hv : g • v = E.mulVec (La.mulVec v) + W.mulVec (La'.mulVec v)) :
    g • ThetaConnection T v = E.mulVec (La.mulVec (ThetaConnection T v)) + W.mulVec (La'.mulVec (ThetaConnection T v)) := by
  obtain ⟨k, h1⟩ := sc_Th_E hS (La.mulVec v) (La'.mulVec v)
  rw [← hv, Th_smul_leibniz, smul_add, smul_comm g _ v, hv, ← eq_sub_iff_add_eq', smul_add, ← Matrix.mulVec_smul E (s * ∂ g),
    ← Matrix.mulVec_smul W (s * ∂ g), add_sub_add_comm, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub, smul_smul] at h1
  exact sc_sat hS.1 (mul_ne_zero hS.1.1 hS.1.1) h1

open Classical in
theorem sc_min (H : holomorphicClosureProperties₂ β) (hB : EigBasis p β T xs ws) (hS : IsSubconnectionModEigensections p β T E W La La' g Γ) (n : ℕ) :
    ∀ f : Fin R → PowerSeries CC, (Finset.univ.filter fun i => f i ≠ 0).card ≤ n →
      La.mulVec (∑ i, f i • ws i) ≠ 0 → (∀ i, Hol β (f i)) →
      g • (∑ i, f i • ws i) = E.mulVec (La.mulVec (∑ i, f i • ws i)) + W.mulVec (La'.mulVec (∑ i, f i • ws i)) →
      ∃ x v, La.mulVec v ≠ 0 ∧ IsEigensectionInSpan p β T E W La La' g x v := by
  have hne : ∀ f : Fin R → PowerSeries CC, La.mulVec (∑ i, f i • ws i) ≠ 0 → ∃ i, f i ≠ 0 := fun f hf => by
    by_contra h0
    push Not at h0
    exact hf (by simp [h0])
  induction n with
  | zero =>
    intro f hc hf
    exfalso
    obtain ⟨i, hi⟩ := hne f hf
    have : i ∈ Finset.univ.filter fun i => f i ≠ 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at this
    simp at this
  | succ n ih =>
    intro f hc hf hH hI
    obtain ⟨i0, hi0⟩ := hne f hf
    set v := ∑ i, f i • ws i with hv
    let f' : Fin R → PowerSeries CC := fun i => f i0 * (s * ∂ (f i) + (1 + PowerSeries.C (xs i) * s) * f i) -
      s * ∂ (f i0) * f i - (1 + PowerSeries.C (xs i0) * s) * f i0 * f i
    have he : ∑ i, f' i • ws i =
        f i0 • ThetaConnection T v - (s * ∂ (f i0)) • v - ((1 + PowerSeries.C (xs i0) * s) * f i0) • v := by
      rw [hv, Th_comb hB]
      simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul, f']
    have h1 : ∀ i, Hol β (1 + PowerSeries.C (xs i) * s) := fun i => H.add (hol_one_of_closure H) (H.mul (H.C _) H.X)
    have hI' : g • (∑ i, f' i • ws i) =
        E.mulVec (La.mulVec (∑ i, f' i • ws i)) + W.mulVec (La'.mulVec (∑ i, f' i • ws i)) := by
      have h2 := smul_theta_eq_decomposition hS hI
      rw [he]
      simp only [smul_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_comm g, hI, h2, smul_add]
      abel
    by_cases h0 : La.mulVec (∑ i, f' i • ws i) = 0
    · have hvH : ∀ r, Hol β (v r) := fun r => by
        rw [hv, Finset.sum_apply]
        exact hol_sum_of_closure H _ fun i => H.mul (hH i) ((hB.1.2.2.1 i).1 r)
      rw [h0, Matrix.mulVec_zero, zero_add] at hI'
      obtain ⟨a, ha⟩ := Classical.axiomOfChoice hS.2.2.2.2.2.2.1
      obtain ⟨w, k, h3, h4⟩ := sc_key H hB ha (eq_zero_of_column_mulVec_eq_zero hS.1) (xs i0) v (f i0) hvH (hH i0) hi0 hS.1.1 _
        (by rw [← he]; exact hI')
      have hs : s ≠ 0 := PowerSeries.X_ne_zero
      refine ⟨xs i0, w, fun h5 => hf ?_, h3, sc_sat hS.1 (mul_ne_zero hS.1.1 (mul_ne_zero hs hi0))
        (f := s • La.mulVec v) (k := s • La'.mulVec v - g • k) ?_⟩
      · have := congrArg La.mulVec h4
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hS.1.2.2.1, Matrix.zero_mulVec, Matrix.mulVec_smul,
          Matrix.mulVec_smul, h5, smul_zero, add_zero] at this
        exact (smul_eq_zero.1 this).resolve_left hs
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, ← add_sub_assoc,
          ← smul_add, ← hI, smul_comm s g, h4, smul_add, mul_smul g, add_sub_cancel_right]
    · refine ih f' ?_ h0 (fun i => hol_sub_of_closure H (hol_sub_of_closure H (H.mul (hH i0) (H.add (H.mul H.X (H.der (hH i)))
        (H.mul (h1 i) (hH i)))) (H.mul (H.mul H.X (H.der (hH i0))) (hH i))) (H.mul (H.mul (h1 i0) (hH i0)) (hH i))) hI'
      have hsub : (Finset.univ.filter fun i => f' i ≠ 0) ⊆ (Finset.univ.filter fun i => f i ≠ 0).erase i0 := by
        intro i hi
        have hi := (Finset.mem_filter.1 hi).2
        refine Finset.mem_erase.2 ⟨fun h => hi ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hi ?_⟩⟩
        · subst h; simp only [f']; ring
        · simp only [f', h, map_zero]; ring
      have := Finset.card_le_card hsub
      have hm : i0 ∈ Finset.univ.filter fun i => f i ≠ 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩
      rw [Finset.card_erase_of_mem hm] at this
      omega

variable (p) in
theorem surfaceGroupEigensections_of_discFunction (hF : FunAuxiliaryStatement p) : SurfaceGroupEigensections p := by
  intro g0 h R m q G β T xs ws E W La La' g Γ hβ hB hm hS
  have H := holomorphicClosureProperties_of_disc hF G β hβ
  let j : Fin m := ⟨0, hm⟩
  obtain ⟨f, hf, he⟩ := exists_hol_coeff_X_smul_eq_sum H hB (fun r => E r j) fun r => hS.2.2.1 r j
  have hE : ((PowerSeries.X : PowerSeries G.CC) • fun r => E r j) =
      E.mulVec ((PowerSeries.X : PowerSeries G.CC) • Pi.single j 1) + W.mulVec 0 := by
    rw [Matrix.mulVec_smul]; funext r; simp
  refine sc_min H hB hS _ f le_rfl (fun h0 => ?_) hf ?_
  · rw [← he, hE, (left_inverses_mulVec_add hS.1 _ _).1] at h0
    have h2 := congrFun h0 j
    simp at h2
    exact hS.1.1 h2
  · rw [← he]
    exact sc_sat hS.1 one_ne_zero ((one_smul _ _).trans hE)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
