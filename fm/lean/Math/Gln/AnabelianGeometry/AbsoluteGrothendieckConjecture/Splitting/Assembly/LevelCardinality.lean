import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainComplexLemmas.Basic

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dz_one_eq_zero (A : ChainFormData p) : A.dz 1 = 0 := by
  funext r
  have h1 : ev p 1 (th p (A.δ r)) = 1 := by
    rw [(DeterminantFactorization.w64_EV p A.h).1, ChainComplexLemmas.ap_th_grp, ((DeterminantFactorization.w64_GR p A.h).2.2.1 _).1]
    exact map_one _
  show ev p 1 (th p (A.δ r) - 1) = 0
  rw [← ChainComplexLemmas.torsionEvalHom_apply ChainComplexLemmas.ap_tor_one, map_sub, map_one, ChainComplexLemmas.torsionEvalHom_apply, h1, sub_self]

theorem as_skew_one (A : ChainFormData p) (hA : A.Ok) (v w : Fin A.R → ℂ_[p]) : A.bz 1 v w = -A.bz 1 w v := by
  have ht : Tor p (1 : Fin A.h → ℂ_[p]) := ChainComplexLemmas.ap_tor_one
  have he : ∀ i : Fin A.R, (fun r => ev p 1 ((Pi.single i 1 : A.P) r)) = Pi.single i 1 := by
    intro i; funext r
    rw [← ChainComplexLemmas.torsionEvalHom_apply ht]
    simp [Pi.single_apply, apply_ite (ChainComplexLemmas.torsionEvalHom ht)]
  have h1 : ∀ i j, A.B.map (ev p 1) j i = -A.B.map (ev p 1) i j := by
    intro i j
    have := congrArg (ChainComplexLemmas.torsionEvalHom ht) (hA.2.2.2.2.1 (Pi.single i 1) (Pi.single j 1))
    rw [map_add, map_neg, map_mul, ChainComplexLemmas.torsionEvalHom_apply, ChainComplexLemmas.torsionEvalHom_apply, ChainComplexLemmas.torsionEvalHom_apply, ChainComplexLemmas.ap_ev_inv ht, inv_one,
      ChainComplexLemmas.ap_ev_b A ht, ChainComplexLemmas.ap_ev_b A ht, ChainComplexLemmas.ap_ev_d A ht, dz_one_eq_zero, inv_one, he, he] at this
    simp [ChainFormData.bz] at this
    simpa using eq_neg_of_add_eq_zero_left this
  simp only [ChainFormData.bz, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1 i j]; ring

theorem isUnit_det_B_map_ev (A : ChainFormData p) (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (ht : Tor p ζ) : IsUnit (A.B.map (ev p ζ)).det := by
  have : A.B.map (ev p ζ) = (ChainComplexLemmas.torsionEvalHom ht).mapMatrix A.B := by
    ext i j; simp [ChainComplexLemmas.torsionEvalHom_apply]
  rw [this, ← RingHom.map_det]
  exact hA.2.1.map _

theorem as_no_zero (hPt : Pt_Cut p) {A : ChainFormData p} {act : OpenInertiaAction p A.h}
    {U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h)} {N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]}
    {T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)} {s : ℤ → ℕ} (hG : A.Gal act U N T s) {x : Fin A.R → ℂ_[p]}
    (hx : A.EigR act U 1 0 x) (hk : ∀ z ∈ A.orthogonalComplementAt 1, x ⬝ᵥ z = 0) : x = 0 := by
  have ht : Tor p (1 : Fin A.h → ℂ_[p]) := ChainComplexLemmas.ap_tor_one
  obtain ⟨m, a, k, I, h1, -, h3, -, h5, h6, -⟩ := hG.2.2.2.2.2 1 ht
  have hu := isUnit_det_B_map_ev A hG.1 ht
  have hs : ∀ y, ∃ v, A.B.map (ev p 1) *ᵥ v = y := fun y =>
    ⟨(A.B.map (ev p 1))⁻¹ *ᵥ y, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]⟩
  obtain ⟨v, hv⟩ := hs x
  have hρ : A.ρz 1 = 0 := by
    obtain hz : A.B.map (ev p 1) *ᵥ A.ρz 1 = 0 := by
      funext j
      have := congrArg (ev p 1) (hG.1.2.2.1 (Pi.single j 1))
      rw [ChainComplexLemmas.ap_ev_b A ht, ChainComplexLemmas.ap_ev_inv ht, inv_one, ChainComplexLemmas.ap_ev_d A ht, dz_one_eq_zero, zero_dotProduct] at this
      have he : (fun r => ev p 1 ((Pi.single j 1 : A.P) r)) = Pi.single j 1 := by
        funext r
        rw [← ChainComplexLemmas.torsionEvalHom_apply ht]
        simp [Pi.single_apply, apply_ite (ChainComplexLemmas.torsionEvalHom ht)]
      rw [he] at this
      show (A.B.map (ev p 1) *ᵥ fun r => ev p 1 (A.ρ r)) j = 0
      simpa [ChainFormData.bz] using this
    exact Matrix.eq_zero_of_mulVec_eq_zero hu.ne_zero hz
  have ha : ∀ i, a i ⬝ᵥ v = 0 := by
    intro i
    by_cases hi : k i = 1
    · obtain ⟨u, hu'⟩ := hs (a i)
      have hJ : ∀ z ∈ A.SpanOfValuesAt 1, a i ⬝ᵥ z = 0 := (h5 (a i)).2 ⟨Pi.single i 1, 0, fun j hj => by
        have : j ≠ i := fun e => hj (e ▸ h6 i hi)
        simp [this], by simp [Pi.single_apply]⟩
      have hp : u ∈ A.orthogonalComplementAt 1 := (ChainComplexLemmas.mem_orthogonalComplementAt A).2 fun w hw => by
        rw [inv_one] at hw
        rw [ChainFormData.bz, hu', dotProduct_comm]; exact hJ w hw
      have e1 : A.bz 1 u v = a i ⬝ᵥ v := by rw [ChainFormData.bz, hu', dotProduct_comm]
      have e2 : A.bz 1 v u = 0 := by rw [ChainFormData.bz, hv, dotProduct_comm]; exact hk u hp
      rw [← e1, as_skew_one A hG.1, e2, neg_zero]
    · exact (hPt A act U N T hG.1 hG.2.1).1 1 ht (k i) 0 (a i) x v (h1 i) (by rwa [inv_one]) (by simpa using hi) hv
  have hv0 : v = 0 := by
    funext j
    obtain ⟨c, e, hc⟩ := h3 (Pi.single j 1) (by rw [hρ, dotProduct_zero])
    have := congrArg (· ⬝ᵥ v) hc
    simpa [dz_one_eq_zero, sum_dotProduct, smul_dotProduct, ha] using this
  rw [← hv, hv0, Matrix.mulVec_zero]

theorem as_lev_card (h k : ℕ) : (Lev p h k).ncard = p ^ (k * h) := by
  classical
  have hp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have : NeZero (p ^ k) := ⟨hp.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ k)
  have e : Lev p h k = (Fintype.piFinset fun _ : Fin h => Polynomial.nthRootsFinset (p ^ k) (1 : ℂ_[p]) :
      Finset (Fin h → ℂ_[p])) := by
    ext ζ
    simp [Lev, Polynomial.mem_nthRootsFinset hp]
  rw [e, Set.ncard_coe_finset, Fintype.card_piFinset]
  simp [hz.card_nthRootsFinset, pow_mul]

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
