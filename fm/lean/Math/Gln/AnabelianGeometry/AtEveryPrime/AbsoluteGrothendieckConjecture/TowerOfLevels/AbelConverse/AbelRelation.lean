import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.AbelConverse.AbelRelation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.Coordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.AbelConverse.ThreeCusps


namespace AbsoluteGrothendieck.LevelTower.AbelConverse
open AbsoluteGrothendieck.PointsSpecialisationsForms AbsoluteGrothendieck.PointsSpecialisationsForms.Tp
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  Matrix Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ab_P_atEveryPrime {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) : Prop :=
  ∃ (N : ℕ) (hh : ℤ_[p]) (μ : Fin N → M.B) (U : Subgroup (padicInertiaSubgroup p)), IsOpen (U : Set (padicInertiaSubgroup p)) ∧ hh ≠ 0 ∧
    (∀ c, μ c ≠ 0) ∧ (∀ u ∈ U, ∀ j c, u • form (z.c j) (μ c) = form (z.c j) (μ c)) ∧
    ∀ XX, z.Reps XX → ∀ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k =
        ∑ c, z.G.io (GaussFieldAbelConverse.zc p hh * form (z.c j) (μ c) * form (z.c k) (μ c)) / z.β (μ c)

theorem abel_relation_of_three_cusps_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hFM : AbelRelationFormalPartAtEveryPrime p) (hDT : EigensectionDeterminantLimitAtEveryPrime p) (X : CtxAtEveryPrime p)
    (hNS : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.NoStableNoncuspidalClass p X.ρ X.x) (M : L0.ModAtEveryPrime X) (z : PtAtEveryPrime M) (hF : M.IsFull) (h3 : L1.N3AtEveryPrime X M.V) : ab_P_atEveryPrime z := by
  have hp3 : 2 ≤ p := X.hyp.1.1
  obtain ⟨act, c, up, U, H, N, x, φ, hh, hB, hc, hCD, hφ⟩ := exists_determinant_data_of_three_cusps_atEveryPrime hC hG X hNS M z hF h3
  have hE := fun (XX : Finset z.G.CC) (hXX : z.Reps XX) => sum_multiplicity_mul_eta_coordinates_atEveryPrime hC hG hFM hDT z hp3 hB hc hCD hφ hXX
  obtain ⟨hN, -, ⟨m, hm⟩, -, hH, hHG, hx, -⟩ := hCD
  have hp0 : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hl : ∀ i j : Fin N, ∃ l : M.B, ∀ e, l ⬝ᵥ x e = (p : ℤ_[p]) ^ m *
      (Pi.single i 1 - Pi.single j 1 : Fin N → ℤ_[p]) e := fun i j => hm _ (by simp [Finset.sum_sub_distrib])
  have hx0 : ∀ e, x e ≠ 0 := fun e he => by
    obtain ⟨j, -, hj, -⟩ := Hv.exists_two_other_indices_of_three_le hN e
    obtain ⟨l, hl⟩ := hl e j
    have := hl e
    simp [he, hj] at this
    exact hp0 this.symm
  have key : ∀ XX, z.Reps XX → ∀ j k, ∑ y ∈ XX, (z.m y : z.G.CC) * z.E y j k =
      ∑ e, z.G.io (GaussFieldAbelConverse.zc p hh * form (z.c j) (x e) * form (z.c k) (x e)) / z.β (x e) := fun XX hXX j k => by
    have e1 : ∑ y ∈ XX, (z.m y : z.G.CC) * z.E y j k =
        ∑ i, z.G.io (z.c j i) * ∑ y ∈ XX, (z.m y : z.G.CC) * z.eta y i k := by
      simp only [PtAtEveryPrime.E, GaussField₂.frm, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
    simp only [e1, hE XX hXX, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, map_mul, show form (z.c j) (x e) = ∑ i, GaussFieldAbelConverse.zc p (x e i) * z.c j i from rfl, map_sum,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [map_mul]; ring
  by_cases h0 : hh = 0
  · refine ⟨0, 1, Fin.elim0, ⊤, isOpen_univ, one_ne_zero, fun e => e.elim0, fun _ _ _ e => e.elim0,
      fun XX hXX j k => ?_⟩
    rw [key XX hXX, h0]
    simp
  · exact ⟨N, hh, x, H, hH, h0, hx0, fun u hu j e => by rw [← hc]; exact smul_form_toV_eq_of_weight_one hB.1 (hHG hu) (hx u hu e) j, key⟩

end

end AbsoluteGrothendieck.LevelTower.AbelConverse
