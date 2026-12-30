import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.EulerOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Equivariance


namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : OpenInertiaAction p (d' + 1 + e')}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

variable (O : openImageBaseOver d' e' act' c' up' S) (Y : leafFunctionData S L)
  {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin h → ℂ_[p]}

section Chain

variable {r : ℝ}

theorem torsionCosetPullback_zero (hq : preservesLattice q) : torsionCosetPullback O Y q ze 0 = 0 := by
  have := P_C (O := O) (Y := Y) (ze := ze) hq 0
  rwa [map_zero, map_zero, map_zero] at this

theorem ds_torsionCosetPullback (hq : preservesLattice q) (hr0 : 0 < r) (hr1 : r < 1) (hz : ∀ i, ‖ze i - 1‖ ≤ r)
    {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    Y.ds (torsionCosetPullback O Y q ze f) =
      ∑ l, torsionCosetPullback O Y q ze (pderiv (R := ℂ_[p]) l f) * Y.ds (torsionCosetSubst O Y q ze l) := by
  rw [torsionCosetPullback_eq_subst, ds_subst_eq_sum_subst_pderiv Y (hasSubst_torsionCosetSubst O Y q ze hq)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.th_pderiv_map, T_pderiv hr0 hr1 hz hf, torsionCosetPullback_eq_subst]

theorem pderiv_torsionCosetPullback (hq : preservesLattice q) (hr0 : 0 < r) (hr1 : r < 1) (hz : ∀ i, ‖ze i - 1‖ ≤ r)
    {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (k : Fin S.g) :
    pderiv (R := Cp) k (torsionCosetPullback O Y q ze f) =
      ∑ l, torsionCosetPullback O Y q ze (pderiv (R := ℂ_[p]) l f) * pderiv (R := Cp) k (torsionCosetSubst O Y q ze l) := by
  rw [torsionCosetPullback_eq_subst, AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.pderiv_subst_mvPowerSeries_chain_rule (hasSubst_torsionCosetSubst O Y q ze hq)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.th_pderiv_map, T_pderiv hr0 hr1 hz hf, torsionCosetPullback_eq_subst]

theorem ds_torsionCosetSubst (hq : preservesLattice q) (i : Fin h) :
    Y.ds (torsionCosetSubst O Y q ze i) =
      C (O.io (ze i)) * (C (S.be (cg_b O q i)) * Y.ua (cg_b O q i)) := by
  rw [torsionCosetSubst_eq_C_mul_ua_sub_one, ← smul_eq_C_mul, Derivation.map_smul, map_sub, Derivation.map_one_eq_zero, sub_zero,
    Y.leafDeriv_unit _ (b_lat O hq i), smul_eq_C_mul]

theorem pderiv_torsionCosetSubst (hq : preservesLattice q) (i : Fin h) (k : Fin S.g) :
    pderiv (R := Cp) k (torsionCosetSubst O Y q ze i) =
      C (O.io (ze i)) * (pderiv (R := Cp) k (∑ m, C (S.lin (cg_b O q i) m) * AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.leafCoordinates Y m) *
        Y.ua (cg_b O q i)) := by
  rw [torsionCosetSubst_eq_C_mul_ua_sub_one, ← smul_eq_C_mul, Derivation.map_smul, map_sub, Derivation.map_one_eq_zero, sub_zero,
    AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.pderiv_ua_of_mem_lat Y (b_lat O hq i), smul_eq_C_mul]

theorem torsionCosetPullback_sum (hq : preservesLattice q) (hr0 : 0 < r) (hz : ∀ i, ‖ze i - 1‖ ≤ r) {ι : Type*}
    (s : Finset ι) (f : ι → padicComplexPowerSeries p h) (hf : ∀ k ∈ s, f k ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    torsionCosetPullback O Y q ze (∑ k ∈ s, f k) = ∑ k ∈ s, torsionCosetPullback O Y q ze (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, torsionCosetPullback_zero O Y hq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      torsionCosetPullback_add hq hr0 hz (hf a (Finset.mem_insert_self a s))
        (Subring.sum_mem _ fun x hx => hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

theorem torsionCosetPullback_C_mul (hq : preservesLattice q) (hr0 : 0 < r) (hz : ∀ i, ‖ze i - 1‖ ≤ r) (a : ℂ_[p])
    {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    torsionCosetPullback O Y q ze (C a * f) = C (O.io a) * torsionCosetPullback O Y q ze f := by
  rw [torsionCosetPullback_mul hq hr0 hz (C_mem_tateAlgebraEqualRadius₅ r a) hf, P_C hq]

theorem pderiv_torsionCosetPullback_log (hq : preservesLattice q) (hr0 : 0 < r) (hr1 : r < 1)
    (hz : ∀ i, ‖ze i - 1‖ ≤ r) (i : Fin h) (k : Fin S.g) :
    pderiv (R := Cp) k (torsionCosetPullback O Y q ze (logOneAddX₂ p i)) =
      pderiv (R := Cp) k (∑ m, C (S.lin (cg_b O q i) m) * AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.leafCoordinates Y m) := by
  rw [pderiv_torsionCosetPullback O Y hq hr0 hr1 hz (log_one_add_X_mem_tateAlgebra i hr0.le hr1) k]
  rw [Finset.sum_eq_single i (fun l _ hl => by
    rw [pderiv_log_one_add_X_of_ne i l hl, torsionCosetPullback_zero O Y hq, zero_mul]) (fun hi => absurd (Finset.mem_univ i) hi)]
  have hd : pderiv (R := ℂ_[p]) i (logOneAddX₂ p i) ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
    a_pderiv_mem hr0 (log_one_add_X_mem_tateAlgebra i hr0.le hr1) i
  have hinv : torsionCosetPullback O Y q ze (pderiv (R := ℂ_[p]) i (logOneAddX₂ p i)) *
      (C (O.io (ze i)) * Y.ua (cg_b O q i)) = 1 := by
    have h1 := congrArg (torsionCosetPullback O Y q ze) (one_add_X_mul_pderiv_log_self (p := p) i)
    rw [torsionCosetPullback_mul hq hr0 hz (add_mem (Subring.one_mem _) (X_mem_tateAlgebraEqualRadius₃ r i)) hd,
      torsionCosetPullback_add hq hr0 hz (Subring.one_mem _) (X_mem_tateAlgebraEqualRadius₃ r i), torsionCosetPullback_one hq,
      P_X hq hr0 hz i] at h1
    rw [← h1]
    ring
  rw [pderiv_torsionCosetSubst O Y hq]
  linear_combination (pderiv (R := Cp) k (∑ m, C (S.lin (cg_b O q i) m) * AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.leafCoordinates Y m)) * hinv

end Chain

section Inj

variable {dA eA : ℕ} {actA : OpenInertiaAction p (dA + 1 + eA)}
  {cA : Fin (dA + 1) → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p])} {upA : Fin eA → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p])}

theorem hodgeTateMatrix_injective (hHT : openActionHodgeTateData p dA eA actA cA upA) (io : ℂ_[p] →+* Cp) (x : Fin (dA + 1) → Cp)
    (y : Fin eA → Cp)
    (hxy : ∀ i, ∑ j, io (cA j (Pi.single i 1)) * x j + ∑ l, io (upA l (Pi.single i 1)) * y l = 0) :
    x = 0 ∧ y = 0 := by
  classical
  set M := linearFormMatrix cA upA with hM
  have hdet : (io.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h0 => (isUnit_det_linearFormMatrix hHT).ne_zero (io.injective (by rw [h0, map_zero]))
  have hw : Matrix.mulVec (io.mapMatrix M) (Fin.append x y) = 0 := by
    funext i
    have := hxy i
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.zero_apply]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hM, linearFormMatrix_left, linearFormMatrix_right]
    exact this
  by_contra hne
  apply hdet
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨Fin.append x y, ?_, hw⟩
  intro h0
  apply hne
  refine ⟨funext fun j => ?_, funext fun l => ?_⟩
  · have := congrFun h0 (Fin.castAdd eA j)
    simpa using this
  · have := congrFun h0 (Fin.natAdd (dA + 1) l)
    simpa using this

end Inj

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
