import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.DiscRestriction

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ form Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL zA HolomorphicFunctions HLe PLe WtF Dat ex HasGaussNormLe)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br GenericAtAllScales pr)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg Src)
noncomputable section

section Alg
variable {S : Type} [CommRing S] {R : ℕ}
def lgK (d ρ : Fin R → S) (ε : Fin R → Fin R → S) : Prop := (∀ i j, ε i j + ε j i = 0) ∧
  (∀ i j k, ε i j * ρ k + ε j k * ρ i + ε k i * ρ j = 0) ∧ ∀ j, ∑ i, d i * ε i j = 0
def lgA (T : Matrix (Fin R) (Fin R) S) (c : S) (ε : Fin R → Fin R → S) (i j : Fin R) : S :=
  ∑ l, T i l * ε l j + ∑ l, T j l * ε i l + c * ε i j
def wedgeOperatorMatrix (T : Matrix (Fin R) (Fin R) S) (c : S) : Matrix (Fin R × Fin R) (Fin R × Fin R) S := fun a b =>
  (if a.2 = b.2 then T a.1 b.1 else 0) + (if a.1 = b.1 then T a.2 b.2 else 0) + if a = b then c else 0
def wedgeConditionMatrix (d ρ : Fin R → S) : Matrix ((Fin R × Fin R) ⊕ (Fin R × Fin R × Fin R) ⊕ Fin R) (Fin R × Fin R) S
  | .inl a, b => (if a = b then 1 else 0) + if (a.2, a.1) = b then 1 else 0
  | .inr (.inl a), b => (if (a.1, a.2.1) = b then ρ a.2.2 else 0) + (if (a.2.1, a.2.2) = b then ρ a.1 else 0) +
      if (a.2.2, a.1) = b then ρ a.2.1 else 0
  | .inr (.inr j), b => if j = b.2 then d b.1 else 0

theorem wedgeOperatorMatrix_mul (T : Matrix (Fin R) (Fin R) S) (c : S) (v : Fin R × Fin R → S) (a : Fin R × Fin R) :
    (wedgeOperatorMatrix T c *ᵥ v) a = lgA T c (fun i j => v (i, j)) a.1 a.2 := by
  obtain ⟨i, j⟩ := a
  simp only [mulVec, dotProduct, wedgeOperatorMatrix, lgA, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 2
  · simp [Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]; simp

theorem wedgeConditionMatrix_mul (d ρ : Fin R → S) (v : Fin R × Fin R → S) :
    wedgeConditionMatrix d ρ *ᵥ v = 0 ↔ lgK d ρ fun i j => v (i, j) := by
  simp only [funext_iff, Sum.forall, Prod.forall, mulVec, dotProduct, wedgeConditionMatrix, lgK, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, one_mul, Pi.zero_apply]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · simp only [mul_comm]
  · simp [Fintype.sum_prod_type]
end Alg

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h R : ℕ} {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r r1 : Fin 2 → ℝ}

theorem holomorphic_plane_mono_radius (hr : ∀ i, 0 ≤ r i) (hrr : ∀ i, r i ≤ r1 i) {f : PS 1 CC} (hf : f ∈ CharacterSumFunctions β Set.univ r1) :
    f ∈ CharacterSumFunctions β Set.univ r := by
  obtain ⟨K, T, g, hT, e, hg⟩ := hf
  exact ⟨K, T, g, hT, e, fun a ha => Le_mono_r hr hrr (hg a ha)⟩

theorem fin_cons_one_zero_eq_vecCons : (Fin.cons 1 0 : Fin 2 → ℤ) = ![1, 0] := by
  funext i; fin_cases i <;> rfl

theorem exists_eigenvector_expansion_fintype (hE : HolomorphicEigenvectorExpansion p) (hD : Diag_Cut p) {ι κ : Type} [Fintype ι] [Fintype κ] {μ K : ℝ} {Γ : Finset CC}
    (A : Matrix ι ι (PS 1 CC)) (L : Matrix κ ι (PS 1 CC)) (v : ℕ → ι → PS 1 CC) (hl : LeafAlmostInvariantDescent.Lin io β) (hG : Gen β r)
    (hG1 : Gen β r1) (hdom : Dom p β r) (hr : ∀ i, r i ≤ r1 i) (hμ : 0 < μ) (hω : μ * r 0 < expConvergenceRadius p)
    (hA : ∀ i j, A i j ∈ CharacterSumFunctions β Set.univ r1) (hL : ∀ i j, L i j ∈ CharacterSumFunctions β Set.univ r1)
    (hv : ∀ i, v 0 i ∈ CharacterSumFunctions β Set.univ r1)
    (h1 : ∀ j i, MvPowerSeries.X 0 * v (j + 1) i = WeightedEulerOperator ![1, 0] (v j i) + (A *ᵥ v j) i) (h2 : ∀ j, L *ᵥ v j = 0)
    (h3 : ∀ (P : Polynomial CC) (B : ℝ), 0 ≤ B → PLe Γ μ P B → ∀ i,
      HLe β r1 (P.sum fun j a => MvPowerSeries.C a * v j i) (K * B)) :
    ∃ (q : ℕ) (w : Fin q → ι → PS 1 CC) (x : Fin q → CC) (a : Fin q → PS 1 CC),
      (∀ j, a j ∈ CharacterSumFunctions β Set.univ r ∧ (∀ i, w j i ∈ CharacterSumFunctions β Set.univ r) ∧ L *ᵥ w j = 0 ∧
        ∀ i, WeightedEulerOperator ![1, 0] (w j i) + (A *ᵥ w j) i = MvPowerSeries.C (x j) * MvPowerSeries.X 0 * w j i) ∧
      v 0 = ∑ j, a j • w j := by
  have e := (Fintype.equivFin ι).symm
  have e' := (Fintype.equivFin κ).symm
  have hr0 := m0_Gen_nn hG
  have c1 : ∀ u : ι → PS 1 CC, (u ∘ e) ∘ e.symm = u := fun u => by ext1 i; simp
  obtain ⟨q, w, x, a, hw, hs⟩ := hE CC io 1 h _ _ β r r1 μ K Γ (A.submatrix e e) (L.submatrix e' e)
    (fun j => v j ∘ e) le_rfl hl hG hG1 hr hμ hω (fun i j => holomorphic_of_mem_characterSumFunctions (hA _ _)) (fun i j => holomorphic_of_mem_characterSumFunctions (hL _ _))
    (fun j i => by rw [fin_cons_one_zero_eq_vecCons, submatrix_mulVec_equiv, c1]; exact h1 j (e i))
    (fun j => by rw [submatrix_mulVec_equiv, c1, h2]; rfl) (fun P B hB hP i => h3 P B hB hP (e i))
  rw [fin_cons_one_zero_eq_vecCons] at hw
  obtain ⟨q', w', x', a', hw', hs'⟩ := hD CC io h _ _ q β r (A.submatrix e e) (L.submatrix e' e) (v 0 ∘ e) w x a
    hl hG hdom (fun i j => holomorphic_plane_mono_radius hr0 hr (hA _ _)) (fun i j => holomorphic_plane_mono_radius hr0 hr (hL _ _))
    (fun i => holomorphic_plane_mono_radius hr0 hr (hv _)) (fun j => (hw j).2) hs
  refine ⟨q', fun j => w' j ∘ e.symm, x', a', fun j => ⟨(hw' j).1, fun i => (hw' j).2.1 _, ?_, fun i => ?_⟩, ?_⟩
  · have := (hw' j).2.2.1
    rw [submatrix_mulVec_equiv] at this
    ext1 k
    simpa using congrFun this (e'.symm k)
  · have := (hw' j).2.2.2 (e.symm i)
    rw [submatrix_mulVec_equiv] at this
    simpa using this
  · ext1 i
    have := congrFun hs' (e.symm i)
    simpa [Finset.sum_apply] using this

theorem exists_wedge_eigenvector_expansion (hE : HolomorphicEigenvectorExpansion p) (hD : Diag_Cut p) {μ K : ℝ} {Γ : Finset CC} (T : Matrix (Fin R) (Fin R) (PS 1 CC))
    (c : PS 1 CC) (d ρ : Fin R → PS 1 CC) (ε : ℕ → Fin R → Fin R → PS 1 CC) (hl : LeafAlmostInvariantDescent.Lin io β) (hG : Gen β r)
    (hG1 : Gen β r1) (hdom : Dom p β r) (hr : ∀ i, r i ≤ r1 i) (hμ : 0 < μ) (hω : μ * r 0 < expConvergenceRadius p)
    (hT : ∀ i j, T i j ∈ CharacterSumFunctions β Set.univ r1) (hc : c ∈ CharacterSumFunctions β Set.univ r1) (hd : ∀ i, d i ∈ CharacterSumFunctions β Set.univ r1)
    (hρ : ∀ i, ρ i ∈ CharacterSumFunctions β Set.univ r1) (hv : ∀ i j, ε 0 i j ∈ CharacterSumFunctions β Set.univ r1)
    (h1 : ∀ n i j, MvPowerSeries.X 0 * ε (n + 1) i j = WeightedEulerOperator ![1, 0] (ε n i j) + lgA T c (ε n) i j)
    (h2 : ∀ n, lgK d ρ (ε n))
    (h3 : ∀ (P : Polynomial CC) (B : ℝ), 0 ≤ B → PLe Γ μ P B → ∀ i j,
      HLe β r1 (P.sum fun n a => MvPowerSeries.C a * ε n i j) (K * B)) :
    ∃ (q : ℕ) (w : Fin q → Fin R → Fin R → PS 1 CC) (x : Fin q → CC) (a : Fin q → PS 1 CC),
      (∀ n, a n ∈ CharacterSumFunctions β Set.univ r ∧ (∀ i j, w n i j ∈ CharacterSumFunctions β Set.univ r) ∧ lgK d ρ (w n) ∧
        ∀ i j, WeightedEulerOperator ![1, 0] (w n i j) + lgA T c (w n) i j = MvPowerSeries.C (x n) * MvPowerSeries.X 0 * w n i j) ∧
      ∀ i j, ε 0 i j = ∑ n, a n * w n i j := by
  let S : Subring (PS 1 CC) := characterSumSubring (A' := Set.univ) r1 (m0_Gen_nn hG1)
    (beta_add_of_lin io fun i => (hl.2 i).2) trivial fun _ _ _ _ => trivial
  have hi : ∀ (Q : Prop) [Decidable Q] (f : PS 1 CC), f ∈ S → (if Q then f else 0) ∈ S := fun Q _ f hf => by
    split_ifs
    exacts [hf, zero_mem S]
  obtain ⟨q, w, x, a, hw, hs⟩ := exists_eigenvector_expansion_fintype hE hD (wedgeOperatorMatrix T c) (wedgeConditionMatrix d ρ) (fun n b => ε n b.1 b.2) hl hG hG1 hdom hr hμ hω
    (fun i j => show _ ∈ S from add_mem (add_mem (hi _ _ (hT _ _)) (hi _ _ (hT _ _))) (hi _ _ hc))
    (fun i j => show _ ∈ S from match i with
      | .inl _ => add_mem (hi _ _ (one_mem S)) (hi _ _ (one_mem S))
      | .inr (.inl _) => add_mem (add_mem (hi _ _ (hρ _)) (hi _ _ (hρ _))) (hi _ _ (hρ _))
      | .inr (.inr _) => hi _ _ (hd _))
    (fun i => hv _ _) (fun n b => by rw [wedgeOperatorMatrix_mul]; exact h1 n _ _) (fun n => (wedgeConditionMatrix_mul d ρ _).2 (h2 n))
    (fun P B hB hP b => h3 P B hB hP _ _)
  refine ⟨q, fun n i j => w n (i, j), x, a, fun n => ⟨(hw n).1, fun i j => (hw n).2.1 _,
    (wedgeConditionMatrix_mul d ρ _).1 (hw n).2.2.1, fun i j => ?_⟩, fun i j => ?_⟩
  · have := (hw n).2.2.2 (i, j)
    rwa [wedgeOperatorMatrix_mul] at this
  · simpa [Finset.sum_apply] using congrFun hs (i, j)

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
