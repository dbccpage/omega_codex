import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.SeparatedSystems

namespace AbsoluteGrothendieck.W72.SplittingComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {ι : Type} [Fintype ι]
  [DecidableEq ι] {r : ℝ}

def EntriesConvergeOn (r : ℝ) (M : Matrix ι ι (PowerSeries CC)) : Prop := ∀ k l, Conv r (M k l)

theorem entriesConvergeOn_mul (hr : 0 ≤ r) {A B : Matrix ι ι (PowerSeries CC)} (hA : EntriesConvergeOn r A) (hB : EntriesConvergeOn r B) : EntriesConvergeOn r (A * B) :=
  fun k l => by rw [Matrix.mul_apply]; exact conv_sum hr _ _ fun j _ => conv_mul hr (hA _ _) (hB _ _)
theorem entriesConvergeOn_add (hr : 0 ≤ r) {A B : Matrix ι ι (PowerSeries CC)} (hA : EntriesConvergeOn r A) (hB : EntriesConvergeOn r B) : EntriesConvergeOn r (A + B) :=
  fun k l => conv_add hr (hA k l) (hB k l)
theorem entriesConvergeOn_sub (hr : 0 ≤ r) {A B : Matrix ι ι (PowerSeries CC)} (hA : EntriesConvergeOn r A) (hB : EntriesConvergeOn r B) : EntriesConvergeOn r (A - B) :=
  fun k l => conv_sub hr (hA k l) (hB k l)
theorem entriesConvergeOn_neg {A : Matrix ι ι (PowerSeries CC)} (hA : EntriesConvergeOn r A) : EntriesConvergeOn r (-A) := fun k l => conv_neg (hA k l)
theorem entriesConvergeOn_entrywiseDerivative (hr : 0 < r) {A : Matrix ι ι (PowerSeries CC)} (hA : EntriesConvergeOn r A) : EntriesConvergeOn r (entrywiseDerivative A) :=
  fun k l => conv_deriv hr (hA k l)
theorem MC_constDiagonalMatrix (l0 : ι → CC) : EntriesConvergeOn r (constDiagonalMatrix l0 : Matrix ι ι (PowerSeries CC)) := fun k l => by
  unfold constDiagonalMatrix; rw [Matrix.diagonal_apply]; split_ifs
  · exact conv_C _
  · exact conv_zero

theorem exists_bd_of_entriesConvergeOn {M : Matrix ι ι (PowerSeries CC)} (h : EntriesConvergeOn r M) : ∃ C : ℝ, 0 < C ∧ ∀ k l, Bd r C (M k l) := by
  choose c hc hb using fun q : ι × ι => conv_bd (h q.1 q.2)
  refine ⟨1 + ∑ q, c q, by have := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => (hc q).le; linarith,
    fun k l => bd_mono (hb (k, l)) ?_⟩
  have := Finset.single_le_sum (fun q _ => (hc q).le) (Finset.mem_univ (k, l))
  linarith

theorem bd_matrix_mul (hr : 0 ≤ r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : Matrix ι ι (PowerSeries CC)}
    (hA : ∀ k l, Bd r a (A k l)) (hB : ∀ k l, Bd r b (B k l)) (k l : ι) : Bd r (a * b) ((A * B) k l) := by
  rw [Matrix.mul_apply]
  exact bd_sum hr (mul_nonneg ha hb) _ _ fun j _ => bd_mul hr (hA _ _) (hB _ _)

theorem bd_constDiagonalMatrix {c : ℝ} (hc : 0 ≤ c) (l0 : ι → CC) (h : ∀ k, ‖l0 k‖ ≤ c) (k l : ι) :
    Bd r c ((constDiagonalMatrix l0 : Matrix ι ι (PowerSeries CC)) k l) := by
  unfold constDiagonalMatrix; rw [Matrix.diagonal_apply]; split_ifs
  · exact bd_mono (bd_C _) (h k)
  · exact bd_zero hc

theorem exists_eq_X_smul_of_constantCoeff_eq_zero (M : Matrix ι ι (PowerSeries CC)) (h : ∀ k l, PowerSeries.constantCoeff (M k l) = 0) :
    ∃ F : Matrix ι ι (PowerSeries CC), M = (PowerSeries.X : PowerSeries CC) • F := by
  choose F hF using fun q : ι × ι => PowerSeries.X_dvd_iff.mpr (h q.1 q.2)
  exact ⟨Matrix.of fun k l => F (k, l), Matrix.ext fun k l => by
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; exact hF (k, l)⟩

end

section
variable {CC : Type} [Field CC] {n R : ℕ}

theorem cc_card (P : Fin R → Prop) [DecidablePred P] :
    (Finset.univ.filter fun k : Fin n × Fin R => P k.2).card = n * (Finset.univ.filter P).card := by
  rw [show (Finset.univ.filter fun k : Fin n × Fin R => P k.2) = (Finset.univ : Finset (Fin n)) ×ˢ
      Finset.univ.filter P by ext ⟨b, i⟩; simp, Finset.card_product, Finset.card_univ, Fintype.card_fin]

theorem cc_set (hn : 0 < n) (P : Fin R → Prop) [DecidablePred P] (Y : Matrix (Fin R) (Fin n × Fin R) CC)
    (v0 : Fin R → Fin R → CC) (hY : ∀ b i, (fun u => Y u (b, i)) = v0 i) :
    {v : Fin R → CC | ∃ k ∈ Finset.univ.filter (fun k : Fin n × Fin R => P k.2), v = fun u => Y u k} =
      {v | ∃ i, P i ∧ v = v0 i} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨b, i⟩, hP, rfl⟩
    exact ⟨i, hP, hY b i⟩
  · rintro ⟨i, hP, rfl⟩
    exact ⟨(⟨0, hn⟩, i), hP, (hY _ i).symm⟩

end
end
end AbsoluteGrothendieck.W72.SplittingComparison
