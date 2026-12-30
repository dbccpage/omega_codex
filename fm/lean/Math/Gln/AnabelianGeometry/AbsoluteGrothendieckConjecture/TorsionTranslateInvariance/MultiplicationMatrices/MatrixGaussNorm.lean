import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.ExponentialBound

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {n : ℕ} {r c c' δ : ℝ}

def MatrixGaussNormLe (r c : ℝ) (m : Matrix (Fin n) (Fin n) (PowerSeries CC)) : Prop := ∀ a b, Bd r c (m a b)
def MatrixConvergesOn (r : ℝ) (m : Matrix (Fin n) (Fin n) (PowerSeries CC)) : Prop := ∀ a b, Conv r (m a b)

variable {m m' A A' B B' : Matrix (Fin n) (Fin n) (PowerSeries CC)}

theorem matrixBound_mono (h : MatrixGaussNormLe r c m) (hc : c ≤ c') : MatrixGaussNormLe r c' m := fun a b => bd_mono (h a b) hc
theorem matrixBound_zero₂ (hc : 0 ≤ c) : MatrixGaussNormLe r c (0 : Matrix (Fin n) (Fin n) (PowerSeries CC)) :=
  fun _ _ => bd_zero hc
theorem matrixBound_add₂ (hr : 0 ≤ r) (h : MatrixGaussNormLe r c m) (h' : MatrixGaussNormLe r c m') : MatrixGaussNormLe r c (m + m') :=
  fun a b => bd_add hr (h a b) (h' a b)
theorem matrixBound_sub (hr : 0 ≤ r) (h : MatrixGaussNormLe r c m) (h' : MatrixGaussNormLe r c m') : MatrixGaussNormLe r c (m - m') :=
  fun a b => bd_sub hr (h a b) (h' a b)
theorem matrixBound_mul₂ (hr : 0 ≤ r) (hc : 0 ≤ c) (hc' : 0 ≤ c') (h : MatrixGaussNormLe r c m) (h' : MatrixGaussNormLe r c' m') :
    MatrixGaussNormLe r (c * c') (m * m') := fun a b => by
  rw [Matrix.mul_apply]
  exact bd_sum hr (mul_nonneg hc hc') _ _ fun j _ => bd_mul hr (h a j) (h' j b)
theorem matrixBound_one₂ : MatrixGaussNormLe r 1 (1 : Matrix (Fin n) (Fin n) (PowerSeries CC)) := fun a b => by
  rw [Matrix.one_apply]
  split_ifs
  · exact bd_one
  · exact bd_zero zero_le_one
theorem matrixBound_pow₂ (hr : 0 ≤ r) (hc : 0 ≤ c) (h : MatrixGaussNormLe r c m) (k : ℕ) : MatrixGaussNormLe r (c ^ k) (m ^ k) := by
  induction k with
  | zero => simpa using (matrixBound_one₂ : MatrixGaussNormLe r 1 (1 : Matrix (Fin n) (Fin n) (PowerSeries CC)))
  | succ k ih => rw [pow_succ, pow_succ]; exact matrixBound_mul₂ hr (pow_nonneg hc k) hc ih h

theorem MB_mul_sub_mul (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hA' : MatrixGaussNormLe r 1 A') (hB : MatrixGaussNormLe r 1 B)
    (hA : MatrixGaussNormLe r δ (A - A')) (hB' : MatrixGaussNormLe r δ (B - B')) : MatrixGaussNormLe r δ (A * B - A' * B') := by
  have e : A * B - A' * B' = (A - A') * B + A' * (B - B') := by
    rw [sub_mul, mul_sub]; abel
  rw [e]
  refine matrixBound_add₂ hr ?_ ?_
  · simpa using matrixBound_mul₂ hr hδ zero_le_one hA hB
  · simpa using matrixBound_mul₂ hr zero_le_one hδ hA' hB'

theorem matrixBound_pow_sub_pow (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hA : MatrixGaussNormLe r 1 A) (hA' : MatrixGaussNormLe r 1 A') (hd : MatrixGaussNormLe r δ (A - A'))
    (k : ℕ) : MatrixGaussNormLe r δ (A ^ k - A' ^ k) := by
  induction k with
  | zero => simpa using (matrixBound_zero₂ hδ : MatrixGaussNormLe r δ (0 : Matrix (Fin n) (Fin n) (PowerSeries CC)))
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact MB_mul_sub_mul hr hδ (by simpa using matrixBound_pow₂ hr zero_le_one hA' k) hA ih hd

theorem matrixBound_list_prod {h : ℕ} (hr : 0 ≤ r) (cs : Fin h → ℝ) (hc : ∀ i, 0 ≤ cs i)
    (A : Fin h → Matrix (Fin n) (Fin n) (PowerSeries CC)) (hA : ∀ i, MatrixGaussNormLe r (cs i) (A i)) :
    MatrixGaussNormLe r (∏ i, cs i) (List.ofFn A).prod := by
  induction h with
  | zero => simpa using (matrixBound_one₂ : MatrixGaussNormLe r 1 (1 : Matrix (Fin n) (Fin n) (PowerSeries CC)))
  | succ h ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    exact matrixBound_mul₂ hr (hc 0) (Finset.prod_nonneg fun i _ => hc i.succ) (hA 0)
      (ih (fun i => cs i.succ) (fun i => hc i.succ) (fun i => A i.succ) (fun i => hA i.succ))

theorem matrixBound_list_prod_sub {h : ℕ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (A A' : Fin h → Matrix (Fin n) (Fin n) (PowerSeries CC))
    (hA : ∀ i, MatrixGaussNormLe r 1 (A i)) (hA' : ∀ i, MatrixGaussNormLe r 1 (A' i)) (hd : ∀ i, MatrixGaussNormLe r δ (A i - A' i)) :
    MatrixGaussNormLe r δ ((List.ofFn A).prod - (List.ofFn A').prod) := by
  induction h with
  | zero => simpa using (matrixBound_zero₂ hδ : MatrixGaussNormLe r δ (0 : Matrix (Fin n) (Fin n) (PowerSeries CC)))
  | succ h ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    refine MB_mul_sub_mul hr hδ (hA' 0) ?_ (hd 0)
      (ih (fun i => A i.succ) (fun i => A' i.succ) (fun i => hA i.succ) (fun i => hA' i.succ) (fun i => hd i.succ))
    simpa using matrixBound_list_prod hr (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun i => A i.succ) (fun i => hA i.succ)

theorem mc_add (hr : 0 ≤ r) (h : MatrixConvergesOn r m) (h' : MatrixConvergesOn r m') : MatrixConvergesOn r (m + m') :=
  fun a b => conv_add hr (h a b) (h' a b)
theorem mc_sub (hr : 0 ≤ r) (h : MatrixConvergesOn r m) (h' : MatrixConvergesOn r m') : MatrixConvergesOn r (m - m') :=
  fun a b => conv_sub hr (h a b) (h' a b)
theorem mc_mul (hr : 0 ≤ r) (h : MatrixConvergesOn r m) (h' : MatrixConvergesOn r m') : MatrixConvergesOn r (m * m') := fun a b => by
  rw [Matrix.mul_apply]; exact conv_sum hr _ _ fun j _ => conv_mul hr (h a j) (h' j b)
theorem mc_one : MatrixConvergesOn r (1 : Matrix (Fin n) (Fin n) (PowerSeries CC)) := fun a b => by
  rw [Matrix.one_apply]; split_ifs
  · exact conv_one
  · exact conv_zero
theorem mc_pow (hr : 0 ≤ r) (h : MatrixConvergesOn r m) (k : ℕ) : MatrixConvergesOn r (m ^ k) := by
  induction k with
  | zero => simpa using (mc_one : MatrixConvergesOn r (1 : Matrix (Fin n) (Fin n) (PowerSeries CC)))
  | succ k ih => rw [pow_succ]; exact mc_mul hr ih h
theorem mc_prod {h : ℕ} (hr : 0 ≤ r) (A : Fin h → Matrix (Fin n) (Fin n) (PowerSeries CC))
    (hA : ∀ i, MatrixConvergesOn r (A i)) : MatrixConvergesOn r (List.ofFn A).prod := by
  induction h with
  | zero => simpa using (mc_one : MatrixConvergesOn r (1 : Matrix (Fin n) (Fin n) (PowerSeries CC)))
  | succ h ih =>
    rw [List.ofFn_succ, List.prod_cons]
    exact mc_mul hr (hA 0) (ih (fun i => A i.succ) (fun i => hA i.succ))
end

end
end AbsoluteGrothendieck.W72.Mult
