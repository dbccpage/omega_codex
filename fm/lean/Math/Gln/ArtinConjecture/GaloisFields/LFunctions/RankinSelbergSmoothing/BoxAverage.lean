import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.IteratedIdentity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.ColumnSmoothingIdentity
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_iter
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem Ym_mul_Ym_eq_zero {q q' : ℕ} (hq : m ≤ q) (z w : Fin m → x.K) : ColumnBlockMatrix₂ n q z * ColumnBlockMatrix₂ n q' w = 0 := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  simp only [ColumnBlockMatrix₂, Matrix.of_apply]
  split_ifs with h1 h2 <;> first | (exfalso; omega) | simp

def ColumnBlockSum (n : ℕ) {k : ℕ} (X : Fin k × Fin m → x.K) : Matrix (Fin n) (Fin n) x.K :=
  ∑ i : Fin k, ColumnBlockMatrix₂ n (m + 1 + i.val) (fun c => X (i, c))

theorem Ns_mul_self_eq_zero {k : ℕ} (X : Fin k × Fin m → x.K) : ColumnBlockSum n X * ColumnBlockSum n X = 0 := by
  unfold ColumnBlockSum
  rw [Finset.sum_mul_sum]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Ym_mul_Ym_eq_zero (by omega) _ _

theorem Ym_mul_Ns_eq_zero {q k : ℕ} (hq : m ≤ q) (z : Fin m → x.K) (X : Fin k × Fin m → x.K) : ColumnBlockMatrix₂ n q z * ColumnBlockSum n X = 0 := by
  unfold ColumnBlockSum
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun i _ => Ym_mul_Ym_eq_zero hq _ _

def ColumnBoxUnipotent (n : ℕ) {k : ℕ} (X : Fin k × Fin m → x.K) : x.G n := u1 (ColumnBlockSum n X) (Ns_mul_self_eq_zero X)

theorem Cg_val {k : ℕ} (X : Fin k × Fin m → x.K) : (ColumnBoxUnipotent n X).val = 1 + ColumnBlockSum n X := rfl

theorem continuous_Ym (q : ℕ) : Continuous fun z : Fin m → x.K => ColumnBlockMatrix₂ n q z := continuous_matrix fun i c => by
  simp only [ColumnBlockMatrix₂, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem continuous_Ns {k : ℕ} : Continuous fun X : Fin k × Fin m → x.K => ColumnBlockSum n X := by
  unfold ColumnBlockSum
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_Ym (x := x) (n := n) (m := m) (m + 1 + i.val)).comp
    (f := fun X : Fin k × Fin m → x.K => fun c => X (i, c)) (continuous_pi fun c => continuous_apply _)

theorem Cg_cont {k : ℕ} : Continuous fun X : Fin k × Fin m → x.K => ColumnBoxUnipotent n X := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun X => 1 + ColumnBlockSum n X
    exact continuous_const.add continuous_Ns
  · show Continuous fun X => 1 - ColumnBlockSum n X
    exact continuous_const.sub continuous_Ns

def ColumnBox (x : LocalCorrespondence.LF) (lv : ℕ → ℕ) (k m : ℕ) : Set (Fin k × Fin m → x.K) :=
  {X | ∀ p, ‖X p‖ ≤ (x.q : ℝ) ^ lv p.1.val}

theorem isCompact_columnBox (lv : ℕ → ℕ) (k : ℕ) : IsCompact (ColumnBox x lv k m) := by
  have e : ColumnBox x lv k m = Set.univ.pi fun p : Fin k × Fin m => Metric.closedBall (0 : x.K) ((x.q : ℝ) ^ lv p.1.val) := by
    ext X; simp [ColumnBox]
  rw [e]
  exact isCompact_univ_pi fun p => isCompact_closedBall _ _

theorem columnBoxUnipotent_join {k : ℕ} (X : Fin k × Fin m → x.K) (z : Fin m → x.K) (hc : m ≤ m + 1 + k) :
    ColumnBoxUnipotent n (jn X z) = ColumnBlockUnipotent n hc z * ColumnBoxUnipotent n X := by
  apply Units.ext
  rw [Units.val_mul, Cg_val, Cg_val, Cu_val_eq_one_add_Ym]
  have e : ColumnBlockSum n (jn X z) = ColumnBlockSum n X + ColumnBlockMatrix₂ n (m + 1 + k) z := by
    unfold ColumnBlockSum
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      funext c
      simp [jn]
    · congr 1
      funext c
      simp [jn]
  rw [e, add_mul, one_mul, mul_add, mul_one, Ym_mul_Ns_eq_zero (by omega)]
  abel

theorem jn_mem_box_succ_iff {lv : ℕ → ℕ} {k : ℕ} (X : Fin k × Fin m → x.K) (z : Fin m → x.K) :
    jn X z ∈ ColumnBox x lv (k + 1) m ↔ X ∈ ColumnBox x lv k m ∧ z ∈ VectorClosedBall x m ((x.q : ℝ) ^ lv k) := by
  rw [mem_vectorClosedBall (by positivity)]
  constructor
  · intro h
    refine ⟨fun p => ?_, fun c => ?_⟩
    · have := h (p.1.castSucc, p.2)
      simpa [jn] using this
    · have := h (Fin.last k, c)
      simpa [jn] using this
  · rintro ⟨h1, h2⟩ ⟨i, c⟩
    induction i using Fin.lastCases with
    | last => simpa [jn] using h2 c
    | cast i => simpa [jn] using h1 (i, c)

theorem split_w (D : LocalCorrespondence.Ms x) {l r : ℕ} (F : (Fin (l + 1) × Fin r → x.K) → ℂ)
    (hF : Integrable F (mu D (Fin (l + 1) × Fin r))) :
    ∫ X, F X ∂mu D (Fin (l + 1) × Fin r) = ∫ w, ∫ X, F (jn X w) ∂mu D (Fin l × Fin r) ∂mu D (Fin r) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  let f : Fin r ⊕ (Fin l × Fin r) → Fin (l + 1) × Fin r :=
    Sum.elim (fun c => (Fin.last l, c)) fun t => (t.1.castSucc, t.2)
  have hf : Function.Bijective f := by
    constructor
    · rintro (b | ⟨a, b⟩) (b' | ⟨a', b'⟩) h <;> simp [f, Prod.ext_iff, Fin.ext_iff] at h ⊢ <;> omega
    · rintro ⟨a, b⟩
      induction a using Fin.lastCases with
      | last => exact ⟨.inl b, rfl⟩
      | cast a => exact ⟨.inr (a, b), rfl⟩
  let e := Equiv.ofBijective f hf
  let Φ := (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin r ⊕ (Fin l × Fin r) => x.K).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (l + 1) × Fin r => x.K) e)
  have hΦ : MeasurePreserving Φ ((mu D (Fin r)).prod (mu D (Fin l × Fin r))) (mu D (Fin (l + 1) × Fin r)) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (l + 1) × Fin r => D.dx) e).comp
      (measurePreserving_sumPiEquivProdPi_symm fun _ : Fin r ⊕ (Fin l × Fin r) => D.dx)
  have hj : ∀ w X, Φ (w, X) = jn X w := fun w X => by
    funext t
    obtain ⟨s, rfl⟩ := e.surjective t
    show MeasurableEquiv.piCongrLeft (fun _ : Fin (l + 1) × Fin r => x.K) e _ (e s) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rcases s with b | ⟨a, b⟩
    · show w b = jn X w (Fin.last l, b)
      simp [jn]
    · show X (a, b) = jn X w (a.castSucc, b)
      simp [jn]
  rw [← hΦ.integral_comp', integral_prod]
  · simp only [hj]
  · exact (hΦ.integrable_comp_emb Φ.measurableEmbedding).2 hF

theorem integrable_indicator_box_of_continuous (D : LocalCorrespondence.Ms x) (lv : ℕ → ℕ) {k : ℕ} {f : (Fin k × Fin m → x.K) → ℂ} (hf : Continuous f) :
    Integrable ((ColumnBox x lv k m).indicator f) (mu D (Fin k × Fin m)) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  exact (hf.continuousOn.integrableOn_compact (isCompact_columnBox lv k)).integrable_indicator (isCompact_columnBox lv k).measurableSet

theorem fold_eq (D : LocalCorrespondence.Ms x) (lv : ℕ → ℕ) {W : x.G n → ℂ} (hW : Continuous W) (k : ℕ) (g : x.G n) :
    (List.range k).foldl (fun Ψ i => columnAverage D n m (m + 1 + i) (lv i) Ψ) W g =
      ∫ X, (ColumnBox x lv k m).indicator (fun X => W (g * ColumnBoxUnipotent n X)) X ∂mu D (Fin k × Fin m) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  induction k generalizing g with
  | zero =>
    have e : (fun X : Fin 0 × Fin m → x.K => (ColumnBox x lv 0 m).indicator (fun X => W (g * ColumnBoxUnipotent n X)) X) =
        fun _ => W g := by
      funext X
      rw [Set.indicator_of_mem (fun p => absurd p.1.2 (by omega))]
      congr 1
      have : ColumnBoxUnipotent n X = 1 := by
        apply Units.ext
        rw [Cg_val, Units.val_one]
        simp [ColumnBlockSum]
      rw [this, mul_one]
    rw [e, integral_const]
    simp [Measure.real]
  | succ k ih =>
    have hc : m ≤ m + 1 + k := by omega
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, col_eq D hc]
    simp only [ih]
    rw [← integral_indicator (measurableSet_vectorClosedBall _), split_w D ((ColumnBox x lv (k + 1) m).indicator fun X => W (g * ColumnBoxUnipotent n X))
      (integrable_indicator_box_of_continuous D lv (f := fun X => W (g * ColumnBoxUnipotent n X)) (hW.comp (continuous_const.mul Cg_cont)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ VectorClosedBall x m ((x.q : ℝ) ^ lv k)
    · rw [Set.indicator_of_mem hz]
      refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
      dsimp only
      by_cases hX : X ∈ ColumnBox x lv k m
      · rw [Set.indicator_of_mem hX, Set.indicator_of_mem ((jn_mem_box_succ_iff X z).2 ⟨hX, hz⟩), columnBoxUnipotent_join X z hc, mul_assoc]
      · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (fun h => hX ((jn_mem_box_succ_iff X z).1 h).1)]
    · rw [Set.indicator_of_notMem hz]
      refine (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun X => ?_)).symm
      exact Set.indicator_of_notMem (fun h => hz ((jn_mem_box_succ_iff X z).1 h).2) _

end ArtinGaloisProofs.ColumnSmoothingIdentity
