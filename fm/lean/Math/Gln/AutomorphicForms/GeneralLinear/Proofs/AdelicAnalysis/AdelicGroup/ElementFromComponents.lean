import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.MatrixEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicGroupComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem f_cont (B : AdeleComponentProperties k) : Continuous (glInfiniteComponent (k := k) (n := n)) ∧ Continuous (jE (k := k) (n := n)) ∧
    ∀ v : Pl k, Continuous (gv (n := n) v) :=
  ⟨cont_map _ B.cont.1, cont_emb _ B.cont.2.1, fun v => cont_map _ (B.cont.2.2 v).1⟩

theorem infiniteEmbeddingGL_val_apply (y : GL (Fin n) (EE k)) (a b) :
    (jE y : G k n).val a b = (1 : Matrix (Fin n) (Fin n) (Ad k)) a b + infiniteInclusion ((y.val - 1) a b) := rfl
theorem finiteEmbeddingGL_val_apply (v : Pl k) (y : GL (Fin n) (v.adicCompletion k)) (a b) :
    (finitePlaceEmbedding v y : G k n).val a b = (1 : Matrix (Fin n) (Fin n) (Ad k)) a b + ev v ((y.val - 1) a b) := rfl

theorem components_infiniteEmbeddingGL (B : AdeleComponentProperties k) (y : GL (Fin n) (EE k)) : glInfiniteComponent (jE y : G k n) = y ∧ ∀ v, gv v (jE y : G k n) = 1 := by
  refine ⟨Units.ext (Matrix.ext fun a b => ?_), fun v => Units.ext (Matrix.ext fun a b => ?_)⟩
  · rw [infiniteComponent_val_apply, infiniteEmbeddingGL_val_apply, map_add, (B.infiniteEmbeddingComponents _).1, Matrix.sub_apply]
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  · rw [localComponent_val_apply₂, infiniteEmbeddingGL_val_apply, map_add, (B.infiniteEmbeddingComponents _).2 v]
    rw [Matrix.one_apply, Units.val_one, Matrix.one_apply]; split_ifs <;> simp

theorem components_finiteEmbeddingGL (B : AdeleComponentProperties k) (v : Pl k) (y : GL (Fin n) (v.adicCompletion k)) :
    glInfiniteComponent (finitePlaceEmbedding v y : G k n) = 1 ∧ gv v (finitePlaceEmbedding v y : G k n) = y ∧ ∀ w ≠ v, gv w (finitePlaceEmbedding v y : G k n) = 1 := by
  refine ⟨Units.ext (Matrix.ext fun a b => ?_), Units.ext (Matrix.ext fun a b => ?_), fun w hw => Units.ext (Matrix.ext fun a b => ?_)⟩
  · rw [infiniteComponent_val_apply, finiteEmbeddingGL_val_apply, map_add, (B.ev v _).1]
    rw [Matrix.one_apply, Units.val_one, Matrix.one_apply]; split_ifs <;> simp
  · rw [localComponent_val_apply₂, finiteEmbeddingGL_val_apply, map_add, (B.ev v _).2.1, Matrix.sub_apply]
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  · rw [localComponent_val_apply₂, finiteEmbeddingGL_val_apply, map_add, (B.ev v _).2.2 w hw]
    rw [Matrix.one_apply, Units.val_one, Matrix.one_apply]; split_ifs <;> simp

theorem f_ae (B : AdeleComponentProperties k) (g : G k n) : ∀ᶠ v in cofinite, gv v g ∈ KO v n := by
  have h : ∀ᶠ v in cofinite, ∀ a b, ‖pv v (g.val a b)‖ ≤ 1 ∧ ‖pv v (g.inv a b)‖ ≤ 1 := by
    simp only [Filter.eventually_all]
    exact fun a b => (B.ae _).and (B.ae _)
  filter_upwards [h] with v hv using (mem_integralGL_iff_norm_entries_le_one₂ B v _).2 hv

theorem f_ex (B : AdeleComponentProperties k) (e : GL (Fin n) (EE k)) (f : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k))
    (hf : ∀ᶠ v in cofinite, f v ∈ KO v n) : ∃ g : G k n, glInfiniteComponent g = e ∧ ∀ v, gv v g = f v := by
  have hx : ∀ a b, ∃ x : Ad k, pinf x = e.val a b ∧ ∀ v, pv v x = (f v).val a b := fun a b =>
    B.ex _ _ (by filter_upwards [hf] with v hv using ((mem_integralGL_iff_norm_entries_le_one₂ B v (f v)).1 hv a b).1)
  have hw : ∀ a b, ∃ x : Ad k, pinf x = e.inv a b ∧ ∀ v, pv v x = (f v).inv a b := fun a b =>
    B.ex _ _ (by filter_upwards [hf] with v hv using ((mem_integralGL_iff_norm_entries_le_one₂ B v (f v)).1 hv a b).2)
  choose X hX0 hXv using hx
  choose W hW0 hWv using hw
  have mX0 : (of X).map pinf = e.val := Matrix.ext fun a b => by exact hX0 a b
  have mW0 : (of W).map pinf = e.inv := Matrix.ext fun a b => by exact hW0 a b
  have mXv : ∀ v, (of X).map (pv v) = (f v).val := fun v => Matrix.ext fun a b => by exact hXv a b v
  have mWv : ∀ v, (of W).map (pv v) = (f v).inv := fun v => Matrix.ext fun a b => by exact hWv a b v
  have e1 : of X * of W = 1 := adelic_matrix_ext B (by rw [Matrix.map_mul, mX0, mW0, e.val_inv, Matrix.map_one _ (map_zero _) (map_one _)])
    fun v => by rw [Matrix.map_mul, mXv, mWv, (f v).val_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have e2 : of W * of X = 1 := adelic_matrix_ext B (by rw [Matrix.map_mul, mX0, mW0, e.inv_val, Matrix.map_one _ (map_zero _) (map_one _)])
    fun v => by rw [Matrix.map_mul, mXv, mWv, (f v).inv_val, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨⟨of X, of W, e1, e2⟩, Units.ext mX0, fun v => Units.ext (mXv v)⟩

end GeneralLinearForms.Proofs₂.AdelicGroupComponents
