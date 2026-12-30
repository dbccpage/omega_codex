import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.WhittakerIntegralRows

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergWhittakerCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem norm_lastRow_mul_integralGL_le_one_iff (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) {v : Pl k} (Mt : MatApi (v.adicCompletion k) m) (a κ : GL (Fin m) (v.adicCompletion k))
    (hκ : κ ∈ KO v m) : (∀ i, ‖lastRow₄ (a * κ) i‖ ≤ 1) ↔ ∀ i, ‖lastRow₄ a i‖ ≤ 1 :=
  ⟨fun h i => by
    have := norm_lastRow_mul_integralGL_le_one B C Mt (a * κ) κ⁻¹ (inv_mem hκ) h i
    rwa [mul_inv_cancel_right] at this, norm_lastRow_mul_integralGL_le_one B C Mt a κ hκ⟩

def cl (v : Pl k) (c : v.adicCompletion k) (r : Fin m → v.adicCompletion k) : Prop := ∀ i, ‖c * (r i - lastRow₄ 1 i)‖ ≤ 1

theorem lastRow_localComponent (Mt : MatApi (Ad k) m) (v : Pl k) (g : G k m) : lastRow₄ (gv v g) = pv v ∘ lastRow₄ g := ((Mt.map _ (pv v)).2.2.2 g).1
theorem lastRow_infiniteComponent (Mt : MatApi (Ad k) m) (g : G k m) : lastRow₄ (glInfiniteComponent g) = pinf ∘ lastRow₄ g := ((Mt.map _ pinf).2.2.2 g).1

theorem cut_iff (Mt : MatApi (Ad k) m) (M' : (Ad k)ˣ) (g : G k m) :
    cut M' (lastRow₄ g) ↔ ∀ v, cl v (pv v (M'⁻¹).val) (lastRow₄ (gv v g)) := by
  unfold cut IsIntegralAdele₂ cl
  rw [forall_comm]
  refine forall_congr' fun v => forall_congr' fun i => ?_
  rw [map_mul, map_sub, lastRow_localComponent Mt]
  have : pv v (lastRow₄ (1 : G k m) i) = lastRow₄ (1 : GL (Fin m) (v.adicCompletion k)) i := by
    have := congrFun (lastRow_localComponent Mt v 1) i
    rw [map_one] at this; exact this.symm
  rw [this]; rfl

theorem one_int (_B : AdeleComponentProperties k) (hm : 0 < m) (v : Pl k) (i : Fin m) :
    lastRow₄ (1 : GL (Fin m) (v.adicCompletion k)) i ∈ v.adicCompletionIntegers k := by
  rw [lastRow_one_apply_eq_ite hm]; split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem cl_iff (B : AdeleComponentProperties k) (hm : 0 < m) (v : Pl k) {c : v.adicCompletion k} (hc : ‖c‖ = 1) (r : Fin m → v.adicCompletion k) :
    cl v c r ↔ ∀ i, ‖r i‖ ≤ 1 := by
  refine forall_congr' fun i => ?_
  rw [norm_mul, hc, one_mul, (B.nrm v _).1, (B.nrm v _).1, sub_eq_add_neg, add_mem_cancel_right (neg_mem (one_int B hm v i))]

theorem norm_inv_one {v : Pl k} {M' : (Ad k)ˣ} (h : ‖pv v M'.val‖ = 1) : ‖pv v (M'⁻¹).val‖ = 1 := by
  have e : pv v (M'⁻¹).val * pv v M'.val = 1 := by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have := congrArg norm e
  rwa [norm_mul, h, mul_one, norm_one] at this

theorem unif_le (B : AdeleComponentProperties k) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (j : ℤ) : ‖((ϖ ^ j : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ≤ 1 ↔ 0 ≤ j := by
  unfold Unif at hϖ
  rw [(B.nrm v _).1, HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul,
    ← WithZero.exp_zero, WithZero.exp_le_exp]
  simp

theorem norm_lastRow_dg_le_one_iff_lst_nonneg (B : AdeleComponentProperties k) (hm : 0 < m) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (l : Fin m → ℤ) :
    (∀ i, ‖lastRow₄ (dg fun j => ϖ ^ l j) i‖ ≤ 1) ↔ 0 ≤ lastEntry l := by
  have e : lastRow₄ (dg fun j => ϖ ^ l j) = fun j => ((ϖ ^ l ⟨m - 1, by omega⟩ : (v.adicCompletion k)ˣ) : v.adicCompletion k) * lastRow₄ 1 j := by
    have := lastRow_diagonalGL_mul hm (fun j => ϖ ^ l j) 1
    rwa [mul_one] at this
  rw [e, lastEntry_eq_of_pos hm, ← unif_le B hϖ]
  constructor
  · intro h
    have := h ⟨m - 1, by omega⟩
    beta_reduce at this
    rwa [lastRow_one_last_eq_one hm, mul_one] at this
  · intro h i
    show ‖_ * _‖ ≤ 1
    rw [lastRow_one_apply_eq_ite hm]; split_ifs
    · rwa [mul_one]
    · simp

theorem cut_lastRow_mul_near_iff (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (Mt : St_mat) (hm : 0 < m) {S : Set (Pl k)} {M' : (Ad k)ˣ} (hM : IsModulus₂ S M') {y g : G k m}
    (hy : Near Sᶜ 0 1 y) : cut M' (lastRow₄ (g * y)) ↔ cut M' (lastRow₄ g) := by
  rw [cut_iff (Mt _ _), cut_iff (Mt _ _)]
  refine forall_congr' fun v => ?_
  rw [map_mul]
  by_cases hv : v ∈ S
  · rw [hy.2.1 v (by simpa using hv), mul_one]
  · rw [cl_iff B hm v (norm_inv_one (hM.2.2 v hv)), cl_iff B hm v (norm_inv_one (hM.2.2 v hv))]
    exact norm_lastRow_mul_integralGL_le_one_iff B C (Mt _ _) _ _ (hy.2.2 v).1

theorem row_fin (Mt : St_mat) (hm : 0 < m) (t : Fin m → (Ad k)ˣ) (u : Pl k) (ht : pv u (t ⟨m - 1, by omega⟩).val = 1) (a g : G k m) :
    lastRow₄ (gv u (dg t * a * g)) = lastRow₄ (gv u a * gv u g) := by
  rw [mul_assoc, map_mul]
  have : gv u (dg t) = dg fun i => Units.map (pv u).toMonoidHom (t i) := ((Mt _ _).map _ (pv u)).2.2.1 t
  rw [this, lastRow_diagonalGL_mul hm, map_mul]; funext j
  show pv u _ * _ = _
  rw [ht, one_mul]

theorem row_inf (C : AdelicGLComponentProperties k m) (Mt : St_mat) (hm : 0 < m) (t : Fin m → (Ad k)ˣ) (ht : pinf (t ⟨m - 1, by omega⟩).val = 1) (a g : G k m)
    (ha : glInfiniteComponent a = 1) : lastRow₄ (glInfiniteComponent (dg t * a * g)) = lastRow₄ (glInfiniteComponent g) := by
  rw [mul_assoc, map_mul]
  have : glInfiniteComponent (dg t) = dg fun i => Units.map pinf.toMonoidHom (t i) := ((Mt _ _).map _ pinf).2.2.1 t
  rw [this, lastRow_diagonalGL_mul hm, map_mul, ha, one_mul]; funext j
  show pinf (k := k) _ * _ = _
  rw [ht, one_mul]

theorem cut_whittaker (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (Mt : St_mat) (hm : 0 < m) {S : Set (Pl k)} {M' : (Ad k)ˣ} (hM : IsModulus₂ S M') {v : Pl k}
    (hv : v ∉ S) {g : G k m} (hg : gv v g ∈ KO v m) (t : Fin m → (Ad k)ˣ) (ht : t ⟨m - 1, by omega⟩ = 1) {ϖ : (v.adicCompletion k)ˣ}
    (hϖ : Unif v ϖ) (l : Fin m → ℤ) :
    cut M' (lastRow₄ (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g)) ↔ 0 ≤ lastEntry l ∧ cut M' (lastRow₄ g) := by
  rw [cut_iff (Mt _ _), cut_iff (Mt _ _)]
  have hr : ∀ u, lastRow₄ (gv u (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g)) = lastRow₄ (gv u (finitePlaceEmbedding v (dg fun j => ϖ ^ l j)) * gv u g) :=
    fun u => row_fin Mt hm t u (by rw [ht]; simp) _ _
  have hc := norm_inv_one (hM.2.2 v hv)
  have key : cl v (pv v (M'⁻¹).val) (lastRow₄ (gv v (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g))) ↔ 0 ≤ lastEntry l := by
    rw [hr, (C.jF v _).2.1, cl_iff B hm v hc, norm_lastRow_mul_integralGL_le_one_iff B C (Mt _ _) _ _ hg, norm_lastRow_dg_le_one_iff_lst_nonneg B hm hϖ]
  have keyg : cl v (pv v (M'⁻¹).val) (lastRow₄ (gv v g)) := by
    rw [cl_iff B hm v hc]
    have := (norm_lastRow_mul_integralGL_le_one_iff B C (Mt _ _) 1 _ hg).2 fun i => (B.nrm v _).1.2 (one_int B hm v i)
    rwa [one_mul] at this
  constructor
  · intro H
    refine ⟨key.1 (H v), fun u => ?_⟩
    by_cases e : u = v
    · rw [e]; exact keyg
    · have := H u
      rwa [hr, (C.jF v _).2.2 u e, one_mul] at this
  · rintro ⟨h0, H⟩ u
    by_cases e : u = v
    · rw [e]; exact key.2 h0
    · rw [hr, (C.jF v _).2.2 u e, one_mul]; exact H u
end GeneralLinearForms.Proofs₂.RankinSelbergWhittakerCutoff
