import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.CosetTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

section loc
variable {v : Pl k}

def In (X : Matrix (Fin n) (Fin n) (v.adicCompletion k)) : Prop := ∀ a b, ‖X a b‖ ≤ 1
def IsLastRowNearIdentity₂ (ε : ℝ) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)) : Prop := ∀ b, ‖(X - 1) (Fin.last m) b‖ ≤ ε

theorem norm_sum_le' (hb : St_bas) {ι : Type} (s : Finset ι) (f : ι → (v.adicCompletion k)) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i ∈ s, ‖f i‖ ≤ ε) : ‖∑ i ∈ s, f i‖ ≤ ε := by
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((((hb k).nrm v _).2.2 _).2).trans (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem in_mul (hb : St_bas) {X Y : Matrix (Fin n) (Fin n) (v.adicCompletion k)} (hX : In X) (hY : In Y) : In (X * Y) := by
  intro a b
  rw [Matrix.mul_apply]
  exact norm_sum_le hb _ _ fun c _ => by rw [norm_mul]; exact mul_le_one₀ (hX a c) (norm_nonneg _) (hY c b)

theorem rw_aux (hb : St_bas) {ε : ℝ} (hε : 0 ≤ ε) {X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)} (hX : IsLastRowNearIdentity₂ ε X) (hY : In Y) (b) :
    ‖((X - 1) * Y) (Fin.last m) b‖ ≤ ε := by
  rw [Matrix.mul_apply]
  exact norm_sum_le' hb _ _ hε fun c _ => by
    rw [norm_mul]; exact (mul_le_mul (hX c) (hY c b) (norm_nonneg _) hε).trans (by rw [mul_one])

theorem rw_mul (hb : St_bas) {ε : ℝ} (hε : 0 ≤ ε) {X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)} (hX : IsLastRowNearIdentity₂ ε X) (hY : In Y) (hY' : IsLastRowNearIdentity₂ ε Y) : IsLastRowNearIdentity₂ ε (X * Y) := by
  intro b
  have e : X * Y - 1 = (X - 1) * Y + (Y - 1) := by rw [Matrix.sub_mul, Matrix.one_mul]; abel
  rw [e, Matrix.add_apply]
  exact ((((hb k).nrm v _).2.2 _).2).trans (max_le (rw_aux hb hε hX hY b) (hY' b))

theorem k1_iff (hc : St_cmp) (M : (Ad k)ˣ) (x : GL (Fin (m + 1)) (v.adicCompletion k)) :
    K1 v M x ↔ In x.val ∧ In (x⁻¹).val ∧ IsLastRowNearIdentity₂ ‖pv v M.val‖ x.val := by
  unfold K1
  rw [(hc k (m + 1)).ko v x]
  exact ⟨fun h => ⟨fun a b => (h.1 a b).1, fun a b => (h.1 a b).2, h.2⟩, fun h => ⟨fun a b => ⟨h.1 a b, h.2.1 a b⟩, h.2.2⟩⟩

theorem k1_one (M : (Ad k)ˣ) : K1 v M (1 : GL (Fin (m + 1)) (v.adicCompletion k)) :=
  ⟨one_mem _, fun b => by simp⟩

theorem k1_mul (hb : St_bas) (hc : St_cmp) (M : (Ad k)ˣ) {x y : GL (Fin (m + 1)) (v.adicCompletion k)} (hx : K1 v M x) (hy : K1 v M y) : K1 v M (x * y) :=
  ⟨mul_mem hx.1 hy.1, by
    rw [k1_iff hc] at hx hy
    exact rw_mul hb (norm_nonneg _) hx.2.2 hy.1 hy.2.2⟩

theorem k1_inv (hb : St_bas) (hc : St_cmp) (M : (Ad k)ˣ) {x : GL (Fin (m + 1)) (v.adicCompletion k)} (hx : K1 v M x) : K1 v M x⁻¹ :=
  ⟨inv_mem hx.1, by
    rw [k1_iff hc] at hx
    intro b
    have e : (x⁻¹).val - 1 = -((x.val - 1) * (x⁻¹).val) := by
      rw [Matrix.sub_mul, Matrix.one_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; abel
    rw [e, Matrix.neg_apply, norm_neg]
    exact rw_aux hb (norm_nonneg _) hx.2.2 hx.2.1 b⟩

theorem norm_det_of_mem_maximalCompact₈ {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ KO v n) : ‖x.val.det‖ = 1 := by
  obtain ⟨x', rfl⟩ := hx
  rw [← map_det]
  have h1 : ∀ u : (v.adicCompletionIntegers k)ˣ, ‖(v.adicCompletionIntegers k).subtype u.val‖ ≤ 1 := fun u => by
    have := u.val.2
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at this
    exact (Valued.toNormedField.norm_le_one_iff).2 this
  set u := GeneralLinearGroup.det x'
  have h2 : ‖(v.adicCompletionIntegers k).subtype u.val‖ * ‖(v.adicCompletionIntegers k).subtype (u⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
  nlinarith [h1 u, h1 u⁻¹, norm_nonneg ((v.adicCompletionIntegers k).subtype u.val), norm_nonneg ((v.adicCompletionIntegers k).subtype (u⁻¹).val)]

theorem mem_doubleCoset_iff_isLastRowNearIdentity (M : (Ad k)ˣ) (j : ℕ) (x : GL (Fin (m + 1)) (v.adicCompletion k)) :
    x ∈ IntegralLastRowDeterminantSet v M j ↔ (In x.val ∧ IsLastRowNearIdentity₂ ‖pv v M.val‖ x.val) ∧ ‖x.val.det‖ = (q v ^ j)⁻¹ := by
  unfold IntegralLastRowDeterminantSet IntegralLastRowIndicator
  rw [Set.mem_ofPred_eq]
  refine and_congr_left fun _ => ?_
  have : (∀ b, ‖x.val (Fin.last m) b - if b = Fin.last m then 1 else 0‖ ≤ ‖pv v M.val‖) ↔ IsLastRowNearIdentity₂ ‖pv v M.val‖ x.val := by
    refine forall_congr' fun b => ?_
    rw [Matrix.sub_apply, Matrix.one_apply]
    simp only [eq_comm]
  rw [← this]
  unfold In
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · exact ⟨fun e => absurd rfl e, fun e => absurd e h⟩

theorem mirahoric_mul_mem_doubleCoset (hb : St_bas) (hc : St_cmp) (M : (Ad k)ˣ) (j : ℕ) {κ x : GL (Fin (m + 1)) (v.adicCompletion k)} (hκ : K1 v M κ) (hx : x ∈ IntegralLastRowDeterminantSet v M j) : κ * x ∈ IntegralLastRowDeterminantSet v M j := by
  have hd := norm_det_of_mem_maximalCompact₈ hκ.1
  rw [k1_iff hc] at hκ
  rw [mem_doubleCoset_iff_isLastRowNearIdentity] at hx ⊢
  refine ⟨⟨in_mul hb hκ.1 hx.1.1, rw_mul hb (norm_nonneg _) hκ.2.2 hx.1.1 hx.1.2⟩, ?_⟩
  rw [Units.val_mul, Matrix.det_mul, norm_mul, hd, one_mul, hx.2]

end loc

end GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
