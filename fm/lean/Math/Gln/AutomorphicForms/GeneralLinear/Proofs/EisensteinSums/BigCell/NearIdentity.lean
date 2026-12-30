import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.BlockCriterion
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanFactor.BlockBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSectionLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.EisensteinSectionContinuity (cell_data mA mB mC lowerRightSubmatrix m_blocks)
open GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor (blockWeyl_mul_unipotent_mul_eq_fromBlocks s11 s12 s21 s22)

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

def eb {m n : Type} (A : Matrix m n (v.adicCompletion k)) (r : ℝ) : Prop := ∀ a b, ‖A a b‖ ≤ r
section
variable {m n p : Type} [Fintype n]
theorem eb.add {A B : Matrix m n (v.adicCompletion k)} {r} (h : eb A r) (h' : eb B r) : eb (A + B) r := fun a b =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a b) (h' a b))
theorem eb.neg {A : Matrix m n (v.adicCompletion k)} {r} (h : eb A r) : eb (-A) r := fun a b => (norm_neg _).trans_le (h a b)
theorem eb.sub {A B : Matrix m n (v.adicCompletion k)} {r} (h : eb A r) (h' : eb B r) : eb (A - B) r := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem eb.mul {A : Matrix m n (v.adicCompletion k)} {B : Matrix n p (v.adicCompletion k)} {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : eb A r) (h' : eb B s) : eb (A * B) (r * s) := fun a b =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun c _ => norm_mul_le_of_le (h a c) (h' c b)
theorem eb.mono {A : Matrix m n (v.adicCompletion k)} {r s} (h : eb A r) (e : r ≤ s) : eb A s := fun a b => (h a b).trans e
theorem eb.eb_submatrix {m' n' : Type} {A : Matrix m n (v.adicCompletion k)} {r} (h : eb A r) (f : m' → m) (g : n' → n) : eb (A.submatrix f g) r := fun a b => h _ _
theorem entryBound_one₂ {n : Type} [DecidableEq n] : eb (1 : Matrix n n (v.adicCompletion k)) 1 := fun a b => by rw [Matrix.one_apply]; split_ifs <;> simp
end

theorem neu (hb : AdeleComponentProperties k) {n : ℕ} (E : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1) (h : eb E q) :
    ∃ Z : Matrix (Fin n) (Fin n) (v.adicCompletion k), (1 - E) * Z = 1 ∧ Z * (1 - E) = 1 ∧ eb Z 1 ∧ eb (Z - 1) q := by
  have hT : eb (1 - E) 1 := entryBound_one₂.sub (h.mono q1.le)
  set T₀ : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) := of fun a b => ⟨(1 - E) a b, ((hb.nrm v _).1).1 (hT a b)⟩ with hT0
  have e0 : T₀.map (v.adicCompletionIntegers k).subtype = 1 - E := by ext a b; rfl
  have hres : T₀.map (IsLocalRing.residue (v.adicCompletionIntegers k)) = 1 := by
    ext a b
    have hm : (⟨E a b, ((hb.nrm v _).1).1 ((h a b).trans q1.le)⟩ : v.adicCompletionIntegers k) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers k) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨w, hw⟩
      have h1 : E a b * ((w⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k) = 1 := by
        have := congrArg (fun x : v.adicCompletionIntegers k => (x : v.adicCompletion k)) (Units.mul_inv w)
        rw [hw] at this; exact this
      have h2 : ‖((w⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)‖ ≤ 1 := ((hb.nrm v _).1).2 (w⁻¹).val.2
      have h3 : ‖E a b‖ * ‖((w⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)‖ = 1 := by rw [← norm_mul, h1, norm_one]
      nlinarith [norm_nonneg (E a b), h a b, norm_nonneg ((w⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)]
    have e1 : T₀ a b = (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k)) a b - ⟨E a b, ((hb.nrm v _).1).1 ((h a b).trans q1.le)⟩ := by
      apply Subtype.ext
      show (1 - E) a b = _
      rw [Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [Matrix.map_apply, e1, map_sub, (IsLocalRing.residue_eq_zero_iff _).2 hm, sub_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hdet : IsUnit T₀.det := by
    have : IsUnit (IsLocalRing.residue (v.adicCompletionIntegers k) T₀.det) := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hres, det_one]; exact isUnit_one
    exact isUnit_of_map_unit _ _ this
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  set Z := (U⁻¹).val.map (v.adicCompletionIntegers k).subtype with hZ
  have z1 : (1 - E) * Z = 1 := by
    rw [← e0, hZ, ← Matrix.map_mul, ← hU, Units.mul_inv]; simp
  have z2 : Z * (1 - E) = 1 := by
    rw [← e0, hZ, ← Matrix.map_mul, ← hU, Units.inv_mul]; simp
  have z3 : eb Z 1 := fun a b => ((hb.nrm v _).1).2 ((U⁻¹).val a b).2
  refine ⟨Z, z1, z2, z3, ?_⟩
  have : Z - 1 = Z * E := by
    have := z2; rw [Matrix.mul_sub, Matrix.mul_one] at this
    rw [← this]; abel
  rw [this]
  have := z3.mul zero_le_one q0 h
  rwa [one_mul] at this
theorem mem_maximalCompact_of_entryBound_sub_one (hb : AdeleComponentProperties k) (hc : St_cmp) {n : ℕ} (α : GL (Fin n) (v.adicCompletion k)) (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1) (h : eb (α.val - 1) q) : α ∈ KO v n := by
  obtain ⟨Z, z1, _, z3, _⟩ := neu hb (1 - α.val) q q0 q1 (by have := h.neg; rwa [neg_sub] at this)
  rw [sub_sub_cancel] at z1
  have : α.inv = Z := by
    have h2 : α.inv * (α.val * Z) = α.inv := by rw [z1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, α.inv_val, Matrix.one_mul] at h2; exact h2.symm
  rw [(hc k n).ko]
  intro a b
  refine ⟨?_, by rw [this]; exact z3 a b⟩
  have e : α.val = (α.val - 1) + 1 := by abel
  rw [e]; exact ((h.mono q1.le).add entryBound_one₂) a b

variable {i l : ℕ}

theorem loc (hb : AdeleComponentProperties k) (hc : St_cmp) (c : ℝ) (c0 : 0 ≤ c) (c1 : c < 1) (X : Blk (i + l) l → v.adicCompletion k) (hX : ∀ p, ‖X p‖ ≤ c) (t : GL (Fin (i + l)) (v.adicCompletion k)) (ht : eb (t.val - 1) (c ^ 2)) :
    ∃ (u₁ : Blk (i + l) i → v.adicCompletion k) (α : GL (Fin i) (v.adicCompletion k)) (δ : GL (Fin l) (v.adicCompletion k)) (x' : Blk (i + l) l → v.adicCompletion k), wb i l * uni X * t = uni u₁ * bl α δ * wb i l * uni x' ∧
      α ∈ KO v i ∧ eb (α.val - 1) c ∧ δ ∈ KO v l ∧ eb (δ.val - 1) c ∧ ∀ p, ‖x' p‖ ≤ c := by
  have q0 : 0 ≤ c ^ 2 := by positivity
  have qc : c ^ 2 ≤ c := by nlinarith
  have q1 : c ^ 2 < 1 := lt_of_le_of_lt qc c1
  have eX : eb (xm X) c := fun a b => hX _
  have t21 : eb (t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl)) (c ^ 2) := by rw [s21]; exact ht.eb_submatrix _ _
  have t12 : eb (t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr)) (c ^ 2) := by rw [s12]; exact ht.eb_submatrix _ _
  have t22 : eb (1 - t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr)) (c ^ 2) := by rw [s22]; exact (ht.eb_submatrix _ _).neg
  have t11 : eb (t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) - 1) (c ^ 2) := by rw [s11, add_sub_cancel_left]; exact ht.eb_submatrix _ _
  have t22' : eb (t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr)) 1 := by
    have : t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr) = 1 - (1 - t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr)) := by abel
    rw [this]; exact entryBound_one₂.sub (t22.mono q1.le)
  have xt : eb (xm X * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl)) (c ^ 2) := by
    have := eX.mul c0 q0 t21
    exact this.mono (by nlinarith)
  obtain ⟨Z, z1, z2, z3, z4⟩ := neu hb (-((t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) - 1) + xm X * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl))) (c ^ 2) q0 q1 (t11.add xt).neg
  have eC' : 1 - -((t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) - 1) + xm X * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl)) =
      t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) + xm X * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl) := by abel
  rw [eC'] at z1 z2
  set δ : GL (Fin l) (v.adicCompletion k) := ⟨_, Z, z1, z2⟩ with hδ
  obtain ⟨α, hα⟩ := cell_of (wb i l * uni X * t) _ _ δ _ (blockWeyl_mul_unipotent_mul_eq_fromBlocks X t)
  have dD : eb (t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr) + xm X * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr)) c := by
    have := eX.mul c0 zero_le_one t22'
    rw [mul_one] at this
    exact (t12.mono qc).add this
  have zD : eb (Z * (t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr) + xm X * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr))) c := by
    have := z3.mul zero_le_one c0 dD
    rwa [one_mul] at this
  have eδ : eb (δ.val - 1) (c ^ 2) := by
    have : δ.val - 1 = (t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) - 1) + xm X * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl) := by
      show t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) + xm X * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl) - 1 = _
      abel
    rw [this]; exact t11.add xt
  have eα : eb (α.val - 1) (c ^ 2) := by
    obtain ⟨_, _, h3⟩ := cell_data _ _ α δ _ hα
    have b1 := (fromBlocks_inj.1 ((reindex finSumFinEquiv (eC i l)).injective ((m_blocks (wb i l * uni X * t).val).symm.trans (blockWeyl_mul_unipotent_mul_eq_fromBlocks X t))))
    rw [h3, b1.1, b1.2.1, b1.2.2.2]
    have : t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr) - t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl) * (δ.inv * (t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr) + xm X * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr))) - 1 =
        -(1 - t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr)) - t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl) * (Z * (t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr) + xm X * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr))) := by
      have hz : δ.inv = Z := rfl
      rw [hz]; abel
    rw [this]
    refine t22.neg.sub ((t21.mul q0 c0 zD).mono (by nlinarith))
  refine ⟨_, α, δ, _, hα, mem_maximalCompact_of_entryBound_sub_one hb hc α _ q0 q1 eα, eα.mono qc, mem_maximalCompact_of_entryBound_sub_one hb hc δ _ q0 q1 eδ, eδ.mono qc, fun p => ?_⟩
  exact zD _ _

end GeneralLinearForms.Proofs₂.EisensteinSectionLevel
