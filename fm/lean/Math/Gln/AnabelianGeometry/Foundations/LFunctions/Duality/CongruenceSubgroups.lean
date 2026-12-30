import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Derivations
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.MatrixNorm

noncomputable section
open Matrix
namespace PadicSections.G.MatrixCongruenceSubgroups
open FunctionFieldLanglands FunctionFieldLanglands.ProductFormulaTraceTheory
variable {l : ℕ} [Fact l.Prime] {d : ℕ}

theorem eig {A : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)} {b : PadicAlgClosure₃ l} (h : b ∈ A.charpoly.roots) :
    ∃ v : Fin d → PadicAlgClosure₃ l, v ≠ 0 ∧ A.mulVec v = b • v := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, ← Matrix.charpoly_toLin',
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  exact ⟨v, hv.2, hv.apply_eq_smul⟩

def MatrixEntriesNormLe₃ (r : ℝ) (X : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)) : Prop := ∀ i j, ‖X i j‖ ≤ r

variable {r s : ℝ} {X Y : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)}
theorem MatrixEntriesNormLe₃.mono (h : MatrixEntriesNormLe₃ r X) (hr : r ≤ s) : MatrixEntriesNormLe₃ s X := fun i j => (h i j).trans hr
theorem MatrixEntriesNormLe₃.add (h : MatrixEntriesNormLe₃ r X) (h' : MatrixEntriesNormLe₃ r Y) : MatrixEntriesNormLe₃ r (X + Y) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem MatrixEntriesNormLe₃.mul (h : MatrixEntriesNormLe₃ r X) (h' : MatrixEntriesNormLe₃ s Y) : MatrixEntriesNormLe₃ (r * s) (X * Y) := fun i j => by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h i j)
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr ((norm_nonneg _).trans (h' i j))) fun k _ => ?_
  rw [norm_mul]; exact mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr
theorem MatrixEntriesNormLe₃.tr (h : MatrixEntriesNormLe₃ r X) (hr : 0 ≤ r) : ‖X.trace‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun k _ => h k k
theorem MatrixEntriesNormLe₃.smul (h : MatrixEntriesNormLe₃ r X) (c : PadicAlgClosure₃ l) : MatrixEntriesNormLe₃ (‖c‖ * r) (c • X) := fun i j => by
  rw [Matrix.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)

theorem MatrixEntriesNormLe₃.root (h : MatrixEntriesNormLe₃ r (X - 1)) {b : PadicAlgClosure₃ l} (hb : b ∈ X.charpoly.roots) (hr : 0 ≤ r) : ‖b - 1‖ ≤ r := by
  obtain ⟨v, h0, hv⟩ := eig hb
  have e : (b - 1) • v = (X - 1).mulVec v := by rw [Matrix.sub_mulVec, hv, Matrix.one_mulVec, sub_smul, one_smul]
  have : ‖(b - 1) • v‖ ≤ r * ‖v‖ := by
    rw [e, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    show ‖∑ k, (X - 1) i k * v k‖ ≤ _
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
    rw [norm_mul]; exact mul_le_mul (h i k) (norm_le_pi_norm v k) (norm_nonneg _) hr
  rw [norm_smul] at this
  exact le_of_mul_le_mul_right this (norm_pos_iff.2 h0)

theorem MatrixEntriesNormLe₃.pw (h : MatrixEntriesNormLe₃ r X) (h0 : 0 ≤ r) (h1 : r ≤ 1) (m : ℕ) : MatrixEntriesNormLe₃ (r * r) ((X + 1) ^ m - 1 - (m : PadicAlgClosure₃ l) • X) := by
  induction m with
  | zero => intro i j; simp; positivity
  | succ m ih =>
    have e : (X + 1) ^ (m + 1) - 1 - ((m + 1 : ℕ) : PadicAlgClosure₃ l) • X = ((X + 1) ^ m - 1 - (m : PadicAlgClosure₃ l) • X) * X +
        ((X + 1) ^ m - 1 - (m : PadicAlgClosure₃ l) • X) + (m : PadicAlgClosure₃ l) • (X * X) := by
      rw [pow_succ, Nat.cast_succ, add_smul, one_smul, ← Matrix.smul_mul]; noncomm_ring
    rw [e]
    exact (((ih.mul h).mono (mul_le_of_le_one_right (by positivity) h1)).add ih).add (((h.mul h).smul _).mono
      (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ m)))

theorem MatrixEntriesNormLe₃.lp (h : MatrixEntriesNormLe₃ ‖(l : PadicAlgClosure₃ l)‖ (X - 1)) (j : ℕ) : MatrixEntriesNormLe₃ (‖(l : PadicAlgClosure₃ l)‖ ^ (j + 1)) (X ^ l ^ j - 1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h1 : ‖(l : PadicAlgClosure₃ l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ l
    have := ih.pw (by positivity) (pow_le_one₀ (norm_nonneg _) h1) l
    rw [sub_add_cancel, ← pow_mul, ← pow_succ, ← pow_add] at this
    have := (this.mono (pow_le_pow_of_le_one (norm_nonneg _) h1 (show j + 1 + 1 ≤ _ by omega))).add
      ((ih.smul (l : PadicAlgClosure₃ l)).mono (pow_succ' _ _).ge)
    rwa [sub_add_cancel] at this

theorem unity {F : Type} [NormedField F] [IsUltrametricDist F] (hF : ‖(l : F)‖ < 1) {b : F} {j : ℕ} (h : b ^ l ^ j = 1) : ‖b - 1‖ < 1 := by
  have hl : l.Prime := Fact.out
  have hq : l ^ j ≠ 0 := pow_ne_zero _ hl.ne_zero
  let S : Subring F :=
    { carrier := {x | ‖x‖ ≤ 1}
      one_mem' := by simp
      zero_mem' := by simp
      neg_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        show ‖x * y‖ ≤ 1
        rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
      add_mem' := fun hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy) }
  have hb : b ∈ S := ((pow_eq_one_iff_of_nonneg (norm_nonneg b) hq).1 (by rw [← norm_pow, h, norm_one])).le
  obtain ⟨t, ht⟩ := exists_add_pow_prime_pow_eq hl ((⟨b, hb⟩ : S) - 1) 1 j
  have h2 : ‖(((⟨b, hb⟩ - 1) * t : S) : F)‖ ≤ 1 := (((⟨b, hb⟩ : S) - 1) * t).2
  have h3 := congrArg Subtype.val ht
  push_cast at h2 h3
  have h4 : (b - 1) ^ l ^ j = -(l * ((b - 1) * t)) := by
    rw [sub_add_cancel, h, one_pow] at h3; linear_combination -h3
  refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) hq).1 ?_
  rw [← norm_pow, h4, norm_neg, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans_lt hF

theorem unityM {j : ℕ} (h : X ^ l ^ j = 1) {b : PadicAlgClosure₃ l} (hb : b ∈ X.charpoly.roots) : ‖b - 1‖ < 1 := by
  obtain ⟨v, h0, hv⟩ := eig hb
  have : ∀ m : ℕ, (X ^ m).mulVec v = b ^ m • v := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have h2 := this (l ^ j)
  rw [h, Matrix.one_mulVec] at h2
  exact unity FunctionFieldLFunctionRoots.ellAdicAlgClosure_norm_ell_lt_one (j := j) (smul_left_injective _ h0 (h2.symm.trans (one_smul _ v).symm))

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem core (F : G →* Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)) (hF : Continuous F) (h0 : 0 < r) (h1 : r ≤ 1) :
    ∃ N : OpenNormalSubgroup G, ∀ g, g ∈ N ↔ ∀ h, MatrixEntriesNormLe₃ r (F (h * g * h⁻¹) - 1) ∧ MatrixEntriesNormLe₃ r (F (h * g⁻¹ * h⁻¹) - 1) := by
  have m : ∀ a b, MatrixEntriesNormLe₃ r (F a - 1) → MatrixEntriesNormLe₃ r (F b - 1) → MatrixEntriesNormLe₃ r (F (a * b) - 1) := fun a b ha hb => by
    rw [map_mul, show F a * F b - 1 = (F a - 1) * (F b - 1) + (F a - 1) + (F b - 1) by noncomm_ring]
    exact (((ha.mul hb).mono (mul_le_of_le_one_right h0.le h1)).add ha).add hb
  let S : Subgroup G :=
    { carrier := {g | MatrixEntriesNormLe₃ r (F g - 1) ∧ MatrixEntriesNormLe₃ r (F g⁻¹ - 1)}
      one_mem' := by constructor <;> intro i j <;> simp [h0.le]
      mul_mem' := fun ha hb => ⟨m _ _ ha.1 hb.1, by rw [_root_.mul_inv_rev]; exact m _ _ hb.2 ha.2⟩
      inv_mem' := fun ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩ }
  have o : IsOpen {X : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l) | ∀ i j, ‖(X - 1) i j‖ < r} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
  have hS : IsOpen (S : Set G) := S.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset
    (((o.preimage hF).inter (o.preimage (hF.comp continuous_inv))).mem_nhds (by constructor <;> intro i j <;> simp [h0]))
    fun g hg => ⟨fun i j => (hg.1 i j).le, fun i j => (hg.2 i j).le⟩)
  have := S.quotient_finite_of_isOpen hS
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨⟨⟨S.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (S.normalCore_isClosed (S.isClosed_of_isOpen hS))⟩, S.normalCore_normal⟩, fun g => forall_congr' fun h => ?_⟩
  rw [show h * g⁻¹ * h⁻¹ = (h * g * h⁻¹)⁻¹ by group]; rfl

end PadicSections.G.MatrixCongruenceSubgroups
