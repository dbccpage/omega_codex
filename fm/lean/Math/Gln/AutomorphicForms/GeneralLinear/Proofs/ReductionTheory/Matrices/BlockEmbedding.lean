import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.MatrixSubgroups

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixBlockEmbedding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {R : Type} [CommRing R] {n m : ℕ}

theorem inc_entry (M : Matrix (Fin m) (Fin m) R) (i j : Fin n) : (inc R n m * M * (inc R n m)ᵀ) i j =
    if e : i.val < m ∧ j.val < m then M ⟨i, e.1⟩ ⟨j, e.2⟩ else 0 := by
  rw [mul_apply]
  simp only [mul_apply, transpose_apply, inc, of_apply]
  split_ifs with e
  · rw [Finset.sum_eq_single ⟨j, e.2⟩, Finset.sum_eq_single ⟨i, e.1⟩]
    · simp
    · intro c _ hc
      have : i.val ≠ c.val := fun E => hc (Fin.ext E.symm)
      simp [this]
    · simp
    · intro d _ hd
      have : j.val ≠ d.val := fun E => hd (Fin.ext E.symm)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hj : j.val = d.val
    · have hi : ∀ c : Fin m, i.val ≠ c.val := fun c E => e ⟨E ▸ c.2, hj ▸ d.2⟩
      simp [hi]
    · simp [hj]

theorem up_val (h : m ≤ n) (a : GL (Fin m) R) : (up h a).val = 1 + inc R n m * (a.val - 1) * (inc R n m)ᵀ := rfl

theorem up_entry (h : m ≤ n) (a : GL (Fin m) R) (i j : Fin n) : (up h a).val i j =
    if e : i.val < m ∧ j.val < m then a.val ⟨i, e.1⟩ ⟨j, e.2⟩ else if i = j then 1 else 0 := by
  rw [up_val, Matrix.add_apply, inc_entry, one_apply]
  split_ifs with e1 e2 <;> simp_all [Matrix.sub_apply, one_apply, Fin.ext_iff]

theorem up_det (h : m ≤ n) (a : GL (Fin m) R) : GeneralLinearGroup.det (up h a) = GeneralLinearGroup.det a := by
  apply Units.ext
  change (up h a).val.det = a.val.det
  rw [up_val, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc, inc_mul h, Matrix.mul_one, add_sub_cancel]

theorem sum_castLE (h : m ≤ n) (F : Fin n → R) (hF : ∀ i : Fin n, m ≤ i.val → F i = 0) :
    ∑ i, F i = ∑ i : Fin m, F (Fin.castLE h i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb h)))]
  · rw [Finset.sum_map]; rfl
  · intro i _ hi
    apply hF
    by_contra hlt
    exact hi (Finset.mem_map.mpr ⟨⟨i, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem up_sup (h : m ≤ n) (a : GL (Fin m) R) (p : ℕ) : SymmetricFunctions.sup p (up h a) = SymmetricFunctions.sup p a := by
  unfold SymmetricFunctions.sup
  rw [sum_castLE h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_castLE h]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [up_entry]
      simp
    · intro j hj
      split_ifs with c
      · rw [up_entry, dif_neg (fun e => absurd e.2 (not_lt.mpr hj)), if_neg]
        intro E; rw [← E] at c; omega
      · rfl
  · intro i hi
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with c
    · rw [up_entry, dif_neg (fun e => absurd e.1 (not_lt.mpr hi)), if_neg]
      intro E; rw [← E] at c; omega
    · rfl

theorem mirabolic_blockEmbedding_iff (h : m ≤ n) (a : GL (Fin m) R) (p : ℕ) (_hp : p ≤ m) : IsUnipotentFromRow p (up h a) ↔ IsUnipotentFromRow p a := by
  constructor
  · intro H i j hi hj
    have := H (Fin.castLE h i) (Fin.castLE h j) hi hj
    rw [up_entry] at this
    simpa [Fin.ext_iff] using this
  · intro H i j hi hj
    rw [up_entry]
    by_cases e : i.val < m ∧ j.val < m
    · rw [dif_pos e, H ⟨i, e.1⟩ ⟨j, e.2⟩ hi hj]
      simp [Fin.ext_iff]
    · rw [dif_neg e]

theorem up_uni (h : m ≤ n) (a : GL (Fin m) R) (H : Uni a) : Uni (up h a) := by
  intro i j hj
  rw [up_entry]
  by_cases e : i.val < m ∧ j.val < m
  · rw [dif_pos e, H ⟨i, e.1⟩ ⟨j, e.2⟩ hj]
    simp [Fin.ext_iff]
  · rw [dif_neg e]

theorem columnUnipotent_blockEmbedding (h : m ≤ n) (a : GL (Fin m) R) (l : ℕ) (H : IsUnipotentTrivialColumns₂ l a) : IsUnipotentTrivialColumns₂ l (up h a) := by
  refine ⟨up_uni h a H.1, fun i j hj hij => ?_⟩
  rw [up_entry]
  split_ifs with e
  · exact H.2 ⟨i, e.1⟩ ⟨j, e.2⟩ hj fun E => hij (Fin.ext (by simpa using E))
  · rfl

theorem up_rfl (g : GL (Fin n) R) : RankinSelbergDefinitions.up le_rfl g = g := by
  apply Units.ext
  ext i j
  rw [up_entry, dif_pos ⟨i.2, j.2⟩]

theorem up_up {l : ℕ} (h : l ≤ m) (h' : m ≤ n) (a : GL (Fin l) R) : RankinSelbergDefinitions.up h' (RankinSelbergDefinitions.up h a) = RankinSelbergDefinitions.up (h.trans h') a := by
  apply Units.ext
  ext i j
  simp only [up_entry]
  split_ifs <;> first | rfl | (exfalso; simp_all [Fin.ext_iff]; done) | (exfalso; omega)

theorem col_entry (l : ℕ) (x : Fin l → R) (i j : Fin n) : (RankinSelbergDefinitions.col l x : GL (Fin n) R).val i j =
    (if i = j then 1 else 0) + if e : i.val < l ∧ j.val = l then x ⟨i, e.1⟩ else 0 := by
  change (1 + blk _ : Matrix (Fin n) (Fin n) R) i j = _
  rw [Matrix.add_apply, one_apply]
  congr 1
  simp only [blk, of_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem up_col {l : ℕ} (hl : l < m) (h' : m ≤ n) (x : Fin l → R) : RankinSelbergDefinitions.up h' (RankinSelbergDefinitions.col l x) = RankinSelbergDefinitions.col l x := by
  apply Units.ext
  ext i j
  rw [up_entry, col_entry]
  split_ifs with e1 e2 e3 e4 e5 e6
  all_goals first
    | (rw [col_entry]; simp_all [Fin.ext_iff]; done)
    | (exfalso; omega)
    | simp

theorem main : BlockEmbeddingProperties := by
  intro R _ n
  exact ⟨fun m h a => ⟨up_det h a, fun p hp => mirabolic_blockEmbedding_iff h a p hp, fun l => columnUnipotent_blockEmbedding h a l, up_sup h a, up_entry h a⟩,
    up_rfl, fun l m h h' => ⟨up_up h h', fun hl x => up_col hl h' x⟩⟩

end GeneralLinearForms.Proofs₂.MatrixBlockEmbedding
