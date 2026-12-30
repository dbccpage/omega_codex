import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.Split

open Set MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

open Finset

theorem Sublattice.IsDistributive.relVal_le_sum {L T : Type*} [Lattice L] [MetricLattice L]
    [Fintype T] {D : Sublattice L}
    (h : D.IsDistributive) {U : Set L} (finite : U.Finite) (sub : U ⊆ D) {A B : T → L} {V J : L}
    (hV : V ∈ D) (hJ : J ∈ D)
    (cover : ∀ V' ≤ V, ∀ J' ≥ J, ¬V' ≤ J' → (∀ X ∈ U, V' ≤ X ∨ X ≤ J') → ∃ t, V' ≤ A t ∧ B t ≤ J') :
    relVal V J ≤ ∑ t, relVal (V ⊓ A t) (J ⊔ B t) := by
  induction U, finite using Set.Finite.induction_on generalizing V J with
  | empty =>
    have nonneg (t) (_ : t ∈ Finset.univ) := relVal_nonneg (V ⊓ A t) (J ⊔ B t)
    by_cases le : V ≤ J
    · exact (relVal_nonpos_iff.2 le).trans (sum_nonneg nonneg)
    obtain ⟨t, le, ge⟩ := cover V le_rfl J le_rfl le (by simp)
    grw [← single_le_sum nonneg (mem_univ t), inf_of_le_left le, sup_of_le_left ge]
  | @insert X U _ _ ih =>
    obtain ⟨hX, sub⟩ := Set.insert_subset_iff.1 sub
    have inside := ih sub (D.inf_mem hV hX) hJ fun V' le J' ge ne rest =>
      cover V' (le.trans inf_le_left) J' ge ne
        (Set.forall_mem_insert.2 ⟨.inl (le.trans inf_le_right), rest⟩)
    have outside := ih sub hV (D.sup_mem hX hJ) fun V' le J' ge ne rest =>
      cover V' le J' (le_sup_right.trans ge) ne
        (Set.forall_mem_insert.2 ⟨.inr (le_sup_left.trans ge), rest⟩)
    have additive : relVal V J = relVal (V ⊓ X) J + relVal V (X ⊔ J) := by
      rw [relVal, relVal, relVal, h V hV X hX J hJ, inf_assoc, inf_inf_distrib_left V X]
      linarith [val_sup_add_val_inf (V ⊓ X) (V ⊓ J)]
    have parts (t) : relVal (V ⊓ X ⊓ A t) (J ⊔ B t) + relVal (V ⊓ A t) (X ⊔ J ⊔ B t) ≤
        relVal (V ⊓ A t) (J ⊔ B t) := by
      simp only [relVal, inf_right_comm V X, inf_assoc (V ⊓ A t), sup_assoc]
      linarith [val_inf_supermodular (V ⊓ A t) X (J ⊔ B t)]
    grw [additive, inside, outside, ← sum_add_distrib, parts]

namespace RealFiltration

variable {L ι : Type*} [CompleteMetricLattice L] {u : ι → RealFiltration L} {c : ι → ℝ}
    {s : Finset ι} {V J : L}

theorem le_step_coneSum (h : ∀ i, V ≤ (u i).step (c i)) : V ≤ (coneSum s u).step (∑ i ∈ s, c i) :=
  coneSum_induction_on (P := fun t x => V ≤ step x (∑ i ∈ t, c i)) s
    (by simp [step_zero]) fun i _ _ _ _ ih => by
    grw [sum_cons, ← step_inf_step_le_step_coneAdd, ← ih, ← h, inf_idem]

theorem step_coneSum_le (h : ∀ i, (u i).step (c i) ≤ J) : ∀ a, ∑ i ∈ s, c i < a →
    (coneSum s u).step a ≤ J := by
  refine coneSum_induction_on
    (P := fun t x => ∀ a, ∑ i ∈ t, c i < a → step x a ≤ J) s ?_ fun i _ t _ _ ih a lt => ?_
  · simp +contextual [step_zero, ← not_lt]
  · grw [← add_sub_cancel (c i) a, step_coneAdd_le_sup, h,
      ih _ (by simpa [lt_sub_iff_add_lt'] using lt), sup_idem]

theorem iInf_step_le_step_coneSum_smul (b : ι → ℝ≥0) :
    ⨅ i, (u i).step (c i) ≤ (coneSum s fun i => b i • u i).step (∑ i ∈ s, b i * c i) := by
  refine le_step_coneSum fun i => (iInf_le _ i).trans ?_
  obtain zero | ne := eq_or_ne (b i) 0
  · simp [zero, RealFiltration.zero_smul, step_zero]
  · simp [step_smul ne, ne]

theorem step_coneSum_smul_le (b : ι → ℝ≥0) {a : ℝ} (lt : ∑ i ∈ s, b i * c i < a) :
    (coneSum s fun i => b i • u i).step a ≤ ⨆ i, (u i).step (c i) := by
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) #s
  refine step_coneSum_le (c := fun i => b i * c i + ε) (fun i => le_iSup_of_le i ?_) a
    (by simpa [sum_add_distrib, lt_sub_iff_add_lt'] using small)
  obtain zero | ne := eq_or_ne (b i) 0
  · simp [zero, RealFiltration.zero_smul, step_zero, pos.not_ge]
  · exact (step_smul ne ..).trans_le
      ((u i).antitone_step (by simp [add_div, ne, div_nonneg pos.le]))

variable [Fintype ι] {R δ : ℝ} (pos : 0 < R)
include pos

theorem relVal_iInf_step_le : relVal ⊤ (⨅ i, (u i).step (-R)) ≤ (∑ i, ‖u i‖ ^ 2) / R ^ 2 := by
  grw [← inf_univ_eq_iInf, relVal_finset_inf_le_sum, le_div_iff₀ (by positivity), sum_mul]
  exact sum_le_sum fun i
    _ => by simpa [step_zero, norm_def, dist_comm] using relVal_mul_sq_le 0 (u i) (-R) pos.le

theorem relVal_iSup_step_le : relVal (⨆ i, (u i).step R) ⊥ ≤ (∑ i, ‖u i‖ ^ 2) / (R / 2) ^ 2 := by
  grw [← sup_univ_eq_iSup, relVal_finset_sup_le_sum, le_div_iff₀ (by positivity), sum_mul]
  exact sum_le_sum fun i _ => by
    simpa [step_zero, norm_def, (half_pos pos).not_ge] using
      relVal_mul_sq_le (u i) 0 (R / 2) (half_pos pos).le

theorem exists_le_relVal_iInf_step [Nonempty ι] {D : Sublattice L} (distrib : D.IsDistributive)
    (mem : ∀ i, (u i).StepsIn D) {H : L} (hH : H ∈ D) {n : ℕ} (grid : n * δ = 2 * R)
    {A T : Type*} [Fintype A] [Fintype T] (pick : T → A → ι) (B : T → (A → ℝ) → L)
    (cover : ∀ V J (c : ι → ℝ), ¬V ≤ J → H ≤ J → (∀ i, -R ≤ c i ∧ c i + δ ≤ R) →
      (∀ i, V ≤ (u i).step (c i) ∧ (u i).step (c i + δ) ≤ J) → ∃ t, B t (c ∘ pick t) ≤ J) {v : ℝ}
    (often : 5 * (∑ i, ‖u i‖ ^ 2) / R ^ 2 + Fintype.card T * n ^ Fintype.card A * v < relVal ⊤ H) :
    ∃ t, ∃ k : A → Fin n,
      v ≤ relVal (⨅ α, (u (pick t α)).step (k α * δ - R)) (B t (k · * δ - R)) := by
  classical
  by_contra! rare
  let V₀ := ⨅ i, (u i).step (-R)
  let J₀ := ⨆ i, (u i).step R
  let e (k : ℕ) := k * δ - R
  have δ_pos : 0 < δ := pos_of_mul_pos_left (by linarith) n.cast_nonneg
  have range (k : Fin n) : -R ≤ e k ∧ e k + δ ≤ R := by
    have le : (k + 1 : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right (mod_cast k.2) δ_pos.le
    exact ⟨by simp [e, δ_pos], by linarith⟩
  let U := image2 (fun i k => (u i).step (e k)) univ (Set.Iic n)
  let box (q : T × (A → Fin n)) := ⨅ α, (u (pick q.1 α)).step (e (q.2 α))
  have covered (V) (le : V ≤ V₀) (J) (ge : J₀ ⊔ H ≤ J) (ne : ¬V ≤ J)
      (decided : ∀ X ∈ U, V ≤ X ∨ X ≤ J) : ∃ q, V ≤ box q ∧ B q.1 (e <| q.2 ·) ≤ J := by
    have last (i) : ∃ k : Fin n, V ≤ (u i).step (e k) ∧ (u i).step (e (k + 1)) ≤ J := by
      by_contra! climb
      have all (k) (hk : k ≤ n) : V ≤ (u i).step (e k) := by
        induction k with
        | zero => simpa [e] using le_iInf_iff.1 le i
        | succ k ih =>
          exact (decided _ (mem_image2_of_mem trivial hk)).resolve_right
            (climb ⟨k, hk⟩ (ih (by omega)))
      have top : (u i).step (e n) ≤ J₀ := le_iSup_of_le i (by simp [e, grid, two_mul])
      exact ne ((all n le_rfl).trans (top.trans (le_sup_left.trans ge)))
    choose k values using last
    obtain ⟨t, avoid⟩ := cover V J (e <| k ·) ne (le_sup_right.trans ge) (range <| k ·)
      (by simpa [e, add_mul, add_sub_right_comm] using values)
    exact ⟨(t, k ∘ pick t), le_iInf fun _ => (values _).1, avoid⟩
  have hV : V₀ ∈ D := D.infClosed.iInf_mem_of_nonempty fun _ => mem ..
  have hJ : J₀ ∈ D := D.supClosed.iSup_mem_of_nonempty fun _ => mem ..
  have union : relVal V₀ (J₀ ⊔ H) ≤ ∑ q, relVal (V₀ ⊓ box q) (J₀ ⊔ H ⊔ B q.1 (e <| q.2 ·)) :=
    distrib.relVal_le_sum U.toFinite (by simp [U, mem _ _]) hV (D.sup_mem hJ hH) covered
  have small (q) : relVal (box q) (B q.1 (e <| q.2 ·)) < v := rare ..
  refine often.not_ge <| calc relVal ⊤ H
    _ ≤ relVal ⊤ V₀ + (relVal V₀ (J₀ ⊔ H) + relVal J₀ ⊥) := by
      grw [relVal_triangle ⊤ V₀, relVal_triangle V₀ (J₀ ⊔ H), relVal_sup_eq_of_le le_rfl,
        relVal_mono (le_refl J₀) bot_le]
    _ ≤ 5 * (∑ i, ‖u i‖ ^ 2) / R ^ 2 + ∑ q, relVal (box q) (B q.1 (e <| q.2 ·)) := by
      grw [relVal_iInf_step_le pos, relVal_iSup_step_le pos, union,
        relVal_mono inf_le_right le_sup_right]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      grw [small]
      simp

end RealFiltration
