import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.SymmetricExteriorPowers

open Function Matrix Complex Module Finset
open GaussianFoundations.Lie (IsLie Exp)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.ExtP

theorem exists_upper {n : ℕ} (x y : Fin n → ℝ) (h : ∑ s, x s * y s ≠ 0) :
    ∃ A : Finset (Fin n), ∑ s ∈ A, y s ≠ 0 ∧ ∀ B : Finset (Fin n), B.card = A.card → ∑ s ∈ A, x s ≤ ∑ s ∈ B, x s → B = A := by
  have : ∃ A : Finset (Fin n), ∑ s ∈ A, y s ≠ 0 ∧ ∀ s ∈ A, ∀ t ∉ A, x t < x s := by
    by_contra! k
    have k' : ∀ A : Finset (Fin n), (∀ s ∈ A, ∀ t ∉ A, x t < x s) → ∑ s ∈ A, y s = 0 := fun A a => by
      by_contra n
      obtain ⟨s, m, t, m', l⟩ := k A n
      exact (a s m t m').not_ge l
    refine h ?_
    rw [← sum_fiberwise_of_maps_to (g := x) (t := univ.image x) fun s m => mem_image_of_mem x m]
    refine sum_eq_zero fun c _ => ?_
    have e1 := k' {s | c ≤ x s} fun s m t m' => by simp at m m'; linarith
    have e2 := k' {s | c < x s} fun s m t m' => by simp at m m'; linarith
    have : ({s | c ≤ x s} : Finset _) = univ.filter (c < x ·) ∪ univ.filter (x · = c) := by ext s; simp [le_iff_lt_or_eq, eq_comm]
    rw [this, sum_union (by simp [disjoint_left]; exact fun a l => l.ne'), e2, zero_add] at e1
    rw [sum_congr rfl (g := fun s => c * y s) fun s m => by rw [(mem_filter.1 m).2], ← mul_sum, e1, mul_zero]
  obtain ⟨A, a, u⟩ := this
  refine ⟨A, a, fun B c l => ?_⟩
  by_contra ne
  have cd : (B \ A).card = (A \ B).card := card_sdiff_comm c
  have n1 : (B \ A).Nonempty := sdiff_nonempty.2 fun s => ne (eq_of_subset_of_card_le s c.ge)
  obtain ⟨s, m, mn⟩ := exists_min_image (A \ B) x (card_pos.1 (cd ▸ n1.card_pos))
  have l1 : ∑ t ∈ B \ A, x t < ∑ _t ∈ B \ A, x s := sum_lt_sum_of_nonempty n1 fun t m' => u s (mem_sdiff.1 m).1 t (mem_sdiff.1 m').2
  have l2 : ∑ _t ∈ A \ B, x s ≤ ∑ t ∈ A \ B, x t := sum_le_sum mn
  rw [sum_const, cd] at l1; rw [sum_const] at l2
  have := sum_sdiff_sub_sum_sdiff (s₁ := A) (s₂ := B) (f := x)
  linarith

variable {r d : ℕ}
def IsDiagonalizedWithWeights (T : RealCoordinateSpace₂ r → Mat d) (V : (Mat d)ˣ) (w : Fin d → RealWeightSpace r) : Prop := ∀ Z, T Z = V * diagonal (fun s => (w s Z : ℂ)) * (V⁻¹ : (Mat d)ˣ)

theorem exists_isDiagonalizedWithWeights (h14 : St_wt) {T : RealCoordinateSpace₂ r → Mat d} (h : Toral T) : ∃ V w, IsDiagonalizedWithWeights T V w := by
  have i := ((h14 r).2 d T h).1
  let b := i.collectedBasis fun μ => finBasis ℂ (sp T μ)
  let e := b.indexEquiv (Pi.basisFun ℂ (Fin d))
  let P := (Pi.basisFun ℂ (Fin d)).toMatrix (b.reindex e)
  have := (Pi.basisFun ℂ (Fin d)).invertibleToMatrix (b.reindex e)
  refine ⟨unitOfInvertible P, fun s => (e.symm s).1, fun Z => (Units.eq_mul_inv_iff_mul_eq _).2 (Matrix.ext fun k s => ?_)⟩
  have := End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 (i.collectedBasis_mem (fun μ => finBasis ℂ (sp T μ)) (e.symm s)) Z)
  have := congrFun this k
  have p : ∀ k, P k s = b (e.symm s) k := fun k => by simp [P, Basis.toMatrix_apply]
  rw [mul_diagonal, mul_apply]
  simp only [val_unitOfInvertible, p]
  rw [mul_comm]
  exact this

def ex (Z : RealCoordinateSpace₂ r) (μ : RealWeightSpace r) : ℂ := exp (μ Z * I)

theorem exp_eq_conj_diagonal_of_weights {T : RealCoordinateSpace₂ r → Mat d} {V w} (h : IsDiagonalizedWithWeights T V w) (Z) : NormedSpace.exp (I • T Z) = V * diagonal (fun s => ex Z (w s)) * (V⁻¹ : (Mat d)ˣ) := by
  rw [h, ← smul_mul_assoc, ← mul_smul_comm, exp_units_conj, ← diagonal_smul, exp_diagonal]
  congr 3; funext s
  rw [Pi.coe_exp, ← exp_eq_exp_ℂ, ex, mul_comm]; rfl

theorem uniq (h14 : St_wt) {m m' : Multiset (RealWeightSpace r)} (h : ∀ Z, (m.map (ex Z)).sum = (m'.map (ex Z)).sum) : m = m' := by
  have e : ∀ (m : Multiset (RealWeightSpace r)) (s : Finset (RealWeightSpace r)), m.toFinset ⊆ s → ∀ Z, (m.map (ex Z)).sum = ∑ μ ∈ s, (m.count μ : ℂ) * ex Z μ := fun m s l Z => by
    rw [sum_multiset_map_count, ← sum_subset l fun μ _ n => by simp at n; simp [n]]; simp
  ext μ
  have := linearIndependent_iff'ₛ.1 (h14 r).1 (insert μ (m.toFinset ∪ m'.toFinset)) (fun μ => m.count μ) (fun μ => m'.count μ) (funext fun Z => by
    have := h Z
    rw [e m _ (subset_union_left.trans (subset_insert μ _)), e m' _ (subset_union_right.trans (subset_insert μ _))] at this
    simp only [Finset.sum_apply]; exact this) μ (mem_insert_self _ _)
  exact_mod_cast this

theorem peak {T : RealCoordinateSpace₂ r → Mat d} {V w} (h : IsDiagonalizedWithWeights T V w) (Z : RealCoordinateSpace₂ r) (s : Fin d) (u : ∀ t, w s Z ≤ w t Z → t = s) :
    ∃ v, Peak (T Z) (w s Z) v ∧ ∀ Z', T Z' *ᵥ v = (w s Z' : ℂ) • v := by
  have e : ∀ Z', T Z' *ᵥ (V.1 *ᵥ Pi.single s 1) = (w s Z' : ℂ) • (V.1 *ᵥ Pi.single s 1) := fun Z' => by
    rw [mulVec_mulVec, h, Units.inv_mul_cancel_right, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul, smul_eq_mul]
  refine ⟨V.1 *ᵥ Pi.single s 1, ⟨fun z => ?_, e Z, fun c x l k => ?_⟩, e⟩
  · have := congrArg ((V⁻¹).1 *ᵥ ·) z
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at this
    simpa using congrFun this s
  · obtain ⟨y, rfl⟩ : ∃ y, x = V.1 *ᵥ y := ⟨(V⁻¹).1 *ᵥ x, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
    have := congrArg ((V⁻¹).1 *ᵥ ·) k
    simp only [h Z, mulVec_smul, mulVec_mulVec, Units.inv_mul_cancel_right, Units.inv_mul_cancel_left, Units.inv_mul, one_mulVec] at this
    refine Submodule.mem_span_singleton.2 ⟨y s, ?_⟩
    rw [← mulVec_smul]; congr 1; funext t
    by_cases ts : t = s
    · simp [ts]
    · have := congrFun this t
      rw [mulVec_diagonal, Pi.smul_apply, real_smul] at this
      have : y t = 0 := by
        by_contra n
        exact ts (u t (l.trans_eq (ofReal_injective (mul_right_cancel₀ n this)).symm))
      simp [ts, this]

variable {G : Cpt} [IsLie G] (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G)

theorem weights (h1 : St_char) (h14 : St_wt) (c : ∀ Z Z', ⁅j Z, j Z'⁆ = 0) {f : G → ℂ} (h : IsUnitaryRepCharacter f) : ∃ m : Multiset (RealWeightSpace r), (∀ Z, f (Exp (j Z)) = (m.map (ex Z)).sum) ∧
    ∀ μ ∈ m, ∃ (d : ℕ) (ρ : Rep G d) (V : _) (w : _) (s : _), IrrOn Set.univ ρ ∧ IsDiagonalizedWithWeights (HermitianGenerator ρ ∘ j) V w ∧ w s = μ ∧ univ.1.map w ≤ m := by
  induction ((h1 G).1 f).1 h using AddSubmonoid.closure_induction with
  | mem f k =>
    obtain ⟨d, ρ, i, rfl⟩ := k
    obtain ⟨V, w, e⟩ := exists_isDiagonalizedWithWeights h14 (toral_hermitianGenerator_comp ρ j c)
    refine ⟨univ.1.map w, fun Z => ?_, fun μ m => ?_⟩
    · rw [tr, rep_Exp, show HermitianGenerator ρ (j Z) = (HermitianGenerator ρ ∘ j) Z from rfl, exp_eq_conj_diagonal_of_weights e, trace_units_conj, trace_diagonal, Multiset.map_map]; rfl
    · obtain ⟨s, -, k⟩ := Multiset.mem_map.1 m
      exact ⟨d, ρ, V, w, s, i, e, k, le_rfl⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add f g a b hf hg =>
    obtain ⟨m, e, k⟩ := hf (((h1 G).1 f).2 a)
    obtain ⟨m', e', k'⟩ := hg (((h1 G).1 g).2 b)
    refine ⟨m + m', fun Z => by simp [e, e'], fun μ n => ?_⟩
    rcases Multiset.mem_add.1 n with n | n
    · obtain ⟨d, ρ, V, w, s, i, e, k, l⟩ := k μ n
      exact ⟨d, ρ, V, w, s, i, e, k, l.trans (Multiset.le_add_right _ _)⟩
    · obtain ⟨d, ρ, V, w, s, i, e, k, l⟩ := k' μ n
      exact ⟨d, ρ, V, w, s, i, e, k, l.trans (Multiset.le_add_left _ _)⟩

theorem exterior (π : Rep G d) {V w} (e : IsDiagonalizedWithWeights (HermitianGenerator π ∘ j) V w) (k : ℕ) : ∃ f, IsUnitaryRepCharacter f ∧ ∀ Z, f (Exp (j Z)) =
    (((powersetCard k univ).1.map fun B => ∑ s ∈ B, w s).map (ex Z)).sum := by
  obtain ⟨κ, _, _, F, c, st, dg⟩ := LanglandsGroupTheory.Forms.isFunctor_exterior k d
  refine ⟨_, isUnitaryCharacter_trace (F.comp (mats π)) (c.comp (continuous_mats π)) fun g => ?_, fun Z => ?_⟩
  · show (F (π g).1)ᴴ = F (π g⁻¹).1
    rw [val_inv, st]
  · obtain ⟨y, h, h'⟩ := dg fun s => ex Z (w s)
    show (F (π _).1).trace = _
    rw [rep_Exp, show HermitianGenerator π (j Z) = (HermitianGenerator π ∘ j) Z from rfl, exp_eq_conj_diagonal_of_weights e, map_mul, trace_mul_comm, ← map_mul, Units.inv_mul_cancel_left, h, trace_diagonal,
      sum_eq_multiset_sum, h', LanglandsGroupTheory.Statement.exterior, Multiset.powersetCard_map, ← map_val_val_powersetCard]
    simp only [Multiset.map_map]
    congr 2; funext B
    simp [ex, sum_mul, exp_sum]

end GeneralLinearForms.Unique.ExtP

namespace GeneralLinearForms.Unique
open ExtP

theorem s_ext (h1 : St_char) (h14 : St_wt) : St_ext := by
  intro G _ n π X Y c ne
  let j : RealCoordinateSpace₂ 2 →ₗ[ℝ] CompactLieAlgebra G := Fintype.linearCombination ℝ ![X, Y]
  have c' : ⁅Y, X⁆ = 0 := by rw [← lie_skew, c, neg_zero]
  have cj : ∀ Z Z', ⁅j Z, j Z'⁆ = 0 := fun Z Z' => by simp [j, Fintype.linearCombination_apply, c, c']
  obtain ⟨a, jX⟩ : ∃ a, j a = X := ⟨Pi.single 0 1, by simp [j]⟩
  obtain ⟨b, jY⟩ : ∃ a, j a = Y := ⟨Pi.single 1 1, by simp [j]⟩
  clear_value j
  subst jX jY
  obtain ⟨V, w, e⟩ := exists_isDiagonalizedWithWeights h14 (toral_hermitianGenerator_comp π j cj)
  obtain ⟨A, n0, u⟩ := exists_upper (w · a) (w · b) fun z => ne (by
    rw [show HermitianGenerator π (j a) = _ from e a, show HermitianGenerator π (j b) = _ from e b, ← mul_assoc, ← mul_assoc, Units.inv_mul_cancel_right, mul_assoc V.1, trace_units_conj,
      diagonal_mul_diagonal, trace_diagonal]
    exact_mod_cast z)
  obtain ⟨f, h, ef⟩ := exterior j π e A.card
  obtain ⟨m, em, k⟩ := weights j h1 h14 cj h
  obtain rfl := uniq h14 fun Z => (ef Z).symm.trans (em Z)
  obtain ⟨d, ρ, V', w', s, i, e', ws, le⟩ := k _ (Multiset.mem_map.2 ⟨A, mem_def.1 (mem_powersetCard_univ.2 rfl), rfl⟩)
  have := Multiset.countP_le_of_le (fun ν : RealWeightSpace 2 => w' s a ≤ ν a) le
  rw [Multiset.countP_map, Multiset.countP_map] at this
  have : (univ.filter fun t => w' s a ≤ w' t a).card ≤ 1 := this.trans (show (filter (fun B => w' s a ≤ (∑ s ∈ B, w s) a) (powersetCard A.card univ)).card ≤ 1 from card_le_one_iff_subset_singleton.2 ⟨A, fun B m => by
    have := mem_filter.1 m
    exact mem_singleton.2 (u B (mem_powersetCard_univ.1 this.1) (by simpa [ws] using this.2))⟩)
  obtain ⟨v, p, ev⟩ := peak e' a s fun t l => card_le_one.1 this _ (by simpa using l) _ (by simp)
  refine ⟨d, ρ, _, v, i, p, fun z => ?_⟩
  rcases smul_eq_zero.1 ((ev b).symm.trans z) with z | z
  · exact n0 (by simpa [ws] using ofReal_eq_zero.1 z)
  · exact p.1 z

end GeneralLinearForms.Unique
