import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Chebotarev.CompactGroupLemmas

open Filter Topology MeasureTheory Matrix
open scoped ComplexConjugate Kronecker

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.LawB

variable {G : Type} [Group G] [TopologicalSpace G]

structure IsUnitaryRepresentation {n : Type} [Fintype n] [DecidableEq n] (σ : G → Matrix n n ℂ) : Prop where
  cont : Continuous σ
  mul : ∀ g h, σ (g * h) = σ g * σ h
  unit : ∀ g, σ g * (σ g)ᴴ = 1

def Chi (G : Type) [Group G] [TopologicalSpace G] : Set (G → ℂ) :=
  {χ | ∃ (d : ℕ) (σ : URep G d), 0 < d ∧ (∀ M, (∀ g, Commute M (σ g).val) → ∃ c : ℂ, M = c • 1) ∧ χ = fun g => (σ g).val.trace}

theorem isU {d : ℕ} (σ : URep G d) : IsUnitaryRepresentation fun g => (σ g).val :=
  ⟨LawA.cont σ, fun g h => by simp, fun g => (σ g).2.2⟩

section
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {σ : G → Matrix n n ℂ}

theorem IsUnitaryRepresentation.unit' (h : IsUnitaryRepresentation σ) (g : G) : (σ g)ᴴ * σ g = 1 := mul_eq_one_comm.1 (h.unit g)
theorem IsUnitaryRepresentation.one (h : IsUnitaryRepresentation σ) : σ 1 = 1 := by
  have := congrArg (· * (σ 1)ᴴ) (h.mul 1 1)
  simp only [mul_one, mul_assoc, h.unit] at this
  exact this.symm
theorem IsUnitaryRepresentation.inv (h : IsUnitaryRepresentation σ) (g : G) : σ g⁻¹ = (σ g)ᴴ := by
  have := congrArg (· * (σ g)ᴴ) (h.mul g⁻¹ g)
  simp only [inv_mul_cancel, h.one, one_mul, mul_assoc, h.unit, mul_one] at this
  exact this.symm

theorem IsUnitaryRepresentation.cut (h : IsUnitaryRepresentation σ) (V : Matrix n m ℂ) (i : Vᴴ * V = 1) (c : ∀ g, V * Vᴴ * σ g = σ g * (V * Vᴴ)) :
    (IsUnitaryRepresentation fun g => Vᴴ * σ g * V) ∧ ∀ M, (∀ g, Commute M (σ g)) → (∀ g, Commute (Vᴴ * M * V) (Vᴴ * σ g * V)) ∧
      ∀ g, (V * Vᴴ * (M * σ g)).trace = (Vᴴ * M * V * (Vᴴ * σ g * V)).trace := by
  have r g : V * (Vᴴ * (σ g * V)) = σ g * V := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, c, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one]
  have l g (X : Matrix n m ℂ) : Vᴴ * (σ g * (V * (Vᴴ * X))) = Vᴴ * (σ g * X) := by
    rw [← Matrix.mul_assoc V, ← Matrix.mul_assoc (σ g), ← c, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, i, Matrix.one_mul]
  refine ⟨⟨(continuous_const.matrix_mul h.cont).matrix_mul continuous_const, fun g k => ?_, fun g => ?_⟩, fun M k => ⟨fun g => ?_, fun g => ?_⟩⟩
  · simp only [Matrix.mul_assoc, r, h.mul]
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, l]
    rw [← Matrix.mul_assoc (σ g), h.unit, Matrix.one_mul, i]
  · change _ * _ = _ * _
    simp only [Matrix.mul_assoc, r, l]
    rw [← Matrix.mul_assoc M, (k g).eq, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc, r]

theorem IsUnitaryRepresentation.chi (h : IsUnitaryRepresentation σ) [Nonempty n] (irr : ∀ M, (∀ g, Commute M (σ g)) → ∃ c : ℂ, M = c • 1) : (fun g => (σ g).trace) ∈ Chi G := by
  let e := reindexAlgEquiv ℂ ℂ (Fintype.equivFin n)
  have mem g : e (σ g) ∈ unitaryGroup (Fin (Fintype.card n)) ℂ := by
    rw [mem_unitaryGroup_iff, ← map_one e, ← h.unit g, map_mul]; rfl
  refine ⟨_, ⟨MonoidHom.mk' (fun g => ⟨_, mem g⟩) fun g k => Subtype.ext (by simp only [h.mul, map_mul]; rfl),
    (h.cont.matrix_submatrix _ _).subtype_mk _⟩, Fintype.card_pos, fun M k => ?_, funext fun g => ?_⟩
  · obtain ⟨c, hc⟩ := irr (e.symm M) fun g => by
      have : Commute (e.symm M) (e.symm (e (σ g))) := (k g).map e.symm
      rwa [e.symm_apply_apply] at this
    exact ⟨c, by rw [← e.apply_symm_apply M, hc, map_smul, map_one]⟩
  · exact ((Fintype.equivFin n).symm.sum_comp fun i => σ g i i).symm

theorem IsUnitaryRepresentation.herm (h : IsUnitaryRepresentation σ) (red : ¬∀ M, (∀ g, Commute M (σ g)) → ∃ c : ℂ, M = c • 1) :
    ∃ A : Matrix n n ℂ, A.IsHermitian ∧ (∀ g, Commute A (σ g)) ∧ ¬∃ c : ℂ, A = c • 1 := by
  by_contra! H
  refine red fun M k => ?_
  have k' g : Commute Mᴴ (σ g) := by
    have := congrArg conjTranspose (k g⁻¹).eq
    simp only [conjTranspose_mul, h.inv, conjTranspose_conjTranspose] at this
    exact this.symm
  obtain ⟨a, ha⟩ := H (M + Mᴴ) (by simp [IsHermitian, add_comm]) fun g => (k g).add_left (k' g)
  obtain ⟨b, hb⟩ := H (Complex.I • (M - Mᴴ)) (by simp [IsHermitian, smul_sub, sub_eq_add_neg, add_comm]) fun g => ((k g).sub_left (k' g)).smul_left _
  refine ⟨(a - Complex.I * b) / 2, ?_⟩
  rw [div_eq_inv_mul, mul_smul, sub_smul, mul_smul, ← ha, ← hb, smul_smul, Complex.I_mul_I]
  module
end

theorem columns {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (u : Uᴴ * U = 1) (p : n → Prop) [DecidablePred p] :
    ∃ V : Matrix n {i // p i} ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = U * diagonal (fun i => if p i then 1 else 0) * Uᴴ := by
  refine ⟨U.submatrix id Subtype.val, ?_, ?_⟩
  · ext i j
    have := congrFun₂ u i j
    simpa [mul_apply, one_apply, Subtype.ext_iff] using this
  · ext i j
    rw [mul_apply, mul_apply]
    simp only [mul_diagonal, submatrix_apply, conjTranspose_apply, id, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter p) (by simp) fun l => U i l * star (U j l)).symm

theorem span_chi (N : ℕ) : ∀ (n : Type) [Fintype n] [DecidableEq n] (σ : G → Matrix n n ℂ), Fintype.card n = N → IsUnitaryRepresentation σ → ∀ M, (∀ g, Commute M (σ g)) →
    (fun g => (M * σ g).trace) ∈ Submodule.span ℂ (Chi G) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n _ _ σ hn h M k
  by_cases irr : ∀ M, (∀ g, Commute M (σ g)) → ∃ c : ℂ, M = c • 1
  · cases isEmpty_or_nonempty n
    · convert Submodule.zero_mem _ using 1
      funext g; simp [trace]
    obtain ⟨c, rfl⟩ := irr M k
    convert Submodule.smul_mem _ c (Submodule.subset_span (h.chi irr)) using 1
    funext g; simp
  obtain ⟨A, hA, kA, ns⟩ := h.herm irr
  obtain ⟨U, D, u, u', e⟩ : ∃ (U : Matrix n n ℂ) (D : n → ℂ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ A = U * diagonal D * Uᴴ :=
    ⟨hA.eigenvectorUnitary, _, hA.eigenvectorUnitary.2.1, hA.eigenvectorUnitary.2.2, hA.spectral_theorem⟩
  have uu (X : Matrix n n ℂ) : Uᴴ * (U * X) = X := by rw [← mul_assoc, u, one_mul]
  have uu' (X : Matrix n n ℂ) : U * (Uᴴ * X) = X := by rw [← mul_assoc, u', one_mul]
  obtain ⟨i, j, ij⟩ : ∃ i j, D i ≠ D j := by
    by_contra! H
    cases isEmpty_or_nonempty n
    · exact ns ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨i⟩ := ‹Nonempty n›
    refine ns ⟨D i, ?_⟩
    rw [e, show D = fun _ => D i from funext fun j => H j i, ← smul_one_eq_diagonal]
    simp [u']
  have com (f : ℂ → ℂ) g : U * diagonal (fun l => f (D l)) * Uᴴ * σ g = σ g * (U * diagonal (fun l => f (D l)) * Uᴴ) := by
    have a : diagonal D * (Uᴴ * σ g * U) = (Uᴴ * σ g * U) * diagonal D := by
      have := congrArg (fun X => Uᴴ * X * U) (kA g).eq
      simpa only [e, mul_assoc, uu, u, mul_one] using this
    have b : diagonal (fun l => f (D l)) * (Uᴴ * σ g * U) = (Uᴴ * σ g * U) * diagonal fun l => f (D l) := by
      ext s t
      have := congrFun₂ a s t
      rw [diagonal_mul, mul_diagonal] at this ⊢
      by_cases z : (Uᴴ * σ g * U) s t = 0
      · rw [z, mul_zero, zero_mul]
      · rw [mul_comm] at this
        rw [mul_left_cancel₀ z this, mul_comm]
    have := congrArg (fun X => U * X * Uᴴ) b
    simpa only [mul_assoc, uu', u', mul_one] using this
  classical
  have part (p : ℂ → Prop) (l : n) (hl : ¬p (D l)) :
      (fun g => (U * diagonal (fun i => if p (D i) then 1 else 0) * Uᴴ * (M * σ g)).trace) ∈ Submodule.span ℂ (Chi G) := by
    obtain ⟨V, v, w⟩ := columns U u fun i => p (D i)
    obtain ⟨h1, h2⟩ := h.cut V v fun g => by rw [w]; exact com (fun z => if p z then 1 else 0) g
    obtain ⟨h3, h4⟩ := h2 M k
    rw [← w, funext h4]
    exact ih _ (hn ▸ Fintype.card_subtype_lt (x := l) hl) _ _ rfl h1 _ h3
  convert Submodule.add_mem _ (part (· = D i) j ij.symm) (part (· ≠ D i) i (by simp)) using 1
  funext g
  rw [Pi.add_apply, ← trace_add, ← add_mul, ← add_mul, ← mul_add, diagonal_add]
  congr 1
  convert (one_mul _).symm
  convert u' using 2
  convert mul_one U
  convert diagonal_one
  rename_i l
  by_cases D l = D i <;> simp [*]

def coeffs (G : Type) [Group G] [TopologicalSpace G] : StarSubalgebra ℂ C(G, ℂ) where
  carrier := {F | ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (σ : G → Matrix n n ℂ) (M : Matrix n n ℂ), IsUnitaryRepresentation σ ∧ ∀ g, F g = (M * σ g).trace}
  mul_mem' := by
    rintro F F' ⟨n, _, _, σ, M, h, e⟩ ⟨n', _, _, σ', M', h', e'⟩
    refine ⟨n × n', inferInstance, inferInstance, fun g => σ g ⊗ₖ σ' g, M ⊗ₖ M', ⟨?_, fun g k => ?_, fun g => ?_⟩, fun g => ?_⟩
    · exact continuous_matrix fun i j => (h.cont.matrix_elem _ _).mul (h'.cont.matrix_elem _ _)
    · rw [h.mul, h'.mul, mul_kronecker_mul]
    · rw [conjTranspose_kronecker, ← mul_kronecker_mul, h.unit, h'.unit, one_kronecker_one]
    · rw [← mul_kronecker_mul, trace_kronecker, ← e, ← e']; rfl
  add_mem' := by
    rintro F F' ⟨n, _, _, σ, M, h, e⟩ ⟨n', _, _, σ', M', h', e'⟩
    refine ⟨n ⊕ n', inferInstance, inferInstance, fun g => fromBlocks (σ g) 0 0 (σ' g), fromBlocks M 0 0 M', ⟨?_, fun g k => ?_, fun g => ?_⟩, fun g => ?_⟩
    · exact h.cont.matrix_fromBlocks continuous_const continuous_const h'.cont
    · simp [fromBlocks_multiply, h.mul, h'.mul]
    · simp [fromBlocks_conjTranspose, fromBlocks_multiply, h.unit, h'.unit]
    · simp [fromBlocks_multiply, e, e', trace]
  algebraMap_mem' c := ⟨Unit, inferInstance, inferInstance, fun _ => 1, c • 1, ⟨continuous_const, by simp, by simp⟩, fun g => by simp⟩
  star_mem' := by
    rintro F ⟨n, _, _, σ, M, h, e⟩
    refine ⟨n, inferInstance, inferInstance, fun g => (σ g)ᴴᵀ, Mᴴᵀ, ⟨h.cont.matrix_conjTranspose.matrix_transpose, fun g k => ?_, fun g => ?_⟩, fun g => ?_⟩
    · rw [h.mul, conjTranspose_mul, transpose_mul]
    · have : (σ g)ᴴᵀᴴ = (σ g)ᵀ := by ext; simp
      rw [this, ← transpose_mul, h.unit, transpose_one]
    · rw [← transpose_mul, ← conjTranspose_mul, trace_transpose, trace_conjTranspose, ← e]; rfl

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]

theorem average {n : Type} [Fintype n] [DecidableEq n] {σ : G → Matrix n n ℂ} (h : IsUnitaryRepresentation σ) (M : Matrix n n ℂ) :
    ∃ P : Matrix n n ℂ, (∀ g, Commute P (σ g)) ∧ ∀ g, ∫ x, (M * σ (x⁻¹ * g * x)).trace ∂μ = (P * σ g).trace := by
  have int {f : G → ℂ} (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  let T x := σ x * M * σ x⁻¹
  have cT : Continuous T := (h.cont.matrix_mul continuous_const).matrix_mul (h.cont.comp continuous_inv)
  let P : Matrix n n ℂ := .of fun i j => ∫ x, T x i j ∂μ
  have key (X : Matrix n n ℂ) : ∫ x, (T x * X).trace ∂μ = (P * X).trace := by
    simp only [trace, diag_apply, mul_apply (M := T _), mul_apply (M := P)]
    rw [integral_finset_sum (f := fun i x => ∑ j, T x i j * X j i) _ fun i _ => int (continuous_finset_sum _ fun j _ => (cT.matrix_elem _ _).mul continuous_const)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum (f := fun j x => T x i j * X j i) _ fun j _ => int ((cT.matrix_elem _ _).mul continuous_const)]
    exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _
  refine ⟨P, fun g => ?_, fun g => ?_⟩
  · have a (X : Matrix n n ℂ) : (P * σ g * X).trace = (σ g * P * X).trace := by
      rw [mul_assoc, ← key, mul_assoc, trace_mul_comm (σ g), mul_assoc, ← key, ← integral_mul_left_eq_self _ g]
      congr 1; funext x
      have : σ g⁻¹ * σ g = 1 := by rw [h.inv, h.unit']
      simp only [T, _root_.mul_inv_rev, h.mul, mul_assoc]
      rw [← mul_assoc (σ g⁻¹), this, one_mul, trace_mul_comm]
      simp only [mul_assoc]
    ext i j
    simpa [trace_mul_single] using a (single j i 1)
  · rw [← key]
    congr 1; funext x
    simp only [T, h.mul]
    rw [← mul_assoc, trace_mul_comm]
    simp only [mul_assoc]

include μ in
theorem peter_weyl (sep : ∀ g h : G, g ≠ h → ∃ (d : ℕ) (σ : URep G d), σ g ≠ σ h) (F : C(G, ℂ)) (cl : ∀ g h, F (h * g * h⁻¹) = F g) {ε : ℝ} (e0 : 0 < ε) :
    ∃ χ ∈ Submodule.span ℂ (Chi G), ∀ g, ‖F g - χ g‖ ≤ ε := by
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (coeffs G) fun g h ne => by
    obtain ⟨d, σ, s⟩ := sep g h ne
    obtain ⟨i, j, ij⟩ : ∃ i j, (σ g).val i j ≠ (σ h).val i j := by
      by_contra! H
      exact s (Subtype.ext (Matrix.ext H))
    exact ⟨_, ⟨⟨fun x => (σ x).val i j, (LawA.cont σ).matrix_elem i j⟩, ⟨Fin d, inferInstance, inferInstance, _, single j i 1, isU σ,
      fun x => by simp [trace_single_mul]⟩, rfl⟩, ij⟩
  have : F ∈ closure (coeffs G : Set C(G, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, top]; trivial
  obtain ⟨f, ⟨n, _, _, σ, M, h, e⟩, near⟩ := Metric.mem_closure_iff.1 this ε e0
  obtain ⟨P, k, av⟩ := average μ h M
  refine ⟨_, span_chi _ n σ rfl h P k, fun g => ?_⟩
  have c : Continuous fun x => f (x⁻¹ * g * x) := by fun_prop
  have : F g - (P * σ g).trace = ∫ x, (F g - f (x⁻¹ * g * x)) ∂μ := by
    rw [integral_sub (integrable_const _) (c.integrable_of_hasCompactSupport (.of_compactSpace _)), ← av]
    simp [e]
  rw [this]
  refine (norm_integral_le_of_norm_le_const (C := ε) (.of_forall fun x => ?_)).trans (by simp)
  rw [← cl g x⁻¹, inv_inv, ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist _).trans near.le

end UnramifiedPlaces.PotentialAutomorphy.LawB
