import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.LevelDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.WhittakerLevelInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

open GeneralLinearForms.Proofs₂.UnitEntryDecomposition GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation

theorem fix_lev (hc : St_cmp) {M' : (Ad k)ˣ} {F : G k (J + 1) → ℂ} (hF : Lev {u} M' F) {x : GL (Fin (J + 1)) (u.adicCompletion k)}
    (h1 : x ∈ KO u (J + 1)) (h2 : ∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv u M'.val‖) (y : G k (J + 1)) : F (y * finitePlaceEmbedding u x) = F y := by
  refine hF _ y ⟨?_, fun w hw => ((hc k _).jF u x).2.2 w hw, fun w => ?_⟩
  · rw [((hc k _).jF u x).1, Units.val_one, sub_self, norm_zero]
  · by_cases hw : w = u
    · subst hw; rw [((hc k _).jF w x).2.1]; exact ⟨h1, h2⟩
    · rw [((hc k _).jF u x).2.2 w hw]; exact ⟨one_mem _, fun a b => by simp⟩

theorem fix_col (hb : St_bas) (hm : St_mat) {M' : (Ad k)ˣ} {F : G k (J + 1) → ℂ} (hF : K1F u M' F) {c : Fin J → u.adicCompletion k}
    (h : ∀ i, ‖c i‖ ≤ 1) (y : G k (J + 1)) : F (y * finitePlaceEmbedding u (RankinSelbergDefinitions.col J c)) = F y :=
  hF.1 _ (col_mem_maximalCompact hb hm h) (fun a b _ hab => uni_col hm J c a b hab) y

theorem fix_up (hm : St_mat) {M' : (Ad k)ˣ} {F : G k (J + 1) → ℂ} (hF : K1F u M' F) {A : GL (Fin J) (u.adicCompletion k)}
    (h : A ∈ KO u J) (y : G k (J + 1)) : F (y * finitePlaceEmbedding u (up J.le_succ A)) = F y :=
  hF.1 _ (k1_up hm M' h).1 ((((hm _ (J + 1)).up J J.le_succ A).2.1 J le_rfl).2 ((hm _ J).z0 A).2.2.2.2.1) y

theorem orb (hb : St_bas) (hc : St_cmp) (hq : NumberFieldPlaces.St_q1) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) (i : ℕ)
    {h : GL (Fin J) (u.adicCompletion k) ⧸ KO u J} (hh : h ∈ MulAction.orbit (KO u J) ((blockScalarDiagonal i ϖ : GL (Fin J) _) : _ ⧸ KO u J)) :
    In h.out.val ∧ ∀ a b, ‖(h.out⁻¹).val a b‖ ≤ ‖ϖ.val‖⁻¹ := by
  obtain ⟨κ₁, e⟩ := hh
  have e1 : ((κ₁.val * blockScalarDiagonal i ϖ : GL (Fin J) (u.adicCompletion k)) : _ ⧸ KO u J) = (h.out : _ ⧸ KO u J) := by
    rw [QuotientGroup.out_eq']; exact e
  have h2 := QuotientGroup.eq.1 e1
  set κ₂ := (κ₁.val * blockScalarDiagonal i ϖ)⁻¹ * h.out with hκ₂
  have e2 : h.out = κ₁.val * blockScalarDiagonal i ϖ * κ₂ := by rw [hκ₂, mul_inv_cancel_left]
  have k1 := ((hc k J).ko u _).1 κ₁.2
  have k2 := ((hc k J).ko u _).1 h2
  have hlt := pi_lt hb hq hϖ
  have hpos : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  have h1 : (1 : ℝ) ≤ ‖ϖ.val‖⁻¹ := (one_le_inv₀ hpos).2 hlt.le
  have d1 : In (blockScalarDiagonal i ϖ : GL (Fin J) (u.adicCompletion k)).val := fun a b => by
    show ‖(diagonal fun a : Fin J => if a.val < i then ϖ.val else 1) a b‖ ≤ 1
    rw [Matrix.diagonal_apply]
    split_ifs <;> simp [hlt.le]
  have d2 : ∀ a b, ‖((blockScalarDiagonal i ϖ : GL (Fin J) (u.adicCompletion k))⁻¹).val a b‖ ≤ ‖ϖ.val‖⁻¹ := fun a b => by
    show ‖(diagonal fun a : Fin J => if a.val < i then (ϖ⁻¹ : (u.adicCompletion k)ˣ).val else 1) a b‖ ≤ _
    rw [Matrix.diagonal_apply]
    split_ifs
    · simp
    · simpa using h1
    · simp
  rw [e2]
  refine ⟨in_mul hb (in_mul hb (fun a b => (k1 a b).1) d1) fun a b => (k2 a b).1, ?_⟩
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  exact bd_mul_r hb (inv_nonneg.2 hpos.le) (fun a b => (k2 a b).2) (bd_mul_l hb (inv_nonneg.2 hpos.le) d2 fun a b => (k1 a b).2)

theorem key (hb : St_bas) (hc : St_cmp) (hm : St_mat) {M' : (Ad k)ˣ} (hε : ‖pv u M'.val‖ < 1) {F : G k (J + 1) → ℂ} (hF : K1F u M' F)
    {κ : GL (Fin (J + 1)) (u.adicCompletion k)} (hκ : K1 u M' κ) {c : Fin J → u.adicCompletion k} (hcI : ∀ i, ‖c i‖ ≤ 1) :
    ∃ (c' : Fin J → u.adicCompletion k) (A : GL (Fin J) (u.adicCompletion k)) (d : u.adicCompletion k), (∀ i, ‖c' i‖ ≤ 1) ∧ A ∈ KO u J ∧
      ‖d - 1‖ ≤ ‖pv u M'.val‖ ∧ d = (κ * RankinSelbergDefinitions.col J c).val (Fin.last J) (Fin.last J) ∧ (∀ i, c' i * d = (κ * RankinSelbergDefinitions.col J c).val i.castSucc (Fin.last J)) ∧
      ∀ h : GL (Fin J) (u.adicCompletion k), In h.val → ∀ g, F (g * finitePlaceEmbedding u κ * finitePlaceEmbedding u (RankinSelbergDefinitions.col J c * up J.le_succ h)) =
        F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J c' * up J.le_succ (A * h))) := by
  obtain ⟨c', A, d, ρ, h1, h2, h3, h4, e, h5, h6⟩ := dec hb hc hm hε (k1_mul hb hc M' hκ (k1_col hb hm M' hcI))
  refine ⟨c', A, d.val, h1, h2, h3, h5, h6, fun h hh g => ?_⟩
  have e1 : κ * (RankinSelbergDefinitions.col J c * up J.le_succ h) = RankinSelbergDefinitions.col J c' * up J.le_succ (A * h) * blockScalarDiagonal (J + 1) d * row (h.valᵀ *ᵥ ρ) := by
    rw [← mul_assoc, e, mul_assoc _ _ (up J.le_succ h), mul_assoc (blockScalarDiagonal _ _), row_up hm, ← mul_assoc (blockScalarDiagonal _ _), GeneralLinearForms.Proofs₂.UnitEntryDecomposition.scalarMatrix_succ_mul_comm, map_mul]
    simp only [mul_assoc]
  have hρ : ∀ j, ‖(h.valᵀ *ᵥ ρ) j‖ ≤ ‖pv u M'.val‖ := fun j => by
    have := bd_vec hb zero_le_one (norm_nonneg _) (X := h.valᵀ) (fun a b => hh b a) h4 j
    rwa [one_mul] at this
  rw [mul_assoc, ← map_mul, e1, map_mul, map_mul, ← mul_assoc, ← mul_assoc,
    fix_lev hc hF.2 (row_mem_maximalCompact hb hc hm fun j => (hρ j).trans hε.le) (row_sub _ (norm_nonneg _) hρ),
    fix_lev hc hF.2 (dia_mem_KO_of_norm_eq_one hc (norm_d hb hε h3)) (norm_dia_sub_one_apply_le (norm_nonneg _) h3)]

theorem shift (hb : St_bas) (hm : St_mat) {M' : (Ad k)ˣ} {F : G k (J + 1) → ℂ} (hF : K1F u M' F) {η : ℝ} (hη : 0 < η)
    {c c' : Fin J → u.adicCompletion k} (ht : ∀ i, ‖c i - c' i‖ ≤ η) {h : GL (Fin J) (u.adicCompletion k)} (hh : ∀ a b, ‖(h⁻¹).val a b‖ ≤ η⁻¹) (g) :
    F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J c * up J.le_succ h)) = F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J c' * up J.le_succ h)) := by
  have e0 : c = c' + (c - c') := by abel
  have e1 : h.val *ᵥ ((h⁻¹).val *ᵥ (c - c')) = c - c' := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have cj := ((hm _ (J + 1)).cj J J.le_succ h ((h⁻¹).val *ᵥ (c - c'))).1
  rw [e1] at cj
  have e2 : (RankinSelbergDefinitions.col J c : GL (Fin (J + 1)) (u.adicCompletion k)) * up J.le_succ h = RankinSelbergDefinitions.col J c' * up J.le_succ h * RankinSelbergDefinitions.col J ((h⁻¹).val *ᵥ (c - c')) := by
    rw [mul_assoc, cj, ← mul_assoc, ← ((hm _ (J + 1)).col J c' (c - c')).2.1, ← e0]
  rw [e2, map_mul, ← mul_assoc, fix_col hb hm hF]
  intro i
  have := bd_vec hb (inv_nonneg.2 hη.le) hη.le hh (x := c - c') ht i
  rwa [inv_mul_cancel₀ hη.ne'] at this

end GeneralLinearForms.Proofs₂.WhittakerLevelInvariance
