import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.FrickeSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.Operators

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (norm_matrix_le_iff_entries)
open Fin (last)
namespace ColSum
open Ops
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

theorem perm {A A' M : Type} [AddCommMonoid M] {S : Finset A} {T : Finset A'} (C : A → A' → Prop) {f : A → M} {g : A' → M}
    (h : ∀ a ∈ S, ∃! b, b ∈ T ∧ C a b) (h' : ∀ b ∈ T, ∃! a, a ∈ S ∧ C a b) (e : ∀ a ∈ S, ∀ b ∈ T, C a b → f a = g b) : ∑ a ∈ S, f a = ∑ b ∈ T, g b := by
  choose i hi hu using h
  refine Finset.sum_bij i (fun a ha => (hi a ha).1) (fun a ha a' ha' e => (h' _ (hi a ha).1).unique ⟨ha, (hi a ha).2⟩ ⟨ha', e ▸ (hi a' ha').2⟩) (fun b hb => ?_)
    fun a ha => e a ha _ (hi a ha).1 (hi a ha).2
  obtain ⟨a, ha, -⟩ := h' b hb
  exact ⟨a, ha.1, (hu a ha.1 b ⟨hb, ha.2⟩).symm⟩

theorem dot (x y : Fin (m + 1) → kv v) : ‖x ⬝ᵥ y‖ ≤ ‖x‖ * ‖y‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by
    rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)

theorem ent {κ : GL (Fin (m + 1)) (kv v)} (h : κ ∈ KO v (m + 1)) (a b) : ‖κ.val a b‖ ≤ 1 := (LocalLevelDrop.norm_entries_le_one_of_mem_integralGL₂ (adelic_analysis_basis_statement k) h a b).1

theorem mv_le {κ : GL (Fin (m + 1)) (kv v)} (h : κ ∈ KO v (m + 1)) (x) : ‖κ.val *ᵥ x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => (dot (κ.val a) x).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).2 (ent h a)))

theorem mv_eq {κ : GL (Fin (m + 1)) (kv v)} (h : κ ∈ KO v (m + 1)) (x) : ‖κ.val *ᵥ x‖ = ‖x‖ :=
  (mv_le h x).antisymm (by have := mv_le (inv_mem h) (κ.val *ᵥ x); rwa [mulVec_mulVec, Units.inv_mul, one_mulVec] at this)

def c (x : Matrix (Fin (m + 1)) (Fin (m + 1)) (kv v)) : Fin (m + 1) → kv v := x *ᵥ Pi.single (last m) 1
theorem c_apply (x : Matrix (Fin (m + 1)) (Fin (m + 1)) (kv v)) (i) : c x i = x i (last m) := by simp [c]
theorem c_mul (x y : Matrix (Fin (m + 1)) (Fin (m + 1)) (kv v)) : c (x * y) = x *ᵥ c y := (mulVec_mulVec _ _ _).symm
theorem c_le {κ : GL (Fin (m + 1)) (kv v)} (h : κ ∈ KO v (m + 1)) : ‖c κ.val‖ ≤ 1 := (mv_le h _).trans (by simp [Pi.norm_single])
theorem c_inv (κ : GL (Fin (m + 1)) (kv v)) : κ⁻¹.val *ᵥ c κ.val = Pi.single (last m) 1 := by rw [← c_mul, Units.inv_mul, c, one_mulVec]

theorem col (r : Fin (m + 1) → kv v) : ∃ κ ∈ KO v (m + 1), ∃ s : kv v, ‖s‖ = ‖r‖ ∧ (‖r‖ = 1 → s = 1) ∧ r = s • c κ.val := by
  obtain ⟨i, hi⟩ : ∃ i, ‖r i‖ = ‖r‖ := let ⟨i, hi⟩ := Finite.exists_max fun i => ‖r i‖
    ⟨i, (norm_le_pi_norm r i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)⟩
  by_cases h0 : r = 0
  · exact ⟨1, one_mem _, 0, by simp [h0]⟩
  obtain ⟨s, hs, h1⟩ : ∃ s : kv v, ‖s‖ = ‖r‖ ∧ (‖r‖ = 1 → s = 1) := by
    by_cases h : ‖r‖ = 1
    exacts [⟨1, by simp [h]⟩, ⟨r i, hi, fun h' => absurd h' h⟩]
  have p := norm_pos_iff.2 h0
  obtain ⟨κ, hκ, e⟩ := LocalLevelDrop.prim (adelic_analysis_basis_statement k) (fun a => r a / s)
    (fun a => by rw [norm_div, hs, div_le_one p]; exact norm_le_pi_norm r a) i (by rw [norm_div, hs, hi, div_self p.ne'])
  exact ⟨κ, hκ, s, hs, h1, funext fun a => by rw [Pi.smul_apply, c_apply, e, smul_eq_mul, mul_div_cancel₀ _ (norm_pos_iff.1 (hs ▸ p))]⟩

variable [AdeleTopologyProperties k] {F : CuspEigenformOfRank k m} {L : Loc F v} (B : L.Base) (l : ℕ)

variable (L) in
def χ (x : kv v) : ℂ := psi (ev v (-L.δ.val * x / L.ϖ.val ^ l))
theorem χ_add (x y) : χ L l (x + y) = χ L l x * χ L l y := by rw [χ, mul_add, add_div]; exact L.dif.2.add _ _
theorem χ_le (x : kv v) : ‖-L.δ.val * x / L.ϖ.val ^ l‖ ≤ ‖L.δ.val‖ ↔ ‖x‖ ≤ ‖L.ϖ.val ^ l‖ := by
  rw [norm_div, norm_mul, norm_neg, div_le_iff₀ (norm_pos_iff.2 (p0 l)), mul_le_mul_iff_right₀ L.dif.2.pos]
theorem χ_one {x} (h : ‖x‖ ≤ ‖L.ϖ.val ^ l‖) : χ L l x = 1 := L.dif.2.one _ ((χ_le l x).2 h)
theorem χ_eq {x y} (h : ‖x - y‖ ≤ ‖L.ϖ.val ^ l‖) : χ L l x = χ L l y := by rw [← add_sub_cancel y x, χ_add, χ_one l h, mul_one]
theorem χ_conj (x y) : χ L l x * conj (χ L l y) = χ L l (x - y) := by
  have : ‖χ L l y‖ = 1 := (adelic_analysis_additive_character k).2.1 _
  rw [← sub_add_cancel x y, χ_add, mul_assoc, mul_conj', this]; simp

include B
theorem res : ∃ P : Finset (Fin (m + 1) → kv v), (∀ r ∈ P, ‖r‖ ≤ 1) ∧ (∀ x, ‖x‖ ≤ 1 → ∃! r, r ∈ P ∧ ‖x - r‖ ≤ ‖L.ϖ.val ^ l‖) ∧
    ∀ x, ‖x‖ ≤ 1 → ∑ r ∈ P, χ L l (r ⬝ᵥ x) = if ‖x‖ ≤ ‖L.ϖ.val ^ l‖ then (q v : ℂ) ^ (l * (m + 1)) else 0 := by
  obtain ⟨T1, h1⟩ := HermiteNormalFormExistence.res1 (adelic_analysis_basis_statement k) v L.ϖ L.unif
  obtain ⟨T, hc, hT, hu⟩ := HermiteNormalFormExistence.res_all L.ϖ.ne_zero (pow_one L.ϖ.val ▸ p1 B 1) h1 l
  rw [← norm_pow] at hu
  have a : ∀ r ∈ Fintype.piFinset fun _ : Fin (m + 1) => T, ‖r‖ ≤ 1 := fun r hr => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => hT _ (Fintype.mem_piFinset.1 hr i)
  have u : ∀ x, ‖x‖ ≤ 1 → ∃! r, (r ∈ Fintype.piFinset fun _ : Fin (m + 1) => T) ∧ ‖x - r‖ ≤ ‖L.ϖ.val ^ l‖ := fun x hx => by
    choose r hr hr' using fun i => hu (x i) ((norm_le_pi_norm _ i).trans hx)
    exact ⟨r, ⟨Fintype.mem_piFinset.2 fun i => (hr i).1, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (hr i).2⟩,
      fun r' h => funext fun i => hr' i _ ⟨Fintype.mem_piFinset.1 h.1 i, (norm_le_pi_norm (x - r') i).trans h.2⟩⟩
  refine ⟨_, a, u, fun x hx => ?_⟩
  split_ifs with h
  · rw [Finset.sum_congr rfl fun r hr => χ_one l ((dot r x).trans ((mul_le_of_le_one_left (norm_nonneg _) (a r hr)).trans h))]
    have : (T.card : ℂ) = (q v : ℂ) ^ l := by exact_mod_cast hc
    simp [this, pow_mul]
  · obtain ⟨i, hi⟩ := not_forall.1 (mt (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h)
    obtain ⟨y, hy, n⟩ := L.dif.2.non _ (not_le.1 (mt (χ_le l _).1 hi))
    have n1 : ‖(Pi.single i y : Fin (m + 1) → kv v)‖ ≤ 1 := by rwa [Pi.norm_single]
    have := perm (fun r r' => ‖r + Pi.single i y - r'‖ ≤ ‖L.ϖ.val ^ l‖) (f := fun r => χ L l (r ⬝ᵥ x) * χ L l (y * x i)) (g := fun r => χ L l (r ⬝ᵥ x))
      (fun r hr => u _ ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a r hr) n1)))
      (fun r hr => (existsUnique_congr fun r' => by rw [norm_sub_rev, ← sub_eq_add_neg, sub_sub_eq_add_sub]).1
        (u (r + -Pi.single i y) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a r hr) (by rwa [norm_neg])))))
      fun r _ r' _ e => by
        rw [← χ_add, ← single_dotProduct, ← add_dotProduct]
        exact χ_eq l (by rw [← sub_dotProduct]; exact (dot _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans e))
    rw [← Finset.sum_mul] at this
    exact eq_zero_of_mul_eq_self_right (fun e => n (by rw [← e, χ]; congr 2; ring)) this

theorem small {s : kv v} (h : ‖s‖ < 1) : ‖s‖ ≤ ‖L.ϖ.val‖ := by
  by_cases h0 : s = 0
  · simp [h0]
  have p := B.pow 1
  rw [pow_one, pow_one, ← _root_.zpow_neg_one] at p
  rw [norm_eq_zpow_neg_order₂ h0, zpow_lt_one_iff_right₀ B.q1] at h
  rw [norm_eq_zpow_neg_order₂ h0, p, zpow_le_zpow_iff_right₀ B.q1]; omega

theorem cell {b : GL (Fin (m + 1)) (kv v)} (hb : b ∈ KO v (m + 1)) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) (kv v)) :
    (∀ i j, ‖((b * L.g₀ l)⁻¹.val * x * (L.g₀ l).val) i j‖ ≤ 1) ∧ Row v (L.ϖ.val ^ l) ((b * L.g₀ l)⁻¹.val * x * (L.g₀ l).val) ↔
      (∀ i j, ‖x i j‖ ≤ 1) ∧ ‖c x - c b.val‖ ≤ ‖L.ϖ.val ^ l‖ := by
  have e1 : (∀ i j, ‖x i j‖ ≤ 1) ↔ ∀ i j, ‖(b⁻¹.val * x) i j‖ ≤ 1 := by
    rw [forall_comm, @forall_comm _ _ fun i j => ‖(b⁻¹.val * x) i j‖ ≤ 1]
    refine forall_congr' fun j => ?_
    rw [← pi_norm_le_iff_of_nonneg zero_le_one, ← pi_norm_le_iff_of_nonneg zero_le_one, ← mv_eq (inv_mem hb)]; rfl
  rw [e1, ← mv_eq (inv_mem hb), mulVec_sub, c_inv, ← c_mul, _root_.mul_inv_rev, Units.val_mul, mul_assoc _ _ x, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  generalize b⁻¹.val * x = y
  have e : ∀ i j, ((L.g₀ l)⁻¹.val * y * (L.g₀ l).val) i j = (if i = last m then L.ϖ.val ^ l else 1) * y i j / if j = last m then L.ϖ.val ^ l else 1 := fun i j => by
    show (diagonal _ * y * diagonal _ : Matrix _ _ _) i j = _
    have := L.δ.ne_zero
    rw [mul_diagonal, diagonal_mul]; beta_reduce; split_ifs <;> simp <;> field_simp
  have t0 := norm_pos_iff.2 (p0 (L := L) l)
  have t1 := p1 B l
  have t2 := p0 (L := L) l
  generalize L.ϖ.val ^ l = t at *
  simp only [Row, e, Fin.forall_fin_succ', Fin.castSucc_ne_last, ite_true, ite_false, norm_one, mul_div_cancel_left₀ _ t2, Pi.sub_apply, c_apply, Pi.single_apply, one_mul, div_one, sub_zero,
    norm_div, norm_mul, div_le_one t0, mul_le_iff_le_one_right t0]
  exact ⟨fun h => ⟨⟨fun i => ⟨(h.1.1 i).1, (h.1.1 i).2.trans t1⟩, h.2.1, h.1.2.2⟩, fun i => (h.1.1 i).2, h.2.2⟩,
    fun h => ⟨⟨fun i => ⟨(h.1.1 i).1, h.2.1 i⟩, fun i => (mul_le_of_le_one_right t0.le (h.1.2.1 i)).trans t1, h.1.2.2⟩, h.1.2.1, h.2.2⟩⟩

end ColSum
end GeneralLinearForms.Newforms
