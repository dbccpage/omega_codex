import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Cutoff.LatticeExponent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelCutExistence
open GeneralLinearForms.Proofs₂.CutoffBaseCase GeneralLinearForms.LevelCuts GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.KirillovFinitePlaces

theorem main : NumberFieldPlaces.St_q1 → ConverseTheoremPreliminaries.St_base → GeneralLinearForms.LevelCuts.SingleColumnCutOperator := by
  intro _ ⟨_, hb, hx, hc, _, _, hp, hd, _, _, _, _, hm, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ k _ _ n S M l ln ⟨⟨v0, hv0⟩, hM, hq⟩
  have A := hb k
  have C := hc k n
  have Q := hm (Ad k) n
  obtain ⟨ψ1, ψ2, -, -, ψ3⟩ := hp k
  obtain ⟨D, hD⟩ := hd k
  let cu : (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 (1 : k) one_ne_zero)
  have cu1 : cu.val = algebraMap k _ (1 : k) := rfl
  let E : (Ad k)ˣ := D * M⁻¹ * cu⁻¹
  have cE : ∀ x, algebraMap k _ (1 : k) * (E.val * x) = (D * M⁻¹).val * x := fun x => by
    rw [← cu1, ← mul_assoc, ← Units.val_mul]; simp only [E, mul_comm cu, inv_mul_cancel_right]
  have ρ0 : ∀ v, 0 < ‖pv v M.val‖ := fun v => norm_pos_iff.2 (M.isUnit.map _).ne_zero
  have D1 : ∀ v, 1 ≤ ‖pv v D.val‖ := fun v => by
    have := hD.2.1 v
    rw [map_units_inv, norm_inv] at this
    exact (inv_le_one₀ (norm_pos_iff.2 (D.isUnit.map _).ne_zero)).1 this
  have lt : ∀ v ∈ S, ‖pv v M.val‖ < 1 := fun v hv => (le_mul_of_one_le_right (norm_nonneg _) (D1 v)).trans_lt (hq D hD v hv)
  have cu0 : cu = 1 := Units.ext (by simp [cu])
  obtain ⟨e, e2, he⟩ : ∃ e : ℕ, e = 2 ∧ ∀ v ∈ S, ‖pv v E.val‖ * ‖pv v M.val‖ ^ e ≤ 1 := ⟨2, rfl, fun v hv => by
    have h1 := (hq D hD v hv).le
    have h2 := (ρ0 v).ne'
    simp only [E, cu0, inv_one, mul_one, Units.val_mul, map_mul, map_units_inv, norm_mul, norm_inv]
    calc _ = ‖pv v M.val‖ * ‖pv v D.val‖ := by field_simp
      _ ≤ 1 := h1⟩
  rw [show M ^ 5 = M ^ (2 * e + 1) by rw [e2]]
  obtain ⟨Λ, Λ', hΛ, hΛ', _⟩ := exists_lattice_finite_quotient A hx S (l + 1) (E * M⁻¹).val (D * M⁻¹).val
  have := Fintype.ofFinite (Λ ⧸ Λ')
  let u : Λ → Fin (l + 1) → Ad k := fun o => E.val • o.1
  let cc : Λ → G k n := fun o => RankinSelbergDefinitions.col (l + 1) (u o)
  let bb : Λ → ℂ := fun o => conj (psi ((D * M⁻¹).val * o.1 (Fin.last l)))
  have ca : ∀ o o', cc (o + o') = cc o * cc o' := fun o o' => Eq.trans (congrArg (RankinSelbergDefinitions.col (l + 1)) (funext fun i => by
    simp only [u, AddSubgroup.coe_add, smul_add, Pi.add_apply])) (Q.col _ _ _).2.1
  have cz : cc 0 = 1 := left_eq_mul.1 (by rw [← ca 0, add_zero])
  have ci : ∀ o, (cc o)⁻¹ = cc (-o) := fun o => inv_eq_of_mul_eq_one_right (by rw [← ca, add_neg_cancel, cz])
  have ba : ∀ o o', bb (o + o') = bb o * bb o' := fun o o' => by
    simp only [bb, AddSubgroup.coe_add, Pi.add_apply, mul_add, ψ1, map_mul]
  have c1 : ∀ o, glInfiniteComponent (cc o) = 1 := fun o => col_one _ _ fun i => by
    simp only [u, Pi.smul_apply, smul_eq_mul, map_mul, norm_le_zero_iff.1 ((hΛ _).1 o.2 i).1.1, mul_zero]
  have c2 : ∀ o, IsTrivialOff (S : Set (Pl k)) (cc o) := fun o w a => col_one _ _ fun i => by
    simp only [u, Pi.smul_apply, smul_eq_mul, map_mul, ((hΛ _).1 o.2 i).2 _ a, mul_zero]
  have t1 : ∀ v, 1 ≤ (‖pv v M.val‖ ^ e)⁻¹ := fun v => (one_le_inv₀ (pow_pos (ρ0 v) _)).2 (pow_le_one₀ (ρ0 v).le (hM.2.1 v))
  have c4 : ∀ o v, mb (gv v (cc o)).val (‖pv v M.val‖ ^ e)⁻¹ := fun o v => by
    refine sub_add_cancel (gv v (cc o)).val 1 ▸ mb.add ?_ (matrixBound_one_one.mono (t1 v))
    by_cases b : v ∈ S
    · refine col_sub_one_entries_bounded (zero_le_one.trans (t1 v)) fun i => ?_
      simp only [u, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (((hΛ _).1 o.2 i).1.2 v)).trans (by
        rw [← one_div, le_div_iff₀ (pow_pos (ρ0 v) _)]; exact he v b)
    · intro x y; rw [c2 o v b, Units.val_one, sub_self]; exact norm_zero.trans_le (zero_le_one.trans (t1 v))
  have nr : ∀ t ∈ Λ', Near (S : Set (Pl k)) 0 M (cc t) := by
    have : ∀ t ∈ Λ', ∀ v, mb ((gv v (cc t)).val - 1) ‖pv v M.val‖ := fun t a v => col_sub_one_entries_bounded (norm_nonneg _) fun i => by
      have := ((hΛ' _).1 a i).1 v
      rw [Units.val_mul, mul_right_comm, map_mul, map_units_inv, norm_mul, norm_inv, mul_inv_le_iff₀ (ρ0 v), one_mul] at this
      exact this
    exact fun t a => near_of C hM.2.1 (c1 _) (c2 _) fun v => ⟨this t a v, by rw [ci]; exact this _ (neg_mem a) v⟩
  have bt : ∀ t ∈ Λ', bb t = 1 := fun t a => by
    simp only [bb]; rw [ψ3 _ ((hΛ' _).1 a _).2]
    simp [ee, norm_le_zero_iff.1 ((hΛ _).1 t.2 _).1.1]
  have b0 : bb 0 = 1 := bt 0 (zero_mem _)
  refine ⟨∑ j : Λ ⧸ Λ', Finsupp.single (cc j.out) ((Fintype.card (Λ ⧸ Λ') : ℂ)⁻¹ * bb j.out),
    fun y hy => ?_, fun F lv => ⟨fun y g hy => ?_, fun g x gO gQ xO => ?_⟩⟩
  · obtain ⟨j, rfl⟩ := supp_sum _ _ hy
    exact ⟨⟨c1 _, c2 _⟩, _, rfl⟩
  · rw [act_sum, act_sum]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ((congrArg F (show g * y * cc j.out = g * cc j.out * ((cc j.out)⁻¹ * y * cc j.out) by group)).trans
      (lv _ _ (near_conj₂ C hM.2.1 hy fun v => ⟨c4 _ v, by rw [ci]; exact c4 _ v, le_of_eq ?_⟩)))
    have := (ρ0 v).ne'
    simp only [Units.val_pow_eq_pow_val, map_pow, norm_pow]
    field_simp
    ring
  let h : Λ → ℂ := fun o => bb o * F (g * x * cc o)
  have hin : ∀ o, ∀ t ∈ Λ', h (o + t) = h o := fun o t a => by
    simp only [h]; rw [ba, bt t a, mul_one, ca, ← mul_assoc, lv _ _ (nr t a)]
  have cm : ∀ o, x * cc o = cc o * x := fun o => C.ext _ _ (by simp [c1]) fun w => by
    by_cases e : w ∈ S
    · simp [xO w e]
    · simp [c2 o w e]
  have h0 : h 0 = F (g * x) := by simp [h, b0, cz]
  let el : Fin (l + 1) → Ad k := Pi.single (Fin.last l) 1
  have key : ∀ p (ρ : Fin (l + 1) → Ad k), p ≤ l + 1 → IsPartialWhittakerType 1 S p F → (∀ o, sup p (g * cc o * g⁻¹) = ρ ⬝ᵥ u o) →
      act (∑ j : Λ ⧸ Λ', Finsupp.single (cc j.out) ((Fintype.card (Λ ⧸ Λ') : ℂ)⁻¹ * bb j.out)) F (g * x) =
        if ∀ o : Λ, psi ((ρ - el) ⬝ᵥ (D * M⁻¹).val • o.1) = 1 then F (g * x) else 0 := fun p ρ pl ty hs => by
    rw [act_sum, ← h0, ← average_quotient_character_eq_ite Λ' h (fun o : Λ => psi ((ρ - el) ⬝ᵥ (D * M⁻¹).val • o.1)) hin fun o o0 => ?_, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    have z := (mat Q ln gQ (u o0)).1
    have := ty (g * cc o0 * g⁻¹) (g * x * cc o) ⟨z.1, fun a b e => z.2 a b (e.trans_le pl)⟩
      ⟨by simp [gO.1, c1], fun v e => by simp [gO.2 v e, c2 o0 v e]⟩
    rw [show g * cc o0 * g⁻¹ * (g * x * cc o) = g * x * cc (o + o0) from
      (show _ = g * (cc o0 * x) * cc o by group).trans (by rw [← cm, add_comm, ca]; group), hs] at this
    have e1 : algebraMap k _ (1 : k) * (ρ ⬝ᵥ u o0) = ρ ⬝ᵥ (D * M⁻¹).val • o0.1 := by
      simp only [dotProduct, Finset.mul_sum, u, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, cE]
    have eb : bb o0 = conj (psi (el ⬝ᵥ (D * M⁻¹).val • o0.1)) := by simp [bb, el]
    have d3 := ψ1 ((ρ - el) ⬝ᵥ (D * M⁻¹).val • o0.1) (el ⬝ᵥ (D * M⁻¹).val • o0.1)
    rw [← add_dotProduct, sub_add_cancel] at d3
    have d4 : conj (psi (el ⬝ᵥ (D * M⁻¹).val • o0.1)) * psi (el ⬝ᵥ (D * M⁻¹).val • o0.1) = 1 := by rw [conj_mul', ψ2]; simp
    simp only [h]; rw [this, ba, eb, e1, d3]
    linear_combination (bb o * psi ((ρ - el) ⬝ᵥ (D * M⁻¹).val • o0.1) * F (g * x * cc o)) * d4
  have ll : l < n := by omega
  refine ⟨fun ty => ?_, fun p pl ty => ?_⟩
  · rw [key (l + 1) 0 le_rfl ty fun o => by rw [(mat Q ln gQ _).2, if_neg (lt_irrefl _), zero_dotProduct], if_neg]
    intro a
    have := cong A hD (fun o b => a ⟨o, (hΛ o).2 b⟩) hv0 (Fin.last l)
    simp only [el, Pi.sub_apply, Pi.zero_apply, Pi.single_eq_same, zero_sub, map_neg, map_one, norm_neg, norm_one] at this
    exact absurd (lt v0 hv0) (not_lt.2 this)
  · rw [key p (fun i => g.val ⟨l, by omega⟩ (i.castLE ln.le)) (by omega) ty fun o => by rw [(mat Q ln gQ _).2, if_pos (by omega)]]
    refine if_congr ⟨fun a v hv i j il jl => ?_, fun a o => triv A hp hD (fun v hv j => ?_) ((hΛ _).1 o.2)⟩ rfl rfl
    · have := cong A hD (fun o b => a ⟨o, (hΛ o).2 b⟩) hv ⟨j, by omega⟩
      obtain rfl : i = ⟨l, ll⟩ := Fin.ext il
      simpa [el, Pi.single_apply, Fin.ext_iff, apply_ite (pv v), gv, eq_comm] using this
    · have := a v hv ⟨l, by omega⟩ (j.castLE ln.le) rfl (by simpa using Nat.lt_succ_iff.1 j.2)
      simpa [el, Pi.single_apply, Fin.ext_iff, apply_ite (pv v), gv, eq_comm] using this

end GeneralLinearForms.Proofs₂.LevelCutExistence
