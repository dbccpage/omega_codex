import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.HeckeOperators.LargestEntry

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCosetsAndRowNorms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (nrm_unif)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → SymmetricFunctions.St_cos → ArchimedeanConverse.PrimitiveLastRowDecomposition → ArchimedeanConverse.St_hk1 := by
  intro hb hcm hcos _ k _ _ u n ϖ hϖ hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc := hcm k (m + 1)
  have dv : ∀ x : ℝ, x / q u = x * ‖ϖ.val‖ := fun x => by rw [nrm_unif hb u hϖ, div_eq_mul_inv]
  have ht := pi_lt (hb k) hϖ
  have outO : ∀ h ∈ O1 u (m + 1) ϖ, ∃ κ ∈ KO u (m + 1), ∃ κ' ∈ KO u (m + 1), h.out = κ * blockScalarDiagonal 1 ϖ * κ' := by
    rintro h ⟨κ₁, e⟩
    have e1 : ((κ₁.val * blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)) : _ ⧸ KO u (m + 1)) = (h.out : _ ⧸ KO u (m + 1)) := by
      rw [QuotientGroup.out_eq']; exact e
    exact ⟨κ₁.val, κ₁.2, _, QuotientGroup.eq.1 e1, by rw [mul_inv_cancel_left]⟩
  have memO : ∀ κ ∈ KO u (m + 1), ((κ * blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) _) : _ ⧸ KO u (m + 1)) ∈ O1 u (m + 1) ϖ := fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩
  have chr : ∀ v : Fin (m + 1) → u.adicCompletion k, v ≠ 0 → ∀ κ ∈ KO u (m + 1),
      ‖(v ᵥ* κ.val) ᵥ* (blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)).val‖ = ‖v‖ * ‖ϖ.val‖ → IsFirstEntryStrictlyLargest (v ᵥ* κ.val) := by
    intro v hv κ hκ e
    by_contra hs
    rw [d2 ht.le hs, norm_vecMul_of_mem_KO (hb k) hc hκ] at e
    have : 0 < ‖v‖ := norm_pos_iff.2 hv
    nlinarith
  refine ⟨?_, outO, memO, fun v hv => ⟨fun h hh => ?_, ?_⟩, fun h hh => ?_⟩
  · obtain ⟨U, -, hU⟩ := hcos k u (m + 1) 1 ϖ hϖ hn
    have fin : {x : Finset (Fin (m + 1)) × GL (Fin (m + 1)) (u.adicCompletion k) | x.1.card = 1 ∧ x.2 ∈ U x.1}.Finite := by
      refine (Set.finite_iUnion fun I : Finset (Fin (m + 1)) => (Set.finite_singleton I).prod (U I).finite_toSet).subset fun x hx => ?_
      exact Set.mem_iUnion.2 ⟨x.1, rfl, hx.2⟩
    have := fin.image (fun x : Finset (Fin (m + 1)) × GL (Fin (m + 1)) (u.adicCompletion k) =>
      ((x.2 * dg fun j => if j ∈ x.1 then ϖ else 1 : GL (Fin (m + 1)) _) : _ ⧸ KO u (m + 1)))
    rw [hU.image_eq] at this
    exact this
  · obtain ⟨κ, hκ, κ', hκ', e⟩ := outO h hh
    rw [e, no (hb k) hc hκ', dv]
    by_cases hs : IsFirstEntryStrictlyLargest (v ᵥ* κ.val)
    · right; rw [d1 hb hϖ hs, norm_vecMul_of_mem_KO (hb k) hc hκ]
    · left; rw [d2 ht.le hs, norm_vecMul_of_mem_KO (hb k) hc hκ]
  · obtain ⟨κ, hκ, hs⟩ := ex_k (hb k) hc v hv
    refine ⟨_, ⟨memO κ hκ, ?_⟩, ?_⟩
    · obtain ⟨κ₁, hκ₁, κ', hκ', e⟩ := outO _ (memO κ hκ)
      have e2 : ((κ * blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)) : _ ⧸ KO u (m + 1)).out = κ * blockScalarDiagonal 1 ϖ * ((κ * blockScalarDiagonal 1 ϖ)⁻¹ *
          ((κ * blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)) : _ ⧸ KO u (m + 1)).out) := by rw [mul_inv_cancel_left]
      rw [e2, no (hb k) hc (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm), d1 hb hϖ hs, norm_vecMul_of_mem_KO (hb k) hc hκ, dv]
    · rintro h ⟨hh, hn'⟩
      obtain ⟨κ₁, hκ₁, κ', hκ', e⟩ := outO h hh
      rw [e, no (hb k) hc hκ', dv] at hn'
      have s1 := chr v hv κ₁ hκ₁ hn'
      have eh : h = ((κ₁ * blockScalarDiagonal 1 ϖ * κ' : GL (Fin (m + 1)) (u.adicCompletion k)) : _ ⧸ KO u (m + 1)) := by rw [← e, QuotientGroup.out_eq']
      rw [eh]
      refine QuotientGroup.eq.2 ?_
      have s2 : IsFirstEntryStrictlyLargest ((v ᵥ* κ₁.val) ᵥ* (κ₁⁻¹ * κ).val) := by rwa [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_left]
      have := mul_mem (inv_mem hκ') (cjK hb hc hϖ (mul_mem (inv_mem hκ₁) hκ) s1 s2)
      convert this using 1
      group
  · obtain ⟨κ, hκ, κ', hκ', e⟩ := outO h hh
    refine ⟨Pi.single 0 1 ᵥ* (κ⁻¹).val, by rw [norm_vecMul_of_mem_KO (hb k) hc (inv_mem hκ), e0_norm], fun v c hvc => ?_⟩
    rw [e, no (hb k) hc hκ', dv]
    set r := (v - c • (Pi.single 0 1 ᵥ* (κ⁻¹).val)) ᵥ* κ.val with hr
    have nr : ‖r‖ < ‖c‖ := by rw [hr, norm_vecMul_of_mem_KO (hb k) hc hκ]; exact hvc
    have ev : v ᵥ* κ.val = c • Pi.single 0 1 + r := by
      rw [hr, Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
      abel
    have hs : IsFirstEntryStrictlyLargest (v ᵥ* κ.val) := fun j hj => by
      rw [ev]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, hj, if_false, if_true, smul_eq_mul, mul_zero, mul_one, zero_add]
      rw [iso (hb k) (lt_of_le_of_lt (norm_le_pi_norm r 0) nr)]
      exact lt_of_le_of_lt (norm_le_pi_norm r j) nr
    rw [d1 hb hϖ hs, norm_vecMul_of_mem_KO (hb k) hc hκ]

end GeneralLinearForms.Proofs₂.HeckeCosetsAndRowNorms
