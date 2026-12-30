import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.MaassToAdelicForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinityToFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ClassicalMaassForms.St_q0 → ClassicalHecke.RatFinitePlacesPrimes → ClassicalHecke.St_q3 → ClassicalHecke.St_row → ClassicalHecke.RationalInfinityToFiniteTransfer := by
  intro hB hC hq0 hq3a hq3 _ n N χ τ e M Ψ γ c y x hL hc hy hw
  obtain ⟨hN, hMN, hInv, hLev, hPc⟩ := hL
  have B := hB ℚ
  have C := hC ℚ (n + 1)
  obtain ⟨q1, -, -, q4, q5, q6, -⟩ := hq0 (n + 1) τ e
  have hint : ∀ (v : Pl ℚ) (t : ℤ), ‖(t : v.adicCompletion ℚ)‖ ≤ 1 := by
    intro v t
    obtain ⟨p, hp, hq⟩ := hq3a.2.1 v
    exact ((hq3 v p hp hq).2.2.1 t).1
  obtain ⟨κ, hκ1, hκ2⟩ := C.ex 1 (fun w => if ‖(N : w.adicCompletion ℚ)‖ = 1 then 1 else gv w (rat γ)) (Filter.Eventually.of_forall fun w => by
    show (if ‖(N : w.adicCompletion ℚ)‖ = 1 then 1 else gv w (rat γ)) ∈ KO w (n + 1)
    split_ifs with h
    · exact one_mem _
    · rcases hw w with h' | h'
      · exact absurd h'.2 h
      · exact h'.2.1)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (rat γ)⁻¹ * infinitePlaceEmbedding _ e (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) := ⟨_, rfl⟩
  have hgr : gr τ δ = 1 := by rw [hδ, map_mul, map_inv, q6, (q1 _).1, inv_mul_cancel]
  have hginf : glInfiniteComponent δ = 1 := (q4 δ).1 hgr
  have hgv : ∀ w, gv w δ = (gv w (rat γ))⁻¹ := by intro w; rw [hδ, map_mul, map_inv, (q1 _).2 w, mul_one]
  have hone : ∀ v : Pl ℚ, (1 : GL (Fin (n + 1)) (v.adicCompletion ℚ)) ∈ KO v (n + 1) ∧
      ∀ a b, ‖((1 : GL (Fin (n + 1)) (v.adicCompletion ℚ)).val - 1) a b‖ ≤ ‖(N : v.adicCompletion ℚ)‖ :=
    fun v => ⟨one_mem _, fun a b => by simp⟩
  have hK0 : K0 N κ c := by
    refine ⟨hc, hκ1, fun v => ?_⟩
    rw [hκ2 v]
    by_cases h : ‖(N : v.adicCompletion ℚ)‖ = 1
    · rw [if_pos h]
      refine ⟨⟨one_mem _, fun b => ?_⟩, fun _ => rfl⟩
      rw [h]
      have e1 : ((1 : GL (Fin (n + 1)) (v.adicCompletion ℚ)).val - (c : v.adicCompletion ℚ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (v.adicCompletion ℚ))) (Fin.last n) b
          = (((if Fin.last n = b then 1 - c else 0 : ℤ)) : v.adicCompletion ℚ) := by
        simp only [Units.val_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [e1]; exact hint v _
    · rw [if_neg h]
      rcases hw v with h' | h'
      · exact absurd h'.2 h
      · exact ⟨h'.2, fun h'' => absurd h'' h⟩
  have hSmallSpreadSmallDefect : Near Set.univ 0 M (κ * y * δ) := by
    refine ⟨by rw [map_mul, map_mul, hκ1, hy, hginf]; simp only [mul_one, Units.val_one, sub_self]; exact norm_zero.le, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
    rw [map_mul, map_mul, hκ2, hgv, hMN v]
    rcases hw v with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h2, h1, one_mul, mul_inv_cancel]; exact hone v
    · by_cases h : ‖(N : v.adicCompletion ℚ)‖ = 1
      · rw [if_pos h, h1, one_mul, one_mul, h]
        have hk := inv_mem h2.1
        refine ⟨hk, fun a b => ?_⟩
        have h3 := ((C.ko v _).1 hk a b).1
        rw [Matrix.sub_apply, sub_eq_add_neg]
        refine ((B.nrm v _).2.2 _).2.trans (max_le h3 ?_)
        rw [norm_neg, Matrix.one_apply]
        split_ifs
        · simp
        · simp
      · rw [if_neg h, h1, mul_one, mul_inv_cancel]; exact hone v
  calc Ψ (infinitePlaceEmbedding _ e (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * x))
      = Ψ (rat γ⁻¹ * infinitePlaceEmbedding _ e (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * x)) :=
        (hInv γ⁻¹ _ (fun a b h => absurd a.2 (by omega))).symm
    _ = Ψ (δ * infinitePlaceEmbedding _ e x) := by rw [map_mul (infinitePlaceEmbedding _ e), map_inv, hδ, mul_assoc]
    _ = Ψ (infinitePlaceEmbedding _ e x * δ) := by rw [(q5 δ x hgr).eq]
    _ = Ψ (infinitePlaceEmbedding _ e x * y⁻¹ * κ⁻¹ * (κ * y * δ)) := by congr 1; group
    _ = Ψ (infinitePlaceEmbedding _ e x * y⁻¹ * κ⁻¹) := hLev _ _ hSmallSpreadSmallDefect
    _ = χ (c : ℤ) * Ψ (infinitePlaceEmbedding _ e x * y⁻¹ * κ⁻¹ * κ) := (hPc κ c hK0 _).symm
    _ = χ (c : ℤ) * Ψ (infinitePlaceEmbedding _ e x * y⁻¹) := by rw [inv_mul_cancel_right]

end GeneralLinearForms.Proofs₂.InfinityToFinitePlaces
