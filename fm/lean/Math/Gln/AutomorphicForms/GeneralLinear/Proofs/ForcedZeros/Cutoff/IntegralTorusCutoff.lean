import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.Cutoff.LevelOfTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalCutoffOperators
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem D_ev (hb : AdeleComponentProperties k) (D : (Ad k)ˣ) (v : Pl k) (x : v.adicCompletion k) : D.val * ev v x = ev v (pv v D.val * x) := by
  apply hb.ext
  · rw [map_mul, (hb.ev v _).1, (hb.ev v _).1, mul_zero]
  · intro u
    by_cases hu : u = v
    · subst hu; rw [map_mul, (hb.ev u _).2.1, (hb.ev u _).2.1]
    · rw [map_mul, (hb.ev v _).2.2 u hu, (hb.ev v _).2.2 u hu, mul_zero]

theorem ev_add (hb : AdeleComponentProperties k) (v : Pl k) (x y : v.adicCompletion k) : ev v (x + y) = ev v x + ev v y := by
  apply hb.ext
  · rw [map_add, (hb.ev v _).1, (hb.ev v _).1, (hb.ev v _).1, add_zero]
  · intro u
    by_cases hu : u = v
    · subst hu; rw [map_add, (hb.ev u _).2.1, (hb.ev u _).2.1, (hb.ev u _).2.1]
    · rw [map_add, (hb.ev v _).2.2 u hu, (hb.ev v _).2.2 u hu, (hb.ev v _).2.2 u hu, add_zero]

theorem mean12 (hb : St_bas) (hC : St_cmp) (hpsi : St_psi) (hm : St_mat) (h1 : St_co1) (h2 : St_co2) (v : Pl k) [ProperSpace (v.adicCompletion k)] (h2n : 2 ≤ n)
    (D : (Ad k)ˣ) (hD : IsDif D) (Mv : (Ad k)ˣ) (φ : AdelicBoundedContinuous k n) (hinv : IsInvariantRationalUnipotentFromRow n φ) (hLv : Lev {v} Mv φ) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (y : J → G k n), (∀ j, IsTrivialOffPlaces {v} (y j)) ∧ (∃ M₀, IsModulus₂ {v} M₀ ∧ Lev {v} M₀ (Top Finset.univ c y φ)) ∧
      ∀ z, gv v z = 1 → ∀ t : (v.adicCompletion k)ˣ, (‖t.val‖ ≤ 1 → co 1 0 (Top Finset.univ c y φ) (z * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = co 1 0 φ (z * finitePlaceEmbedding v (blockScalarDiagonal 1 t))) ∧
        (1 < ‖t.val‖ → co 1 0 (Top Finset.univ c y φ) (z * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = 0) := by
  have hc := hC k n
  have hW := hc.opn 1 Mv one_pos
  have hpre : (LocalElementaryUnipotent n v) ⁻¹' {y : G k n | Near Set.univ 1 Mv y} ∈ 𝓝 (0 : v.adicCompletion k) :=
    (continuous_Yy (hb k) v).continuousAt.preimage_mem_nhds (by rw [Yy_zero_eq_one (hb k) hm]; exact hW)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hsmall : ∀ x : v.adicCompletion k, ‖x‖ ≤ δ / 2 → Near {v} 0 Mv (LocalElementaryUnipotent n v x) := fun x hx =>
    near_on (on_singleton_Yy (hb k) hm v x) (hball (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  obtain ⟨J, iJ, x, hJ, hxR, hperm⟩ := repsAdd v ‖pv v D.val‖ (δ / 2) (norm_nonneg _) (by linarith)
  have hN : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨J, iJ, fun _ => (Fintype.card J : ℂ)⁻¹, fun j => LocalElementaryUnipotent n v (x j), fun j => on_singleton_Yy (hb k) hm v _,
    lev_tr hc _ _ v (fun j => on_singleton_Yy (hb k) hm v _) Mv φ hLv, fun z hz t => ?_⟩
  set χ : v.adicCompletion k → ℂ := fun a => psi (ev v (t.val * a)) with hχ
  have hadd : ∀ a b, χ (a + b) = χ a * χ b := fun a b => by
    simp only [hχ]; rw [mul_add, ev_add (hb k), (hpsi k).1]
  have hkey : ∀ a, co 1 0 φ (z * finitePlaceEmbedding v (blockScalarDiagonal 1 t) * LocalElementaryUnipotent n v a) = χ a * co 1 0 φ (z * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) := fun a => by
    have hZ : IsUnipotentTrivialColumns₂ (0 + 1) (LocalElementaryUnipotent n v (t.val * a)) := ((hm (Ad k) n).col 1 _ 0).1
    rw [mul_assoc, jFin_dia_mul_Yy (hb k) hC hm (by omega) v t a, ← mul_assoc, ← comm_on hc v _ z (on_singleton_Yy (hb k) hm v _) hz, mul_assoc,
      (h2 k n 1 φ hinv 0).2.1 _ _ hZ, sup_Yy_eq_ev hm h2n, map_one, one_mul]
  have hsum : co 1 0 (Top Finset.univ (fun _ => (Fintype.card J : ℂ)⁻¹) (fun j => LocalElementaryUnipotent n v (x j)) φ) (z * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) =
      (Fintype.card J : ℂ)⁻¹ * (∑ j, χ (x j)) * co 1 0 φ (z * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) := by
    rw [Top_co h1]
    simp only [hkey]
    rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  have hDpos : 0 < ‖pv v D.val‖ := by
    have h3 : ‖pv v D.val‖ * ‖pv v (D⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    rcases (norm_nonneg (pv v D.val)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h3; exact absurd h3 zero_ne_one
  have hDne : pv v D.val ≠ 0 := norm_pos_iff.1 hDpos
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have h1' : ∀ j, χ (x j) = 1 := fun j => by
      have := (hD.2.2 v t.val).2 ht ((pv v D.val)⁻¹ * x j) (by
        rw [norm_mul, norm_inv, inv_mul_le_iff₀ hDpos, mul_one]; exact hxR j)
      rw [D_ev (hb k)] at this
      simp only [hχ]
      have e : pv v D.val * (t.val * ((pv v D.val)⁻¹ * x j)) = t.val * x j := by field_simp
      rwa [e] at this
    rw [hsum]
    simp only [h1', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ hN, one_mul]
  · rw [hsum]
    by_cases hw : co 1 0 φ (z * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = 0
    · rw [hw, mul_zero]
    · have htr : ∀ a, ‖a‖ ≤ δ / 2 → χ a = 1 := fun a ha => by
        have e1 := hkey a
        rw [TestFunctionSupport.co_lev h1 1 φ hLv (hsmall a ha)] at e1
        exact (mul_right_cancel₀ hw (by rw [one_mul]; exact e1)).symm
      have hne : ¬ ∀ x', ‖x'‖ ≤ 1 → psi (D.val * ev v (t.val * x')) = 1 := fun h => absurd ((hD.2.2 v t.val).1 h) (not_le.2 ht)
      push Not at hne
      obtain ⟨x₁, hx₁, hx₁'⟩ := hne
      have ha : χ (pv v D.val * x₁) ≠ 1 := by
        simp only [hχ]
        rw [D_ev (hb k)] at hx₁'
        have e : t.val * (pv v D.val * x₁) = pv v D.val * (t.val * x₁) := by ring
        rwa [e]
      obtain ⟨σ, hσ⟩ := hperm (pv v D.val * x₁) (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hx₁)
      rw [orthogonality_sum_character_eq_zero x (δ / 2) χ hadd htr _ σ hσ ha, mul_zero, zero_mul]

end GeneralLinearForms.Proofs₂.LocalCutoffOperators
