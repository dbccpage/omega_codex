import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealPrincipalSeries.MonomialsAndSigns

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OrthogonalReproducingKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

theorem main : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.St_r2 → St_lcR → OrthogonalReproducingKernel₂ := by
  intro _ _ hlc n d ε ν hν
  have hoo := hlc.1 n
  have hc : IsCompact (OO n : Set (GL (Fin n) ℝ)) := (hlc.2.cpt n).1
  set s := sD n d with hs
  have hI : ∀ c c' : s → ℂ, Integrable (fun κ : GL (Fin n) ℝ => TT s c κ.val * TT s c' κ.val) ν := fun c c' =>
    int_cont hν hc _ ((TT_cont s c).mul (TT_cont s c'))
  let B : (s → ℂ) →ₗ[ℂ] (s → ℂ) →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun c c' => ∫ κ : GL (Fin n) ℝ, TT s c κ.val * TT s c' κ.val ∂ν)
    (fun c₁ c₂ c' => by rw [← integral_add (hI _ _) (hI _ _)]; congr 1; funext κ; rw [TT_add]; ring)
    (fun a c c' => by rw [smul_eq_mul, ← integral_const_mul]; congr 1; funext κ; rw [TT_smul]; ring)
    (fun c c₁ c₂ => by rw [← integral_add (hI _ _) (hI _ _)]; congr 1; funext κ; rw [TT_add]; ring)
    (fun a c c' => by rw [smul_eq_mul, ← integral_const_mul]; congr 1; funext κ; rw [TT_smul]; ring)
  have hB : ∀ c c', B c c' = ∫ κ : GL (Fin n) ℝ, TT s c κ.val * TT s c' κ.val ∂ν := fun _ _ => rfl
  let lam : (s → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun c => ∑ e : Fin n → Bool, sg ε e * TT s c (diagonal (sv e))
      map_add' := fun a b => by simp only [TT_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a b => by
        simp only [TT_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring }
  have hlam : ∀ c, lam c = ∑ e : Fin n → Bool, sg ε e * TT s c (diagonal (sv e)) := fun _ => rfl
  have hker : ∀ x, (∀ y, B x y = 0) → ∀ κ ∈ OO n, TT s x κ.val = 0 := fun x hx =>
    zero_of_int hν hc _ (TT_cont s x) (by
      have := hx fun m => conj (x m)
      rw [hB] at this
      simpa only [TT_conj] using this)
  obtain ⟨c, hcB⟩ := solve B (fun x y => by rw [hB, hB]; congr 1; funext κ; ring) lam (fun x hx => by
    rw [hlam]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← ke_val_eq_diagonal, hker x hx (ke e) ((hoo _).2 (tinv_ke_eq_self e)), mul_zero])
  refine ⟨MonomialSum s c, ?_, fun P hP => ?_⟩
  · intro t o ht ho
    let e₀ : Fin n → Bool := fun i => decide ((t i).val = -1)
    have ht' : ∀ i, (t i).val = sv e₀ i := by
      intro i
      have h1 := ht i
      rw [Real.norm_eq_abs, abs_eq zero_le_one] at h1
      by_cases h : (t i).val = -1
      · have h2 : e₀ i = true := decide_eq_true h
        rw [sv, if_pos h2, h]
      · have h2 : e₀ i = false := decide_eq_false h
        rw [sv, if_neg (by rw [h2]; exact Bool.false_ne_true), h1.resolve_right h]
    have hv : (dg t * o).val = diagonal (sv e₀) * o.val := by
      show (diagonal fun i => ((t i : ℝˣ) : ℝ)) * o.val = _
      simp only [ht']
    have hg : (∏ i : Fin n, ((t i).val : ℂ) ^ ε i) = sg ε e₀ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ht']; unfold sv; split_ifs <;> simp
    simp only [evM_monomialSum]
    rw [hv, hg]
    set g := sg ε e₀ with hgd
    have hgg : g * g = 1 := sg_mul_self₆ ε e₀
    let c₁ : s → ℂ := fun m => g * ((ch m.1 (sv e₀) : ℂ) * c m) - c m
    have hT1 : ∀ x, TT s c₁ x = g * TT s c (diagonal (sv e₀) * x) - TT s c x := by
      intro x
      rw [TT_diag]
      simp only [TT, c₁, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hz : ∀ y, B c₁ y = 0 := by
      intro y
      have k1 : ∫ κ : GL (Fin n) ℝ, TT s c (diagonal (sv e₀) * κ.val) * TT s y κ.val ∂ν = g * lam y := by
        have k2 := int_left hν (ke e₀) ((hoo _).2 (tinv_ke_eq_self e₀))
          (fun κ => TT s c κ.val * TT s (fun m => (ch m.1 (sv e₀) : ℂ) * y m) κ.val) ((TT_cont s _).mul (TT_cont s _))
        simp only [Units.val_mul, ke_val_eq_diagonal, ← TT_diag, diag_sq] at k2
        rw [k2]
        have k3 := hcB fun m => (ch m.1 (sv e₀) : ℂ) * y m
        rw [hB] at k3
        simp only [TT_diag]
        rw [k3, hlam, hlam, Finset.mul_sum,
          ← Equiv.sum_comp (involutive_xr e₀).toPerm (fun e => g * (sg ε e * TT s y (diagonal (sv e))))]
        refine Finset.sum_congr rfl fun e _ => ?_
        show _ = g * (sg ε (xr e₀ e) * TT s y (diagonal (sv (xr e₀ e))))
        rw [← TT_diag, diagonal_sv_mul_diagonal_sv, sg_xr_eq_mul, ← mul_assoc, ← mul_assoc, hgg, one_mul]
      rw [hB]
      simp only [hT1, sub_mul, mul_assoc]
      have hI2 : Integrable (fun κ : GL (Fin n) ℝ => g * (TT s c (diagonal (sv e₀) * κ.val) * TT s y κ.val)) ν := by
        simp only [TT_diag]; exact (hI _ y).const_mul g
      rw [integral_sub hI2 (hI c y), integral_const_mul, k1]
      have k4 := hcB y
      rw [hB] at k4
      rw [k4]
      linear_combination lam y * hgg
    have h0 := hker c₁ hz o ((hoo _).2 ho)
    rw [hT1] at h0
    linear_combination g * h0 - TT s c (diagonal (sv e₀) * o.val) * hgg
  · simp only [evM_monomialSum, ev_P s P (supp_le P hP)]
    have := hcB fun m => P.coeff m.1
    rw [hB] at this
    rw [this]
    rfl

end GeneralLinearForms.GodementJacquet.OrthogonalReproducingKernel
