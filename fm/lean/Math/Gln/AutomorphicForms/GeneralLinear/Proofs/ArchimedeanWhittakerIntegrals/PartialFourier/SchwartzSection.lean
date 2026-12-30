import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.TraceFormula

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierTriangularInversion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem addChar_map_add (a b : 𝕜) : ek (a + b) = ek a * ek b := by
  simp only [ek, map_add, ← Complex.exp_add]; congr 1; push_cast; ring

theorem addChar_zero₃ : ek (0 : 𝕜) = 1 := by simp [ek]

theorem addChar_continuous : Continuous (ek : 𝕜 → ℂ) := by
  unfold ek
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp RCLike.continuous_re))

def sg (n : ℕ) : L n ⊕ Tri n ≃ Fin n × Fin n where
  toFun := Sum.elim (fun p => (p.1.2, p.1.1)) (fun q => q.1)
  invFun q := if h : q.2 < q.1 then Sum.inl ⟨(q.2, q.1), h⟩ else Sum.inr ⟨q, not_lt.1 h⟩
  left_inv := by
    rintro (p | q)
    · exact dif_pos p.2
    · exact dif_neg (not_lt.2 q.2)
  right_inv := by
    intro q
    by_cases h : q.2 < q.1
    · simp only [dif_pos h, Sum.elim_inl]
    · simp only [dif_neg h, Sum.elim_inr]

theorem split_mp {α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace K] (ν : Measure K) [SigmaFinite ν] (σ : α ⊕ β ≃ γ) :
    MeasurePreserving (fun x : γ → K => ((fun a => x (σ (Sum.inl a)), fun b => x (σ (Sum.inr b))) : (α → K) × (β → K)))
      (Measure.pi fun _ => ν) ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : α ⊕ β => ν)).comp (measurePreserving_piCongrLeft (fun _ : γ => ν) σ).symm

theorem T_mp [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [SigmaFinite μ] :
    MeasurePreserving (T : Mx n 𝕜 → _) (muM μ n n) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
  (split_mp μ (sg n)).comp (GeneralLinearForms.GodementJacquet.LocalFieldLinearChange.measurePreserving_uncurry_pi μ)

theorem T_cont : Continuous (T : Mx n 𝕜 → _) := by unfold T; fun_prop

def MatrixSplitLinearEquiv : Mx n 𝕜 ≃ₗ[ℝ] (L n → 𝕜) × (Tri n → 𝕜) where
  toFun := T
  invFun := S
  left_inv := S_T
  right_inv := T_S
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def RightMulLinearEquiv (x : GL (Fin n) 𝕜) : Mx n 𝕜 ≃ₗ[ℝ] Mx n 𝕜 where
  toFun c := of.symm (of c * x.val)
  invFun c := of.symm (of c * x⁻¹.val)
  left_inv c := by
    show of.symm (of c * x.val * x⁻¹.val) = c
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]; rfl
  right_inv c := by
    show of.symm (of c * x⁻¹.val * x.val) = c
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]; rfl
  map_add' c d := by
    show of.symm ((of c + of d) * x.val) = _
    rw [Matrix.add_mul]; rfl
  map_smul' r c := by
    show of.symm ((r • of c) * x.val) = _
    rw [Matrix.smul_mul]; rfl

def lam (v : L n → 𝕜) : ((L n → 𝕜) × (Tri n → 𝕜)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => 2 * Real.pi * dd 𝕜 * RCLike.re (∑ i, z.2 (dgT i) + ∑ p, z.1 p * v p)
      map_add' := fun z z' => by
        simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]; ring
      map_smul' := fun r z => by
        simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum, map_add, RCLike.smul_re,
          RingHom.id_apply, smul_eq_mul]; ring }

theorem exX (hsek : ArchimedeanRankinSelberg.SchwartzMulCharacter) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (x : GL (Fin n) 𝕜) (v : L n → 𝕜) : ∃ X : 𝓢((L n → 𝕜) × (Tri n → 𝕜), ℂ),
    ∀ z, X z = Ψ (of.symm ((low z.1 + tri z.2) * x.val)) * ek (∑ i, z.2 (dgT i) + ∑ p, z.1 p * v p) := by
  obtain ⟨Y, hY⟩ := hsek _ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ((MatrixSplitLinearEquiv.symm.trans (RightMulLinearEquiv x)).toContinuousLinearEquiv) Ψ) (lam v)
  refine ⟨Y, fun z => ?_⟩
  rw [hY]
  congr 1
  show _ = Complex.exp _
  congr 1
  show (((2 * Real.pi * dd 𝕜 * RCLike.re (∑ i, z.2 (dgT i) + ∑ p, z.1 p * v p) : ℝ)) : ℂ) * I = _
  push_cast; ring

end GeneralLinearForms.Proofs₂.PartialFourierTriangularInversion
