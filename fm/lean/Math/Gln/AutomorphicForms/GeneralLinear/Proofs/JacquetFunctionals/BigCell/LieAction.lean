import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.Factorisation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellDerivativeRestriction
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.JacquetRemainderBound GeneralLinearForms.Proofs₂.CellUnipotentCoordinates GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

def ElementaryLinearMap (a b : Fin n) (z : 𝕜) : (Fin n → 𝕜) →L[ℝ] (Fin n → 𝕜) := LinearMap.toContinuousLinearMap
  { toFun := fun x => Pi.single b (x a * z)
    map_add' := fun x y => by rw [Pi.add_apply, add_mul, Pi.single_add]
    map_smul' := fun r x => by rw [Pi.smul_apply, smul_mul_assoc, Pi.single_smul]; rfl }

lemma der_eq (β : (Fin n → 𝕜) → ℂ) (hβ : IsSmoothCompactlySupported β) (x e : Fin n → 𝕜) : deriv (fun t : ℝ => β (x + t • e)) 0 = fderiv ℝ β x e := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    simpa using this
  have h2 : HasFDerivAt β (fderiv ℝ β x) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact (hβ.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact (h2.comp_hasDerivAt 0 h1).deriv

lemma bump_deriv_single (β : (Fin n → 𝕜) → ℂ) (hβ : IsSmoothCompactlySupported β) (a b : Fin n) (z : 𝕜) : IsSmoothCompactlySupported fun x => deriv (fun t : ℝ => β (x + t • (Pi.single b (x a * z) : Fin n → 𝕜))) 0 := by
  have e : (fun x => deriv (fun t : ℝ => β (x + t • (Pi.single b (x a * z) : Fin n → 𝕜))) 0) = fun x => fderiv ℝ β x (ElementaryLinearMap a b z x) := funext fun x => der_eq β hβ x _
  rw [e]
  refine ⟨(hβ.1.fderiv_right (m := ω') (by simp)).clm_apply (ElementaryLinearMap a b z).contDiff, ?_⟩
  refine (hβ.2.fderiv ℝ).mono fun x hx => ?_
  intro h0
  apply hx
  show fderiv ℝ β x (ElementaryLinearMap a b z x) = 0
  rw [h0]; rfl

lemma TT_v0 (L : List CharacterEntry) (φ : GL (Fin n) 𝕜 → ℂ) (β : (Fin n → 𝕜) → ℂ) (g : GL (Fin (n + 1)) 𝕜) (h : vv 0 g = 0) : TT L φ β g = 0 := by
  unfold TT
  rw [dif_pos ((cc_zero_iff _).mp h)]

lemma res_add (F F' : GL (Fin (n + 1)) 𝕜 → ℂ) (x : Fin n → 𝕜) : JacquetFunctionals.res (F + F') x = JacquetFunctionals.res F x + JacquetFunctionals.res F' x := by
  funext h; simp only [JacquetFunctionals.res, Pi.add_apply]; ring

theorem main : St_k1 → LieDerivativeRules → InducedSpaceStability → RestrictionOfDerivative → St_cell → CellSectionExtensionality → CellSectionDerivative := by
  intro _ _ hk1d hrE hcell hcel0 𝕜 _ n L φ hφ β hβ a b z hab
  obtain ⟨c1, c2, c3, -⟩ := hcell 𝕜 n L φ hφ β hβ
  have hφ' : li (single a b z) φ ∈ NormalisedPrincipalSeries (n := n) L := (hk1d 𝕜 n L φ φ hφ hφ).2.1 _
  obtain ⟨d1, d2, -, -⟩ := hcell 𝕜 n L _ hφ' β hβ
  obtain ⟨e1, e2, -, -⟩ := hcell 𝕜 n L φ hφ _ (bump_deriv_single β hβ a b z)
  have hsum : TT L (li (single a b z) φ) β + TT L φ (fun x => deriv (fun t : ℝ => β (x + t • (Pi.single b (x a * z) : Fin n → 𝕜))) 0) ∈ NormalisedPrincipalSeries (n := n + 1) L := by
    have := (hk1d 𝕜 (n + 1) L _ _ d1 e1).1 1
    rwa [one_smul] at this
  refine hcel0 𝕜 n L _ ((hk1d 𝕜 (n + 1) L _ _ c1 c1).2.1 _) _ hsum (fun g hg => ⟨c3 _ g hg, ?_⟩) fun x => ?_
  · rw [Pi.add_apply, TT_v0 _ _ _ _ hg, TT_v0 _ _ _ _ hg, add_zero]
  · rw [(hrE 𝕜 n _ x c1.1).2 a b z hab, res_add, c2, d2, e2]
    congr 1
    · have := lieDeriv_smul_add hφ.1 smooth_zero_function₂ (β x) (single a b z)
      have h0 : li (single a b z) (0 : GL (Fin n) 𝕜 → ℂ) = 0 := by
        have := wordDeriv_zero₂ (𝕜 := 𝕜) (n := n) []
        funext g
        simp [lieDeriv_eq_deriv]
      rw [add_zero, h0, add_zero] at this
      exact this
    · funext h
      set e : Fin n → 𝕜 := Pi.single b (x a * z) with he
      show li (rwM e) (TT L φ β) (up (Nat.le_succ n) h * sg (n + 1) * ur x) * mp h.val.det (-1 / 2) = deriv (fun t : ℝ => β (x + t • e)) 0 * φ h
      rw [lieDeriv_eq_deriv, ← deriv_mul_const_field, ← deriv_mul_const_field]
      congr 1
      funext t
      have h1 : oneParameterExp (rwM e) t = ur (t • e) := exp_smul_rowMatrix e t
      have h2 := congrFun (c2 (x + t • e)) h
      unfold JacquetFunctionals.res at h2
      rw [h1, mul_assoc, (GeneralLinearForms.Proofs₂.JacquetUnipotentRow.main 𝕜 n).2.1, h2]
      rfl

end GeneralLinearForms.Proofs₂.CellDerivativeRestriction
