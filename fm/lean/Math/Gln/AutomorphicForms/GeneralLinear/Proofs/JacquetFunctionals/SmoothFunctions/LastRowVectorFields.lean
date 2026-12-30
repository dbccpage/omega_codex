import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.QuasiCharacterDerivative

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowVectorFields
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.CellUnipotentCoordinates GeneralLinearForms.Proofs₂.QuasiCharacterDerivative GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def ScaledLastRowMatrix (g : GL (Fin (n + 1)) 𝕜) (a : Fin (n + 1)) (w : 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := of fun i j => if i = a then w * g.val (Fin.last n) j else 0
def ScaledColumnMatrix (g : GL (Fin (n + 1)) 𝕜) (a : Fin (n + 1)) (w : 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := of fun i j => if j = Fin.last n then w * g.val i a else 0

lemma scaledColumn_mul_eq_mul_scaledRow (g : GL (Fin (n + 1)) 𝕜) (a : Fin (n + 1)) (w : 𝕜) : ScaledColumnMatrix g a w * g.val = g.val * ScaledLastRowMatrix g a w := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n), Finset.sum_eq_single a]
  · simp [ScaledColumnMatrix, ScaledLastRowMatrix]; ring
  · intro k _ hk; simp [ScaledLastRowMatrix, hk]
  · simp
  · intro k _ hk; simp [ScaledColumnMatrix, hk]
  · simp

def CharacterLogDerivative (𝕜 : Type) [RCLike 𝕜] (x : CharacterEntry) (s : ℂ) (u : 𝕜) : ℂ := (x.1 : ℂ) * (I * (RCLike.im u : ℝ)) + (x.2 + s) * (dd 𝕜 : ℂ) * (RCLike.re u : ℝ)

theorem liX (L : List CharacterEntry) (f : GL (Fin (n + 1)) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries (n := n + 1) L) (g : GL (Fin (n + 1)) 𝕜) (a : Fin (n + 1)) (w : 𝕜) :
    li (ScaledLastRowMatrix g a w) f g = CharacterLogDerivative 𝕜 (L.getD n 0) ((((n + 1 : ℕ) : ℂ) - 1) / 2 - (n : ℂ)) (w * g.val (Fin.last n) a) * f g := by
  obtain ⟨Φ, H⟩ := rep_one hf.1
  set u : 𝕜 := w * g.val (Fin.last n) a with hu
  set x := L.getD n 0 with hx
  set s : ℂ := (((n + 1 : ℕ) : ℂ) - 1) / 2 - (n : ℂ) with hs
  let τ : ℝ → 𝕜ˣ := fun t => if h : 1 + (t : 𝕜) * u = 0 then 1 else Units.mk0 _ h
  let c'' : ℝ → Fin n → 𝕜 := fun t i => (t : 𝕜) * (w * g.val i.castSucc a) / (1 + (t : 𝕜) * u)
  let b : ℝ → GL (Fin (n + 1)) 𝕜 := fun t => uc (c'' t) * dg (Fin.snoc (α := fun _ => 𝕜ˣ) (fun _ => 1) (τ t))
  have hτ : ∀ t : ℝ, 1 + (t : 𝕜) * u ≠ 0 → (τ t).val = 1 + (t : 𝕜) * u := fun t ht => by simp only [τ, dif_neg ht, Units.val_mk0]
  have hbv : ∀ t : ℝ, 1 + (t : 𝕜) * u ≠ 0 → (b t).val = 1 + (t : 𝕜) • ScaledColumnMatrix g a w := by
    intro t ht
    ext i k
    have hP : (b t).val i k = (uc (c'' t)).val i k * ((Fin.snoc (α := fun _ => 𝕜ˣ) (fun _ => 1) (τ t) : Fin (n + 1) → 𝕜ˣ) k).val := by
      show (uc (c'' t) * dg _).val i k = _
      rw [Units.val_mul]
      show ((uc (c'' t)).val * diagonal fun i => ((Fin.snoc (α := fun _ => 𝕜ˣ) (fun _ => 1) (τ t) : Fin (n + 1) → 𝕜ˣ) i).val) i k = _
      rw [Matrix.mul_diagonal]
    rw [hP, uc_val_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · simp only [Fin.snoc_last, hτ t ht, if_true, ScaledColumnMatrix, of_apply, smul_eq_mul]
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [if_true, Fin.lastCases_last, add_zero, one_mul, hu]
      · have : i'.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i').ne
        simp only [this, if_false, zero_add, Fin.lastCases_castSucc, c'']
        field_simp
    · have : k'.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last k').ne
      simp [this, ScaledColumnMatrix]
  have hev : ∀ᶠ t : ℝ in 𝓝 0, 1 + (t : 𝕜) * u ≠ 0 := by
    have hc : Continuous fun t : ℝ => 1 + (t : 𝕜) * u := continuous_const.add (RCLike.continuous_ofReal.mul continuous_const)
    exact hc.continuousAt.eventually_ne (by simp)
  have hb0 : b 0 = 1 := by
    apply Units.ext
    rw [hbv 0 (by simp)]; simp
  have hz : HasDerivAt (fun t : ℝ => vl (b t * g)) (uv (g.val * ScaledLastRowMatrix g a w)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => uv g.val + t • uv (g.val * ScaledLastRowMatrix g a w)) (uv (g.val * ScaledLastRowMatrix g a w)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (uv (g.val * ScaledLastRowMatrix g a w))).const_add (uv g.val)
      simpa using this
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    show ((b t * g).val : Matrix _ _ 𝕜) = g.val + t • (g.val * ScaledLastRowMatrix g a w)
    rw [Units.val_mul, hbv t ht, add_mul, one_mul, Matrix.smul_mul, scaledColumn_mul_eq_mul_scaledRow, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hc := H.chain hz
  rw [hb0, one_mul, ← H.lieDeriv_eq_fderiv_of_rep] at hc
  have hd := (dA x s u).mul_const (f g)
  have hfe : (fun t : ℝ => f (b t * g)) =ᶠ[𝓝 0] fun t : ℝ => Ach x s (1 + (t : 𝕜) * u) * f g := by
    filter_upwards [hev] with t ht
    show f (uc (c'' t) * dg _ * g) = _
    rw [hf.2 _ _ _ (uni_uc _), Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, Units.val_one]
    have h1 : ∀ i : Fin n, ArchimedeanWhittaker.ch (L.getD (i.castSucc : Fin (n + 1)).val 0) (1 : 𝕜ˣ) * mp (1 : 𝕜) ((((n + 1 : ℕ) : ℂ) - 1) / 2 - ((i.castSucc : Fin (n + 1)).val : ℂ)) = 1 := by
      intro i
      obtain ⟨-, -, -, e1, e2, -⟩ := GeneralLinearForms.Proofs₂.JacquetCharacterSmoothness.main 𝕜 (L.getD (i.castSucc : Fin (n + 1)).val 0) ((((n + 1 : ℕ) : ℂ) - 1) / 2 - ((i.castSucc : Fin (n + 1)).val : ℂ))
      rw [e1, e2, one_mul]
    rw [Finset.prod_eq_one fun i _ => h1 i, one_mul, Ach_eq, hτ t ht]
  exact (hc.congr_of_eventuallyEq hfe.symm).unique hd

end GeneralLinearForms.Proofs₂.LastRowVectorFields
