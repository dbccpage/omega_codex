import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.RestrictionType

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem laurentSeries_coeff_of_vanishing {a : ℤ → ℂ} {e₀ : ℤ} (h : ∀ e < e₀, a e = 0) (e : ℤ) : (ls a).coeff e = a e := by
  have hb : BddBelow (Function.support a) := ⟨e₀, fun m hm => not_lt.1 fun h' => hm (h m h')⟩
  rw [ls, dif_pos hb]; rfl

theorem ls_const_mul (z : ℂ) (a : ℤ → ℂ) : ls (fun e => z * a e) = z • ls a := by
  by_cases hz : z = 0
  · subst hz
    have : (fun e : ℤ => (0 : ℂ) * a e) = fun _ => 0 := by funext e; simp
    rw [this, zero_smul]
    ext e
    rw [laurentSeries_coeff_of_vanishing (e₀ := 0) (fun _ _ => rfl)]; rfl
  · have hs : Function.support (fun e => z * a e) = Function.support a := by
      ext e; simp [hz]
    unfold ls
    by_cases hb : BddBelow (Function.support a)
    · rw [dif_pos hb, dif_pos (hs ▸ hb)]
      ext e; simp
    · rw [dif_neg hb, dif_neg (hs ▸ hb), smul_zero]

theorem ls_mul_const_mul (z : ℂ) (w a : ℤ → ℂ) : ls (fun e => w e * (z * a e)) = z • ls (fun e => w e * a e) := by
  rw [← ls_const_mul]; congr 1; funext e; ring

theorem invGammaLaurentSeries_ne_zero (q : ℝ) (z : ℂ) : invGammaLaurentSeries q z ≠ 0 := by
  unfold invGammaLaurentSeries
  refine mul_ne_zero ?_ (inv_ne_zero ?_)
  · intro h
    have := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h
    simp [HahnSeries.coeff_single_of_ne] at this
  · intro h
    have := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h
    simp [HahnSeries.coeff_single_of_ne] at this

theorem localIntegral_const_mul {H : Type} [Group H] (μ : Measure (v.adicCompletion k)) (j : GL (Fin n) (v.adicCompletion k) →* H) (Ψ : Mx n (v.adicCompletion k) → ℂ) (Φ : H → ℂ) (a : ℂ) (g : H) :
    LocalMatrixIntegral μ j Ψ (fun y => a * Φ y) g = a * LocalMatrixIntegral μ j Ψ Φ g := by
  unfold LocalMatrixIntegral
  rw [← integral_const_mul]
  congr 1; funext x
  unfold ex0
  split_ifs <;> ring

abbrev RowShellIntegral (μ : Measure (v.adicCompletion k)) {i l : ℕ} (h' : i + l = n) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (R : ℝ) (g : GL (Fin n) (v.adicCompletion k)) (e : ℤ) : ℂ :=
  LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v l R)) (NormalizedBlockRestriction v h' F g) 1

theorem rowShellIntegral_series_identity (hrow : St_row) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {i l : ℕ} (h : i + (l + 1) = n) (h' : i + 1 + l = n) {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    {α : List ℂ} {z : ℂ} (hz : α.getD i 1 = z) (z0 : z ≠ 0) (p0 : psi (ev v (0 : v.adicCompletion k)) = 1)
    (ty : ∀ y g, Uni y → F (y * g) = psi (ev v (sup (i + 1) y)) * F g)
    (tor : ∀ (t : Fin n → (v.adicCompletion k)ˣ) g, (∀ j, i + 1 ≤ j.val → t j = 1) → F (dg t * g) = (∏ j : Fin n, chU v α j (t j) * ((‖(t j).val‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) * F g)
    (c : ℤ → ℂ) {t : v.adicCompletion k} (t0 : t ≠ 0) (t1 : ‖t‖ < 1) :
    ∀ᶠ R : ℝ in atTop, ∃ (C : ℂ) (a : ℤ), C ≠ 0 ∧ ∀ g, HasLevelAlong v (MonoidHom.id _) t (NormalizedBlockRestriction v h F g) → (∀ e : ℤ, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (l + 1) R)) (NormalizedBlockRestriction v h F g) 1 = c e * NormalizedBlockRestriction v h F g 1) →
      F g • ls (fun e => ((q v ^ ((e : ℝ) * ((l + 1 : ℕ) + 1) / 2) : ℝ) : ℂ) * c e) =
        HahnSeries.single a C * invGammaLaurentSeries (q v) z * ls fun e => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * RowShellIntegral μ h' F R g e := by
  filter_upwards [hrow k v μ l z t z0 t0 t1] with R ⟨C, a, C0, hR⟩
  refine ⟨C, a, C0, fun g hl hs => ?_⟩
  have := hR (NormalizedBlockRestriction v h F g) hl (fun x τ y => restriction_unipotent_diagonal_mul hm h hz p0 ty tor g x τ y)
  rw [La_La_one_eq_La h h'] at this
  unfold sr at this
  simp only [hs, La_apply_one] at this
  rw [← this, ← ls_mul_const_mul]
  congr 1; funext e; ring

end GeneralLinearForms.Proofs₂.GammaInductiveStep
