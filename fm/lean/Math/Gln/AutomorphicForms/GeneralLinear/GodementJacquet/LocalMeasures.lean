import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.PrincipalSeriesZetaIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def St_nu : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] (n : ℕ) (J : Subgroup (GL (Fin n) K)),
  IsCompact (J : Set (GL (Fin n) K)) → ∃ ν, IsHaarProbabilityOn J ν
def St_lin : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) Kp Ts, Lc μ Kp Ts → (∀ (ι : Type) [Fintype ι] (g : Matrix ι ι K), g.det ≠ 0 →
    (Measure.pi fun _ : ι => μ).map (g *ᵥ ·) = ENNReal.ofReal ‖g.det‖⁻¹ • Measure.pi fun _ => μ) ∧
  ∀ n l, (∀ᵐ x ∂muM μ n n, IsUnit (of x)) ∧ MeasurePreserving (fun (x : Fin n → Fin l → K) a b => x b a) (muM μ n l) (muM μ l n) ∧
    (∀ g : GL (Fin n) K, (muM μ n l).map (fun x => of.symm (g.val * of x)) = ENNReal.ofReal (‖g.val.det‖⁻¹ ^ l) • muM μ n l) ∧
    ∀ g : GL (Fin l) K, (muM μ n l).map (fun x => of.symm (of x * g.val)) = ENNReal.ofReal (‖g.val.det‖⁻¹ ^ n) • muM μ n l
def IntegrationFormulaCompactFactor : Prop := ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ] [LocallyCompactSpace Γ]
  [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ] (m lam ν : Measure Γ) [IsFiniteMeasureOnCompacts m] [IsFiniteMeasureOnCompacts lam]
  [IsProbabilityMeasure ν] (P J : Subgroup Γ), IsCompact (J : Set Γ) → m ≠ 0 → lam ≠ 0 → (∀ g, ∃ p ∈ P, ∃ κ ∈ J, g = p * κ) →
  (∀ᵐ p ∂lam, p ∈ P) → (∀ᵐ κ ∂ν, κ ∈ J) → (∀ κ ∈ J, ν.map (κ * ·) = ν ∧ ν.map (· * κ) = ν ∧ m.map (· * κ) = m) →
  (∀ p ∈ P, m.map (p * ·) = m ∧ lam.map (p * ·) = lam ∧ ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ lam.map (· * p) = c • lam) →
  ∃ c : ℝ, 0 < c ∧ (lam.prod ν).map (fun x => x.1 * x.2) = ENNReal.ofReal c • m
def ParabolicIwasawaIntegration : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) Kp Ts, Lc μ Kp Ts → ∀ i l ν, IsHaarProbabilityOn (Kp (i + l)) ν → ∃ c : ℝ, 0 < c ∧
  ((((muM μ i i).prod ((muM μ i l).prod (muM μ l l))).withDensity fun x => ENNReal.ofReal (‖(of x.2.2).det‖ ^ i)).prod ν).map
    (fun x => of.symm (bm x.1.1 x.1.2.1 x.1.2.2 * x.2.val)) = ENNReal.ofReal c • muM μ (i + l) (i + l)
def BorelIwasawaIntegration : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) Kp Ts, Lc μ Kp Ts → ∀ n, (∀ (y : GL (Fin n) K) t, Uni y → (∀ i, ‖(t i).val‖ = 1) → ∃ e : (Tri n → K) ≃ᵐ (Tri n → K),
    MeasurePreserving e (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) ∧ ∀ b, tri (e b) = tri b * (y * dg t).val) ∧
  ∀ ν, IsHaarProbabilityOn (Kp n) ν → ∃ c : ℝ, 0 < c ∧ (((Measure.pi fun _ : Tri n => μ).withDensity fun b =>
    ENNReal.ofReal (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val)).prod ν).map (fun x => of.symm (tri x.1 * x.2.val)) = ENNReal.ofReal c • muM μ n n
def sz {K : Type} [NormedField K] {n : ℕ} (x : GL (Fin n) K) : ℝ := 1 + ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖)
def ZetaIntegrandIntegrable : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) Kp Ts, Lc μ Kp Ts → ∀ n r : ℕ, (∀ f : GL (Fin n) K → ℂ, Continuous f → Measurable (ex0 f)) ∧ ∃ σ₀ : ℝ, ∀ σ ≥ σ₀, ∀ Ψ : Mx n K → ℂ,
  Measurable Ψ → (∀ N : ℕ, ∃ C, ∀ x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ C) →
    Integrable (fun x => ex0 (fun y => (sz y : ℂ) ^ r) x * Ψ x * Real.exp (σ * Real.log ‖(of x).det‖)) (muM μ n n)
def St_rel : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) Kp Ts, Lc μ Kp Ts → ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) K →* H) (𝒜 : Submodule ℂ (H → ℂ)) s₀ m h,
  (∀ Φ ∈ Submodule.span ℂ {Φ | Rel μ Ts j 𝒜 s₀ m h Φ}, Rel μ Ts j 𝒜 s₀ m h Φ) ∧ ∀ Φ, Rel μ Ts j 𝒜 s₀ m h Φ →
    (∀ 𝒜' ≥ 𝒜, Rel μ Ts j 𝒜' s₀ m h Φ) ∧ ∀ κ ∈ Kp n, ∀ y : H, (∀ x, y * j x = j x * y) →
      (∀ F ∈ 𝒜, (fun g => F (g * y)) ∈ 𝒜 ∧ (fun g => F (g * j κ)) ∈ 𝒜) → Rel μ Ts j 𝒜 s₀ m h fun g => Φ (g * (j κ * y))
def PrincipalSeriesModerateGrowth₂ : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) Kp Ts, Lc μ Kp Ts → ∀ n χ, IsModerateCharacterFamily χ → ∀ f : GL (Fin n) K → ℂ, Ind χ f → Continuous f → LG (MonoidHom.id _) f ∧
  ∀ ν, ∀ Ψ ∈ Ts n, IsHaarProbabilityOn (Kp n) ν → CompactMeanIsBorelSum χ ν Ψ f → ∃ (c : ℂ) (σ : ℝ), c ≠ 0 ∧ ∀ κ ∈ Kp n, ∀ s : ℂ, σ < s.re →
    LocalGodementJacquetZeta μ (MonoidHom.id _) Ψ f s κ = c * ZB μ χ (lt κ⁻¹ Ψ) s
def St_cut : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) Kp Ts, Lc μ Kp Ts → ∀ n, ∃ ρ : ℕ → Mx n K → ℂ, (∀ R, Cpt (ρ R) ∧ (∀ x, ‖ρ R x‖ ≤ 1) ∧ ∀ κ ∈ Kp n, lt κ (ρ R) = ρ R) ∧
  ∀ x, IsUnit (of x) → ∀ᶠ R in atTop, ρ R x = 1
def ZetaIntegralsFiniteDimensional : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) Kp Ts, Lc μ Kp Ts → ∀ n χ 𝒬 (H : Type) [Group H] (j : GL (Fin n) K →* H) (θ : (GL (Fin n) K → ℂ) →ₗ[ℂ] (H → ℂ)), Src Kp Ts χ 𝒬 →
  (∀ f ∈ 𝒬, LG j (θ f) ∧ ∀ f' ∈ 𝒬, ∀ β, Cpt β → Cnv μ (MonoidHom.id _) β f f' → Cnv μ j β (θ f) (θ f')) →
  ∀ f ∈ 𝒬, ∀ Ψ ∈ Ts n, ∃ E ≤ 𝒬, FiniteDimensional ℂ E ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → LocalGodementJacquetZeta μ (MonoidHom.id _) Ψ f s ∈ E ∧
    θ (LocalGodementJacquetZeta μ (MonoidHom.id _) Ψ f s) = LocalGodementJacquetZeta μ j Ψ (θ f) s
def St_g2 : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) Kp Ts, Lc μ Kp Ts → ∀ n χ 𝒬 (H : Type) [Group H] (j : GL (Fin n) K →* H) (θ : (GL (Fin n) K → ℂ) →ₗ[ℂ] (H → ℂ)), Src Kp Ts χ 𝒬 →
  (∀ f ∈ 𝒬, LG j (θ f) ∧ ∀ f' ∈ 𝒬, ∀ β, Cpt β → Cnv μ (MonoidHom.id _) β f f' → Cnv μ j β (θ f) (θ f')) →
  ∀ s₀ m, ∀ p ∈ 𝒬, IsZetaLeadingTerm μ Kp Ts χ s₀ m p → Rel μ Ts j (𝒬.map θ) s₀ m (fun _ => 1) (θ p)
def ZetaIntegralParabolicReduction : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) Kp Ts, Lc μ Kp Ts → ∀ i l (H : Type) [Group H] (j : GL (Fin (i + l)) K →* H) (Θ : H → ℂ), LG j Θ →
  FiniteDimensional ℂ (Submodule.span ℂ {F | ∃ κ ∈ Kp (i + l), F = fun g => Θ (g * j κ)}) → ∀ Ψ ∈ Ts (i + l),
  ∃ (N : ℕ) (c : Fin N → ℂ) (A : Fin N → Mx i K → ℂ) (D : Fin N → Mx l K → ℂ) (κ : Fin N → GL (Fin (i + l)) K) (σ : ℝ),
    (∀ r, A r ∈ Ts i ∧ D r ∈ Ts l ∧ κ r ∈ Kp (i + l)) ∧ ∀ s : ℂ, σ < s.re → ∀ g,
      (∀ (u : Blk (i + l) i → K) x, Θ (g * j (uni u * x)) = Θ (g * j x)) → LocalGodementJacquetZeta μ j Ψ Θ s g = ∑ r, c r *
        LocalGodementJacquetZeta μ (MonoidHom.id _) (D r) (fun d => LocalGodementJacquetZeta μ (MonoidHom.id _) (A r) (fun a => Θ (g * j (bl a d * κ r))) (s - l / 2) 1) (s + i / 2) 1

def AdicCompletionProperMeasure : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k), ProperSpace (v.adicCompletion k) ∧ (∃ μ : Measure (v.adicCompletion k), μ.IsAddHaarMeasure) ∧
  ∀ μ : Measure (v.adicCompletion k), μ.IsAddHaarMeasure → μ {0} = 0 ∧ (∀ a : v.adicCompletion k, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ) ∧
    Integrable (fun t => ((1 + ‖t‖) ^ 2)⁻¹) μ
def St_lcF2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)), μ.IsAddHaarMeasure → Lc μ (KO v) (TsF _)
def PieriRecursionHasSolution : Prop := ∀ (n : ℕ) (a : Multiset ℂ), a.card = n → a.prod ≠ 0 → ∃ s : (Fin n → ℤ) → ℂ, Pieri a s ∧ s 0 = 1

end GeneralLinearForms.GodementJacquet
