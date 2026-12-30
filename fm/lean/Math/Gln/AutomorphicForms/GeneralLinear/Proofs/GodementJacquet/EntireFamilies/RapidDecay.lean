import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.EntireFamilies.Span

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GodementJacquetVectorDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K]
  [BorelSpace K] {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {ι : K →ₙ+* Ad k} {π : Ad k →+* K}
  {S S' : Finset (Pl k)} {n : ℕ} {b : Sys k} {ω : (Ad k)ˣ →* ℂ} {e : G k n → ℂ}

theorem decay (hht : St_ht) (hzi : ZetaIntegrandIntegrable) (hrd : RapidDecayStability) (hL : Lc μ Kp Ts) (hG : Gl Kp Ts ι π S) (h : 0 < n) (hω : IsChar ω)
    (he : ModerateHeckeVector S' b ω e) (r : ℕ) : ∃ σ₁ : ℝ, ∀ a b' : ℝ, ∃ Γ : G k n → GL (Fin n) k, ∀ Ψ ∈ Ts n, ∀ s : ℂ, σ₁ < s.re → ∃ C : ℝ,
      ∀ g, lnd g ∈ Set.Icc a b' → ‖LocalGodementJacquetZeta μ (emb ι) Ψ e s g‖ * hh (rat (Γ g) * g) ^ r ≤ C := by
  have descentField1 : ∀ z g, ‖e (blockScalarDiagonal n z * g)‖ = ‖e g‖ := fun z g => by rw [he.sp.2.1 z g, norm_mul, hω.abs, one_mul]
  obtain ⟨c, hc⟩ := ((hrd k n e he.rd).2.2.2 h descentField1).2 r
  obtain ⟨-, C', c', hC'⟩ := hG.hm n
  obtain ⟨σ₀, hσ₀⟩ := bound (n := n) hzi hL (c' * c)
  refine ⟨σ₀ + (n + 1) / 2, fun a b' => ?_⟩
  obtain ⟨C, hC⟩ := hc a b'
  have hex : ∀ g, ∃ γ, lnd g ∈ Set.Icc a b' → ∀ y : G k n, ‖e (g * y)‖ * hh (rat γ * g) ^ r ≤ C * hh y ^ c := by
    intro g
    by_cases hg : lnd g ∈ Set.Icc a b'
    · obtain ⟨γ, hγ⟩ := hC g hg
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' hg⟩
  choose Γ hΓ using hex
  refine ⟨Γ, fun Ψ hΨ s hs => ?_⟩
  obtain ⟨I, hI, hb⟩ := hσ₀ Ψ hΨ s (by linarith)
  refine ⟨|C| * C' ^ c * I, fun g hg => ?_⟩
  have hH : 0 < hh (rat (Γ g) * g) ^ r := pow_pos (lt_of_lt_of_le one_pos ((hht k n).one _).1) r
  have hx : ∀ x, ‖e (g * emb ι x)‖ ≤ (|C| * C' ^ c / hh (rat (Γ g) * g) ^ r) * sz x ^ (c' * c) := by
    intro x
    have h1 := hΓ g hg (emb ι x)
    have h2 : hh (emb ι x : G k n) ≤ C' * sz x ^ c' := hC' x (sz x) (ZetaCutoffLimit.one_le_sz x) (ZetaCutoffLimit.bounded_by_size x)
    have h3 : 0 ≤ hh (emb ι x : G k n) := le_trans zero_le_one ((hht k n).one _).1
    have h4 : hh (emb ι x : G k n) ^ c ≤ C' ^ c * sz x ^ (c' * c) := by
      calc hh (emb ι x : G k n) ^ c ≤ (C' * sz x ^ c') ^ c := pow_le_pow_left₀ h3 h2 c
        _ = _ := by rw [mul_pow, pow_mul]
    have h5 : C * hh (emb ι x : G k n) ^ c ≤ |C| * (C' ^ c * sz x ^ (c' * c)) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg h3 c)) (mul_le_mul_of_nonneg_left h4 (abs_nonneg C))
    rw [div_mul_eq_mul_div, le_div_iff₀ hH]
    linarith
  have := hb (G k n) (emb ι) e g _ hx
  calc ‖LocalGodementJacquetZeta μ (emb ι) Ψ e s g‖ * hh (rat (Γ g) * g) ^ r ≤ (|C| * C' ^ c / hh (rat (Γ g) * g) ^ r * I) * hh (rat (Γ g) * g) ^ r := by gcongr
    _ = _ := by field_simp

theorem rdF (hht : St_ht) (h1 : St_fin1) (hzi : ZetaIntegrandIntegrable) (hrd : RapidDecayStability) (hL : Lc μ Kp Ts) (hG : Gl Kp Ts ι π S) (h : 0 < n) (hω : IsChar ω)
    (he : ModerateHeckeVector S' b ω e) (Ψ : Mx n K → ℂ) (hΨ : Ψ ∈ Ts n) (l : ℂ → ℂ) (N : ℕ) (E : Fin N → ℂ → ℂ) (f : Fin N → G k n → ℂ) (σ : ℝ)
    (hE : ∀ r, Differentiable ℂ (E r)) (hq : ∀ s : ℂ, σ < s.re → ∀ g, l s * LocalGodementJacquetZeta μ (emb ι) Ψ e s g = ∑ r, E r s * f r g) (s₀ : ℂ) :
    IsRapidlyDecreasingOnBands fun g => ∑ r, E r s₀ * f r g := by
  intro r a b'
  obtain ⟨σ₁, h2⟩ := decay hht hzi hrd hL hG h hω he r
  obtain ⟨Γ, hΓ⟩ := h2 a b'
  obtain ⟨M, x, c, hx, -, hs⟩ := entireFamily_eq_sum_of_values h1 N E f hE (max σ σ₁)
  choose C hC using fun i => hΓ Ψ hΨ (x i) (lt_of_le_of_lt (le_max_right _ _) (hx i))
  refine ⟨∑ i, ‖c i s₀‖ * (‖l (x i)‖ * C i), fun g hg => ⟨Γ g, ?_⟩⟩
  show ‖∑ r, E r s₀ * f r g‖ * hh (rat (Γ g) * g) ^ r ≤ _
  rw [hs s₀ g]
  have hH : 0 ≤ hh (rat (Γ g) * g) ^ r := pow_nonneg (le_trans zero_le_one ((hht k n).one _).1) r
  calc ‖∑ i, c i s₀ * ∑ r, E r (x i) * f r g‖ * hh (rat (Γ g) * g) ^ r
      ≤ (∑ i, ‖c i s₀ * ∑ r, E r (x i) * f r g‖) * hh (rat (Γ g) * g) ^ r := by gcongr; exact norm_sum_le _ _
    _ = ∑ i, ‖c i s₀‖ * (‖l (x i)‖ * (‖LocalGodementJacquetZeta μ (emb ι) Ψ e (x i) g‖ * hh (rat (Γ g) * g) ^ r)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hq (x i) (lt_of_le_of_lt (le_max_left _ _) (hx i)) g, norm_mul, norm_mul]
        ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := hC i g hg
        gcongr
end

theorem main : ConverseTheoremPreliminaries.St_base → St_ht → St_fin1 → ZetaIntegrandIntegrable → RapidDecayStability → RapidlyDecreasingZetaIntegral → GodementJacquetNonzeroVectorCuspForm := by
  intro hb hht h1 hzi hrd hzv k _ _ _ _ K _ _ _ _ μ Kp Ts ι π S hL hG L n h S' b ω e₀ hGJ hSS hω he₀ hne
  have form : ∀ e : G k n → ℂ, ModerateHeckeVector S' b ω e → e ≠ 0 → IsCuspForm e := by
    intro e he h0
    obtain ⟨C, hC⟩ := he.mg.2
    exact (hb.cusp k n e).2 he.mg.1 he.sp.1 (fun z => ⟨ω z, he.sp.2.1 z⟩) ⟨C, fun g => by simpa using hC g⟩ h0
  have par : ∀ e : G k n → ℂ, ModerateHeckeVector S' b ω e → ∀ v ∉ S', Sat v e (b v) := fun e he v hv => he.sp.2.2 v (by simpa using hv)
  refine ⟨form e₀ he₀ hne, par e₀ he₀, fun e he Ψ hΨ => ?_⟩
  by_cases h0 : e = 0
  · refine ⟨0, Fin.elim0, Fin.elim0, 0, fun r => r.elim0, fun s _ g => ?_⟩
    subst h0
    simp [LocalGodementJacquetZeta]
  have hcof : ∀ᶠ v in cofinite, v ∉ S' := by
    rw [Filter.eventually_cofinite]
    simp
  have hpure : Pure ⟨n, h, e, form e he h0⟩ := ⟨hcof.mono fun v hv => ⟨b v, par e he v hv⟩, he.lev, he.fin⟩
  have hsame : Same ⟨n, h, e, form e he h0⟩ ⟨n, h, e₀, form e₀ he₀ hne⟩ := hcof.mono fun v hv => ⟨b v, par e he v hv, par e₀ he₀ v hv⟩
  obtain ⟨N, E, f, σ, hE, hq⟩ := hGJ.2.2 ⟨n, h, e, form e he h0⟩ hpure Ψ hΨ
  rw [hGJ.2.1 _ _ hsame] at hq
  change ∀ s : ℂ, σ < s.re → ∀ g, L ⟨n, h, e₀, form e₀ he₀ hne⟩ s * LocalGodementJacquetZeta μ (emb ι) Ψ e s g = ∑ r, E r s * f r g at hq
  generalize L ⟨n, h, e₀, form e₀ he₀ hne⟩ = l at hq ⊢
  obtain ⟨σz, hσz⟩ := hzv k K μ Kp Ts ι π S hL hG n S' b ω e hSS he
  obtain ⟨M, x, c, hx, hc, hs⟩ := entireFamily_eq_sum_of_values h1 N E f hE (max σ σz)
  have hxl : ∀ i, σ < (x i).re := fun i => lt_of_le_of_lt (le_max_left _ _) (hx i)
  refine ⟨M, fun i s => c i s * l (x i), fun i => if l (x i) = 0 then e else LocalGodementJacquetZeta μ (emb ι) Ψ e (x i), σ, fun i => ⟨(hc i).mul_const _, ?_⟩,
    fun s hs' g => ?_⟩
  · show ModerateHeckeVector S' b ω (if l (x i) = 0 then e else LocalGodementJacquetZeta μ (emb ι) Ψ e (x i))
    split_ifs with hl
    · exact he
    · refine hσz Ψ hΨ (x i) (lt_of_le_of_lt (le_max_right _ _) (hx i)) ?_
      intro r a b'
      obtain ⟨C, hC⟩ := rdF hht h1 hzi hrd hL hG h hω he Ψ hΨ l N E f σ hE hq (x i) r a b'
      refine ⟨‖l (x i)‖⁻¹ * C, fun g hg => ?_⟩
      obtain ⟨γ, hγ⟩ := hC g hg
      refine ⟨γ, ?_⟩
      replace hγ : ‖∑ r, E r (x i) * f r g‖ * hh (rat γ * g) ^ r ≤ C := hγ
      rw [← hq (x i) (hxl i) g, norm_mul] at hγ
      have hp : 0 < ‖l (x i)‖ := norm_pos_iff.2 hl
      rw [inv_mul_eq_div, le_div_iff₀ hp]
      linarith
  · show l s * LocalGodementJacquetZeta μ (emb ι) Ψ e s g = ∑ i, (c i s * l (x i)) * (if l (x i) = 0 then e else LocalGodementJacquetZeta μ (emb ι) Ψ e (x i)) g
    rw [hq s hs' g, hs s g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hq (x i) (hxl i) g]
    by_cases hl : l (x i) = 0
    · simp [hl]
    · simp only [if_neg hl]; ring

end GeneralLinearForms.GodementJacquet.GodementJacquetVectorDecay
