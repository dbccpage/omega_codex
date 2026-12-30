import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.Nonvanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.DescentByCuspPairing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

variable [IsTotallyReal k] [AdeleTopologyProperties k] {i l : ℕ}
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {ι : K →ₙ+* Ad k} {π : Ad k →+* K} {S S' S'' : Finset (Pl k)}

theorem pairingCondition_localZeta {n : ℕ} {z : (Ad k)ˣ} {c : ℂ} (j : GL (Fin n) K →* G k (i + l)) (Ψ : Mx n K → ℂ) {Φ : G k (i + l) → ℂ} (s : ℂ)
    (h : PP z c Φ) : PP z c (LocalGodementJacquetZeta μ j Ψ Φ s) := by
  refine ⟨fun x g => ?_, fun γ γ' g => ?_, fun g => ?_⟩
  · simp only [LocalGodementJacquetZeta, mul_assoc (uni x), h.1]
  · simp only [LocalGodementJacquetZeta, mul_assoc (bl (rat γ) (rat γ')), h.2.1]
  · simp only [LocalGodementJacquetZeta, mul_assoc (blockScalarDiagonal i z), h.2.2]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : IsUnit (of x)
    · simp only [dif_pos hx]; ring
    · simp only [dif_neg hx]; ring

theorem rel_gen (ht : St_ht) (dn1 : ConstantTermPairingProperties) (zmg : ZetaIntegralModerateGrowth) (dz3 : PoleClearingRankInduction) (hL : Lc μ Kp Ts) (hG : Gl Kp Ts ι π S)
    {z : (Ad k)ˣ} {c : ℂ} {w y : ℝ} {ω : (Ad k)ˣ →* ℂ} (hC : CentralExponentRelation i l z c w y ω) {a b : Sys k} {s₀ : ℂ} {m : ℕ} {h : ℂ → ℂ}
    {ℬ : Submodule ℂ (G k (i + l) → ℂ)} (hF : ModerateFormSpace μ Kp Ts (emb ι) S' a s₀ m h ℬ) (hP : ∀ Θ ∈ ℬ, PP z c Θ) (Lf : ℂ → ℂ)
    (hgj : ∀ e, ModerateHeckeVector S'' b ω e → ∀ A ∈ Ts i, ∃ (N : ℕ) (E : Fin N → ℂ → ℂ) (f : Fin N → G k i → ℂ) (σ : ℝ),
      (∀ r, Differentiable ℂ (E r) ∧ ModerateHeckeVector S'' b ω (f r)) ∧
      ∀ s : ℂ, σ < s.re → ∀ g, Lf s * LocalGodementJacquetZeta μ (emb ι) A e s g = ∑ r, E r s * f r g)
    (𝒜 : Submodule ℂ (G k l → ℂ)) (h𝒜 : ∀ e Θ, ModerateHeckeVector S'' b ω e → Θ ∈ ℬ → dn w y e Θ ∈ 𝒜)
    (e : G k i → ℂ) (he : ModerateHeckeVector S'' b ω e) (Θ : G k (i + l) → ℂ) (hΘ : Θ ∈ ℬ) :
    Rel μ Ts (emb ι) 𝒜 s₀ m (fun s => h s * Lf (s + y)) (dn w y e Θ) := by
  obtain ⟨ι₁, ι₂, i1, i2, α, Ψ, Φ, t, Φ', σ, h1, h2, h3, h4⟩ := hF.rel Θ hΘ
  choose rr hrr using fun r => hF.mg (Φ r) (h1 r).2.2
  have hz := fun r => dz3 k K μ Kp Ts ι π S hL hG i l (rr r) z c w y ω S'' b Lf e (Φ r) hC he (hrr r) (hP _ (h1 r).2.2)
    (hF.fin (Φ r) (h1 r).2.2) (hgj e he) (Ψ r) (h1 r).2.1
  choose N E f D κ σ1 hA hB using hz
  have hm := fun r => (zmg k K μ Kp Ts ι π S hL hG (i + l) (i + l) (rr r) (emb ι) (hG.hm (i + l))).2
  choose σ2 hm using hm
  obtain ⟨Dn, hDn⟩ := dn_ext ht dn1 hC (rapidlyDecreasingCentral_of_moderateHeckeVector he)
  have hBP : ∀ Θ ∈ ℬ, Θ ∈ PS ht i l z c := fun Θ hΘ => ⟨hF.mg Θ hΘ, hP Θ hΘ⟩
  let σs : ℝ := |σ| + ∑ r, (|σ1 r| + |σ2 r|)
  have hs0 : σ ≤ σs := (le_abs_self σ).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun r _ => by positivity))
  have hsr : ∀ r, |σ1 r| + |σ2 r| ≤ σs := fun r =>
    (Finset.single_le_sum (f := fun r => |σ1 r| + |σ2 r|) (fun r _ => by positivity) (Finset.mem_univ r)).trans
      (le_add_of_nonneg_left (abs_nonneg σ))
  have hs1 : ∀ r, σ1 r ≤ σs := fun r => (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hsr r))
  have hs2 : ∀ r, σ2 r ≤ σs := fun r => (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hsr r))
  refine ⟨Σ r : ι₁, Fin (N r), ι₂, inferInstance, i2, fun p s => α p.1 s * E p.1 p.2 s, fun p => D p.1 p.2,
    fun p => dn w y (f p.1 p.2) fun g => Φ p.1 (g * emb ι (κ p.1 p.2)), t, fun r => dn w y e (Φ' r), σs, fun p => ?_,
    fun r => ⟨(h2 r).1, h𝒜 _ _ he (h2 r).2⟩, ?_, fun s hs d => ?_⟩
  · exact ⟨(h1 p.1).1.mul (hA p.1 p.2).1, (hA p.1 p.2).2.2.1, h𝒜 _ _ (hA p.1 p.2).2.1
      (hF.kk _ (h1 p.1).2.2 _ ((hG.kk (i + l)).1 _ (hA p.1 p.2).2.2.2))⟩
  · rw [← hDn Θ (hBP Θ hΘ), ← h3, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul, hDn _ (hBP _ (h2 r).2)]
  · have e1 : (s - s₀) ^ m • ∑ r, α r s • LocalGodementJacquetZeta μ (emb ι) (Ψ r) (Φ r) s = h s • ∑ r, t r s • Φ' r := by
      funext g
      have := h4 s (hs0.trans_lt hs) g
      simpa only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using this
    have e2 := congrFun (congrArg Dn e1) d
    simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at e2
    have e3 : ∀ r, Dn (LocalGodementJacquetZeta μ (emb ι) (Ψ r) (Φ r) s) = dn w y e (LocalGodementJacquetZeta μ (emb ι) (Ψ r) (Φ r) s) := fun r =>
      hDn _ ⟨⟨rr r, (hm r s ((hs2 r).trans_lt hs) (Ψ r) (h1 r).2.1 (Φ r) (hrr r)).1⟩, pairingCondition_localZeta _ _ _ (hP _ (h1 r).2.2)⟩
    have e4 : ∀ r, Dn (Φ' r) = dn w y e (Φ' r) := fun r => hDn _ (hBP _ (h2 r).2)
    simp only [e3, e4] at e2
    rw [Fintype.sum_sigma]
    calc (s - s₀) ^ m * ∑ r, ∑ q, α r s * E r q s *
          LocalGodementJacquetZeta μ (emb ι) (D r q) (dn w y (f r q) fun g => Φ r (g * emb ι (κ r q))) s d
        = (s - s₀) ^ m * ∑ r, α r s * (Lf (s + y) * dn w y e (LocalGodementJacquetZeta μ (emb ι) (Ψ r) (Φ r) s) d) := by
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hB r s ((hs1 r).trans_lt hs) d, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ = Lf (s + y) * ((s - s₀) ^ m * ∑ r, α r s * dn w y e (LocalGodementJacquetZeta μ (emb ι) (Ψ r) (Φ r) s) d) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = h s * Lf (s + y) * ∑ r, t r s * dn w y e (Φ' r) d := by rw [e2]; ring

end GeneralLinearForms.GodementJacquet.DescentByCuspPairing
