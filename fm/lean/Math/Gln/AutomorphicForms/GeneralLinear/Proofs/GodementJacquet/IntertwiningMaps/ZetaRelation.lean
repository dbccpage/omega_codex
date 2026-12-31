import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.EntireFamilies.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionEquivariantMap
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : St_fin1 → St_nu → PrincipalSeriesModerateGrowth₂ → ZetaIntegralsFiniteDimensional → St_g2 := by
  intro fin1 nu zb zth K _ _ _ _ μ Kp Ts hL n χ 𝒬 H _ j θ hS hθ s₀ m p hp hLd
  obtain ⟨N, Ψ, a, σ, hΨ, hE⟩ := hLd
  obtain ⟨ν, hν⟩ := nu K n (Kp n) (hL.cpt n).1
  choose f hf hRk using fun r => hS.rk ν hν (Ψ r) (hΨ r).1
  have hz := fun r => (zb K μ Kp Ts hL n χ hS.isModerateCharacterFamily₂ (f r) (hS.ind _ (hf r)).1 (hS.ind _ (hf r)).2.1).2 ν (Ψ r)
    (hΨ r).1 hν (hRk r)
  choose c σ1 hc hz using hz
  have ht := fun r => zth K μ Kp Ts hL n χ 𝒬 H j θ hS hθ (f r) (hf r) (Ψ r) (hΨ r).1
  choose E hEQ hEfd σ2 ht using ht
  let σs : ℝ := |σ| + ∑ r, (|σ1 r| + |σ2 r|)
  have hs0 : σ ≤ σs := (le_abs_self σ).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun r _ => by positivity))
  have hsr : ∀ r, |σ1 r| + |σ2 r| ≤ σs := fun r =>
    (Finset.single_le_sum (f := fun r => |σ1 r| + |σ2 r|) (fun r _ => by positivity) (Finset.mem_univ r)).trans
      (le_add_of_nonneg_left (abs_nonneg σ))
  have hs1 : ∀ r, σ1 r ≤ σs := fun r => (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hsr r))
  have hs2 : ∀ r, σ2 r ≤ σs := fun r => (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hsr r))
  let Es : Submodule ℂ (GL (Fin n) K → ℂ) := (⨆ r, E r) ⊔ Submodule.span ℂ {p}
  haveI : FiniteDimensional ℂ Es := by
    haveI := hEfd
    infer_instance
  have hEsQ : Es ≤ 𝒬 := sup_le (iSup_le hEQ) ((Submodule.span_singleton_le_iff_mem _ _).2 hp)
  have hpE : p ∈ Es := (le_sup_right : _ ≤ Es) (Submodule.mem_span_singleton_self p)
  let Fs : ℂ → GL (Fin n) K → ℂ := fun s => (s - s₀) ^ m • ∑ r, (a r s / c r) • LocalGodementJacquetZeta μ (MonoidHom.id _) (Ψ r) (f r) s
  have hFs : ∀ s : ℂ, σs < s.re → Fs s ∈ Es := fun s hs => Es.smul_mem _ (Es.sum_mem fun r _ => Es.smul_mem _
    ((le_sup_left : _ ≤ Es) (le_iSup E r (ht r s ((hs2 r).trans_lt hs)).1)))
  have hinj : ∀ F ∈ 𝒬, (∀ κ ∈ (Kp n : Set (GL (Fin n) K)), F κ = 0) → F = 0 := by
    intro F hF h0
    funext g
    obtain ⟨C, hC⟩ := exists_entryBound₄ g
    obtain ⟨y, t, κ, hy, hκ, rfl, -⟩ := hL.iw n g C hC
    rw [(hS.ind F hF).1 y t κ hy, h0 κ hκ, mul_zero]; rfl
  obtain ⟨N', t, e, hte, hp', hF'⟩ := core fin1 (Kp n : Set (GL (Fin n) K)) 𝒬 Es hinj hEsQ p hpE Fs σs s₀ hFs (by
    intro κ hκ
    obtain ⟨E', h1, h2, h3⟩ := hE κ hκ
    refine ⟨E', h1, h2, fun s hs => ?_⟩
    rw [← h3 s (hs0.trans_lt hs)]
    simp only [Fs, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hz r κ hκ s ((hs1 r).trans_lt hs), ← mul_assoc, div_mul_cancel₀ _ (hc r)])
  refine ⟨Fin N, Fin N', inferInstance, inferInstance, fun r s => a r s / c r, Ψ, fun r => θ (f r), t, fun r => θ (e r), σs,
    fun r => ⟨(hΨ r).2.div_const _, (hΨ r).1, Submodule.mem_map_of_mem (hf r)⟩,
    fun r => ⟨(hte r).1, Submodule.mem_map_of_mem (hEsQ (hte r).2)⟩, ?_, fun s hs g => ?_⟩
  · rw [← hp', map_sum]
    exact Finset.sum_congr rfl fun r _ => (map_smul θ _ _).symm
  · have h1 := congrArg θ (hF' s hs)
    simp only [Fs, map_smul, map_sum] at h1
    have h2 := congrFun h1 g
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h2
    rw [one_mul, ← h2]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(ht r s ((hs2 r).trans_lt hs)).2]

end GeneralLinearForms.GodementJacquet.ConvolutionEquivariantMap
