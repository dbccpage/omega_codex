import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.FullConstantTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RankInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {K : Type} [NormedField K] [MeasurableSpace K] (μ : Measure K)
  (Kp : ∀ n, Subgroup (GL (Fin n) K)) (Ts : ∀ n, Set (Mx n K → ℂ))

theorem base (j : GL (Fin 0) K →* G k 0) (L : Form k → ℂ → ℂ) (S' : Finset (Pl k)) (a : Sys k) (s₀ : ℂ) (m : ℕ) (h : ℂ → ℂ)
    (𝒜 : Submodule ℂ (G k 0 → ℂ)) (hh : Differentiable ℂ h) (hF : ModerateFormSpace μ Kp Ts j S' a s₀ m h 𝒜) : Out L a s₀ m h := by
  obtain ⟨Φ₀, hΦ₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF.ne
  refine ⟨0, S', by simp, fun v hv => ?_, ?_⟩
  · have := (hF.sat Φ₀ hΦ₀ v hv).1
    simpa using this
  · obtain ⟨ι1, ι2, _, _, a', Ψ, Φ, t, Φ', σ, h1, h2, h3, h4⟩ := hF.rel Φ₀ hΦ₀
    have h01 : Φ₀ 1 ≠ 0 := by
      intro h0
      apply hne
      funext g
      rw [Subsingleton.elim g 1, h0]; rfl
    have key := ord h (fun s => ∑ r, a' r s * (Φ r 1 * Ψ r default)) (fun s => ∑ r, t r s * Φ' r 1) s₀ m σ hh
      (Differentiable.fun_sum fun r _ => (h1 r).1.mul_const _) (Differentiable.fun_sum fun r _ => (h2 r).1.mul_const _)
      (by
        have := congrFun h3 1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [this]; exact h01)
      (fun s hs => by
        have := h4 s hs 1
        simp only [zt0] at this
        exact this)
    simpa using key

theorem step (L : Form k → ℂ → ℂ) (S'' : Finset (Pl k)) (a a' b : Sys k) (s₀ : ℂ) (m : ℕ) (h : ℂ → ℂ) (y : ℝ) (f : Form k)
    (hp : Par f S'' b) (ha : ∀ v ∉ S'', a v = (b v).map (· * ((q v ^ y : ℝ) : ℂ)) + a' v)
    (ho : Out L a' s₀ m fun s => h s * L f (s - y)) : Out L a s₀ m h := by
  obtain ⟨x, S₁, h1, h2, h3⟩ := ho
  refine ⟨(y, f, b) ::ₘ x, S'' ∪ S₁, ?_, ?_, ?_⟩
  · intro p hp'
    rcases Multiset.mem_cons.1 hp' with rfl | hp'
    · exact fun v hv => hp v fun hc => hv (Finset.mem_union_left _ hc)
    · exact fun v hv => h1 p hp' v fun hc => hv (Finset.mem_union_right _ hc)
  · intro v hv
    rw [ha v fun hc => hv (Finset.mem_union_left _ hc), h2 v fun hc => hv (Finset.mem_union_right _ hc), Multiset.cons_bind]
  · simpa [mul_assoc] using h3
end

theorem main : ConverseTheoremPreliminaries.St_base → St_up → St_down → St_end := by
  intro _ hup hdn k _ _ _ _ K _ _ _ _ μ Kp Ts ι π S hLc hGl L hL n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S' a s₀ m h 𝒜 hS hh hF hQ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact base μ Kp Ts _ L S' a s₀ m h 𝒜 hh hF
  · obtain ⟨Φ₀, hΦ₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF.ne
    obtain ⟨i, hi0, hi1, hle, hmin⟩ : ∃ i, 0 < i ∧ (∃ Φ ∈ 𝒜, ct i Φ ≠ 0) ∧ i ≤ n ∧
        ∀ i', 0 < i' → i' < i → ∀ Φ ∈ 𝒜, ct i' Φ = 0 := by
      have hn' : 0 < n ∧ ∃ Φ ∈ 𝒜, ct n Φ ≠ 0 := ⟨hn, Φ₀, hΦ₀, by rw [constantTerm_full_eq_self]; exact hne⟩
      have hex : ∃ i, 0 < i ∧ ∃ Φ ∈ 𝒜, ct i Φ ≠ 0 := ⟨n, hn'⟩
      refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, Nat.find_min' hex hn', ?_⟩
      intro i' h0 hlt Φ hΦ
      by_contra hc
      exact Nat.find_min hex hlt ⟨h0, Φ, hΦ, hc⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨ℬ, z, c, w, hB, hw, hz, hP⟩ := hup k K μ Kp Ts ι π S hLc hGl i l S' a s₀ m h 𝒜 hi0 hF hQ hi1 hmin
    obtain ⟨S'', hS'', y, f, b, a', 𝒜', hp, ha, hF', hQ'⟩ :=
      hdn k K μ Kp Ts ι π S hLc hGl L i l S' a s₀ m h ℬ z c w hL hS hi0 hB hw hz hP
    have hd : Differentiable ℂ fun s : ℂ => h s * L f (s - y) :=
      hh.mul ((hL.1 f).comp (differentiable_id.sub_const _))
    exact step L S'' a a' b s₀ m h y f hp ha
      (ih l (by omega) S'' a' s₀ m _ 𝒜' (hS.trans hS'') hd hF' hQ')

end GeneralLinearForms.GodementJacquet.RankInduction
