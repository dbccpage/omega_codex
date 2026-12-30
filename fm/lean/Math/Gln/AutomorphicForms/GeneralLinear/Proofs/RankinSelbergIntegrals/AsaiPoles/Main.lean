import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiPoles.TwistIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiPoles.Orders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPolesTheorem
open GeneralLinearForms.SatakeSystemBackground

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.NumberFieldPlaces.St_up → GeneralLinearForms.EulerProductPoles.St_eul → GeneralLinearForms.EulerProductPoles.AllFieldsEulerProductRules → GeneralLinearForms.EulerProductPoles.St_ps → GeneralLinearForms.EulerProductPoles.St_eulPush →
    GeneralLinearForms.RankinSelbergIntegrals.St_ok0 → GeneralLinearForms.RankinSelbergIntegrals.TwistedAsaiEulerProductOfLift → GeneralLinearForms.RankinSelbergIntegrals.St_alpha → GeneralLinearForms.RankinSelbergIntegrals.CuspSystemsEqOffCharacterKernel → GeneralLinearForms.RankinSelbergIntegrals.St_g5 := by
  intro hq1 hup _ heul hps hpush hok hb2p halpha heqs k k' _ _ _ _ _ h2 κ l S S' a hQ hO hκ ha hra hl hrl ε
  have hapi := hok.api k
  have hapi' := hok.api k'
  obtain ⟨S₀, hS₀⟩ := hb2p k k' h2
  obtain ⟨S₁', hO₁⟩ := (hup k k').1 (S ∪ S₀)
  have hSS : S ⊆ S ∪ S₀ := Finset.subset_union_left
  have hsub' : S' ⊆ S₁' := fun w hw => (hO₁ w).2 (hSS ((hO w).1 hw))
  have hQ₁ : QuadLaw k' κ (S ∪ S₀) := fun v hv => hQ v fun h => hv (hSS h)
  have hκ₁ := hapi.mono _ _ _ hSS hκ
  have ha₁ := hapi.mono _ _ _ hSS ha
  have hra₁ := hapi'.mono _ _ _ hsub' hra
  have hl₁ := hapi.mono _ _ _ hSS hl
  have hrl₁ := hapi'.mono _ _ _ hsub' hrl
  obtain ⟨u, hu⟩ := hS₀ (S ∪ S₀) Finset.subset_union_right κ l S₁' a hQ₁ hO₁ hκ₁ ha₁ hra₁ hl₁
  obtain ⟨C, hC⟩ := hu 1 2 one_pos one_lt_two
  have he1 : satakeSystemTheory.Cusp (S ∪ S₀) (ch fun _ => (1 : ℂ)) := hapi.one _
  obtain ⟨Hp, ⟨hHp, -, hEp⟩, hsdp⟩ := hC (S ∪ S₀) subset_rfl _ he1 (fun v _ => by simp) true
  obtain ⟨Hm, ⟨hHm, -, hEm⟩, hsdm⟩ := hC (S ∪ S₀) subset_rfl _ he1 (fun v _ => by simp) false
  simp only [mul_one, ite_true, Bool.false_eq_true, ite_false] at hEp hEm hsdp hsdm
  obtain ⟨H₃, u', m', hH₃, hH₃0, hE₃, hor, heq⟩ :=
    c1 hps heul hpush hok κ l (S ∪ S₀) S₁' a hQ₁ hO₁ hra₁ hrl₁ u Hp Hm hHp hHm hEp hEm
  have hpole : (Hp (1 + u * I) ≠ 0 ∨ Hm (1 + u * I) ≠ 0) → m' = 1 ∧ u' = u := by
    intro h
    have hsd : ∀ v ∉ S ∪ S₀, κ v = 1 → a v = (a v).map fun z => (qs v (u * I))⁻¹ / l v / z := by
      rcases h with h | h
      · exact hsdp h
      · exact hsdm h
    have hB := c2 hq1 hup hok halpha heqs h2 κ l (S ∪ S₀) S₁' a hQ₁ hO₁ ha₁ hra₁ hl₁ hrl₁ u hsd
    exact pole hq1 hok S₁' (res k' a) _ hra₁ u hB H₃ u' m' hH₃ hE₃ hor
  have hat : ∃ (m : ℕ) (K : ℂ → ℂ), AnalyticOnNhd ℂ K {s | 1 ≤ s.re} ∧ (∀ s : ℂ, 1 ≤ s.re → K s ≠ 0) ∧
      IsEuler (S ∪ S₀) (fun v => eulerFactorPolynomial (if ε then asP (a v) (l v) (l v * κ v) else asP (a v) (l v * κ v) (l v)))
        fun s => K s / (s - 1 - u * I) ^ m := by
    cases ε
    · obtain ⟨m, K, hKa, hK0, hKe⟩ := orders hHm hHp hH₃ hH₃0 (fun s hs => by rw [mul_comm (Hm s)]; exact heq s hs)
        (fun h => hpole h.symm)
      exact ⟨m, K, hKa, hK0, (heul k).congr _ _ _ _ _ (fun v _ => by simp) hKe hEm⟩
    · obtain ⟨m, K, hKa, hK0, hKe⟩ := orders hHp hHm hH₃ hH₃0 heq hpole
      exact ⟨m, K, hKa, hK0, (heul k).congr _ _ _ _ _ (fun v _ => by simp) hKe hEp⟩
  obtain ⟨m, H, hHa, hH0, hHe⟩ := hat
  have hless := (heul k).less S (S ∪ S₀) _ _ hSS hHe
  have hsm : ∀ v ∉ S, ∀ s : ℂ, 1 ≤ s.re →
      ∀ z ∈ (if ε then asP (a v) (l v) (l v * κ v) else asP (a v) (l v * κ v) (l v)), ‖z * qs v s‖ < 1 := by
    intro v hv s hs z hz
    have hl1 : ‖l v‖ = 1 := by
      have := (hapi.nrm S (ch l) hl v hv).1
      simpa [ch] using this
    have hk1 : ‖κ v‖ = 1 := by
      rcases hQ v hv with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    have hlk : ‖l v * κ v‖ = 1 := by rw [norm_mul, hl1, hk1, one_mul]
    have hu := (hapi.uni S a ha v hv).2
    refine GeneralLinearForms.Proofs₂.EulerFactorNonvanishing.small hq1 v s hs z ?_
    cases ε
    · exact (hps : GeneralLinearForms.EulerProductPoles.PowerSumTensorRules).asP_lt (a v) _ _ (q v) hlk hl1 hu z hz
    · exact (hps : GeneralLinearForms.EulerProductPoles.PowerSumTensorRules).asP_lt (a v) _ _ (q v) hl1 hlk hu z hz
  refine ⟨u, m, fun s => H s * ∏ v ∈ (S ∪ S₀) \ S,
    (eulerFactorPolynomial (if ε then asP (a v) (l v) (l v * κ v) else asP (a v) (l v * κ v) (l v)) (qs v s))⁻¹,
    fun s hs => ?_, fun s hs => ?_, ?_⟩
  · refine (hHa s hs).mul (Finset.analyticAt_fun_prod _ fun v hv => ?_)
    exact (GeneralLinearForms.Proofs₂.EulerFactorNonvanishing.analyticAt_eulerFactor_qs hq1 _ v s).inv
      (GeneralLinearForms.Proofs₂.EulerFactorNonvanishing.eul_ne _ _ (hsm v (Finset.mem_sdiff.1 hv).2 s hs))
  · refine mul_ne_zero (hH0 s hs) (Finset.prod_ne_zero_iff.2 fun v hv => inv_ne_zero ?_)
    exact GeneralLinearForms.Proofs₂.EulerFactorNonvanishing.eul_ne _ _ (hsm v (Finset.mem_sdiff.1 hv).2 s hs)
  · convert hless using 2
    dsimp only
    ring

end GeneralLinearForms.Proofs₂.AsaiPolesTheorem
