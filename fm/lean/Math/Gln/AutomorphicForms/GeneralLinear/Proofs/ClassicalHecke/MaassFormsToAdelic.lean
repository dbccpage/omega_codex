import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.MaassToAdelicForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassFormsToAdelic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.RealPlaceAdelicEmbedding → AdelicAnalysis.St_char → ClassicalMaassForms.InfinitesimalCharacterSumZero → ClassicalMaassForms.ClassicalCuspFunctionProperties → ClassicalMaassForms.St_fS → ClassicalMaassForms.St_q2 → ClassicalHecke.RatFinitePlacesPrimes → ClassicalHecke.St_q3 → ClassicalHecke.MaassFormAdelicFunction → ClassicalHecke.AdelicMaassEigenformCombination → ClassicalHecke.HeckeActionOnEigenformCombination → ClassicalHecke.InverseSatakeHeckeBound → ClassicalHecke.MaassFormHasAdelicCuspForm := by
  intro hb hglR hchar htr0 hcf hfS hq2 hq3a hq3 had1 heg1 hjn1 hjn2 n N χ l φ hM
  haveI : AdeleTopologyProperties ℚ := hb.adl ℚ
  obtain ⟨e, -⟩ := hglR ℚ (algebraMap ℚ ℂ)
  obtain ⟨hn1, hN, hC, hInf⟩ := hM.2.1
  obtain ⟨-, -, -, hsc, hx⟩ := hcf (n + 1) N φ hC
  have hsum : l.sum = 0 := htr0 (n + 1) φ l hInf hC.ne hsc
  obtain ⟨M, Φ, hMd, hMN, hAd, hPc, hΦ⟩ := had1 n N χ l φ (algebraMap ℚ ℂ) e hM
  obtain ⟨s, Φ', hΦ', hsp, hs⟩ := heg1 n N χ (algebraMap ℚ ℂ) e M l Φ hMd hMN hsum hAd hPc
  have h0 : ∀ ψ ∈ s, ∀ u a, Sat u (⇑ψ : G ℚ (n + 1) → ℂ) a → (0 : ℂ) ∉ a := by
    intro ψ hψ u a ha h0
    obtain ⟨η, -, -, h⟩ := (hchar ℚ).1 ⟨n + 1, Nat.succ_pos n, ψ, (hs ψ hψ).1⟩
    have h1 := (h u a ha).2
    rw [Multiset.prod_eq_zero h0, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨ψ, hψ, a, b, ha, hb', hc⟩ := hjn1 n N χ (algebraMap ℚ ℂ) e M s Φ' φ
    (fun ψ hψ => ⟨⟨hN, hMN, fun γ g _ => (hs ψ hψ).1.inv γ g, (hs ψ hψ).2.1, (hs ψ hψ).2.2.1⟩,
      fun u hu => by
        obtain ⟨a, ha⟩ := (hs ψ hψ).2.2.2.2.2 u hu
        exact ⟨a, ha, h0 ψ hψ u a ha⟩⟩) hsp (fun x hx => by rw [hΦ']; exact hΦ x hx) hx
  obtain ⟨S, hS⟩ := hfS N hN
  have key : ∀ v : Pl ℚ, ‖(N : v.adicCompletion ℚ)‖ = 1 → v ∉ S := by
    intro v hv hvS
    obtain ⟨p, hp, hq⟩ := hq3a.2.1 v
    have h1 := ((hq3 v p hp hq).2.2.1 (N : ℤ)).2.1 (by rw [Int.cast_natCast]; exact hv)
    exact h1 (Int.natCast_dvd_natCast.2 ((hq3a.2.2 v p hp hq N).1 ((hS v).1.1 hvS)))
  obtain ⟨j1, j2⟩ := hjn2 ⟨n + 1, Nat.succ_pos n, ψ, (hs ψ hψ).1⟩ N χ a b hN (fun v hv => ha v (by rw [hMN]; exact hv)) hb'
  refine ⟨⟨n + 1, Nat.succ_pos n, ψ, (hs ψ hψ).1⟩, S, a, rfl, fun v => (hS v).1, fun v hv => ha v (by rw [hMN]; exact (hS v).2 hv),
    fun τ' => ⟨fun e' => (hq2 (n + 1) _ e ψ).2 (hs ψ hψ).2.2.2.1 _ e', (hq2 (n + 1) _ e ψ).1 l (hs ψ hψ).2.2.2.2.1 τ'⟩, ?_, ?_⟩
  · intro m c δ hE hδ
    rw [hc m c hE]
    exact j1 m δ hE.1 hE.2.1 (fun v hv => hδ v (key v hv))
  · intro p c hp hE
    have hpN : ¬ p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (by simpa using (hE 1).2.1)
    obtain ⟨v, hv, hq, hser⟩ := j2 p hp hpN
    refine ⟨v, key v hv, hq, ?_⟩
    have : c = fun k => muT χ b (p ^ k) := funext fun k => hc _ _ (hE k)
    rw [this]; exact hser

end GeneralLinearForms.Proofs₂.MaassFormsToAdelic
