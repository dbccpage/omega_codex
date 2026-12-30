import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.Different
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.NewtonApproximationStep
open HE HR LocalFrobenius ComapCoprimePartFixed FieldOfCover IntegralDerivations Different₂
variable {K : Type} [Field K] {l p : ℕ} [Fact l.Prime] {H U : Subgroup (GK K)} {s : ClosureValuationSubring K} {Z : ValuationSubringSet K} {μ : GK K → PadicAlgClosureIntegers₅ l}
def SymbolTrivialAtLevel (p : ℕ) (H : Subgroup (GK K)) (μ : GK K → PadicAlgClosureIntegers₅ l) (Z : ValuationSubringSet K) (n : ClosureValuationSubring K → ℕ) (i : ℕ) : Prop :=
  ∀ y (c : ClosureValuationSubring K → ℤ), ProductFormulaTraceTheory.IsSeparableFixedBy H y → y ≠ 0 → c ⊤ = 0 → (∀ s t, s ≠ ⊤ → IsUniformizerFixedBy H s t → s.valuation y = s.valuation t ^ c s ∧
    (below s ∈ Z → s.valuation (y - 1) ≤ s.valuation t ^ (n s + i : ℤ))) → dv p H (o1 μ) c = 1
variable (L : GaloisDiscreteIntegralDerivations K) (D : DK p K) (E : LocalFrobeniusFacts p K) (hH : IsOpenGaloisSubgroup₂ H) (hU : IsOpenGaloisSubgroup₂ U) (hl : U ≤ H)
  [hN : (U.subgroupOf H).Normal] (hz : H.carrier ∩ InertiaOff₂ Z ⊆ U) [Fintype (H ⧸ U.subgroupOf H)]
include L D E hH hU hl hN hz
theorem nrm (hs : IsPlaceOff Z s) {z : Cl K} (hf : ProductFormulaTraceTheory.IsSeparableFixedBy U z) (z0 : z ≠ 0) : ∃ c : ℤ, fr p H s ^ c ∈ U ∧
    ∀ t, IsUniformizerFixedBy H s t → s.valuation (∏ q : H ⧸ U.subgroupOf H, ap q z) = s.valuation t ^ c := by
  have hn : ∀ g ∈ H, ∀ u ∈ U, g⁻¹ * u * g ∈ U := fun g hg u hu => hN.conj_mem' ⟨u, hl hu⟩ hu ⟨g, hg⟩
  obtain ⟨⟨t, ht⟩, hD⟩ := D H s hH hs.1
  obtain ⟨t', ht'⟩ := (D U s hU hs.1).1
  obtain ⟨-, -, -, hv⟩ := hD U hl 1 hU (by rw [one_mul, ramificationIdx_eq_of_isPlaceOff E hH hl hz hs])
  have v := hv t t' ht ht'
  obtain ⟨h0, hd, -⟩ := (L U hU).2 s hs.1 t' ht'
  rw [pow_one] at v
  rw [← v] at h0 hd
  choose f hf' using fun q : H ⧸ U.subgroupOf H => hd (ap q z) (fixedBy_apply_of_normalizes (hn _ q.out.2) hf) (by simpa [ap] using z0)
  obtain ⟨f1, f2, -⟩ := E H hH s hs.1
  have := odv (QuotientGroup.mk' (U.subgroupOf H) ⟨_, f1⟩) f fun q => by
    refine zpow_right_injective₀ h0 ht.2.1.ne ?_
    have e : QuotientGroup.mk' (U.subgroupOf H) ⟨_, f1⟩ * q = (⟨_, f1⟩ : H) • q := by
      induction q using QuotientGroup.induction_on; rfl
    have a := act_valuation_eq_zpow_iff (s := s) (fr p H s ^ (-1 : ℤ)) (ap q z) t (f q)
    rw [act_fr f2, zpow_neg_one, inv_inv, ht.1.2 _ f1] at a
    show _ ^ _ = _ ^ _
    rw [← hf', e, cosetApply_smul _ _ hf]
    exact a.1 (hf' q)
  rw [← map_zpow] at this
  refine ⟨∑ q, f q, (QuotientGroup.eq_one_iff (N := U.subgroupOf H) _).1 this, fun τ hτ => ?_⟩
  rw [valuation_eq_of_uf hτ ht, map_prod]
  simp only [hf']
  exact Finset.induction_on Finset.univ (by simp) fun a T ha ih => by
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ h0.ne']
variable (hμ : IsMultiplicativeOn₄ H (o1 μ)) (hk : ∀ u ∈ U, o1 μ u = 1) {θ : Cl K} (hθ : ProductFormulaTraceTheory.IsSeparableFixedBy U θ) (h1 : ∑ q : H ⧸ U.subgroupOf H, ap q θ = 1) {n : ClosureValuationSubring K → ℕ}
  (hb : ∀ s ≠ ⊤, below s ∈ Z → ∃ m : ℕ, 2 * m + 1 ≤ n s ∧ ∀ t, IsUniformizerFixedBy H s t → ∀ g ∈ H, s.valuation (g θ) ≤ s.valuation t ^ (-m : ℤ))
  (hs : s ≠ ⊤) (hsZ : below s ∈ Z)
include hμ hk hθ h1 hb hs hsZ
theorem step (i : ℕ) (h : SymbolTrivialAtLevel p H μ Z n (i + 1)) : SymbolTrivialAtLevel p H μ Z n i := by
  intro y c hy y0 c0 hc
  have ha : ProductFormulaTraceTheory.IsSeparableFixedBy H (y - 1) := (fx _).2 (sub_mem ((fx _).1 hy) (one_mem _))
  have hf : ProductFormulaTraceTheory.IsSeparableFixedBy U (1 + (y - 1) * θ) := (fx _).2 (add_mem (one_mem _) (mul_mem ((fx _).1 (fixedBy_of_le hl ha)) ((fx _).1 hθ)))
  have e : ∀ q : H ⧸ U.subgroupOf H, ap q (1 + (y - 1) * θ) = 1 + (y - 1) * ap q θ := fun q => by
    rw [ap, ap, map_add, map_one, map_mul, ha.2 _ q.out.2]
  have fw := fixedBy_prod_cosets (H := H) hf
  have hr := fun s hs => nrm (s := s) L D E hH hU hl hz hs hf
  generalize hw : ∏ q : H ⧸ U.subgroupOf H, ap q (1 + (y - 1) * θ) = w at fw hr
  have k : ∀ s t, s ≠ ⊤ → IsUniformizerFixedBy H s t → below s ∈ Z → s.valuation w = 1 ∧ s.valuation (w - y) ≤ s.valuation t ^ (n s + (i + 1 : ℕ) : ℤ) := by
    intro s t hs ht hZ
    obtain ⟨m, hm, hm'⟩ := hb s hs hZ
    have h0 := ((L H hH).2 s hs t ht).1
    have an := zpow_right_strictAnti₀ h0 ht.2.1
    have r1 : s.valuation t ^ (n s + i + -m : ℤ) < 1 := by rw [← zpow_zero (s.valuation t)]; exact an (by omega)
    have := valuation_prod_one_add_sub_le₂ s.valuation Finset.univ (fun q : H ⧸ U.subgroupOf H => (y - 1) * ap q θ) _ r1.le fun q => by
      rw [map_mul, zpow_add₀ h0.ne']; exact mul_le_mul' ((hc s t hs ht).2 hZ) (hm' t ht _ q.out.2)
    simp only [← e, hw] at this
    rw [← Finset.mul_sum, h1, mul_one, add_sub_cancel, ← zpow_add₀ h0.ne'] at this
    exact ⟨v1 _ (this.1.trans_lt r1), this.2.trans (an.antitone (by omega))⟩
  have w0 : w ≠ 0 := by
    obtain ⟨t, ht⟩ := (D H s hH hs).1
    rintro rfl
    simpa using (k s t hs ht hsZ).1
  have z0 : 1 + (y - 1) * θ ≠ 0 := fun e0 => w0 (hw ▸ Finset.prod_eq_zero (Finset.mem_univ 1) (by rw [e0, ap, map_zero]))
  have : ∀ s : ClosureValuationSubring K, ∃ d : ℤ, (s = ⊤ → d = 0) ∧ fr p H s ^ d ∈ U ∧ ∀ t, s ≠ ⊤ → IsUniformizerFixedBy H s t → s.valuation w = s.valuation t ^ d := fun s => by
    by_cases o : IsPlaceOff Z s
    · obtain ⟨d, a, b⟩ := hr s o z0
      exact ⟨d, fun e => absurd e o.1, a, fun t _ => b t⟩
    · exact ⟨0, fun _ => rfl, by simp, fun t hs ht => by rw [zpow_zero]; exact (k s t hs ht (by_contra fun e => o ⟨hs, e⟩)).1⟩
  choose d d0 d1 d2 using this
  rw [← h (y / w) (fun s => c s - d s) ((fx _).2 (div_mem ((fx _).1 hy) ((fx _).1 fw))) (div_ne_zero y0 w0) (by simp [c0, d0 ⊤ rfl])
    fun s t hs ht => ⟨by rw [map_div₀, (hc s t hs ht).1, d2 s t hs ht, zpow_sub₀ ((L H hH).2 s hs t ht).1.ne'], fun hZ => by
      rw [div_sub_one w0, map_div₀, (k s t hs ht hZ).1, div_one, Valuation.map_sub_swap]; exact (k s t hs ht hZ).2⟩]
  refine finprod_congr fun o => ?_
  by_cases ho : o.out = ⊤
  · simp only [d0 _ ho, sub_zero]
  · simp only []
    rw [neg_sub', sub_neg_eq_add, zpow_add, hμ.2 _ (zpow_mem (E H hH _ ho).1 _) _ (hl (d1 _)), hk _ (d1 _), mul_one]
theorem newton (i : ℕ) (h : SymbolTrivialAtLevel p H μ Z n i) : SymbolTrivialAtLevel p H μ Z n 0 := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih (step L D E hH hU hl hz hμ hk hθ h1 hb hs hsZ i h)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.NewtonApproximationStep
