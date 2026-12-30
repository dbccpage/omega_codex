import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.Basic

namespace AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ}

variable {μ : ℝ}

def th_Dec (r : Fin (m + 1) → ℝ) (μ : ℝ) (Γ : Finset CC) (ψ : Fin R → LeafSeriesFractionField m CC) (K : ℝ) : Prop :=
  ∃ φ : CC → Fin R → LeafSeriesFractionField m CC, ψ - ∑ γ' ∈ Γ, φ γ' ∈ L.W0 ∧ ∀ γ' ∈ Γ, GrK L r μ γ' (φ γ') K

variable {L}

theorem boundedDecomposition_of_mem_W0 (H : growthVectorHypotheses L r μ) (Γ : Finset CC) {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ψ ∈ L.W0) (K : ℝ) :
    th_Dec L r μ Γ ψ K := ⟨fun _ => 0, by simpa using hψ, fun γ' _ => growthVectorBound_of_mem_W0 H γ' L.W0.zero_mem K⟩

theorem th_Dec_add (H : growthVectorHypotheses L r μ) {Γ : Finset CC} {ψ ψ' : Fin R → LeafSeriesFractionField m CC} {K : ℝ}
    (h1 : th_Dec L r μ Γ ψ K) (h2 : th_Dec L r μ Γ ψ' K) : th_Dec L r μ Γ (ψ + ψ') K := by
  obtain ⟨φ, a1, b1⟩ := h1
  obtain ⟨φ', a2, b2⟩ := h2
  refine ⟨fun x => φ x + φ' x, ?_, fun γ' hγ' => growthVectorBound_add H (b1 γ' hγ') (b2 γ' hγ')⟩
  rw [Finset.sum_add_distrib, add_sub_add_comm]
  exact L.W0.add_mem a1 a2

theorem th_Dec_sum (H : growthVectorHypotheses L r μ) {Γ : Finset CC} {ι : Type} (s : Finset ι) (F : ι → Fin R → LeafSeriesFractionField m CC) {K : ℝ}
    (hF : ∀ i ∈ s, th_Dec L r μ Γ (F i) K) : th_Dec L r μ Γ (∑ i ∈ s, F i) K :=
  Finset.sum_induction F (fun ψ => th_Dec L r μ Γ ψ K) (fun _ _ => th_Dec_add H)
    (boundedDecomposition_of_mem_W0 H Γ L.W0.zero_mem K) hF

theorem th_Dec_one (H : growthVectorHypotheses L r μ) {Γ : Finset CC} {y y' : CC} (hy' : y' ∈ Γ) (hy : ‖y' - y‖ ≤ μ)
    {ψ : Fin R → LeafSeriesFractionField m CC} {K : ℝ} (hK : 0 ≤ K) (hψ : GrK L r μ y ψ K) : th_Dec L r μ Γ ψ K := by
  classical
  refine ⟨fun z => if z = y' then ψ else 0, by simp [hy'], fun z _ => ?_⟩
  by_cases hz : z = y'
  · simp only [hz, if_true]; exact H.m2 y ψ K hK hψ y' hy
  · simp only [hz, if_false]; exact growthVectorBound_of_mem_W0 H z L.W0.zero_mem K

theorem th_Dec_smul (H : growthVectorHypotheses L r μ) {Γ : Finset CC} {y : CC} (hΓ : ∀ a, ∃ y' ∈ Γ, ‖y' - (y + L.β 0 a)‖ ≤ μ)
    {v : Fin R → LeafSeriesFractionField m CC} {K K' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K') (hv : GrK L r μ y v K) {c : LeafSeriesFractionField m CC}
    (hc : NLe L.β r c K') : th_Dec L r μ Γ (c • v) (K' * K) := by
  obtain ⟨B, T, g, e, hg⟩ := th_pieces H.hr0 hc
  rw [e, Finset.sum_smul]
  refine th_Dec_sum H _ _ fun a ha => ?_
  obtain ⟨y', hy', hy⟩ := hΓ (a 0)
  have := H.m1 y v K hK hv a (g a) _ B (hg a ha)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero B H.hr0.ne')] at this
  exact th_Dec_one H hy' hy (mul_nonneg hK' hK) this

theorem th_Dec_mono (H : growthVectorHypotheses L r μ) {Γ : Finset CC} {ψ : Fin R → LeafSeriesFractionField m CC} {K K' : ℝ}
    (h1 : th_Dec L r μ Γ ψ K) (hK : K ≤ K') : th_Dec L r μ Γ ψ K' :=
  h1.imp fun _ h => ⟨h.1, fun γ' hγ' => growthVectorBound_mono H (h.2 γ' hγ') hK⟩

theorem th_Acts (H : growthVectorHypotheses L r μ) {Γ : Finset CC} {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ ψ ∈ L.W1, ∀ K : ℝ, 0 ≤ K → L.Bd r ψ K → th_Dec L r μ Γ ψ (C * K)) : L.Acts r Γ μ := by
  refine ⟨C, fun P B ψ K hP h1 hψ => ?_⟩
  rcases le_or_gt 0 K with hK | hK
  · obtain ⟨φ, h0, hφ⟩ := hD ψ h1 K hK hψ
    have hb : L.Bd r (L.pol P (∑ γ' ∈ Γ, φ γ')) (B * (C * K)) := by
      rw [pol_sum_right]
      exact th_Bd_sum L H.hr _ _ _ fun γ' hγ' =>
        th_Bd_pol_taylor L H.hr H.hβ (mul_nonneg hC hK) (hφ γ' hγ').2 P (hP γ' hγ')
    have := Bd_add_W0 L H.hr hb (H.n0 P _ h0)
    rwa [← pol_add_right, add_sub_cancel, mul_left_comm, ← mul_assoc] at this
  · exact Bd_of_mem_W0 L (H.n0 P ψ (H.sep ψ fun ε hε => classNormLe_mono L H.hr0.le hψ (hK.trans hε).le)) _

theorem th_cover {β : (Fin h → ℤ_[p]) → CC} (hβ : ∀ a b, β (a + b) = β a + β b) (np : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    {C : ℝ} (hC : ∀ a, ‖β a‖ ≤ C) (hμ : 0 < μ) : ∃ Z : Finset CC, ∀ a, ∃ z ∈ Z, ‖β a - z‖ ≤ μ := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / μ) hp
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  let b : (Fin h → ℤ_[p]) →+ CC := AddMonoidHom.mk' β hβ
  refine ⟨(Fintype.piFinset fun _ : Fin h => Finset.range (p ^ n)).image fun k => β fun i => (k i : ℤ_[p]),
    fun a => ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_range.mpr (PadicInt.appr_lt (a i) n)), ?_⟩⟩
  choose c hc using fun i => Ideal.mem_span_singleton.mp (PadicInt.appr_spec n (a i))
  have e : a - (fun i => ((a i).appr n : ℤ_[p])) = (p ^ n) • c := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, hc, nsmul_eq_mul, Nat.cast_pow]
  have e2 : β a - β (fun i => ((a i).appr n : ℤ_[p])) = (p : CC) ^ n * β c := by
    have := congrArg b e
    rw [map_sub, map_nsmul, nsmul_eq_mul, Nat.cast_pow] at this
    exact this
  rw [e2, norm_mul, norm_pow, np, inv_pow, inv_mul_le_iff₀ hpn]
  rw [div_lt_iff₀ hμ] at hn
  exact (hC c).trans hn.le

end
end AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
