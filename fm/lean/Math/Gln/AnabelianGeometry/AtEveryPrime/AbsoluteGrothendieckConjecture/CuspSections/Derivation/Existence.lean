import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.Existence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements


namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top
  AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem der_ex_atEveryPrime : EX_Cut_atEveryPrime p := by
  intro H V _ _ _ _ _ _ ρ R b μ hB hμ n f f' hf hf'
  obtain ⟨hp2, hH, hidx, hPicZeroTorsionFree, hAct⟩ := hB
  obtain ⟨Hf, hfo, hfH, hfc, hfm⟩ := hf
  obtain ⟨Hf', hfo', hfH', hfc', hfm'⟩ := hf'
  classical
  have hlin : ∀ σ : H, der_Lin p μ n (fun v => f σ * ρ σ v * (f' σ)⁻¹) := by
    intro σ
    have hρc : Continuous (ρ σ).toMonoidHom :=
      hAct.comp (Continuous.prodMk continuous_const continuous_id)
    have h0 : der_Lin p μ n (fun v => ρ σ v) :=
      homActsByPadicMatrix_holds p V R b μ hidx hPicZeroTorsionFree hμ V R b μ hμ (ρ σ).toMonoidHom hρc n
    exact der_Lin_comp p (der_Lin_right p hμ n (f' σ)⁻¹)
      (der_Lin_comp p (der_Lin_left p hμ n (f σ)) h0)
  choose M hM using hlin
  set H1 : Subgroup (padicInertiaSubgroup p) := Hf ⊓ Hf' with hH1
  set B : padicInertiaSubgroup p → Matrix (W0 R n) (W0 R n) ℤ_[p] :=
    fun σ => if h : σ ∈ H then M ⟨σ, h⟩ else 1 with hBdef
  have hBM : ∀ σ : H, B σ = M σ := fun σ => by simp only [hBdef, dif_pos σ.2, Subtype.coe_eta]
  have hH1o : IsOpen (H1 : Set (padicInertiaSubgroup p)) := by
    rw [hH1, Subgroup.coe_inf]; exact hfo.inter hfo'
  have hH1H : H1 ≤ H := inf_le_left.trans hfH
  have hf1 : f 1 = 1 := apply_one_eq_one_of_cocycle_on_subgroup p hfm
  have hf1' : f' 1 = 1 := apply_one_eq_one_of_cocycle_on_subgroup p hfm'
  have hM1 : M 1 = 1 := by
    refine der_mat_Z p hμ n (M 1) (1 : Matrix (W0 R n) (W0 R n) ℤ_[p]) fun v j => ?_
    rw [← hM 1 v j, hf1, hf1']
    simp [Matrix.one_apply]
  have hmul : ∀ s t : H, (s : padicInertiaSubgroup p) ∈ H1 → (t : padicInertiaSubgroup p) ∈ H1 → M (s * t) = M s * M t := by
    intro s t hs ht
    refine der_mat_Z p hμ n (M (s * t)) (M s * M t) fun v j => ?_
    rw [← hM (s * t) v j, der_mul_app]
    simp only [← hM t v, ← hM s]
    rw [hfm s t hs.1 ht.1, hfm' s t hs.2 ht.2]
    simp only [map_mul, map_inv, mul_inv_rev, MulAut.mul_apply, mul_assoc]
  have hinc : Continuous fun σ : H1 => (⟨σ.1, hH1H σ.2⟩ : H) :=
    Continuous.subtype_mk continuous_subtype_val _
  have hc1 : Continuous fun σ : H1 => f ⟨σ.1, hH1H σ.2⟩ :=
    hfc.comp_continuous hinc fun σ => σ.2.1
  have hc2 : Continuous fun σ : H1 => f' ⟨σ.1, hH1H σ.2⟩ :=
    hfc'.comp_continuous hinc fun σ => σ.2.2
  have hcont : ∀ (i : W0 R n) (x : W0 R n → ℤ_[p]),
      x ∈ Submodule.span ℤ_[p] (Set.range (der_m p (RingHom.id _) μ n)) →
      Continuous fun σ : H1 => ∑ w', B σ.1 i w' * x w' := by
    intro i x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      have e : (fun σ : H1 => ∑ w', B σ.1 i w' * der_m p (RingHom.id _) μ n v w') =
          fun σ : H1 => μ (f ⟨σ.1, hH1H σ.2⟩ * ρ ⟨σ.1, hH1H σ.2⟩ v * (f' ⟨σ.1, hH1H σ.2⟩)⁻¹) i.1 := by
        funext σ
        rw [hM ⟨σ.1, hH1H σ.2⟩ v i, ← hBM]
        rfl
      rw [e]
      have hc3 : Continuous fun σ : H1 => ρ ⟨σ.1, hH1H σ.2⟩ v :=
        hAct.comp (hinc.prodMk continuous_const)
      exact (hμ.1 i.1).comp ((hc1.mul hc3).mul hc2.inv)
    | zero => simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]; exact continuous_const
    | add x y _ _ h1 h2 =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact h1.add h2
    | smul a x _ h1 =>
      have e : (fun σ : H1 => ∑ w', B σ.1 i w' * (a • x) w') =
          fun σ : H1 => a * ∑ w', B σ.1 i w' * x w' := by
        funext σ
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w' _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      exact continuous_const.mul h1
  have hBc : ∀ i j : W0 R n, Continuous fun σ : H1 => B σ.1 i j := by
    intro i j
    have := hcont i _ (der_single_mem p (RingHom.id _) hμ n j.1 j.2)
    simpa [Pi.single_apply] using this
  have hrep : isContinuousPadicRep p H1 B := by
    refine ⟨fun σ hσ τ hτ => ?_, fun k => ?_⟩
    · have := hmul ⟨σ, hH1H hσ⟩ ⟨τ, hH1H hτ⟩ hσ hτ
      rw [← hBM, ← hBM, ← hBM] at this
      exact this
    · have hev : ∀ ij : W0 R n × W0 R n, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ∀ hσ : σ ∈ H1,
          (p : ℤ_[p]) ^ k ∣ (fun τ : H1 => B τ.1 ij.1 ij.2) ⟨σ, hσ⟩ -
            (fun τ : H1 => B τ.1 ij.1 ij.2) 1 :=
        fun ij => eventually_pow_dvd_sub_apply_one p hH1o _ (hBc ij.1 ij.2) k
      filter_upwards [Filter.eventually_all.2 hev] with σ hall hσ i j
      have h2 := hall (i, j) hσ
      have h3 : B ((1 : H1) : padicInertiaSubgroup p) = 1 := by
        have := hBM 1
        rw [hM1] at this
        exact this
      simp only [h3] at h2
      exact h2
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative_atEveryPrime p (W0 R n) H1 B hp2 hH1o hrep
  exact ⟨Θ, H1, B, hH1o, hH1H, fun σ _ v w => by rw [hBM]; exact hM σ v w, hrep, hΘ⟩

end

end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation
