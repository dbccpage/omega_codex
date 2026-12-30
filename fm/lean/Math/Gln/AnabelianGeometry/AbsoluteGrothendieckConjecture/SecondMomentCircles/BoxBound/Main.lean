import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.BoxBound.MeanOnLattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.BoxBound.BoxPullbackBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.EigenformMean

namespace AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
open AbsoluteGrothendieck.SecondMomentDistributions Polynomial
noncomputable section
open Classical

variable {p : ℕ} [Fact p.Prime]

theorem lb_P_eig {ι : Type} (Φ : Module.End ℤ_[p] (Lat p ι)) (S : Finset ℤ_[p]) (u : ℤ_[p])
    (hu : u ∈ S) (hann : aeval Φ (∏ v ∈ S, (X - C v)) = 0) (x : Lat p ι) :
    aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u)) (Φ x) =
      u • aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u)) x := by
  set Q := (∏ v ∈ S, (X - C v)) /ₘ (X - C u)
  have hroot : (∏ v ∈ S, (X - C v)).IsRoot u := by
    rw [IsRoot, eval_prod]
    exact Finset.prod_eq_zero hu (by simp)
  have hfac : (X - C u) * Q = ∏ v ∈ S, (X - C v) := mul_divByMonic_eq_iff_isRoot.2 hroot
  have h0 : aeval Φ ((X - C u) * Q) = 0 := by rw [hfac]; exact hann
  have hcomm : aeval Φ Q * Φ = Φ * aeval Φ Q := by
    have : aeval Φ (Q * X) = aeval Φ (X * Q) := by rw [mul_comm]
    simpa [map_mul, aeval_X] using this
  have h1 : (aeval Φ Q * Φ) x = aeval Φ Q (Φ x) := rfl
  rw [← h1, hcomm, Module.End.mul_apply]
  have h2 := congrArg (fun T : Module.End ℤ_[p] (Lat p ι) => T x) h0
  simp only [map_mul, map_sub, aeval_X, aeval_C, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.zero_apply] at h2
  rw [sub_eq_zero] at h2
  rw [h2, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]

theorem planarPushforwardMeanBound_of (hD1 : D1_Cut p) (hD1F : AddCharIntegerKernelFacts p) (hU3 : PrincipalUnitUniqueExponent p) (hD2L : LocallyConstantHasLevel p)
    (hD2 : D2_Cut p) : PlanarPushforwardMeanBound p := by
  intro ι _ μ Φ S u u' K κ s s' γ Y g hS hann hu hu' huu hκ hκK hs hs' _ hΦ hSc hY hγ hg hFT
    hR₀ l l' h T f hh hf
  obtain ⟨R₀, hR⟩ := hR₀
  obtain ⟨e, he⟩ := hD1
  have hK2 : 2 ≤ K := hκ.trans hκK
  have hγ1 : ‖γ‖ = 1 := lb_norm_one_of (hγ.trans_lt (invPrimePow_lt_one (by omega)))
  set ν := push p (res p μ g) Y with hν
  set ν₂ : Dist p (Lat p (Fin 2)) := push p ν (triangularFormMap γ l l') with hν₂
  set B : ℝ := (p : ℝ) ^ (2 + K - κ) with hBdef
  set D : ℝ := (p : ℝ) ^ (3 + K - κ) with hDdef
  have hB : 0 ≤ B := (pow_pos lb_p_pos _).le
  have hD : 0 < D := pow_pos lb_p_pos _
  have hDB : D = p * B := by
    rw [hDdef, hBdef, ← pow_succ']; congr 1; omega
  have hF : ∀ n, K ≤ n → ∀ z₀ z₁ : ℤ_[p], ∀ b, ¬ p ∣ b → ‖ν₂ (lb_F he n K b z₀ z₁)‖ ≤ B := by
    intro n hn z₀ z₁ b hb
    exact lb_mean he hD1F hU3 μ Φ u u' K s s' γ Y g _ _ B (hS u hu) (hS u' hu') huu hK2 hs hs'
      (lb_P_eig Φ S u hu hann) (lb_P_eig Φ S u' hu' hann) hY hγ1 hg hΦ hSc hFT l l' n hn b hb z₀ z₁
  have hrel : ∀ n, K ≤ n → ∀ z₀ z₁,
      ‖ν₂ (boxIndicator (n - K) (n - 1) z₀ z₁) - p * ν₂ (boxIndicator (n - K) n z₀ z₁)‖ ≤ D := by
    intro n hn z₀ z₁
    rw [hDB]
    exact lb_rel he hD1F ν₂ n K hK2 hn z₀ z₁ B hB (fun b hb => hF n hn z₀ z₁ b hb)
  have hRb : ∀ a c z₀ z₁, ‖ν₂ (boxIndicator a c z₀ z₁)‖ ≤ R₀ := by
    intro a c z₀ z₁
    refine hR _ {y | triangularFormMap γ l l' y ∈ lb_box a c z₀ z₁} (fun y => ⟨fun hy => ?_, fun hy => ?_⟩)
    · show boxIndicator a c z₀ z₁ (triangularFormMap γ l l' y) = 1
      rw [boxIndicator_apply]; exact if_pos hy
    · show boxIndicator a c z₀ z₁ (triangularFormMap γ l l' y) = 0
      rw [boxIndicator_apply]; exact if_neg hy
  have hbox := lb_descent ν₂ K D R₀ hD hRb hrel
  have hcell := lb_cells ν₂ K D hD (by omega) hbox hrel
  exact lb_fin_main hD2L hD2 ν γ l l' D hD.le (fun N z₀ z₁ => hcell N z₀ z₁) h T f hh hf

end
end AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
