import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthOneEigenvalues

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem hasSenDerivAt_of_eq_on_open {I : Type} (H H0 : Subgroup (padicInertiaSubgroup p)) (V V' : padicInertiaSubgroup p → I → I → ℂ_[p])
    (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (hVV : ∀ σ ∈ H, V σ = V' σ) (v w : I → ℂ_[p])
    (hD : hasSenDerivAt p H0 V v w) : hasSenDerivAt p H V' v w := by
  obtain ⟨hC, Hv, hHvo, -, hfix, hlim⟩ := hD
  have hrho : ∀ σ ∈ H, semilinearMatrixAction p V' σ v = semilinearMatrixAction p V σ v := by
    intro σ hσ
    unfold semilinearMatrixAction
    rw [hVV σ hσ]
  refine ⟨hC, Hv ⊓ H, ?_, inf_le_right, fun σ hσ hχ => ?_, ?_⟩
  · rw [Subgroup.coe_inf]
    exact hHvo.inter hHo
  · rw [hrho σ hσ.2]
    exact hfix σ hσ.1 hχ
  · have hmono : 𝓝[{σ | σ ∈ Hv ⊓ H ∧ inertiaCyclotomicChar p σ ≠ 1}] (1 : padicInertiaSubgroup p) ≤
        𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicChar p σ ≠ 1}] 1 :=
      nhdsWithin_mono _ fun σ hσ => ⟨hσ.1.1, hσ.2⟩
    refine (hlim.mono_left hmono).congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
    dsimp only
    rw [hrho σ hσ.1.2]

theorem covector_eq_zero_of_vanish_on_differentiable {I : Type} [Fintype I] (H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → I → I → ℂ_[p]) (Θ : I → I → ℂ_[p]) (hDer : isSenDerivMatrix p H U Θ)
    (ℓ : I → ℂ_[p]) (hz : ∀ u d, hasSenDerivAt p H U u d → ∑ w, ℓ w * u w = 0) (w0 : I) :
    ℓ w0 = 0 := by
  classical
  set C : ℝ := ∑ w, ‖ℓ w‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hle : ∀ ε : ℝ, 0 < ε → ‖ℓ w0‖ ≤ C * ε := by
    intro ε hε
    obtain ⟨n, a, u, hu, hlt⟩ :=
      hDer.2 (Pi.single w0 (1 : ℂ_[p]) : I → ℂ_[p]) (tendsto_cofinite_zero_of_finite p _) ε hε
    have hs : ∀ w, ((Pi.single w0 (1 : ℂ_[p]) : I → ℂ_[p]) - ∑ l, a l • u l) w =
        (Pi.single w0 (1 : ℂ_[p]) : I → ℂ_[p]) w - ∑ l, a l * u l w := by
      intro w
      simp [Finset.sum_apply]
    have hzl : ∀ l, ∑ w, ℓ w * (a l * u l w) = 0 := by
      intro l
      obtain ⟨d, hd⟩ := (hu l).2
      rw [show ∑ w, ℓ w * (a l * u l w) = a l * ∑ w, ℓ w * u l w by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hz _ _ hd, mul_zero]
    have e2 : ∑ w, ℓ w * ((Pi.single w0 (1 : ℂ_[p]) : I → ℂ_[p]) - ∑ l, a l • u l) w =
        ℓ w0 := by
      simp only [hs, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_eq_zero fun l _ => hzl l, sub_zero]
      simp [Pi.single_apply]
    rw [← e2]
    exact (norm_sum_mul_le_vectorSupNorm p ℓ _).trans (mul_le_mul_of_nonneg_left hlt.le hC)
  have h0 : ‖ℓ w0‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra hpos'
    have hpos := lt_of_not_ge hpos'
    have h1 := hle (‖ℓ w0‖ / (C + 1)) (div_pos hpos (by linarith))
    have h2 : C * (‖ℓ w0‖ / (C + 1)) < ‖ℓ w0‖ := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  exact norm_eq_zero.1 h0

theorem derivEqOfAgreeOnOpen_holds : derivEqOfAgreeOnOpen p := by
  intro I _ H H0 V V' Θ Θ' hHo _ hVV hD hD'
  funext i j
  have hz : ∀ u d, hasSenDerivAt p H0 V u d → ∑ w, (Θ i w - Θ' i w) * u w = 0 := by
    intro u d hu
    have h1 := congrFun (hD.1 u d (tendsto_cofinite_zero_of_finite p _) hu) i
    have h2 := congrFun (hD'.1 u d (tendsto_cofinite_zero_of_finite p _) (hasSenDerivAt_of_eq_on_open p H H0 V V' hHo hVV u d hu)) i
    simp only [infiniteMatrixMulVec, tsum_fintype] at h1 h2
    simp only [sub_mul, Finset.sum_sub_distrib, ← h1, ← h2, sub_self]
  exact sub_eq_zero.1 (covector_eq_zero_of_vanish_on_differentiable p H0 V Θ hD (fun w => Θ i w - Θ' i w) hz j)

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
