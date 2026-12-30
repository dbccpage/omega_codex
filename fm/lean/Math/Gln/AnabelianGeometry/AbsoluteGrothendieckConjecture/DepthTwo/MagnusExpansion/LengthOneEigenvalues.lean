import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Idempotent

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem inertia_smul_sum_mul_fintype {ι : Type} [Fintype ι] (σ : padicInertiaSubgroup p) (f u : ι → ℂ_[p]) :
    σ • ∑ j, f j * u j = ∑ j, σ • f j * σ • u j := by
  have e := map_sum (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (fun x => f x * u x)
    Finset.univ
  simp only [map_mul, MulSemiringAction.toRingHom_apply] at e
  exact e

theorem norm_le_vectorSupNorm₂ {ι : Type} [Finite ι] (y : ι → ℂ_[p]) (i : ι) :
    ‖y i‖ ≤ vectorSupNorm p y := by
  unfold vectorSupNorm
  exact le_ciSup (Set.finite_range fun i => ‖y i‖).bddAbove i

theorem norm_sum_mul_le_vectorSupNorm {ι : Type} [Fintype ι] (c y : ι → ℂ_[p]) :
    ‖∑ w, c w * y w‖ ≤ (∑ w, ‖c w‖) * vectorSupNorm p y := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_vectorSupNorm₂ p y w) (norm_nonneg _)

def cyclotomicPowRankOneRep (k : ℤ) : padicInertiaSubgroup p → Matrix Unit Unit ℤ_[p] :=
  fun σ _ _ => ((inertiaCyclotomicChar p σ ^ k : ℤ_[p]ˣ) : ℤ_[p])

theorem isContinuousPadicRep_cyclotomicPowRankOneRep (Hr : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (hk : k = 0 ∨ k = 1) :
    isContinuousPadicRep p Hr (cyclotomicPowRankOneRep p k) := by
  refine ⟨fun σ _ τ _ => ?_, fun n => ?_⟩
  · ext i j
    simp [cyclotomicPowRankOneRep, Matrix.mul_apply, mul_zpow]
  · have hc : Continuous fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ ^ k : ℤ_[p]ˣ) : ℤ_[p]) := by
      rcases hk with rfl | rfl
      · simp only [zpow_zero, Units.val_one]
        exact continuous_const
      · simp only [zpow_one]
        exact inertiaCyclotomicChar_cont (p := p)
    have hb : Metric.closedBall (1 : ℤ_[p]) ((p : ℝ) ^ (-(n : ℤ))) ∈ 𝓝 (1 : ℤ_[p]) :=
      Metric.closedBall_mem_nhds _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    have ht := hc.tendsto 1
    simp only [map_one, one_zpow, Units.val_one] at ht
    filter_upwards [ht hb] with σ hσ _ i j
    have hn : ‖((inertiaCyclotomicChar p σ ^ k : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hσ
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at hn
    simpa [cyclotomicPowRankOneRep] using hn

theorem semilinearMatrixAction_cyclotomicPowRankOneRep (k : ℤ) (σ : padicInertiaSubgroup p) (x : ℂ_[p]) :
    semilinearMatrixAction p (repMatrixComplexPadic p (cyclotomicPowRankOneRep p k)) σ (fun _ => x) =
      fun _ => cyclotomicCharPow p σ k * σ • x := by
  funext i
  simp [semilinearMatrixAction, repMatrixComplexPadic, cyclotomicPowRankOneRep, tsum_fintype]

theorem senDeriv_cyclotomicPowRankOneRep_eq_mul (hp2 : p ≠ 2) (Hr : Subgroup (padicInertiaSubgroup p)) (hHr : IsOpen (Hr : Set (padicInertiaSubgroup p)))
    (k : ℤ) (hk : k = 0 ∨ k = 1) (s t : ℂ_[p])
    (hD : hasSenDerivAt p Hr (repMatrixComplexPadic p (cyclotomicPowRankOneRep p k)) (fun _ => s) (fun _ => t)) :
    t = (k : ℂ_[p]) * s := by
  obtain ⟨Θk, hΘ⟩ := continuousRep_has_derivative p Unit Hr (cyclotomicPowRankOneRep p k) hp2 hHr (isContinuousPadicRep_cyclotomicPowRankOneRep p Hr k hk)
  have hvn0 : vectorSupNorm p (fun _ : Unit => (0 : ℂ_[p])) = 0 := by
    simp [vectorSupNorm]
  have h1 : hasSenDerivAt p Hr (repMatrixComplexPadic p (cyclotomicPowRankOneRep p k)) (fun _ => (1 : ℂ_[p]))
      (fun _ => (k : ℂ_[p])) := by
    refine ⟨tendsto_cofinite_zero_of_finite p _, Hr, hHr, le_rfl, fun σ _ hχ => ?_, ?_⟩
    · rw [semilinearMatrixAction_cyclotomicPowRankOneRep, inertia_smul_one_complexPadic]
      simp [cyclotomicCharPow, hχ]
    · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
      dsimp only
      rw [semilinearMatrixAction_cyclotomicPowRankOneRep, inertia_smul_one_complexPadic]
      dsimp only
      have hz : (cyclotomicCharCp p σ - 1)⁻¹ * (cyclotomicCharPow p σ k * 1 - 1) - (k : ℂ_[p]) = 0 := by
        rcases hk with rfl | rfl
        · simp [cyclotomicCharPow]
        · have hc := sub_ne_zero.2 (chiC_ne p σ hσ.2)
          rw [mul_one, show cyclotomicCharPow p σ 1 = cyclotomicCharCp p σ by
            unfold cyclotomicCharPow; rw [zpow_one]; rfl, Int.cast_one, inv_mul_cancel₀ hc, sub_self]
      simp only [hz]
      exact hvn0.symm
  have a1 := congrFun (hΘ.1 _ _ (tendsto_cofinite_zero_of_finite p _) h1) ()
  have a2 := congrFun (hΘ.1 _ _ (tendsto_cofinite_zero_of_finite p _) hD) ()
  simp only [infiniteMatrixMulVec, tsum_fintype, Fintype.sum_unique, mul_one] at a1 a2
  rw [a2, ← a1]


theorem wordSeriesMul_singleton {h : ℕ} (x y : List (Fin h) → ℤ_[p]) (i : Fin h) :
    wordSeriesMul x y [i] = x [] * y [i] + x [i] * y [] := by
  simp [wordSeriesMul, Finset.sum_range_succ]

theorem wordOfLetter_eq_iff {h : ℕ} (i j : Fin h) : wordOfLetter i = wordOfLetter j ↔ i = j := by
  simp [wordOfLetter, Subtype.ext_iff]

theorem gen1_w {h : ℕ} (j : Fin h) (w : nonemptyWordLe h 2) :
    (wordSeriesOnePlusX j w.1 : ℤ_[p]) = if w = wordOfLetter j then 1 else 0 := by
  by_cases hw : w = wordOfLetter j
  · subst hw
    simp [wordSeriesOnePlusX, wordOfLetter]
  · rw [if_neg hw, wordSeriesOnePlusX, if_neg]
    rintro (h0 | h1)
    · have := w.2.1
      rw [h0] at this
      simp at this
    · exact hw (Subtype.ext h1)

theorem eq_wordOfLetter_or_length_two {h : ℕ} (w : nonemptyWordLe h 2) : (∃ j, w = wordOfLetter j) ∨ w.1.length = 2 := by
  obtain ⟨l, h1, h2⟩ := w
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h1
  · exact Or.inl ⟨a, rfl⟩
  · right
    simp only [List.length_cons] at h2 ⊢
    omega

def lengthOneCovector {h : ℕ} (r : Fin h → ℂ_[p]) : nonemptyWordLe h 2 → ℂ_[p] :=
  fun w => ∑ i, r i * if w = wordOfLetter i then 1 else 0

theorem lengthOneCovector_w1 {h : ℕ} (r : Fin h → ℂ_[p]) (j : Fin h) :
    lengthOneCovector p r (wordOfLetter j) = r j := by
  simp [lengthOneCovector, wordOfLetter_eq_iff]

theorem lengthOneCovector_two {h : ℕ} (r : Fin h → ℂ_[p]) (w : nonemptyWordLe h 2) (hw : w.1.length = 2) :
    lengthOneCovector p r w = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg, mul_zero]
  rintro rfl
  simp [wordOfLetter] at hw

theorem lengthOneCovector_dot {h : ℕ} (r : Fin h → ℂ_[p]) (X : nonemptyWordLe h 2 → ℂ_[p]) :
    ∑ w, lengthOneCovector p r w * X w = ∑ i, r i * X (wordOfLetter i) := by
  simp only [lengthOneCovector, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_ite, ite_mul, Finset.sum_ite_eq']

theorem sum_mul_difference_quotient_sub {I : Type} [Fintype I] (c R v d : I → ℂ_[p]) (a : ℂ_[p]) :
    ∑ w, c w * (a * (R w - v w) - d w) =
      a * (∑ w, c w * R w - ∑ w, c w * v w) - ∑ w, c w * d w := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem sum_mul_semilinearMatrixAction_of_eigen {I : Type} [Fintype I] (U : padicInertiaSubgroup p → I → I → ℂ_[p]) (σ : padicInertiaSubgroup p)
    (c : I → ℂ_[p]) (χk : ℂ_[p]) (hc : ∀ w', ∑ w, c w * U σ w w' = χk * σ • c w')
    (v : I → ℂ_[p]) :
    ∑ w, c w * semilinearMatrixAction p U σ v w = χk * σ • ∑ w, c w * v w := by
  simp only [semilinearMatrixAction, tsum_fintype]
  calc ∑ w, c w * ∑ w', U σ w w' * σ • v w' = ∑ w', (∑ w, c w * U σ w w') * σ • v w' := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ w', χk * (σ • c w' * σ • v w') :=
        Finset.sum_congr rfl fun w' _ => by rw [hc]; ring
    _ = χk * σ • ∑ w, c w * v w := by rw [← Finset.mul_sum, inertia_smul_sum_mul_fintype]

theorem vectorSupNorm_nonneg {I : Type} (y : I → ℂ_[p]) : 0 ≤ vectorSupNorm p y := by
  unfold vectorSupNorm
  exact Real.iSup_nonneg fun _ => norm_nonneg _

theorem vnorm_unit (x : ℂ_[p]) : vectorSupNorm p (fun _ : Unit => x) = ‖x‖ := by
  unfold vectorSupNorm
  exact ciSup_const

theorem additive_eq_sum_basis_mul_magnus {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {g : ℕ} (gen : Fin g × Fin 2 → V)
    (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2) (surfaceBasisTop gen))
    (μ : V → List (Fin (g * 2)) → ℤ_[p]) (hMag : isMagnusSeries p gen μ)
    (ψ : (⊤ : Subgroup V) → ℂ_[p]) (hψ : isContinuousHomToCp p ⊤ ψ) (u : (⊤ : Subgroup V)) :
    ψ u = ∑ i, ψ (surfaceBasisTop gen i) * padicIntToComplexPadic p (μ (u : V) [i]) := by
  have hA1 := (free_basis_exists_homs p V ⊤ (g * 2) (surfaceBasisTop gen) (by simp) hPicZeroTorsionFree).2.2 1
    (isPPowerOrderChar_one p) (fun i => ψ (surfaceBasisTop gen i))
  have hZψ : ψ ∈ crossedHomSubmodule p ⊤ (1 : (⊤ : Subgroup V) →* ℂ_[p]ˣ) :=
    ⟨hψ.1, fun u v => by rw [hψ.2]; simp⟩
  have hZf : (fun u : (⊤ : Subgroup V) =>
      ∑ i, ψ (surfaceBasisTop gen i) * padicIntToComplexPadic p (μ (u : V) [i])) ∈
      crossedHomSubmodule p ⊤ (1 : (⊤ : Subgroup V) →* ℂ_[p]ˣ) := by
    refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul
      ((rankOneBaseCp p).ι_cont.comp ((hMag.1 [i]).comp continuous_subtype_val)), fun u v => ?_⟩
    simp only [Subgroup.coe_mul, hMag.2.2.1, wordSeriesMul_singleton, hMag.2.1, one_mul, mul_one, map_add,
      mul_add, Finset.sum_add_distrib, MonoidHom.one_apply, Units.val_one]
    ring
  have hval : ∀ j, (fun u : (⊤ : Subgroup V) =>
      ∑ i, ψ (surfaceBasisTop gen i) * padicIntToComplexPadic p (μ (u : V) [i])) (surfaceBasisTop gen j) =
      ψ (surfaceBasisTop gen j) := by
    intro j
    simp only [hMag.2.2.2 j, wordSeriesOnePlusX]
    simp [apply_ite, Finset.sum_ite_eq']
  exact congrFun (hA1.unique ⟨hZψ, fun i => rfl⟩ ⟨hZf, hval⟩) u

theorem additive_basis_row_eigen_cyclotomicCharPow {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {g : ℕ}
    (gen : Fin g × Fin 2 → V) (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2) (surfaceBasisTop gen))
    (ρ : H0 →* MulAut V) (μ : V → List (Fin (g * 2)) → ℤ_[p]) (hMag : isMagnusSeries p gen μ)
    (A : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) 2) (nonemptyWordLe (g * 2) 2) ℤ_[p])
    (hA : ∀ σ : H0, ∀ v w, μ (ρ σ v) w.1 = ∑ w', A σ w w' * μ v w'.1)
    (HW : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (ψ : (⊤ : Subgroup V) → ℂ_[p])
    (hE : isCyclotomicEigenHom p ρ ⊤ HW k ψ) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ HW) (j : Fin (g * 2)) :
    ∑ i, ψ (surfaceBasisTop gen i) * repMatrixComplexPadic p A σ (wordOfLetter i) (wordOfLetter j) =
      cyclotomicCharPow p σ k * (σ : padicInertiaSubgroup p) • ψ (surfaceBasisTop gen j) := by
  have h1 := hE.2 σ hσ (surfaceBasisTop gen j) (Subgroup.mem_top _)
  rw [additive_eq_sum_basis_mul_magnus p gen hPicZeroTorsionFree μ hMag ψ hE.1] at h1
  refine Eq.trans ?_ h1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hx : μ ((ρ σ) (surfaceBasisTop gen j : V)) [i] =
      ∑ w', A σ (wordOfLetter i) w' * μ (surfaceBasisTop gen j : V) w'.1 := hA σ _ (wordOfLetter i)
  show padicIntToComplexPadic p (A σ (wordOfLetter i) (wordOfLetter j)) = padicIntToComplexPadic p (μ ((ρ σ) (surfaceBasisTop gen j : V)) [i])
  rw [hx]
  congr 1
  simp only [hMag.2.2.2 j, gen1_w p j, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem lengthOneCovector_eigen {h : ℕ} (A : padicInertiaSubgroup p → Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℤ_[p])
    (σ : padicInertiaSubgroup p) (k : ℤ) (r : Fin h → ℂ_[p])
    (hrow : ∀ j, ∑ i, r i * repMatrixComplexPadic p A σ (wordOfLetter i) (wordOfLetter j) = cyclotomicCharPow p σ k * σ • r j)
    (hlow : ∀ w w', w.1.length < w'.1.length → A σ w w' = 0) (w' : nonemptyWordLe h 2) :
    ∑ w, lengthOneCovector p r w * repMatrixComplexPadic p A σ w w' = cyclotomicCharPow p σ k * σ • lengthOneCovector p r w' := by
  rw [lengthOneCovector_dot]
  rcases eq_wordOfLetter_or_length_two w' with ⟨j, rfl⟩ | h2
  · rw [hrow j, lengthOneCovector_w1]
  · rw [lengthOneCovector_two p r w' h2, inertia_smul_zero_complexPadic, mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : A σ (wordOfLetter i) w' = 0 := hlow _ _ (by rw [h2]; simp [wordOfLetter])
    simp only [repMatrixComplexPadic, h0, map_zero, mul_zero]

theorem senDeriv_cyclotomic_eigen_sum_key (hp2 : p ≠ 2) {I : Type} [Fintype I] (H0 HW : Subgroup (padicInertiaSubgroup p))
    (hWo : IsOpen (HW : Set (padicInertiaSubgroup p))) (U : padicInertiaSubgroup p → I → I → ℂ_[p]) (c : I → ℂ_[p]) (k : ℤ)
    (hk : k = 0 ∨ k = 1)
    (hc : ∀ σ ∈ H0, σ ∈ HW → ∀ w', ∑ w, c w * U σ w w' = cyclotomicCharPow p σ k * σ • c w')
    (v d : I → ℂ_[p]) (hD : hasSenDerivAt p H0 U v d) :
    ∑ w, c w * d w = (k : ℂ_[p]) * ∑ w, c w * v w := by
  obtain ⟨-, Hv, hHvo, hHvH, hfix, hlim⟩ := hD
  refine senDeriv_cyclotomicPowRankOneRep_eq_mul p hp2 HW hWo k hk _ _ ⟨tendsto_cofinite_zero_of_finite p _, Hv ⊓ HW, ?_, inf_le_right, ?_, ?_⟩
  · rw [Subgroup.coe_inf]
    exact hHvo.inter hWo
  · intro σ hσ hχ
    rw [semilinearMatrixAction_cyclotomicPowRankOneRep, ← sum_mul_semilinearMatrixAction_of_eigen p U σ c _ (hc σ (hHvH hσ.1) hσ.2), hfix σ hσ.1 hχ]
  · have hmono : 𝓝[{σ | σ ∈ Hv ⊓ HW ∧ inertiaCyclotomicChar p σ ≠ 1}] (1 : padicInertiaSubgroup p) ≤
        𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicChar p σ ≠ 1}] 1 :=
      nhdsWithin_mono _ fun σ hσ => ⟨hσ.1.1, hσ.2⟩
    have ht := (hlim.mono_left hmono).const_mul (∑ w, ‖c w‖)
    rw [mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => vectorSupNorm_nonneg p _)
      (eventually_nhdsWithin_of_forall fun σ hσ => ?_) ht
    dsimp only
    rw [semilinearMatrixAction_cyclotomicPowRankOneRep, vnorm_unit,
      ← sum_mul_semilinearMatrixAction_of_eigen p U σ c _ (hc σ (hHvH hσ.1.1) hσ.1.2), ← sum_mul_difference_quotient_sub]
    exact norm_sum_mul_le_vectorSupNorm p c _

theorem covector_eigen_of_hasSenDerivAt {I : Type} [Fintype I] [DecidableEq I] (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → I → I → ℂ_[p]) (Θ : I → I → ℂ_[p]) (hDer : isSenDerivMatrix p H0 U Θ)
    (c : I → ℂ_[p]) (κ : ℂ_[p])
    (hkey : ∀ v d, hasSenDerivAt p H0 U v d → ∑ w, c w * d w = κ * ∑ w, c w * v w) (w0 : I) :
    ∑ w, c w * Θ w w0 = κ * c w0 := by
  set ℓ : I → ℂ_[p] := fun w' => ∑ w, c w * Θ w w' - κ * c w' with hℓ
  have hz : ∀ u d, hasSenDerivAt p H0 U u d → ∑ w', ℓ w' * u w' = 0 := by
    intro u d hD
    have e1 : ∑ w', ℓ w' * u w' =
        ∑ w, c w * (∑ w', Θ w w' * u w') - κ * ∑ w, c w * u w := by
      simp only [hℓ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have h1 := hkey u d hD
    rw [hDer.1 u d (tendsto_cofinite_zero_of_finite p _) hD] at h1
    simp only [infiniteMatrixMulVec, tsum_fintype] at h1
    rw [e1, h1, sub_self]
  set C : ℝ := ∑ w, ‖ℓ w‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hle : ∀ ε : ℝ, 0 < ε → ‖ℓ w0‖ ≤ C * ε := by
    intro ε hε
    obtain ⟨n, a, u, hu, hlt⟩ := hDer.2 (Pi.single w0 (1 : ℂ_[p]) : I → ℂ_[p]) (tendsto_cofinite_zero_of_finite p _) ε hε
    have hs : ∀ w, ((Pi.single w0 (1 : ℂ_[p]) : I → ℂ_[p]) - ∑ l, a l • u l) w =
        (Pi.single w0 (1 : ℂ_[p]) : I → ℂ_[p]) w - ∑ l, a l * u l w := by
      intro w
      simp [Finset.sum_apply]
    have hzl : ∀ l, ∑ w, ℓ w * (a l * u l w) = 0 := by
      intro l
      obtain ⟨d, hd⟩ := (hu l).2
      rw [show ∑ w, ℓ w * (a l * u l w) = a l * ∑ w, ℓ w * u l w by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hz _ _ hd, mul_zero]
    have e2 : ∑ w, ℓ w * ((Pi.single w0 (1 : ℂ_[p]) : I → ℂ_[p]) - ∑ l, a l • u l) w = ℓ w0 := by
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
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

theorem linearBlock_diagonalisable_zero_one : linearBlockDiagonalisableZeroOne p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e μ A Θ hG
  obtain ⟨hp2, hHyp, hMag, hAct, hDer⟩ := hG
  obtain ⟨-, -, -, hPicZeroTorsionFree, -, -, -, -, hW, -⟩ := hHyp
  obtain ⟨HW, hWo, -, hWsp⟩ := hW
  have hSsp : Submodule.span ℂ_[p] (eigenHomRows p H0 V g gen ρ HW) = ⊤ := by
    rw [eq_top_iff]
    have hA1 := (free_basis_exists_homs p V ⊤ (g * 2) (surfaceBasisTop gen) (by simp) hPicZeroTorsionFree).2.2 1
      (isPPowerOrderChar_one p)
    intro v _
    obtain ⟨φ, ⟨hφc, hφm⟩, hφg⟩ := (hA1 v).exists
    have hφ : isContinuousHomToCp p ⊤ φ := ⟨hφc, fun u w => by rw [hφm]; simp⟩
    obtain ⟨n, c, ψ, kk, hk, hφe⟩ := hWsp φ hφ
    have hv : v = ∑ i, c i • (fun j => ψ i (surfaceBasisTop gen j)) := by
      funext j
      rw [← hφg j, hφe]
      simp [Finset.sum_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨kk i, ψ i, (hk i).1, (hk i).2, rfl⟩)
  obtain ⟨r, hrS, hrli⟩ : ∃ r : Fin (g * 2) → Fin (g * 2) → ℂ_[p],
      (∀ m, r m ∈ eigenHomRows p H0 V g gen ρ HW) ∧ LinearIndependent ℂ_[p] r := by
    obtain ⟨b, hbS, hbsp, hbli⟩ := exists_linearIndependent ℂ_[p] (eigenHomRows p H0 V g gen ρ HW)
    have hbtop : ⊤ ≤ Submodule.span ℂ_[p] (Set.range ((↑) : b → Fin (g * 2) → ℂ_[p])) := by
      rw [Subtype.range_coe, hbsp, hSsp]
    let eqv := (Module.Basis.mk hbli hbtop).indexEquiv (Pi.basisFun ℂ_[p] (Fin (g * 2)))
    exact ⟨fun m => (eqv.symm m : Fin (g * 2) → ℂ_[p]), fun m => hbS (eqv.symm m).2,
      hbli.comp _ eqv.symm.injective⟩
  have hrS' : ∀ m, ∃ (w : ℤ) (ψ : (⊤ : Subgroup V) → ℂ_[p]), (w = 0 ∨ w = 1) ∧
      isCyclotomicEigenHom p ρ ⊤ HW w ψ ∧ r m = fun j => ψ (surfaceBasisTop gen j) := fun m => hrS m
  choose w ψr hw01 hEig hr using hrS'
  have hrowΘ : ∀ m j, ∑ i, r m i * lengthOneBlock p Θ i j = (w m : ℂ_[p]) * r m j := by
    intro m j
    have hc : ∀ σ ∈ H0, σ ∈ HW → ∀ w', ∑ x, lengthOneCovector p (r m) x * repMatrixComplexPadic p A σ x w' =
        cyclotomicCharPow p σ (w m) * σ • lengthOneCovector p (r m) w' := by
      intro σ hσ0 hσW w'
      refine lengthOneCovector_eigen p A σ (w m) (r m) (fun j => ?_) (hAct.2.1 σ) w'
      rw [hr m]
      exact additive_basis_row_eigen_cyclotomicCharPow p gen hPicZeroTorsionFree ρ μ hMag A hAct.1 HW (w m) (ψr m) (hEig m) ⟨σ, hσ0⟩ hσW j
    have h := covector_eigen_of_hasSenDerivAt p H0 (repMatrixComplexPadic p A) Θ hDer (lengthOneCovector p (r m)) (w m)
      (fun v d hD => senDeriv_cyclotomic_eigen_sum_key p hp2 H0 HW hWo _ _ (w m) (hw01 m) hc v d hD) (wordOfLetter j)
    rw [lengthOneCovector_dot, lengthOneCovector_w1] at h
    exact h
  have hRu : IsUnit (Matrix.of r) := Matrix.linearIndependent_rows_iff_isUnit.1 hrli
  have hdet : IsUnit (Matrix.of r).det := (Matrix.isUnit_iff_isUnit_det (A := Matrix.of r)).1 hRu
  have hRQ : Matrix.of r * (Matrix.of r)⁻¹ = 1 := Matrix.mul_nonsing_inv (A := Matrix.of r) hdet
  have hQR : (Matrix.of r)⁻¹ * Matrix.of r = 1 := Matrix.nonsing_inv_mul (A := Matrix.of r) hdet
  generalize (Matrix.of r)⁻¹ = Q at hRQ hQR
  have hRT : Matrix.of r * lengthOneBlock p Θ =
      Matrix.diagonal (fun m => (w m : ℂ_[p])) * Matrix.of r := by
    ext m j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    exact hrowΘ m j
  have hTQ : lengthOneBlock p Θ * Q = Q * Matrix.diagonal (fun m => (w m : ℂ_[p])) := by
    calc lengthOneBlock p Θ * Q = Q * (Matrix.of r * lengthOneBlock p Θ) * Q := by
          rw [← Matrix.mul_assoc, hQR, Matrix.one_mul]
      _ = Q * Matrix.diagonal (fun m => (w m : ℂ_[p])) * (Matrix.of r * Q) := by
          rw [hRT]
          simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun m => (w m : ℂ_[p])) := by rw [hRQ, Matrix.mul_one]
  refine ⟨g * 2, fun l i => Q i l, w, hw01, fun l => ?_, fun v => ⟨Matrix.mulVec (Matrix.of r) v, ?_⟩⟩
  · funext i
    have h := congrFun (congrFun hTQ i) l
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [h, mul_comm]
  · have h := congrArg (fun M => Matrix.mulVec M v) hQR
    simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
    funext i
    rw [Finset.sum_apply]
    conv_lhs => rw [← h]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
