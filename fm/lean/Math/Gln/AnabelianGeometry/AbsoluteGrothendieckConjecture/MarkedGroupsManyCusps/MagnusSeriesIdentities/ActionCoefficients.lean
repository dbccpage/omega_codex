import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.ActionOnCoordinates

namespace AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def magnusBasisImageSubOne {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] {R : ℕ} (b : Fin R → (⊤ : Subgroup V))
    (ρ : H0 →* MulAut V) (μ : V → List (Fin R) → ℤ_[p]) (σ : H0) :
    Fin R → List (Fin R) → ℤ_[p] :=
  fun i u => μ (ρ σ (b i : V)) u - wordSeriesOne u

open Classical in
def magnusActionMatrix₂ (H0 : Subgroup (padicInertiaSubgroup p)) {V : Type} [Group V] {R : ℕ} (b : Fin R → (⊤ : Subgroup V))
    (ρ : H0 →* MulAut V) (μ : V → List (Fin R) → ℤ_[p]) (n : ℕ) :
    padicInertiaSubgroup p → Matrix (nonemptyWordLe R n) (nonemptyWordLe R n) ℤ_[p] :=
  fun σ => if hσ : σ ∈ H0 then
    Matrix.of fun w w' => wordSeriesProd (magnusBasisImageSubOne p b ρ μ ⟨σ, hσ⟩) w'.1 w.1 else 1

section Act

variable {p} {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
  [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {R : ℕ}
  {b : Fin R → (⊤ : Subgroup V)} {ρ : H0 →* MulAut V} {μ : V → List (Fin R) → ℤ_[p]}

theorem magnusBasisImageSubOne_nil (hM : IsMagnusSeries₂ p b μ) (σ : H0) (i : Fin R) :
    magnusBasisImageSubOne p b ρ μ σ i [] = 0 := by
  simp [magnusBasisImageSubOne, hM.2.1, wordSeriesOne]

theorem magnus_one_eq_wordSeriesOne₂ (hM : IsMagnusSeries₂ p b μ) : μ 1 = wordSeriesOne := by
  refine wordSeriesMul_left_cancel (hM.2.1 1) ?_
  rw [← hM.2.2.1, mul_one, wordSeriesMul_one]

theorem magnus_act_eq_wordSeriesSubst
    (hidx : ∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) R b) (hAct : isJointlyContinuousAction p H0 V ρ)
    (hM : IsMagnusSeries₂ p b μ) (σ : H0) (v : V) :
    μ (ρ σ v) = wordSeriesSubst (magnusBasisImageSubOne p b ρ μ σ) (μ v) := by
  have ha := magnusBasisImageSubOne_nil (ρ := ρ) hM σ
  have hone := magnus_one_eq_wordSeriesOne₂ hM
  have h1 : wordSeriesSubst (magnusBasisImageSubOne p b ρ μ σ) (μ 1) = μ 1 := by
    rw [hone, wordSeriesSubst_one]
  let K : Subgroup (⊤ : Subgroup V) :=
    { carrier := {v | μ (ρ σ (v : V)) = wordSeriesSubst (magnusBasisImageSubOne p b ρ μ σ) (μ (v : V))}
      mul_mem' := by
        intro u v hu hv
        simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, map_mul] at hu hv ⊢
        rw [hM.2.2.1, hM.2.2.1, hu, hv, wordSeriesSubst_mul ha]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, map_one, h1]
      inv_mem' := by
        intro v hv
        simp only [Set.mem_ofPred_eq, InvMemClass.coe_inv, map_inv] at hv ⊢
        refine wordSeriesMul_left_cancel (x := μ (ρ σ (v : V))) (hM.2.1 _) ?_
        rw [← hM.2.2.1, mul_inv_cancel, hv, ← wordSeriesSubst_mul ha, ← hM.2.2.1, mul_inv_cancel,
          h1] }
  have hρc : Continuous fun v : V => ρ σ v :=
    hAct.comp (Continuous.prodMk continuous_const continuous_id)
  have hKc : IsClosed (K : Set (⊤ : Subgroup V)) := by
    refine isClosed_eq ?_ ?_
    · exact continuous_pi fun w => (hM.1 w).comp (hρc.comp continuous_subtype_val)
    · refine continuous_pi fun w => ?_
      show Continuous fun v : (⊤ : Subgroup V) => ∑ u ∈ wordsLengthLe R w.length,
        μ (v : V) u * wordSeriesProd (magnusBasisImageSubOne p b ρ μ σ) u w
      exact continuous_finsetSum _ fun u _ =>
        ((hM.1 u).comp continuous_subtype_val).mul continuous_const
  have hgK : ∀ i, b i ∈ K := by
    intro i
    show μ (ρ σ (b i : V)) = wordSeriesSubst (magnusBasisImageSubOne p b ρ μ σ) (μ (b i : V))
    rw [hM.2.2.2 i, wordSeriesSubst_gen ha]
    funext w
    simp only [magnusBasisImageSubOne]
    ring
  exact mem_closed_subgroup_of_contains_free_basis p hidx isOpen_univ hPicZeroTorsionFree K hKc hgK ⟨v, Subgroup.mem_top v⟩

theorem wordSeriesSubst_magnusBasisImageSubOne_prod
    (hidx : ∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) R b) (hAct : isJointlyContinuousAction p H0 V ρ)
    (hM : IsMagnusSeries₂ p b μ) (σ τ : H0) :
    ∀ u, wordSeriesSubst (magnusBasisImageSubOne p b ρ μ σ) (wordSeriesProd (magnusBasisImageSubOne p b ρ μ τ) u) =
      wordSeriesProd (magnusBasisImageSubOne p b ρ μ (σ * τ)) u
  | [] => wordSeriesSubst_one _
  | i :: u => by
    simp only [wordSeriesProd]
    rw [wordSeriesSubst_mul (magnusBasisImageSubOne_nil hM σ), wordSeriesSubst_magnusBasisImageSubOne_prod hidx hPicZeroTorsionFree hAct hM σ τ u]
    congr 1
    have : magnusBasisImageSubOne p b ρ μ τ i = μ (ρ τ (b i : V)) - wordSeriesOne := rfl
    rw [this, wordSeriesSubst_sub, wordSeriesSubst_one, ← magnus_act_eq_wordSeriesSubst hidx hPicZeroTorsionFree hAct hM]
    funext w
    simp only [magnusBasisImageSubOne, Pi.sub_apply, map_mul, MulAut.mul_apply]

end Act

theorem magnusCoordRepAnyBasis_holds : MagnusCoordRepAnyBasis p := by
  intro H0 V _ _ _ _ _ _ ρ R b hH μ hM n
  obtain ⟨-, hH0, hidx, hPicZeroTorsionFree, hAct⟩ := hH
  classical
  refine ⟨magnusActionMatrix₂ p H0 b ρ μ n, ?_, ?_, ?_, ?_⟩
  · intro σ v w
    simp only [magnusActionMatrix₂, dif_pos σ.2, Matrix.of_apply, Subtype.coe_eta]
    rw [magnus_act_eq_wordSeriesSubst hidx hPicZeroTorsionFree hAct hM σ v]
    show ∑ u ∈ wordsLengthLe R w.1.length, μ v u * wordSeriesProd (magnusBasisImageSubOne p b ρ μ σ) u w.1 = _
    rw [sum_Wd w (μ v) (wordSeriesProd (magnusBasisImageSubOne p b ρ μ σ))
      (fun u hu => wordSeriesProd_low (magnusBasisImageSubOne_nil hM σ) u w.1 hu) ?_]
    · exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    · have : w.1 ≠ [] := by
        intro h0; have := w.2.1; rw [h0] at this; simp at this
      simp [wordSeriesProd, wordSeriesOne, this]
  · intro σ w w' hl
    by_cases hσ : σ ∈ H0
    · simp only [magnusActionMatrix₂, dif_pos hσ, Matrix.of_apply]
      exact wordSeriesProd_low (magnusBasisImageSubOne_nil hM _) _ _ hl
    · simp only [magnusActionMatrix₂, dif_neg hσ]
      exact Matrix.one_apply_ne (fun h0 => by rw [h0] at hl; exact lt_irrefl _ hl)
  · intro σ hσ τ hτ
    · ext w w'
      simp only [magnusActionMatrix₂, dif_pos hσ, dif_pos hτ, dif_pos (H0.mul_mem hσ hτ), Matrix.of_apply,
        Matrix.mul_apply]
      have e : (⟨σ * τ, H0.mul_mem hσ hτ⟩ : H0) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ := rfl
      rw [e, ← wordSeriesSubst_magnusBasisImageSubOne_prod hidx hPicZeroTorsionFree hAct hM]
      show ∑ u ∈ wordsLengthLe R w.1.length, _ * _ = _
      rw [sum_Wd w (wordSeriesProd (magnusBasisImageSubOne p b ρ μ ⟨τ, hτ⟩) w'.1)
        (wordSeriesProd (magnusBasisImageSubOne p b ρ μ ⟨σ, hσ⟩))
        (fun u hu => wordSeriesProd_low (magnusBasisImageSubOne_nil hM _) u w.1 hu)
        (by rw [wordSeriesProd_low (magnusBasisImageSubOne_nil hM _) w'.1 [] (by exact w'.2.1), zero_mul])]
      exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  · intro k
    · have hev : ∀ iu : Fin R × {u : List (Fin R) // u.length ≤ n},
          ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ∀ hσ : σ ∈ H0, (p : ℤ_[p]) ^ k ∣
            (fun τ : H0 => μ (ρ τ (b iu.1 : V)) iu.2.1) ⟨σ, hσ⟩ -
            (fun τ : H0 => μ (ρ τ (b iu.1 : V)) iu.2.1) 1 := by
        intro iu
        have hc : Continuous fun τ : H0 => μ (ρ τ (b iu.1 : V)) iu.2.1 :=
          (hM.1 iu.2.1).comp (hAct.comp (Continuous.prodMk continuous_id continuous_const))
        exact eventually_pow_dvd_sub_apply_one p hH0 _ hc k
      have : Finite {u : List (Fin R) // u.length ≤ n} :=
        Set.Finite.to_subtype (List.finite_length_le _ n)
      filter_upwards [Filter.eventually_all.2 hev] with σ hall hσ i j
      simp only [magnusActionMatrix₂, dif_pos hσ, Matrix.of_apply, Matrix.one_apply]
      have hc : ∀ l, wordSeriesCongMod ((p : ℤ_[p]) ^ k) n (magnusBasisImageSubOne p b ρ μ ⟨σ, hσ⟩ l)
          (wordSeriesX l) := by
        intro l u hu
        have h2 := hall ⟨l, ⟨u, hu⟩⟩ hσ
        simp only [map_one, MulAut.one_apply, hM.2.2.2 l] at h2
        rw [gen1_eq] at h2
        have e2 : magnusBasisImageSubOne p b ρ μ ⟨σ, hσ⟩ l u - wordSeriesX l u =
            μ (ρ ⟨σ, hσ⟩ (b l : V)) u - (wordSeriesOne u + wordSeriesX l u) := by
          simp only [magnusBasisImageSubOne]; ring
        rw [e2]; exact h2
      have h3 := wordSeriesProd_cong hc j.1 i.1 i.2.2
      rw [wordSeriesProd_X] at h3
      by_cases hij : i = j
      · rw [if_pos hij]; rw [if_pos (congrArg Subtype.val hij)] at h3; exact h3
      · rw [if_neg hij]; rw [if_neg (fun h0 => hij (Subtype.ext h0))] at h3; exact h3

end

end AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities
