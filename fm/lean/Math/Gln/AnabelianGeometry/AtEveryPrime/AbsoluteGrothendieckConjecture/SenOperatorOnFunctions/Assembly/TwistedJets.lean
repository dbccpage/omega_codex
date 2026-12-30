import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.TwistedJets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.TwistedDifferences


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isTwistedJetFunctional_senOperator_atEveryPrime {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
    (hp2 : 2 ≤ p) (hA : SenOperatorDerivationOfFiniteFunctionsAtEveryPrime p) (hN : SenOperatorEquivarianceAtEveryPrime p) (T : Module.End ℂ_[p] (F → ℂ_[p]))
    (hT : IsSen p (ac p ρ) T) (T' : Module.End ℂ_[p] ((ℕ → F) × F × F → ℂ_[p])) (hT' : IsSen p (diagonalInertiaAction p ρ) T')
    (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) (hχ : xt p V 1 1 ∈ Fn p (ac p ρ)) (hχ0 : T (xt p V 1 1) = 0)
    (hψ : xt p V 1 (fun v => (ψ v : ℂ_[p])) ∈ Fn p (ac p ρ)) (hψ0 : T (xt p V 1 fun v => (ψ v : ℂ_[p])) = 0)
    (j : ℕ) (f : F → ℂ_[p]) (hf : IsTwistedJetFunctional p V ψ j f) (hfn : f ∈ Fn p (ac p ρ)) (hc : Continuous (T f))
    (h1 : T f 1 = 0) : IsTwistedJetFunctional p V ψ j (T f) := by
  classical
  have hac1 : ∀ σ, ac p ρ σ (1 : F) = 1 := fun σ => by unfold ac; split_ifs <;> simp
  refine ⟨hc, h1, fun u hu v hv w hw y => ?_, fun l hl y => ?_⟩
  · obtain ⟨⟨A, hAe⟩, -, hL⟩ := hA hp2 _ _ T' hT'
    have hm : ∀ g, g ∈ A ↔ g ∈ Fn p (diagonalInertiaAction p ρ) := fun g => by rw [← hAe]; rfl
    have pb := fun (ι : (ℕ → F) × F × F → F) h => hN hp2 F _ _ _ T T' ι ⊤ isOpen_univ h hT hT'
    have a := fun i : ℕ => pb (fun t => t.1 i) (fun σ _ t => rfl) _ hχ
    obtain ⟨b1, b2⟩ := pb (fun t => t.1 2 * (t.1 0 * t.1 1) * t.2.2)
      (fun σ _ t => by simp only [diagonalInertiaAction, top_ac_mul]) f hfn
    obtain ⟨c1, c2⟩ := pb (fun t => t.1 2 * (t.1 0 * t.1 1)) (fun σ _ t => by simp only [diagonalInertiaAction, top_ac_mul]) f hfn
    obtain ⟨d1, d2⟩ := pb (fun t => t.1 2 * (t.1 1 * t.1 0) * t.2.2)
      (fun σ _ t => by simp only [diagonalInertiaAction, top_ac_mul]) f hfn
    obtain ⟨e1, e2⟩ := pb (fun t => t.1 2 * (t.1 1 * t.1 0)) (fun σ _ t => by simp only [diagonalInertiaAction, top_ac_mul]) f hfn
    have key : ∀ (i : ℕ) (G : (ℕ → F) × F × F → ℂ_[p]), G ∈ A →
        (xt p V 1 1 ∘ fun t => t.1 i) * G ∈ A ∧
        T' ((xt p V 1 1 ∘ fun t => t.1 i) * G) = (xt p V 1 1 ∘ fun t => t.1 i) * T' G := fun i G hG =>
      ⟨A.mul_mem ((hm _).2 (a i).1) hG, by
        rw [hL _ (a i).1 _ ((hm _).1 hG), (a i).2, hχ0]; funext t; simp⟩
    have g0 := A.sub_mem (A.sub_mem ((hm _).2 b1) ((hm _).2 c1)) (A.sub_mem ((hm _).2 d1) ((hm _).2 e1))
    have k0 := key 0 _ g0
    have k1 := key 1 _ k0.1
    have k2 := (key 2 _ k1.1).2
    rw [k1.2, k0.2, map_sub, map_sub, map_sub, b2, c2, d2, e2] at k2
    have z0 : T' ((xt p V 1 1 ∘ fun t => t.1 2) * ((xt p V 1 1 ∘ fun t => t.1 1) * ((xt p V 1 1 ∘ fun t => t.1 0) *
        ((f ∘ fun t => t.1 2 * (t.1 0 * t.1 1) * t.2.2) - (f ∘ fun t => t.1 2 * (t.1 0 * t.1 1)) -
          ((f ∘ fun t => t.1 2 * (t.1 1 * t.1 0) * t.2.2) - f ∘ fun t => t.1 2 * (t.1 1 * t.1 0)))))) = 0 := by
      rw [← map_zero T']; congr 1; funext t
      by_cases h0 : t.1 0 ∈ V
      · by_cases h1 : t.1 1 ∈ V
        · by_cases h2 : t.1 2 ∈ V
          · simp [hf.2.2.1 _ h0 _ h1 _ h2]
          · simp [xt, h2]
        · simp [xt, h1]
      · simp [xt, h0]
    have := congrFun (z0.symm.trans k2) (fun i => if i = 0 then u else if i = 1 then v else w, 1, y)
    simp [xt, hu, hv, hw] at this
    exact sub_eq_zero.1 this.symm
  · obtain ⟨k1, k2⟩ := senOperator_twistedDifference_comm_atEveryPrime p ρ hp2 hA hN T hT T' hT' _ _ hχ hψ hχ0 hψ0 f hfn j
    have k3 := (hN hp2 _ _ _ _ T' T' (fun t : (ℕ → F) × F × F => (t.1, (1 : F), t.2.2)) ⊤ isOpen_univ
      (fun σ _ t => by simp only [diagonalInertiaAction, hac1]) hT' hT' _ k1).2
    have z0 : (top_K p (xt p V 1 1) (xt p V 1 fun v => (ψ v : ℂ_[p])) f j ∘
        fun t : (ℕ → F) × F × F => (t.1, (1 : F), t.2.2)) = 0 := by
      funext t
      rcases top_K_cases p V (fun v => (ψ v : ℂ_[p])) f j t.1 with h | ⟨l', hl', h⟩
      · exact h 1 t.2.2
      · have := top_K_list p V (fun v => (ψ v : ℂ_[p])) f l' t.1 h 1 t.2.2
        rw [hl'] at this
        simp only [one_mul] at this
        exact this.trans (hf.2.2.2 l' hl' t.2.2)
    rw [z0, map_zero, k2] at k3
    have h4 := top_K_list p V (fun v => (ψ v : ℂ_[p])) (T f) l
      (fun i => if h : i < l.length then (l[i] : F) else 1) (fun i h => dif_pos h) 1 y
    simp only [one_mul] at h4
    subst hl
    rw [← h4]
    exact (congrFun k3 (_, 1, y)).symm

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.Top
