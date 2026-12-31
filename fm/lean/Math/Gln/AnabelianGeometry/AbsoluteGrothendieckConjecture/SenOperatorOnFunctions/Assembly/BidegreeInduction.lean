import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.PolynomialShift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Setting
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem SS_mono₂ {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
    (V : Subgroup F) {D D' : Set (ℕ × ℕ)} (h : D ⊆ D') : BidegreeFunctionals p ρ V D ⊆ BidegreeFunctionals p ρ V D' :=
  fun _ hf => ⟨hf.1, hf.2.1, fun y => Submodule.span_mono (by rintro _ ⟨d, hd, hm⟩; exact ⟨d, h hd, hm⟩) (hf.2.2 y)⟩

theorem finite_totalDegreeBelow (j : ℕ) : (TotalDegreeBelow j).Finite :=
  ((Set.finite_Iio j).prod (Set.finite_Iio j)).subset fun d hd => by
    have : d.1 + d.2 < j := hd
    exact ⟨show d.1 < j by omega, show d.2 < j by omega⟩

theorem top_p1_of (hB : BoundStatement p) (hS : LevelGainExceedsBound p) (hO : OrderTwoFirstStep p) (hT : DerivativeOnTarget p) : P1_Cut p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc T hTs
  have hC := senOnFunctions_setting_holds p H0 F ρ g n α β x hM hW c hc
  have key : ∀ j : ℕ, ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) →
      ∀ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j + 2) 1), PP T 2 f = 0 := by
    intro j
    induction j with
    | zero => exact hO H0 F ρ g n α β x hM hW c hc T hTs
    | succ j ih =>
      intro V hV hVo f hf
      refine hS hB H0 F ρ hC T hTs (TotalAndWeightOneDegreeBelow (j + 2) 1) (j + 2, 0) 2
        ((finite_totalDegreeBelow (j + 2)).subset fun d hd => hd.1) ?_ ?_ (by simp) ih ?_ V hV hVo f
        (SS_mono₂ p ρ V ?_ hf)
      · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
        simp only [TotalAndWeightOneDegreeBelow, Set.mem_ofPred_eq] at *
        omega
      · rintro ⟨a, b⟩ h
        rw [Prod.lt_iff] at h
        simp only [TotalAndWeightOneDegreeBelow, Set.mem_ofPred_eq] at *
        omega
      · intro W hW1 hW2 q m hm
        refine fallingFactorial_eq_zero_of_le T (by norm_num : 1 ≤ 2) _ ?_
        rw [fallingFactorial_succ]
        simpa [PP] using (hT H0 F ρ g n α β x hM hW c hc T hTs W hW1 hW2 q (j + 2)).1 m hm
      · rintro ⟨a, b⟩ ⟨h1, h2⟩
        simp only [TotalAndWeightOneDegreeBelow, Set.mem_insert_iff, Set.mem_ofPred_eq, Prod.mk.injEq] at *
        omega
  intro V hV hVo j f hf
  refine key j V hV hVo f (SS_mono₂ p ρ V ?_ hf)
  intro d hd
  exact ⟨lt_of_lt_of_le hd.1 (by omega), hd.2⟩

theorem top_p2_of (hB : BoundStatement p) (hD : DepthFourStatement p) (hS : LevelGainExceedsBound p) (h1 : P1_Cut p) (hO : OrderTwoSecondStep p)
    (hT : DerivativeOnTarget p) : P2_Cut p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc T hTs V hV hVo j
  have hC := senOnFunctions_setting_holds p H0 F ρ g n α β x hM hW c hc
  have key : ∀ i : ℕ, ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) →
      ∀ f ∈ BidegreeFunctionals p ρ V (D2 j (i + 2)), PP T 3 f = 0 := by
    intro i
    induction i with
    | zero => exact fun V hV hVo => hO hD h1 H0 F ρ g n α β x hM hW c hc T hTs V hV hVo j
    | succ i ih =>
      intro V hV hVo f hf
      by_cases hij : i + 2 + 1 < j
      · refine hS hB H0 F ρ hC T hTs (D2 j (i + 2)) (i + 2, 1) 3
          ((finite_totalDegreeBelow j).subset fun d hd => hd.1) ?_ ?_ (by simp) ih ?_ V hV hVo f
          (SS_mono₂ p ρ V ?_ hf)
        · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
          simp only [D2, Set.mem_ofPred_eq] at *
          omega
        · rintro ⟨a, b⟩ h
          rw [Prod.lt_iff] at h
          simp only [D2, Set.mem_ofPred_eq] at *
          omega
        · intro W hW1 hW2 q m hm
          exact fallingFactorial_eq_zero_of_le T (by norm_num : 2 ≤ 3) _
            ((hT H0 F ρ g n α β x hM hW c hc T hTs W hW1 hW2 q (i + 2)).2 m hm)
        · rintro ⟨a, b⟩ ⟨h1, h2⟩
          simp only [D2, Set.mem_insert_iff, Set.mem_ofPred_eq, Prod.mk.injEq] at *
          omega
      · refine ih V hV hVo f (SS_mono₂ p ρ V ?_ hf)
        rintro ⟨a, b⟩ ⟨h1, h2⟩
        simp only [D2, Set.mem_ofPred_eq] at *
        omega
  intro f hf
  refine key j V hV hVo f (SS_mono₂ p ρ V ?_ hf)
  rintro ⟨a, b⟩ ⟨h1, h2⟩
  simp only [D2, Set.mem_ofPred_eq] at *
  omega

theorem top_p3_of (h1 : P1_Cut p) (h2 : P2_Cut p) (hL : DirectionalLeibnizRule p) (hQ : BidegreeSpaceBasicProperties p) : P3_Cut p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc T hTs V hV hVo j
  have hC := senOnFunctions_setting_holds p H0 F ρ g n α β x hM hW c hc
  obtain ⟨R, w, L, hw, hLa, hLb, hLc⟩ := hL H0 F ρ hC T hTs V hV hVo j
  obtain ⟨-, -, hinf, -, -, -, -, -, -, hsub⟩ := hQ H0 F ρ hC V hV hVo
  choose S hS using hsub
  have hm : ∀ D f, f ∈ S D ↔ f ∈ BidegreeFunctionals p ρ V D := fun D f => by rw [← hS D]; rfl
  have hJ : ∀ b, TotalAndWeightOneDegreeBelow j b ⊆ TotalDegreeBelow j := fun b d hd => hd.1
  have hcap : ∀ D D' f, f ∈ BidegreeFunctionals p ρ V D → f ∈ BidegreeFunctionals p ρ V D' → f ∈ BidegreeFunctionals p ρ V (D ∩ D') := fun D D' f h h' =>
    ⟨h.1, h.2.1, fun y => by rw [← hinf]; exact ⟨h.2.2 y, h'.2.2 y⟩⟩
  have main := filtration_from_first_two_steps ℂ_[p] (F → ℂ_[p]) {i : Fin R // w i = 1} T (fun i => L i.1) (fun b => S (TotalAndWeightOneDegreeBelow j b))
    ?_ (fun b f hf => (hm _ _).2 (hLa _ (hJ b) f ((hm _ _).1 hf)).1) ?_ ?_
    (fun f hf => h1 H0 F ρ g n α β x hM hW c hc T hTs V hV hVo j f ((hm _ _).1 hf))
    (fun f hf => h2 H0 F ρ g n α β x hM hW c hc T hTs V hV hVo j f ((hm _ _).1 hf))
  · intro f hf
    refine main j f ((hm _ _).2 (SS_mono₂ p ρ V ?_ hf))
    intro d hd
    refine ⟨hd, ?_⟩
    have : d.1 + d.2 < j := hd
    omega
  · refine (Submodule.eq_bot_iff _).2 fun f hf => funext fun y => ?_
    have hf' := (hm _ _).1 hf
    have h0 : BidegreeProductSpan p ρ V (TotalAndWeightOneDegreeBelow j 0) = ⊥ := Submodule.span_eq_bot.2 fun h ⟨d, hd, _⟩ => absurd hd.2 (by omega)
    have := hf'.2.2 y
    rw [h0, Submodule.mem_bot] at this
    have e := congrFun this 1
    simpa [dy, hf'.2.1] using e
  · intro b b' f hf
    have hfJ := SS_mono₂ p ρ V (hJ b') ((hm _ _).1 hf)
    constructor
    · intro h i
      have := (hLa _ (hJ (b + 1)) f ((hm _ _).1 h)).2 i.1
      rw [i.2] at this
      refine (hm _ _).2 (SS_mono₂ p ρ V ?_ this)
      rintro ⟨a, b⟩ h
      simp [auxiliaryTransform, TotalAndWeightOneDegreeBelow] at h ⊢
      omega
    · intro h
      have := hLc {1} {d | d.2 < b + 1} f hfJ (fun i hi => by
        have hi' : w i = 1 := hi
        rw [hi']
        refine SS_mono₂ p ρ V ?_ ((hm _ _).1 (h ⟨i, hi'⟩))
        rintro ⟨a, b⟩ h
        simp [auxiliaryTransform, TotalAndWeightOneDegreeBelow] at h ⊢
        omega) (fun d _ _ h1 => by have := h1 rfl; show d.2 < b + 1; omega)
      exact (hm _ _).2 (hcap _ _ f hfJ this)
  · intro b f hf i
    have := hLb f (SS_mono₂ p ρ V (hJ b) ((hm _ _).1 hf)) i.1
    rw [i.2] at this
    simpa using this
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.Top
