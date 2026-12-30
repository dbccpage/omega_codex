import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.SecondOrder
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Cusps.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Setting


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable (hE : SenOperatorOnFunctionsExistsAtEveryPrime p) (hN : SenOperatorEquivarianceAtEveryPrime p) (hWt : WeightVectorIsEigenvectorAtEveryPrime p) (hF : PolyDifferenceFiniteDimAtEveryPrime p)

include hE hN hWt hF in
theorem top_res_atEveryPrime (hD : DepthFourStatementAtEveryPrime p) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (hM : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x) (hW : OnlyWeightsZeroOne p ρ) (c : Fin n)
    (hc : AtCusp p ρ (x c)) (T : Module.End ℂ_[p] (F → ℂ_[p])) (hT : IsSen p (ac p ρ) T) (V : Subgroup F)
    (hV : V.Normal) (hVo : IsOpen (V : Set F)) (h : F → ℂ_[p]) (hh : h ∈ Pol p V 4) (h1 : h 1 = 0)
    (hP : PP T 3 (PP T 3 h) = 0) (v : V) : PP T 3 h v = 0 := by
  have hp2 : 2 ≤ p := hM.1.1
  have hC := senOnFunctions_setting_holds_atEveryPrime p H0 F ρ g n α β x hM hW c hc
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  obtain ⟨H1, h10, ρ1, g', m', α', β', y, hρ1, hM1, hW1, hc1, -⟩ :=
    AbsoluteGrothendieck.IwasawaAlgebraModules.CuspCocycles.cuspDifferenceLowersWeight_holds_atEveryPrime p H0 F ρ g n α β x hM hW c hc V hVo hV
  have hC1 := senOnFunctions_setting_holds_atEveryPrime p H1 V ρ1 g' (m' + 1) α' β' y hM1 hW1 _ hc1
  obtain ⟨T', hT'⟩ := hE hp2 V (ac p ρ1)
  obtain ⟨hfn, S, -, hS⟩ := hF H0 F ρ hC T hT V hV hVo 4
  have hm : ∀ f, f ∈ S ↔ f ∈ Pol p V 4 := fun f => by rw [← hS]; rfl
  have heq : ∀ σ ∈ H1, ∀ u : V, ((ac p ρ1 σ u : V) : F) = ac p ρ σ u := fun σ hσ u => by
    rw [ac, ac, dif_pos hσ, dif_pos (h10 hσ), hρ1]
  let D : (F → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] Subtype.val
  have hTS : ∀ f ∈ S, T f ∈ S := fun f hf => (hm _).2 (hfn f ((hm f).1 hf)).2.1
  have hDT : ∀ f ∈ S, D (T f) = T' (D f) := fun f hf =>
    (hN hp2 F V (ac p ρ) (ac p ρ1) T T' Subtype.val H1 hM1.1.2.1 heq hT hT' f (hfn f ((hm f).1 hf)).1).2.symm
  have hPm := map_fallingFactorial_of_intertwines T T' D S hTS hDT 3
  have hhS := (hm h).2 hh
  obtain ⟨H2, h2o, h21, hsp⟩ := hD H1 V ρ1 g' (m' + 1) α' β' y hM1 hW1 _ hc1
  have hmem := hsp (D h) ⟨hh.1.comp continuous_subtype_val, h1, fun l hl => by
    have := hh.2 (l.map Subtype.val) (fun u hu => by
      obtain ⟨u', -, rfl⟩ := List.mem_map.1 hu
      exact u'.2) (by simp [hl]) 1
    simp only [mul_one] at this
    exact (top_dif_map V l h).trans this⟩
  have hEg : D h ∈ IntegerEigenvectorSpan T' Set.univ := by
    refine Submodule.span_mono ?_ hmem
    rintro f ⟨⟨hfc, -, hfd⟩, k, hk⟩
    have hfP : f ∈ Pol p (⊤ : Subgroup V) 4 := ⟨hfc, fun l _ hl z => top_dif_tr 3 f hfd l hl z⟩
    refine ⟨trivial, k, hWt hp2 V (ac p ρ1) T' hT' f
      ((hF H1 V ρ1 hC1 T' hT' ⊤ inferInstance isOpen_univ 4).1 f hfP).1 H2 k h2o fun σ hσ z => ?_⟩
    rw [ac, dif_pos (h21 hσ)]
    exact hk ⟨σ, h21 hσ⟩ hσ z
  have := fallingFactorial_eq_zero_of_sq_eq_zero T' 3 _ hEg (by
    rw [← hPm h hhS, ← hPm _ (fallingFactorial_mem T S hTS 3 h hhS), hP, map_zero])
  rw [← hPm h hhS] at this
  exact congrFun this v

include hE hN hWt hF in
theorem orderTwoSecondStep_of_allOrdersOfFirstOrder_atEveryPrime (hI : FreeOnDifferentialsAtEveryPrime p) (hQ : BidegreeSpaceBasicPropertiesAtEveryPrime p) (hL : DirectionalLeibnizRuleAtEveryPrime p) (hG : DerivativeOnTargetAtEveryPrime p) : OrderTwoSecondStepAtEveryPrime p := by
  intro hD h1 H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc T hT V hV hVo j f hf
  classical
  have hC := senOnFunctions_setting_holds_atEveryPrime p H0 F ρ g n α β x hM hW c hc
  have hP1 := h1 H0 F ρ g n α β x hM hW c hc T hT V hV hVo
  obtain ⟨-, -, hinf, -, -, -, -, -, polarization_condition, hsub⟩ := hQ H0 F ρ hC V hV hVo
  have : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  letI : Fintype (F ⧸ V) := Fintype.ofFinite _
  have core : ∀ h ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 3 2), PP T 3 h = 0 := by
    intro h hh
    obtain ⟨R, w, L, hw, hLa, hLb, hLc⟩ := hL H0 F ρ hC T hT V hV hVo 3
    obtain ⟨S, hS⟩ := hsub (TotalAndWeightOneDegreeBelow 3 2)
    have hm : ∀ f, f ∈ S ↔ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 3 2) := fun f => by rw [← hS]; rfl
    have hJ : ∀ b, TotalAndWeightOneDegreeBelow 3 b ⊆ TotalDegreeBelow 3 := fun b d hd => hd.1
    have hTS : ∀ f ∈ S, (T - 1) f ∈ S := fun f hf =>
      S.sub_mem ((hm _).2 (hLa _ (hJ 2) f ((hm _).1 hf)).1) hf
    have hu := (hm _).1 (fallingFactorial_mem (T - 1) S hTS 2 h ((hm _).2 hh))
    set u := PP (T - 1) 2 h with hudef
    have huJ := SS_mono₂ p ρ V (hJ 2) hu
    have hu1 : u ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 3 1) := by
      have := hLc {1} {d | d.2 < 1} u huJ (fun i hi => by
        have hi' : w i = 1 := hi
        have e : L i u = 0 := by
          rw [hudef, map_fallingFactorial_of_intertwines (T - 1) T (L i) S hTS (fun f hf => by
            have := hLb f (SS_mono₂ p ρ V (hJ 2) ((hm _).1 hf)) i
            rw [hi'] at this
            rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, this]; simp) 2 h ((hm _).2 hh)]
          refine hP1 3 _ (SS_mono₂ p ρ V ?_ ((hLa _ (hJ 2) h hh).2 i))
          rw [hi']
          rintro ⟨a, b⟩ h
          simp [auxiliaryTransform, TotalAndWeightOneDegreeBelow] at h ⊢
          omega
        rw [e]
        exact ⟨continuous_const, rfl, fun y => by
          have : dy p V (0 : F → ℂ_[p]) y = 0 := by funext v; simp [dy]
          rw [this]; exact Submodule.zero_mem _⟩)
        (fun d _ _ h1 => by have := h1 rfl; show d.2 < 1; omega)
      exact ⟨huJ.1, huJ.2.1, fun y => by
        have e : TotalAndWeightOneDegreeBelow 3 1 = TotalDegreeBelow 3 ∩ {d | d.2 < 1} := rfl
        rw [e, ← hinf]; exact ⟨huJ.2.2 y, this.2.2 y⟩⟩
    have e3 : PP T 3 h = T u := by
      rw [fallingFactorial_succ_eq_sub_one, hudef]
      exact (map_fallingFactorial_of_intertwines (T - 1) (T - 1) T ⊤ (fun _ _ => trivial) (fun g _ => by
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]) 2 h trivial).symm
    have hTT : T (T u) = T u := by
      have := hP1 3 u hu1
      simp [PP] at this
      exact sub_eq_zero.1 this
    have hg1 := (hLa _ (hJ 1) u hu1).1
    have hz := top_res_atEveryPrime p hE hN hWt hF hD H0 F ρ g n α β x hM hW c hc T hT V hV hVo h
      (polarization_condition 3 (SS_mono₂ p ρ V (hJ 2) hh)) hh.2.1 (by
        rw [e3, fallingFactorial_apply_eigenvector T 3 1 _ (by rw [hTT, one_smul])]
        simp [Finset.prod_range_succ])
    rw [e3] at hz ⊢
    rw [← hTT, eq_sum_extendByZero_difference p V (T u) hz, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hk : BidegreeProductSpan p ρ V (TotalAndWeightOneDegreeBelow 3 1) ≤ LinearMap.ker (T ∘ₗ extendByZeroLinearMap p V q.out) := Submodule.span_le.2 (by
      rintro m ⟨⟨a, b⟩, hd, hm⟩
      have hb : b = 0 := by have : b < 1 := hd.2; omega
      subst hb
      exact (hG H0 F ρ g n α β x hM hW c hc T hT V hV hVo q.out a).1 m hm)
    exact hk (hg1.2.2 q.out)
  obtain ⟨-, R, b, μ, hb, -⟩ := hC.2.2 V hVo
  have hle : BidegreeProductSpan p ρ V (D2 j 2) ≤ BidegreeProductSpan p ρ V (TotalAndWeightOneDegreeBelow j 1) ⊔ BidegreeProductSpan p ρ V (TotalAndWeightOneDegreeBelow 3 2) := Submodule.span_le.2 (by
    rintro m ⟨⟨a, b⟩, ⟨hd1, hd2⟩, hm⟩
    rcases hd2 with h0 | ⟨h0, h2⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨(a, b), ⟨hd1, by omega⟩, hm⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨(a, b), ⟨by omega, by omega⟩, hm⟩))
  have hdec := fun y => Submodule.mem_sup.1 (hle (hf.2.2 y))
  choose u0 hu0 u1 hu1 hsum using hdec
  have hlow : ∀ j b, IsLowerSet (TotalAndWeightOneDegreeBelow j b) := by
    rintro j b ⟨a1, a2⟩ ⟨a3, a4⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [TotalAndWeightOneDegreeBelow, Set.mem_ofPred_eq] at *
    omega
  have hfin : ∀ j b, (TotalAndWeightOneDegreeBelow j b).Finite := fun j b => (finite_totalDegreeBelow j).subset fun d hd => hd.1
  obtain ⟨h, hh, hr, hq, -⟩ := (hI H0 F ρ hC V hV hVo R b hb (TotalAndWeightOneDegreeBelow 3 2) (hfin _ _) (hlow _ _)).2
    (fun r => u1 ((b r : V) : F)) (fun q => u1 q.out) (fun r => hu1 _) (fun q => hu1 _)
  have hd : ∀ y, dy p V h y = u1 y → dy p V (f - h) y ∈ BidegreeProductSpan p ρ V (TotalAndWeightOneDegreeBelow j 1) := fun y e => by
    have : dy p V (f - h) y = dy p V f y - dy p V h y := by funext v; simp only [dy, Pi.sub_apply]; ring
    rw [this, e, ← hsum y, add_sub_cancel_right]; exact hu0 y
  have he := (hI H0 F ρ hC V hV hVo R b hb (TotalAndWeightOneDegreeBelow j 1) (hfin _ _) (hlow _ _)).1 (f - h) (hf.1.sub hh.1)
    (by rw [Pi.sub_apply, hf.2.1, hh.2.1, sub_zero]) (fun r => hd _ (hr r)) (fun q hq' => hd _ (hq q hq'))
  have := fallingFactorial_eq_zero_of_le T (by norm_num : 2 ≤ 3) _ (hP1 j _ he)
  rwa [map_sub, core h hh, sub_zero] at this

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.Top
