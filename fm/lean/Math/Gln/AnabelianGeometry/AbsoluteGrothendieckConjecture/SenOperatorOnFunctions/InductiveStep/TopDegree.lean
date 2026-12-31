import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.InductiveStepBounds
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem bidegreeProductSpan_le_of_subset (V : Subgroup F) {D D' : Set (ℕ × ℕ)} (h : D ⊆ D') :
    BidegreeProductSpan p ρ V D ≤ BidegreeProductSpan p ρ V D' := by
  refine Submodule.span_mono ?_
  rintro x ⟨d, hd, hx⟩
  exact ⟨d, h hd, hx⟩

theorem step_mon_mem (V : Subgroup F) {D : Set (ℕ × ℕ)} {d : ℕ × ℕ} (hd : d ∈ D) {h : V → ℂ_[p]}
    (hh : h ∈ Mon p ρ V d) : h ∈ BidegreeProductSpan p ρ V D :=
  Submodule.subset_span ⟨d, hd, hh⟩

def step_L (V : Subgroup F) (u : V) : Module.End ℂ_[p] (V → ℂ_[p]) :=
  LinearMap.funLeft ℂ_[p] ℂ_[p] (fun v : V => v * u) - LinearMap.id

theorem step_L_apply (V : Subgroup F) (u : V) (h : V → ℂ_[p]) :
    step_L p V u h = fun v => h (v * u) - h v := rfl

theorem step_trans (V : Subgroup F) (D : Set (ℕ × ℕ)) (t : ℕ × ℕ) (hD : IsLowerSet D)
    (ht : ∀ d, d < t → d ∈ D)
    (hmon : ∀ d, ∀ h ∈ Mon p ρ V d, ∀ u : V, (fun v => h (v * u) - h v) ∈ BidegreeProductSpan p ρ V {d' | d' < d})
    (u : V) : ∀ h ∈ BidegreeProductSpan p ρ V (insert t D), step_L p V u h ∈ BidegreeProductSpan p ρ V D := by
  intro h hh
  have hle : BidegreeProductSpan p ρ V (insert t D) ≤ (BidegreeProductSpan p ρ V D).comap (step_L p V u) := by
    refine Submodule.span_le.mpr ?_
    rintro g ⟨d, hd, hg⟩
    have hsub : {d' | d' < d} ⊆ D := by
      intro d' hd'
      rcases Set.mem_insert_iff.mp hd with rfl | hd
      · exact ht d' hd'
      · exact hD (le_of_lt hd') hd
    exact bidegreeProductSpan_le_of_subset p ρ V hsub (hmon d g hg u)
  exact hle hh
end

theorem step_top_of (hQF : BidegreeSpaceBasicProperties p) : TopBidegreeCoeffHom p := by
  intro H0 F _ _ _ _ _ _ ρ hC V hV hVo D t hDf hD ht f hf
  obtain ⟨hfd, -, -, -, hmon, -, -, -, -, -⟩ := hQF H0 F ρ hC V hV hVo
  have hfQ : ∀ y, dy p V f y ∈ BidegreeProductSpan p ρ V (insert t D) := hf.2.2
  have : FiniteDimensional ℂ_[p] (BidegreeProductSpan p ρ V (insert t D)) := hfd _ (hDf.insert t)
  let π := (BidegreeProductSpan p ρ V D).mkQ
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℂ_[p] (π '' Mon p ρ V t)
  have hEeq : Submodule.span ℂ_[p] (Set.range ((↑) : b → (V → ℂ_[p]) ⧸ BidegreeProductSpan p ρ V D)) =
      Submodule.span ℂ_[p] (π '' Mon p ρ V t) := by rw [Subtype.range_coe, hspan]
  have hE : ∀ z : BidegreeProductSpan p ρ V (insert t D),
      π z ∈ Submodule.span ℂ_[p] (Set.range ((↑) : b → (V → ℂ_[p]) ⧸ BidegreeProductSpan p ρ V D)) := by
    intro z
    rw [hEeq]
    have hle : BidegreeProductSpan p ρ V (insert t D) ≤ (Submodule.span ℂ_[p] (π '' Mon p ρ V t)).comap π := by
      refine Submodule.span_le.mpr ?_
      rintro g ⟨d, hd, hg⟩
      rcases Set.mem_insert_iff.mp hd with rfl | hd
      · exact Submodule.subset_span ⟨g, hg, rfl⟩
      · have h0 : π g = 0 := (Submodule.Quotient.mk_eq_zero _).2 (step_mon_mem p ρ V hd hg)
        show π g ∈ Submodule.span ℂ_[p] (π '' Mon p ρ V t)
        rw [h0]
        exact Submodule.zero_mem _
    exact hle z.2
  have hEfd : FiniteDimensional ℂ_[p]
      (Submodule.span ℂ_[p] (Set.range ((↑) : b → (V → ℂ_[p]) ⧸ BidegreeProductSpan p ρ V D))) := by
    have hle : Submodule.span ℂ_[p] (Set.range ((↑) : b → (V → ℂ_[p]) ⧸ BidegreeProductSpan p ρ V D)) ≤
        (BidegreeProductSpan p ρ V (insert t D)).map π := by
      rw [hEeq, Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      exact Submodule.mem_map_of_mem (step_mon_mem p ρ V (Set.mem_insert t D) hg)
    exact Submodule.finiteDimensional_of_le hle
  let B := Module.Basis.span hli
  haveI : Finite b := Module.Finite.finite_basis B
  letI : Fintype b := Fintype.ofFinite b
  let eqv := Fintype.equivFin b
  have hM : ∀ x : b, ∃ M ∈ Mon p ρ V t, π M = x.1 := fun x => by
    obtain ⟨M, hM, h⟩ := hbs x.2
    exact ⟨M, hM, h⟩
  choose M hMt hMπ using hM
  let ψ := (π.domRestrict (BidegreeProductSpan p ρ V (insert t D))).codRestrict _ hE
  let co : b → BidegreeProductSpan p ρ V (insert t D) →ₗ[ℂ_[p]] ℂ_[p] := fun x => (B.coord x).comp ψ
  have hψ : ∀ a c : BidegreeProductSpan p ρ V (insert t D), ((a : V → ℂ_[p]) - c) ∈ BidegreeProductSpan p ρ V D → ψ a = ψ c := by
    intro a c h
    apply Subtype.ext
    exact (Submodule.Quotient.eq _).2 h
  refine ⟨Fintype.card b, fun i => M (eqv.symm i),
    fun i y => co (eqv.symm i) ⟨dy p V f y, hfQ y⟩, fun i => ⟨hMt _, ?_, ?_⟩, ?_⟩
  · have hcont : Continuous fun v : V => (⟨dy p V f v, hfQ v⟩ : BidegreeProductSpan p ρ V (insert t D)) := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro w
      exact (hf.1.comp (continuous_const.mul continuous_subtype_val)).sub continuous_const
    exact (LinearMap.continuous_of_finiteDimensional (co (eqv.symm i))).comp hcont
  · intro v1 v2
    have hsplit : ((⟨dy p V f ((v1 * v2 : V) : F), hfQ _⟩ : BidegreeProductSpan p ρ V (insert t D)) : V → ℂ_[p]) -
        ((⟨dy p V f v2, hfQ _⟩ + ⟨dy p V f v1, hfQ _⟩ : BidegreeProductSpan p ρ V (insert t D)) : V → ℂ_[p]) ∈
          BidegreeProductSpan p ρ V D := by
      have h2 := step_trans p ρ V D t hD ht hmon v1 _ (hfQ v2)
      convert h2 using 1
      funext v
      simp only [step_L_apply, dy, Submodule.coe_add, Pi.add_apply, Pi.sub_apply, Subgroup.coe_mul,
        mul_assoc]
      ring
    have h3 := congrArg (B.coord (eqv.symm i)) (hψ _ _ hsplit)
    dsimp only
    simp only [co, LinearMap.comp_apply]
    rw [h3, map_add, map_add, add_comm]
  · intro y
    apply (Submodule.Quotient.mk_eq_zero (BidegreeProductSpan p ρ V D)).1
    rw [← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero]
    simp only [map_smul]
    rw [show (BidegreeProductSpan p ρ V D).mkQ (dy p V f y) = ((ψ ⟨dy p V f y, hfQ y⟩ : _) : (V → ℂ_[p]) ⧸ BidegreeProductSpan p ρ V D)
      from rfl]
    conv_lhs => rw [← B.sum_repr (ψ ⟨dy p V f y, hfQ y⟩)]
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, B, Module.Basis.span_apply]
    refine (Equiv.sum_comp eqv.symm (fun x => B.repr (ψ ⟨dy p V f y, hfQ y⟩) x • (x : (V → ℂ_[p]) ⧸ BidegreeProductSpan p ρ V D))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hMπ]
    rfl
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.InductiveStepBounds
