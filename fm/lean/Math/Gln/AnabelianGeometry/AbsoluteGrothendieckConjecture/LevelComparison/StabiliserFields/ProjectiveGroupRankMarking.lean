import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.FaithfulTowerQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.MaximalProcyclic

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fd_d_fin : Finite (Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_equiv _ Multiplicative.ofAdd

theorem map_eq_one_of_fixesMaxProPUnramifiedOutside {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] {M : Type} [Field M] [Algebra (Qb p) M] (hP : ProP p D)
    {S : Finset (Place (Qb p) M)} {ρ : GaM M →* D} (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (hA : ∀ (V : Place (Qb p) M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S →
      CurveSurfaceGroup.Ine V O δ → ρ δ = 1) (γ : GaM M) (hγ : FixesMaxProPUnramifiedOutside p S γ) : ρ γ = 1 := Tr.tr_one (ρ γ) fun N hN hNn => by
  obtain ⟨e, he⟩ := hP N hN hNn
  exact hγ (N.comap ρ) (Subgroup.Normal.comap hNn ρ) (hN.preimage hc)
    ⟨e, (N.index_comap_of_surjective hs).trans he⟩ fun V O hV hO δ hδ => by
      show ρ δ ∈ N
      rw [hA V O δ hV ⟨hO, hδ⟩]
      exact N.one_mem

theorem fd_D_main (hF : PuncturedLineInertia.FreenessStatement p) (hX : CurveSurfaceGroup.CurveGroupExists p) (hPi : CurveSurfaceGroup.CurveGroupMarkedType p)
    (hGen : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], ClassGroupPTorsion.QuotientBoundByGenus p (Qb p) M) : fd_D p := by
  intro hp D _ _ _ _ _ _ L _ _ ad M _ _ _ _ _ j γ al w O hP hJ hfin ⟨P0⟩ hγ hL hfa hFx hPlc hinj hw
  obtain ⟨r, e, hr, hG, hfr⟩ := fd_d_free p hF hJ hfin
  obtain ⟨b, S, ρ, hb, hS, hc, hs, hA, hI⟩ := faithful_tower_quotient_exists_places hL hfa hFx hPlc hinj
  obtain ⟨⟨ε, hε⟩, -, -⟩ := hX (Qb p) M (AlgebraicClosure M) S
  subst hγ
  refine ⟨r, hr, fun h0 => ?_, fun h1 => ?_⟩
  · subst h0
    have hA' : ∀ (V : Place (Qb p) M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), CurveSurfaceGroup.Ine V O δ → ρ δ = 1 :=
      fun V O δ => hA V O δ fun h => ((hS V).1 h).elim fun c _ => c.elim0
    have hm := map_eq_one_of_fixesMaxProPUnramifiedOutside p hP (S := {P0}) hc hs fun V O δ _ => hA' V O δ
    obtain ⟨k1, k2⟩ := hGen M {P0} r D _ ρ (Finset.singleton_nonempty _) hP hfr hc hs hm
    rw [Finset.card_singleton] at k1 k2
    by_cases hg : FunctionFieldAdelesRiemannRoch.gen (Qb p) M = 0
    · obtain rfl : r = 0 := by omega
      exact Or.inr ⟨hg, rfl, fd_d_triv p hP hG⟩
    refine Or.inl (by_contra fun hne => ?_)
    have hGp : CurveSurfaceGroup.Grp p {P0} ρ := ⟨hc, hs, fun γ => ⟨fun h => (Tr.curveGroupKernel_iff_fixesMaxProPUnramifiedOutside _ γ).2 (k2 (by omega) γ h),
      fun h => hm γ ((Tr.curveGroupKernel_iff_fixesMaxProPUnramifiedOutside _ γ).1 h)⟩⟩
    obtain ⟨O', hO'⟩ := CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (M := M) (KK := AlgebraicClosure M) P0.1
    obtain ⟨-, -, hν⟩ := hX (Qb p) M (AlgebraicClosure M) {P0}
    obtain ⟨ν, hν⟩ := (hν D ρ hGp).2 ε hε P0 O' hO'
    obtain ⟨-, α1, β1, x', h1, -, h3⟩ := hPi hp M (AlgebraicClosure M) D ρ {P0} ε 1 (fun _ => P0) (fun _ => 1) hGp hε
      ⟨fun a b _ => Subsingleton.elim a b, fun V => by simp [eq_comm],
        fun _ => ⟨ν, ⟨O', hν⟩, by rw [hA' P0 O' ν hν.1]⟩⟩
    have h4 := CuspDistribution.kap_pow_ne p (h3 le_rfl (by omega)) 0 0
    rw [pow_zero, pow_one] at h4
    exact h4 (isConj_one_right.1 (h1 0))
  have hcard := Tr.tr_card hb hS
  have hm := map_eq_one_of_fixesMaxProPUnramifiedOutside p hP hc hs hA
  obtain ⟨k1, k2⟩ := hGen M S r D _ ρ (Finset.card_pos.1 (by omega)) hP hfr hc hs hm
  rw [hcard] at k1 k2
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hw ⟨0, h1⟩ (fd_d_triv p hP hG _)
  refine ⟨k1, by omega, fun heq => ?_⟩
  have hGp : CurveSurfaceGroup.Grp p S ρ := ⟨hc, hs, fun γ => ⟨fun h => (Tr.curveGroupKernel_iff_fixesMaxProPUnramifiedOutside _ γ).2 (k2 heq.ge γ h),
    fun h => hm γ ((Tr.curveGroupKernel_iff_fixesMaxProPUnramifiedOutside _ γ).1 h)⟩⟩
  choose O' hO' hO'' using hI
  obtain ⟨-, -, hν⟩ := hX (Qb p) M (AlgebraicClosure M) S
  choose ν hν using fun c => (hν D ρ hGp).2 ε hε (b c) (O' c) (hO' c)
  have hx : ∀ c, ρ (ν c) ∈ Cyc (w c) := fun c => (hO'' c _).1 ⟨ν c, (hν c).1, rfl⟩
  obtain ⟨-, α1, β1, x', h2, h3, h4⟩ := hPi hp M (AlgebraicClosure M) D ρ S ε al b (fun c => ρ (ν c)) hGp hε
    ⟨hb, hS, fun c => ⟨ν c, ⟨O' c, hν c⟩, IsConj.refl _⟩⟩
  refine ⟨fun h5 i => fd_d_cyc p hF hP hJ (hw i) fun χ hχ hk => ?_, fun h5 => ⟨α1, β1, x', h4 h1 h5, fun i => ?_⟩⟩
  · have hg : FunctionFieldAdelesRiemannRoch.gen (Qb p) M = 0 := by omega
    obtain rfl : al = 2 := by omega
    have hcl : IsClosed (χ.ker : Set D) := χ.ker.isClosed_of_isOpen (hχ {1})
    have h6 : χ (x' i) = 1 := by
      have h7 : χ (ρ (ν i)) = 1 := Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le (H := χ.ker)).2 (hk 0)) hcl (hx i)
      have h8 := χ.map_isConj (h2 i)
      rw [h7] at h8
      exact isConj_one_right.1 h8
    have : IsEmpty (Fin (FunctionFieldAdelesRiemannRoch.gen (Qb p) M)) := by rw [hg]; infer_instance
    have h9 := congrArg χ h3.1
    have e0 : ∀ (G : Type) [Group G] (a b : Fin (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) → G) (y : Fin 2 → G), rel a b y = y 0 * y 1 := by
      intro G _ a b y
      have : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) = [] := List.ofFn_eq_nil_iff.2 hg
      simp [rel, this, List.ofFn_succ]
    rw [e0, map_mul, map_one] at h9
    have h10 : ∀ c, χ (x' c) = 1 := by
      intro c
      fin_cases i <;> fin_cases c <;> simp_all
    have := fd_d_fin p
    exact (h3.2 _ (ProLQuotients.isPGroup_multiplicative_zmod_prime p) (fun _ => 1) (fun _ => 1) (fun _ => 1) (by rw [e0, mul_one])).unique
      ⟨hχ, fun i => isEmptyElim i, fun i => isEmptyElim i, h10⟩
      ⟨IsLocallyConstant.const _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨t, ht⟩ := isConj_iff.1 (h2 i)
    have hmax := (cuspDifferenceLowersWeight_holds₂ p hp D _ _ α1 β1 x' hP (h4 h1 h5)).1 i
    have h6 : x' i ∈ Cyc (t * w i * t⁻¹) := ht ▸ MarkedGraphOfGroups.Pt.pt_conj_mem t (hx i)
    have h7 : Cyc (x' i) ≤ Cyc (t * w i * t⁻¹) := Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 h6) (Subgroup.isClosed_topologicalClosure _)
    exact ⟨t, le_antisymm h7 (hmax.2 _ h7)⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
