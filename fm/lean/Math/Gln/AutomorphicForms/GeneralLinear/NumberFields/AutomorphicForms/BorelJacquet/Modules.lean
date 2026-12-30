import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.SmoothVectorModule
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

theorem exists_submodules_matches (b : Base η μ U J) (he : IsCasimirFamily e) (h2 : St_gen k n) (h3 : St_lie k n) (h5 : St_fin e) (h12 : SmoothVectorSpaceProperties η U J) (h13 : St_rel η e) (h14 : St_hc η e) (h15 : St_den η U J) (h16 : St_spl η J) (h17 : St_core η U J) (h18 : St_adm η e) :
    ∃ S : Reps n η → Submodule ℂ (G k n → ℂ), Matches η S := by
  obtain ⟨s⟩ := nonempty_smoothVectorModule h3 h12
  obtain ⟨A, hA, all⟩ := h14.2
  have dec := b.ex.2.1
  have irr := fun π => (dec.irreducible.2 _).2 ⟨π, rfl⟩
  have ss : ∀ φ ∈ A, IsSmoothBoundedCuspidalVector η φ := fun φ m => let ⟨_, _, _, v⟩ := (h14.1 φ).1 (hA φ m).1; v.1
  have inj : ∀ φ ∈ A, ∀ W : Submodule ℂ H, J φ ∈ W → J φ ∈ Wᗮ → φ = 0 := fun φ m W a a' =>
    by_contra fun c => ((h12.2 φ (ss φ m)).2.2.1 c).2 (inner_self_eq_zero.1 (a' _ a))
  let S : Reps n η → Submodule ℂ (G k n → ℂ) := fun π => A ⊓ (space η J π).comap J
  have md : ∀ π, IsModule η (S π) := fun π φ m => ⟨(hA φ m.1).1,
    fun X => ⟨(hA φ m.1).2.1 X, ((h12.2 φ (ss φ m.1)).2.2.2.2 X).2.2.2 _ (irr π).1 m.2⟩, fun y hy => ⟨(hA φ m.1).2.2 y hy, by
      change J _ ∈ space η J π
      rw [((h12.2 φ (ss φ m.1)).2.2.2.1 y).2]; exact (irr π).1.2 y _ m.2⟩⟩
  have den : ∀ π N, S π ≤ N → space η J π ≤ (N.map J).topologicalClosure := fun π N l ξ m =>
    closure_mono (by rintro _ ⟨φ, h, rfl⟩; exact ⟨φ, l ⟨all φ h.1, h.2⟩, rfl⟩) (h15 _ (irr π).1 ξ m)
  have part : ∀ N, IsModule η N → ∀ φ ∈ A, J φ ∈ (N.map J).topologicalClosure → φ ∈ N := fun N hN φ m c => by
    obtain ⟨ψ, m', o⟩ := h16 N φ hN (hA φ m).1
    rwa [sub_eq_zero.1 (inj _ (A.sub_mem m (all ψ (hN ψ m').1)) (N.map J).topologicalClosure
      (by rw [map_sub]; exact sub_mem c ((N.map J).le_topologicalClosure ⟨ψ, m', rfl⟩)) (by rwa [Submodule.orthogonal_closure]))]
  have ne : ∀ π, S π ≠ ⊥ := fun π c => (irr π).2.1 (le_bot_iff.1 ((den π ⊥ c.le).trans
    (Submodule.topologicalClosure_minimal _ (by simp) isClosed_singleton)))
  have eq : ∀ π π', S π ≤ S π' → π = π' := fun π π' l => by_contra fun c =>
    ne π ((Submodule.eq_bot_iff _).2 fun φ m => inj φ m.1 _ (l m).2 (dec.hilbertSum.1 c m.2))
  have sub : ∀ N, IsModule η N → ⨆ π, ⨆ _ : S π ≤ N, S π = N := fun N hN => by
    set N' := ⨆ π, ⨆ _ : S π ≤ N, S π with hN'
    have l : N' ≤ N := iSup₂_le fun _ l => l
    have l' : ∀ π, S π ≤ N → S π ≤ N' := fun π l => le_iSup₂ (f := fun π (_ : S π ≤ N) => S π) π l
    have m' : IsModule η N' := fun φ m => by
      have key : ∀ T : Module.End ℂ s.S, (∀ π (x : s.S), x.1 ∈ S π → (T x).1 ∈ S π) → ∃ x : s.S, (T x).1 ∈ N' ∧ x.1 = φ := fun T h =>
        (iSup₂_le fun π l ψ m => ⟨⟨ψ, (s.mem ψ).2 (ss ψ m.1)⟩, l' π l (h π _ m), rfl⟩ :
          N' ≤ ((N'.comap s.S.subtype).comap T).map s.S.subtype) m
      refine ⟨(hN φ (l m)).1, fun X => ?_, fun y hy => ?_⟩
      · obtain ⟨x, h, rfl⟩ := key (s.d X) fun π x m => by rw [s.hd]; exact (md π _ m).2.1 X
        rwa [s.hd] at h
      · obtain ⟨x, h, rfl⟩ := key (s.t y) fun π x m => by rw [s.ht]; exact (md π _ m).2.2 y hy
        rwa [s.ht] at h
    refine l.antisymm fun φ m => part N' m' φ (all φ (hN φ m).1) ?_
    have : (N.map J).topologicalClosure ≤ (N'.map J).topologicalClosure := by
      rw [← dec.subrep _ (h17 N hN)]
      exact Submodule.topologicalClosure_minimal _ (iSup₂_le fun π l => den π _ (l' π fun ψ m => part N hN ψ m.1 (l m.2)))
        (Submodule.isClosed_topologicalClosure _)
    exact this ((N.map J).le_topologicalClosure ⟨φ, m, rfl⟩)
  have some : ∀ N, IsModule η N → N ≠ ⊥ → ∃ π, S π ≤ N := fun N hN c => by_contra fun h =>
    c (le_bot_iff.1 ((sub N hN).ge.trans (iSup₂_le fun π l => absurd ⟨π, l⟩ h)))
  have inπ : ∀ π, ∀ φ ∈ S π, φ ≠ 0 → φ ∈ π.1.1 := fun π φ m z =>
    (b.ex.2.2 π φ ((h12.2 φ (ss φ m.1)).2.2.1 z).1 (ss φ m.1).2.2.1).1 m.2
  refine ⟨S, fun π φ => ⟨fun m => or_iff_not_imp_left.2 fun z => ⟨inπ π φ m z, (md π φ m).1.level, (md π φ m).1.kFinite⟩, ?_⟩,
    ⟨fun π => Submodule.disjoint_def.2 fun φ m m' => inj φ m.1 (space η J π) m.2 ?_, fun φ => ?_⟩,
    ⟨fun π π' e => eq π π' e.le, fun N => ⟨fun h => ?_, ?_⟩⟩, sub, fun π N hN d ρ => ?_⟩
  · rintro (rfl | ⟨m, lv, kf⟩)
    · exact zero_mem _
    obtain ⟨M, lv, -⟩ := common h3 lv lv
    obtain ⟨d, ρ, ty⟩ := (h5.2 φ kf).1
    obtain ⟨p, hp, v⟩ := h18 π d ρ
    exact ⟨all φ ((h14.1 φ).2 ⟨M, p, hp, v M φ m lv ty⟩), Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, m, rfl⟩)⟩
  · exact (iSup₂_le fun π' c ψ m => dec.hilbertSum.1 c m.2 : ⨆ π', ⨆ _ : π' ≠ π, S π' ≤ (space η J π)ᗮ.comap J) m'
  · have : ⨆ π, S π = A := (iSup_congr fun π => (iSup_pos (f := fun _ : S π ≤ A => S π) inf_le_left).symm).trans (sub A hA)
    rw [this]
    exact ⟨all φ, fun m => (hA φ m).1⟩
  · obtain ⟨π, l⟩ := some N h.1 h.2.1
    exact ⟨π, (h.2.2 _ l (md π)).resolve_left (ne π)⟩
  · rintro ⟨π, rfl⟩
    refine ⟨md π, ne π, fun N l h => or_iff_not_imp_left.2 fun c => ?_⟩
    obtain ⟨π', l'⟩ := some N h c
    obtain rfl := eq _ _ (l'.trans l)
    exact l.antisymm l'
  · obtain ⟨M, hM⟩ := h3.1 N hN
    obtain ⟨p, hp, v⟩ := h18 π d ρ
    have : FiniteDimensional ℂ (Submodule.span ℂ {φ | IsKilledByLaplacianPolynomial η e M p φ}) := (h13 M p hp).2.1
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {φ | IsKilledByLaplacianPolynomial η e M p φ}) (Submodule.span_le.2 ?_)
    rintro _ ⟨f, ⟨a, rfl⟩, h⟩
    by_cases z : f a = 0
    · rw [z]; exact zero_mem _
    refine Submodule.subset_span (v M _ (inπ π _ (h a).1 z) (hM _ (h a).2.1) fun c hc => ?_)
    simp only [Finsupp.sum, (h a).2.2, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun (congrFun hc i) a
    simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
    rw [← Finset.sum_smul, this, zero_smul]
end GeneralLinearForms.BorelJacquet
