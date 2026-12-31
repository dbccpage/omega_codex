import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.SmoothFunctionOperators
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

namespace CuspFormsBounded
open BorelJacquetFiniteDimension
theorem cu {φ : G k n → ℂ} (h : IsAutomorphicCusp η φ) : IsCuspidalFunction₂ φ := ⟨fun γ g _ => h.inv γ g, fun i hi hin g => by
  have hc := h.cusp i hi hin
  revert hc
  unfold IsCell
  rw [Proofs₂.AdelicCuspForms.meq]
  exact fun hc => hc (RankinSelbergDefinitions.muP k _) _ ⟨(adelicAnalysis_average_holds k _).haar, (adelicAnalysis_average_holds k _).dom⟩ g⟩
theorem aut (h12 : SmoothVectorSpaceProperties η U J) {φ : G k n → ℂ} (s : IsSmoothBoundedCuspidalVector η φ) (a : IsKFinite φ) (b : IsCentreFinite φ) : IsAutomorphicCusp η φ := by
  obtain ⟨cc, -, f, -⟩ := h12.2 φ s
  obtain ⟨l, c, z, w, rfl, -⟩ := s
  refine ⟨fun γ g => c.1 γ g (Proofs₂.AdelicCuspForms.fullRank_subgroup_condition γ), z, cc.1, l, a, b, fun x => ⟨‖w‖, 0, fun y => by simpa using w.norm_coe_le_norm _⟩,
    fun i hi hin ν E hE g => ?_⟩
  by_cases ne : ⇑w = 0
  · simp [ne]
  · have := hE.1
    exact (f ne).1.cusp i hi hin ν E hE.2 g
theorem polynomial_lieLaplacian_rightTranslate_eq_zero (h3 : St_lie k n) (h4 : St_env e) {φ p y} (c : IsSmoothWithLevel φ) (hy : (infPart y).val ∈ unitary (Lie k n)) (z : pl (LieLaplacian e) p φ = 0) :
    pl (LieLaplacian e) p (R y φ) = 0 := by
  obtain ⟨-, -, h, P, d, hP, hd, -⟩ := h3
  exact (IsEndomorphismOn.la (P := P) fun X => ⟨d X, hd X⟩).pl (.tr y fun φ m => (hP _).2 ((h φ ((hP _).1 m)).2.2 y).1)
    (fun φ m => ((h4 φ ((hP _).1 m)).2.2.2 y).2 hy) ((hP _).2 c) z
theorem v_K (h3 : St_lie k n) (h4 : St_env e) (h12 : SmoothVectorSpaceProperties η U J) {φ p M} (h : IsKilledByLaplacianPolynomial η e M p φ) (κ) : IsKilledByLaplacianPolynomial η e M p (R (maximalCompactInclusion κ) φ) :=
  ⟨((h12.2 φ h.1).2.2.2.1 _).1, (h3.2.1 M φ h.2.1).2.2 _, polynomial_lieLaplacian_rightTranslate_eq_zero h3 h4 (h12.2 φ h.1).1 (inMax_maximalCompactInclusion κ).1 h.2.2⟩
theorem v_Z (h3 : St_lie k n) (h4 : St_env e) (h12 : SmoothVectorSpaceProperties η U J) {φ p M} (h : IsKilledByLaplacianPolynomial η e M p φ) {q} (hq : InCentre q) : IsKilledByLaplacianPolynomial η e M p (act q φ) := by
  obtain ⟨Q, hQ, o⟩ := sm h3 h12 M
  have m := (hQ _).2 ⟨h.1, h.2.1⟩
  have a := (hQ _).1 ((IsEndomorphismOn.act o q).mem m)
  refine ⟨a.1, a.2, (IsEndomorphismOn.la o).pl (.act o q) (fun ψ m => ?_) m h.2.2⟩
  obtain ⟨T, hT⟩ := IsEndomorphismOn.act o q
  have c : ∀ X, ∀ ψ ∈ Q, act q (D X ψ) = D X (act q ψ) := fun X ψ m => ((h4 ψ (h12.2 ψ ((hQ _).1 m).1).1).2.2.1 X).2 q hq
  have := hT (∑ i, ⟨_, (o (e i)).mem ((o (e i)).mem m)⟩)
  simp only [map_sum, Submodule.coe_sum, hT, c _ _ ((o _).mem m), c _ _ m] at this
  exact this
end CuspFormsBounded

open CuspFormsBounded BorelJacquetFiniteDimension in
theorem borelJacquet_hc (b : Base η μ U J) (he : IsCasimirFamily e) (h2 : St_gen k n) (h3 : St_lie k n) (h4 : St_env e) (h5 : St_fin e) (h10 : ApproximateIdentityExists n η) (h11 : ConvolutionCommutesLaplacian η e) (h12 : SmoothVectorSpaceProperties η U J) (h13 : St_rel η e) :
    St_hc η e := by
  have lev : ∀ {φ : G k n → ℂ}, HasLevel φ → ∃ M, Lev Set.univ M φ := fun h => (common h3 h h).imp fun _ => And.left
  have key : ∀ φ, IsAutomorphicCusp η φ ↔ ∃ M, ∃ p ≠ 0, IsKilledByLaplacianPolynomial η e M p φ := fun φ => by
    refine ⟨fun h => ?_, fun ⟨M, p, hp, h⟩ => ?_⟩
    · obtain ⟨M, l⟩ := lev h.level
      have cc : IsSmoothWithLevel φ := ⟨h.smooth, h.level⟩
      have ct := (h3.2.2.1 φ cc).1
      obtain ⟨p, hp, z⟩ := (h5.2 φ h.kFinite).2 cc h.zFinite
      obtain ⟨s, mg⟩ := moderate_growth_height_bound k n φ M ct (cu h).1 l h.moderate
      obtain ⟨β, g, -, t⟩ := h10
      refine ⟨M, p, hp, closedP (h13 M p hp).1 (h13 M p hp).2.1 (fun i => ?_) (t φ ct).2⟩
      obtain ⟨w, hw⟩ := (g i).mg s φ mg (cu h) h.central
      obtain ⟨a, c, d⟩ := (g i).smooth φ ct
      exact ⟨hw ▸ BorelJacquetSmoothVectors.smoothVector_convolution_of_good (g i) (hw ▸ c (cu h)) (hw ▸ d h.central), (g i).lev ((g i).lev l), by
        rw [(h11 _ _ (g i) a).2, (h11 _ _ (g i) cc).2, z, convolution_zero_right, convolution_zero_right]⟩
    · have : FiniteDimensional ℂ (Submodule.span ℂ {φ | IsKilledByLaplacianPolynomial η e M p φ}) := (h13 M p hp).2.1
      refine aut h12 h.1 (fs_le (Q := .span ℂ {φ | IsKilledByLaplacianPolynomial η e M p φ}) ?_) (fs_le (Q := .span ℂ {φ | IsKilledByLaplacianPolynomial η e M p φ}) ?_)
      · rintro _ ⟨κ, rfl⟩
        exact Submodule.subset_span (v_K h3 h4 h12 h κ)
      · rintro _ ⟨q, hq, rfl⟩
        exact Submodule.subset_span (v_Z h3 h4 h12 h hq)
  refine ⟨key, ⟨⟨⟨{φ | IsAutomorphicCusp η φ}, fun {φ ψ} h h' => ?_⟩, ?_⟩, fun c φ h => ?_⟩, fun φ h => ⟨h, fun X => ?_, fun y hy => ?_⟩, fun φ h => h⟩
  · obtain ⟨-, p, hp, s, -, z⟩ := (key _).1 h
    obtain ⟨-, q, hq, s', -, z'⟩ := (key _).1 h'
    obtain ⟨M, l, l'⟩ := common h3 s.1 s'.1
    obtain ⟨Q, hQ, o⟩ := sm h3 h12 M
    obtain ⟨V, hV⟩ := (h13 M _ (mul_ne_zero hp hq)).1
    exact (key _).2 ⟨M, _, mul_ne_zero hp hq, (hV _).1 (V.add_mem ((hV _).2 ⟨s, l, mul_comm q p ▸ (IsEndomorphismOn.la o).mul ((hQ _).2 ⟨s, l⟩) z q⟩)
      ((hV _).2 ⟨s', l', (IsEndomorphismOn.la o).mul ((hQ _).2 ⟨s', l'⟩) z' p⟩))⟩
  · obtain ⟨V, hV⟩ := (h13 1 1 one_ne_zero).1
    exact (key _).2 ⟨1, 1, one_ne_zero, (hV _).1 V.zero_mem⟩
  · obtain ⟨M, p, hp, v⟩ := (key _).1 h
    obtain ⟨V, hV⟩ := (h13 M p hp).1
    exact (key _).2 ⟨M, p, hp, (hV _).1 (V.smul_mem c ((hV _).2 v))⟩
  · obtain ⟨M, p, hp, v⟩ := (key _).1 h
    obtain ⟨Q, hQ, o⟩ := sm h3 h12 M
    choose d hd using o
    have : FiniteDimensional ℂ (Submodule.span ℂ {φ | IsKilledByLaplacianPolynomial η e M p φ}) := (h13 M p hp).2.1
    have le : Submodule.span ℂ {φ | IsKilledByLaplacianPolynomial η e M p φ} ≤ Q := Submodule.span_le.2 fun ψ m => (hQ ψ).2 ⟨m.1, m.2.1⟩
    let W := ⨆ i, LinearMap.range (Q.subtype ∘ₗ d (e i) ∘ₗ Submodule.inclusion le)
    have w : ∀ Y ψ, IsKilledByLaplacianPolynomial η e M p ψ → D Y ψ ∈ W := fun Y ψ m => by
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (he.1.ge (Submodule.mem_top (x := Y)))
      rw [D_sum h3 (h12.2 ψ m.1).1]
      exact W.sum_mem fun i _ => W.smul_of_tower_mem _ (Submodule.mem_iSup_of_mem i ⟨⟨ψ, Submodule.subset_span m⟩, hd _ _⟩)
    have cc := (h12.2 φ v.1).1
    refine aut h12 ((h12.2 φ v.1).2.2.2.2 X).1 (fs_le (Q := W) ?_) (fs_le (Q := W) ?_)
    · rintro _ ⟨κ, rfl⟩
      have := w ((infPart (maximalCompactInclusion κ)).val * X * (infPart (maximalCompactInclusion κ)).inv) _ (v_K h3 h4 h12 v κ)
      rwa [((h3.2.2.1 φ cc).2.2 _).2, mul_assoc, mul_assoc, Units.inv_val, mul_one, ← mul_assoc, Units.inv_val, one_mul] at this
    · rintro _ ⟨q, hq, rfl⟩
      rw [((h4 φ cc).2.2.1 X).2 q hq]
      exact w _ _ (v_Z h3 h4 h12 v hq)
  · obtain ⟨-, p, hp, s, -, z⟩ := (key _).1 h
    have s' := ((h12.2 φ s).2.2.2.1 y).1
    obtain ⟨M, l⟩ := lev s'.1
    exact (key _).2 ⟨M, p, hp, s', l, polynomial_lieLaplacian_rightTranslate_eq_zero h3 h4 (h12.2 φ s).1 hy z⟩
end GeneralLinearForms.BorelJacquet
