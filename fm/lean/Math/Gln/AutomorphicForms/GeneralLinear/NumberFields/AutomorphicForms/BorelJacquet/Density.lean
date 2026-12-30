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

namespace BorelJacquetDensity
open BorelJacquetSmoothVectors BorelJacquetFiniteDimension
omit [CompleteSpace H] in
theorem abs {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (j : E →ₗ[ℂ] H) (hj : Continuous j) (A : Module.End ℂ E) {C : ℝ}
    (up : ∀ φ, ‖A φ‖ ≤ C * ‖j φ‖) (sy : ∀ φ ψ, ⟪j ψ, j (A φ)⟫_ℂ = ⟪j (A ψ), j φ⟫_ℂ)
    (hs : ∀ φ, (∀ c ≠ 0, ∀ x ∈ A.eigenspace c, ⟪j x, j φ⟫_ℂ = 0) → A (A φ) = 0) {ξ : H} (m : ξ ∈ closure (Set.range j))
    (o : ∀ c ≠ 0, ∀ x ∈ A.eigenspace c, ⟪j x, ξ⟫_ℂ = 0) (ψ : E) : ⟪j (A ψ), ξ⟫_ℂ = 0 := by
  obtain ⟨x, hx, t⟩ := mem_closure_iff_seq_limit.1 m
  choose f hf using hx
  obtain rfl : x = fun l => j (f l) := funext fun l => (hf l).symm
  have c : CauchySeq fun l => A (f l) := by
    have := cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg) (fun l => ?_) (by simpa using this.const_mul C))
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]; exact up _
  obtain ⟨φ, hφ⟩ := cauchySeq_tendsto_of_complete c
  have p : ∀ ψ, ⟪j ψ, j φ⟫_ℂ = ⟪j (A ψ), ξ⟫_ℂ := fun ψ => tendsto_nhds_unique
    ((tendsto_const_nhds.inner ((hj.tendsto φ).comp hφ)).congr fun l => sy _ _) (tendsto_const_nhds.inner t)
  have a := hs φ fun c hc x hx => by rw [p, Module.End.mem_eigenspace_iff.1 hx, map_smul, inner_smul_left, o c hc x hx, mul_zero]
  have a : j (A φ) = 0 := inner_self_eq_zero.1 ((sy _ _).trans (by rw [a, map_zero, inner_zero_left]))
  have a : j φ = 0 := inner_self_eq_zero.1 ((p _).trans (by rw [a, inner_zero_left]))
  rw [← p, a, inner_zero_right]

theorem sm {P : Submodule ℂ (G k n → ℂ)} {A : (G k n → ℂ) → G k n → ℂ} (h : IsEndomorphismOn P A) {φ} (m : φ ∈ P) (c : ℂ) : A (c • φ) = c • A φ :=
  let ⟨_, hT⟩ := h
  (hT (c • ⟨φ, m⟩)).symm.trans (by rw [map_smul, Submodule.coe_smul, hT])
theorem one (b : Base η μ U J) (h3 : St_lie k n) (h11 : ConvolutionCommutesLaplacian η e) (h12 : SmoothVectorSpaceProperties η U J) (h14 : St_hc η e) {W : Submodule ℂ H} (hW : IsSubrep U W)
    {E : Submodule ℂ (AdelicBoundedContinuous k n)} (cE : IsClosed (E : Set (AdelicBoundedContinuous k n))) (hE : ∀ w, w ∈ E ↔ (IsCuspidalFunction₂ w ∧ Central η w) ∧ J w ∈ W) {β} (g : Good η β)
    {ξ : H} (m : ξ ∈ closure (Set.range fun w : E => J w.1)) (o : ∀ φ, IsAutomorphicCusp η φ → J φ ∈ W → ⟪J φ, ξ⟫_ℂ = 0) (ψ : E) :
    ⟪J (rightConvolution₆ β ψ.1), ξ⟫_ℂ = 0 := by
  have := b.ms.1
  have := cE.completeSpace_coe
  have cu : ∀ w : E, IsCuspidalFunction₂ w.1 := fun w => ((hE _).1 w.2).1.1
  have ce : ∀ w : E, Central η w.1 := fun w => ((hE _).1 w.2).1.2
  have l := fun w : E => ll b (cu w) (ce w)
  have : ∀ w : E, ∃ w' : E, ⇑w'.1 = rightConvolution₆ β w.1 := fun w => by
    obtain ⟨-, c, z, w', h, -⟩ := smoothVector_convolution_of_good g (cu w) (ce w)
    exact ⟨⟨w', (hE _).2 (h ▸ ⟨⟨c, z⟩, b.smooth hW (l w) g.cc.1 ((hE _).1 w.2).2⟩)⟩, h⟩
  choose a ha using this
  have ext : ∀ {w w' : E}, ⇑w.1 = ⇑w'.1 → w = w' := fun h => Subtype.ext (DFunLike.coe_injective h)
  obtain ⟨A, hA⟩ : ∃ A : Module.End ℂ E, ∀ w, ⇑(A w).1 = rightConvolution₆ β w.1 :=
    ⟨⟨⟨a, fun w w' => ext ((ha _).trans ((convolution_add_of_continuous g.cc.1 w.1.continuous w'.1.continuous).trans (by rw [← ha, ← ha]; rfl)))⟩,
      fun c w => ext ((ha _).trans ((convolution_smul_right β w.1 c).trans (by rw [← ha]; rfl)))⟩, ha⟩
  obtain ⟨C, C0, hC⟩ := godement_good_kernel_convolution_bound b g
  obtain ⟨_, sy⟩ := g.godementBound₄
  replace sy : ∀ w w' : E, sc (A w).1 w'.1 = sc w.1 (A w').1 := fun w w' => by rw [hA, hA]; exact (sy _ (cu w) (ce w)).2 _ (cu w') (ce w')
  obtain ⟨fd, hs⟩ := s_converseTheoremPreliminaries_St_hs _ (m1 k n) E A C cE (fun w => (BoundedContinuousFunction.norm_le
    (mul_nonneg C0 (integral_nonneg fun _ => norm_nonneg _))).2 fun x => by rw [hA]; exact (hC _ (cu w) (ce w) x).1) sy
  rw [← hA]
  refine abs (J ∘ₗ co ∘ₗ E.subtype) (cont_map (J ∘ₗ co) fun w h => le2 b (cu ⟨w, h⟩) (ce ⟨w, h⟩)).restrict A (C := C)
    (fun w => (BoundedContinuousFunction.norm_le (f := (A w).1) (mul_nonneg C0 (norm_nonneg _))).2 fun x => by rw [hA]; exact (hC _ (cu w) (ce w) x).2)
    (fun w w' => (b.inn (l _) (l _)).trans ((sy w w').trans (b.inn (l _) (l _)).symm))
    (fun w h => hs w fun c hc x hx => (b.inn (l _) (l _)).symm.trans (h c hc x hx)) m (fun c hc x hx => o _ ?_ ((hE _).1 x.2).2) ψ
  have := fd c hc
  obtain ⟨⟨S, hS⟩, h12⟩ := h12
  have ev : ∀ w ∈ A.eigenspace c, rightConvolution₆ β w.1 = c • ⇑w.1 := fun w h => by rw [← hA, Module.End.mem_eigenspace_iff.1 h]; rfl
  have s : ∀ w ∈ A.eigenspace c, IsSmoothBoundedCuspidalVector η w.1 := fun w h =>
    (hS _).1 ((S.smul_mem_iff hc).1 (ev w h ▸ (hS _).2 (smoothVector_convolution_of_good g (cu w) (ce w))))
  obtain ⟨T, hT⟩ : IsEndomorphismOn S (LieLaplacian e) := .la fun X => opD h3 (fun φ h => (h12 φ ((hS φ).1 h)).1) fun φ h => (hS _).2 ((h12 φ ((hS φ).1 h)).2.2.2.2 X).1
  obtain ⟨p, hp, z⟩ := (IsEndomorphismOn.res ⟨T, hT⟩ (Q := (A.eigenspace c).map (co ∘ₗ E.subtype)) (by rintro _ ⟨w, h, rfl⟩; exact (hS _).2 (s w h)) (by
    rintro _ ⟨w, h, rfl⟩
    have m := (hS _).2 (s w h)
    obtain ⟨-, c', z', w', h', -⟩ := (hS _).1 (IsEndomorphismOn.mem ⟨T, hT⟩ m)
    have d := (h12 _ (s w h)).2.2.2.2
    refine ⟨⟨w', (hE _).2 (h' ▸ ⟨⟨c', z'⟩, ?_⟩)⟩, Module.End.mem_eigenspace_iff.2 (ext ((hA _).trans ?_)), h'⟩
    · rw [LieLaplacian, map_sum]
      exact W.sum_mem fun i _ => ((h12 _ (d _).1).2.2.2.2 _).2.2.2 W hW ((d _).2.2.2 W hW ((hE _).1 w.2).2)
    · show rightConvolution₆ β w' = c • ⇑w'
      rw [h', ← (h11 β _ g (h12 _ (s w h)).1).1, ev w h]
      exact BorelJacquetDensity.sm ⟨T, hT⟩ m c)).fin
  obtain ⟨M, lv, -⟩ := common h3 (s x hx).1 (s x hx).1
  exact (h14.1 _).2 ⟨M, p, hp, s x hx, lv, z _ ⟨x, hx, rfl⟩⟩
end BorelJacquetDensity

open BorelJacquetSmoothVectors in
theorem borelJacquet_density (b : Base η μ U J) (he : IsCasimirFamily e) (h2 : St_gen k n) (h3 : St_lie k n) (h4 : St_env e) (h10 : ApproximateIdentityExists n η) (h11 : ConvolutionCommutesLaplacian η e) (h12 : SmoothVectorSpaceProperties η U J) (h13 : St_rel η e) (h14 : St_hc η e) :
    St_den η U J := by
  intro W hW ζ hζ
  obtain ⟨F, cF, hF⟩ := lin n η
  obtain ⟨𝒜, mA, hA⟩ := h14.2
  obtain ⟨β, g, -, t⟩ := h10
  let E := F ⊓ W.comap (J ∘ₗ co)
  have hE : ∀ w, w ∈ E ↔ (IsCuspidalFunction₂ w ∧ Central η w) ∧ J w ∈ W := fun w => and_congr_left' (hF w)
  have cE : IsClosed (E : Set (AdelicBoundedContinuous k n)) :=
    (cont_map (J ∘ₗ co) fun w h => le2 b ((hF w).1 h).1 ((hF w).1 h).2).preimage_isClosed_of_isClosed cF hW.1
  have dn : W ≤ (LinearMap.range (J ∘ₗ co ∘ₗ E.subtype)).topologicalClosure := by
    refine (b.ex.2.1.subrep W hW).ge.trans (Submodule.topologicalClosure_minimal _ (iSup₂_le fun π h =>
      Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)) (Submodule.isClosed_topologicalClosure _))
    rintro _ ⟨φ, m, rfl⟩
    have c : IsCuspForm φ := ((b.vec.2 π φ m).1.le m).1
    obtain ⟨C, hC⟩ := c.bdd
    exact ⟨⟨.ofNormedAddCommGroup φ c.cont C hC, (hE _).2 ⟨⟨(adelicAnalysis_cusp_holds k n φ).1 c, π.2 φ m⟩,
      h (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, m, rfl⟩))⟩⟩, rfl⟩
  let N := (𝒜 ⊓ W.comap J).map J
  obtain ⟨a, ma, ξ, mξ, rfl⟩ := N.topologicalClosure.exists_add_mem_mem_orthogonal ζ
  have w : ξ ∈ W := (W.add_mem_iff_right (Submodule.topologicalClosure_minimal _ (Submodule.map_le_iff_le_comap.2 inf_le_right) hW.1 ma)).1 hζ
  have z : ξ ∈ (LinearMap.range (J ∘ₗ co ∘ₗ E.subtype))ᗮ := by
    rintro _ ⟨ψ, rfl⟩
    have o := fun i => BorelJacquetDensity.one b h3 h11 h12 h14 hW cE hE (g i) (dn w)
      (fun φ h h' => mξ _ (Submodule.le_topologicalClosure _ ⟨φ, ⟨hA φ h, h'⟩, rfl⟩)) ψ
    obtain ⟨f, hf, rfl⟩ := b.sp.onto ξ
    replace hf := (b.dic.2.1 f).1 hf
    have l := ll b ((hE _).1 ψ.2).1.1 ((hE _).1 ψ.2).1.2
    have l' := fun i => (b.sm _ _ l (g i).cc.1).2.2.1
    refine (b.inn hf l).trans (tendsto_nhds_unique (l := atTop) ?_ (tendsto_const_nhds.congr fun i => (o i).symm.trans (b.inn hf (l' i))))
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * ‖ψ.1‖)
      (fun i => (hf.1.1.mul (Complex.continuous_conj.measurable.comp (l' i).1.1)).aestronglyMeasurable) ((int1 b hf).norm.mul_const _)
      (fun i => .of_forall fun x => ?_) (.of_forall fun x => ((Complex.continuous_conj.tendsto _).comp
        (tendsto_pi_nhds.1 (t _ ψ.1.continuous).1 x)).const_mul _)
    obtain ⟨w', e', -, le⟩ := (g i).bc ψ.1
    rw [norm_mul, Complex.norm_conj, ← e']
    exact mul_le_mul_of_nonneg_left ((w'.norm_coe_le_norm x).trans le) (norm_nonneg _)
  have z : ξ = 0 := inner_self_eq_zero.1 ((Submodule.orthogonal_orthogonal_eq_closure _).ge (dn w) ξ z)
  rw [z, add_zero]
  refine closure_mono ?_ ma
  rintro _ ⟨φ, h, rfl⟩
  exact ⟨φ, ⟨(mA φ h.1).1, h.2⟩, rfl⟩
end GeneralLinearForms.BorelJacquet
