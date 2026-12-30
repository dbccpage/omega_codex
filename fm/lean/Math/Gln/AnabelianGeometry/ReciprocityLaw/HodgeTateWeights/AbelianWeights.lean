import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.AbelianWeightsCurves
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalBasic
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.StatementPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part03

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open Filter Topology ProPGrothendieck

namespace AbelianWeights

theorem exists_isOpenMap_forall {Γ : Type} [Group Γ] [TopologicalSpace Γ] [MeasureValuedCocycles.Pf Γ] {P : Γ → Prop}
    (h : ∀ᶠ γ in 𝓝 1, P γ) : ∃ (U : Type) (_ : Group U) (_ : TopologicalSpace U) (_ : MeasureValuedCocycles.Pf U)
      (f : U →* Γ), Continuous f ∧ IsOpenMap f ∧ ∀ x, P (f x) := by
  obtain ⟨S, hS, ho, h1⟩ := eventually_nhds_iff.1 h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  exact ⟨U.toSubgroup, inferInstance, inferInstance, {}, U.toSubgroup.subtype,
    continuous_subtype_val, U.isOpen.isOpenMap_subtype_val, fun x => hS _ (hU x.2)⟩

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {ℓ : ℕ} [Fact ℓ.Prime]

theorem trace_cohomology (hX : X.IsClosedSurface) {Y : X.Level} (V : Y.Layer ℓ)
    {O : OpenSubgroup X.Δ} (hO : ∀ x : X.Δ, (x : X.E) ∈ Y.R ↔ x ∈ O) (r : Y.R)
    {H : Submodule ℂ_[ℓ] (O → ℂ_[ℓ])} {η : Module.End ℂ_[ℓ] H} (h : MonodromyTensorLemmas.E.IsLayerAction X.Δ.subtype (r : X.E) η) :
    η.trace _ _ = (matrixOver V.ρ ℂ_[ℓ] (Y.proj r)⁻¹).trace := by
  obtain ⟨_, -, dual⟩ := V.exists_equiv_cohomology hX.isHyperbolic O.toSubgroup
    (fun x => (hO x).symm) H <| h.1.trans <| Set.ext fun l => and_congr_right fun _ =>
      and_congr_right fun hl => iff_of_true nofun fun x hx => by
        obtain rfl : x = 1 := by simpa [Extension.inertiaSets_of_empty hX.cuspGroups] using hx
        exact left_eq_add.1 ((congrArg l (mul_one 1).symm).trans (hl 1 1))
  exact (dual r η h.2).2

theorem coefficients_of_fromCurves (kummer : FreeCase.TorsionBasesCyclotomicTwist) (hX : X.IsClosedSurface)
    (h : ∀ (Y : X.Level) (V : Y.Layer ℓ), FromCurves V.ρ) : MonodromyTensorLemmas.E.B.LayerTraceIsCurveCoefficient ℓ X.Δ.subtype X.proj := by
  intro O
  obtain ⟨Y, hY⟩ := X.exists_level_geom O
  obtain ⟨V⟩ := hX.isHyperbolic.nonempty_layer Y ℓ
  obtain ⟨D, w, b, B, hb, near⟩ := h Y V
  have : MeasureValuedCocycles.Pf Y.R := Extension.profinite_E (X := Y.toExtension)
  obtain ⟨Γ, _, _, _, f, hf, of, act⟩ :=
    exists_isOpenMap_forall ((Y.continuous_proj.tendsto' 1 1 (map_one _)).eventually near)
  choose u M hu hM trace using act
  let j : Γ →* X.E := (SubgroupClass.subtype Y.R).comp f
  have hj : Continuous j := hf.subtype_val
  obtain ⟨F, _, _, _, C, ρ, B', ⟨σ, a, smooth, act⟩, near⟩ :=
    exists_cohomology_coefficient kummer Y.τ.toRingEquiv (π := X.proj.comp j) (X.continuous.comp hj)
      (fun γ => Y.proj_apply (f γ)) hb hu hM (B.map (algebraMap _ _))
  obtain ⟨U, _, _, _, g, hg, og, dual⟩ :=
    exists_isOpenMap_forall ((continuous_inv.tendsto' (1 : Γ) 1 inv_one).eventually near)
  refine ⟨U, F, _, _, ‹_›, _, _, ‹_›, j.comp g, _, C, σ.comp g, a ∘ g, ρ ∘ g, B', hj.comp hg,
    ((Y.R.isOpen.isOpenMap_subtype_val.comp of).comp og).isOpen_range,
    fun i => ⟨(smooth i).1, fun z hz => ⟨((smooth i).2 z hz).1.preimage hg, fun x y => ?_⟩⟩,
    fun x => ⟨act (g x), fun y => ?_, fun H η hη => ?_⟩⟩
  · rw [Function.comp_apply, map_mul]
    exact ((smooth i).2 z hz).2 _ _
  · exact ⟨⟨MulAut.conjNormal (j (g x)) y.1, (hY _).1 <|
      mul_mem (mul_mem (f (g x)).2 ((hY _).2 y.2)) (inv_mem (f (g x)).2)⟩, rfl⟩
  · have h₁ := congrArg (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]) (trace (g x)⁻¹)
    have h₂ := dual x
    rw [inv_inv] at h₂
    rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, Matrix.map_mul, map_inv, map_inv] at h₁
    exact (trace_cohomology hX V hY (f (g x)) hη).trans (h₁.trans h₂)

variable (ι : AlgebraicClosure K →+* PadicAlgCl ℓ)

omit [NumberField K] in
theorem weights_localProj (h : MonodromyTensorLemmas.E.HasWeightsZeroOne₃ ℓ X.Δ.subtype X.proj) : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne ℓ (localProj X ι) :=
  SurfaceGroupOuterActions.K.crossedProduct_WE_of_Wg _ (localKerEquiv X ι).symm.toMulEquiv (.id _) _ _ (localKerEquiv X ι).symm.continuous
    (localKerEquiv X ι).continuous .id (fun _ => rfl) (fun _ _ => localInclusion_injective X ι (by rfl))
    (h ι (localGroup X ι) (MulAut.conjNormal.comp (localInclusion X ι)) rfl fun _ _ => rfl)

theorem cyclotomic_localProj {μ : GaloisGroup K →* ℤ_[ℓ]ˣ} {g : ℕ} {a b : Fin g → X.Δ}
    (hμ : MotivicMarkedExtensions.T1.K.ActsOnSecondHomologyBy₃ μ X.Δ.subtype X.proj a b) (near : ∀ᶠ σ in 𝓝 1, μ σ = MeasureValuedCocycles.cy ℓ K _ σ) :
    AbsoluteGrothendieck.CharacterOnH2FromWeights.H2I ℓ (localProj X ι) (AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.tp ((localKerEquiv X ι).symm ∘ a))
      (AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.tp ((localKerEquiv X ι).symm ∘ b)) := by
  obtain ⟨S, hS, ho, h1⟩ :=
    eventually_nhds_iff.1 (((continuous_restriction ι).tendsto' 1 1 (map_one _)).eventually near)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  refine ⟨U.toSubgroup.map (decomposition ι).subtype,
    (isOpen_decomposition ι).isOpenMap_subtype_val _ U.isOpen, fun z hz _ l m hl hm => ?_⟩
  have hz := hS (localProj X ι z) <|
    hU ((Subgroup.mem_map_iff_mem (decomposition ι).subtype_injective).1 hz)
  rw [restriction_localProj] at hz
  let e := (localKerEquiv X ι).symm
  have pull {l : (localProj X ι).ker → ℤ_[ℓ]} (h : AbsoluteGrothendieck.SecondMomentDistributions.IsHom ℓ ⊤ l) :
      ∃ l' : X.Δ →* Multiplicative ℤ_[ℓ], Continuous l' ∧ ∀ x, (l' x).toAdd = l (e x) :=
    ⟨.mk' (fun x => .ofAdd (l (e x))) fun x y => by rw [map_mul]; exact h.2 _ trivial _ trivial,
      (continuousOn_univ.1 h.1).comp e.continuous, fun _ => rfl⟩
  obtain ⟨⟨l', cl, hl⟩, m', cm, hm⟩ := And.intro (pull hl) (pull hm)
  have conj (x) : e (MulAut.conjNormal z.1.1 x) = MulAut.conjNormal z (e x) :=
    Subtype.ext (localInclusion_injective X ι rfl)
  have := hμ.2 z.1.1 (MulAut.conjNormal z.1.1) (fun _ => rfl) l' m' cl cm
  rw [hz.trans (cyclotomicCharacter_eq_local ι z.2)] at this
  simp only [ProPGrothendieck.om, hl, hm, Function.comp_apply, conj] at this
  exact this

end AbelianWeights

open AbelianWeights in
theorem localOfCurves_of (kummer : FreeCase.TorsionBasesCyclotomicTwist) (weights : MonodromyTensorLemmas.E.B.LayerRootLemma3) (eigenvalues : MonodromyTensorLemmas.E.B.LayerRootLemma1)
    (pure : MonodromyTensorLemmas.E.B.LayerRootLemma2) (multiplier : MonodromyTensorLemmas.E.B.SecondHomologyCyclotomicVariant)
    (occurs : ∀ (ℓ : ℕ) [Fact ℓ.Prime], AbsoluteGrothendieck.CharacterOnH2FromWeights.ProfiniteInertiaChiOnH2Iff ℓ) : LocalOfCurves := by
  intro K _ _ X ℓ _ ι hX odd h
  have hS := coefficients_of_fromCurves kummer hX h
  obtain ⟨g, hg, a, b, c, hp, -⟩ := hX
  have global := preAll_of_isSurfacePresentation (.refl _) hp
  have pullback := preAll_of_isSurfacePresentation (localKerEquiv X ι).symm hp
  rw [Subsingleton.elim (_ ∘ c) Fin.elim0] at global pullback
  have surface : MonodromyTensorLemmas.E.IsSurfaceGroupOfGenus X.Δ g := ⟨hg, a, b, global⟩
  have hW := weights ℓ K _ _ _ _ _ odd X.exact g surface hS
  have hE := eigenvalues ℓ K _ _ _ _ _ odd X.exact (.inl ⟨g, surface⟩) hS
  have hP := (pure ℓ K _ _ _ _ _ odd X.exact (.inl ⟨g, surface⟩) hE).1
  obtain ⟨μ, hμ, near⟩ := multiplier ℓ K _ _ _ _ _ odd X.exact hP hW g a b hg global
  refine ⟨weights_localProj ι hW, (occurs ℓ odd _ _ _ g _ _ ?_ (weights_localProj ι hW)).2
    (cyclotomic_localProj ι hμ near)⟩
  exact ⟨isOpen_decomposition ι, continuous_localProj X ι, localProj_surjective X ι, hg, pullback⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
