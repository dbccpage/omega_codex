import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingDefs
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part06.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part24

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open Function

namespace FillingCurve

theorem isSurfacePresentation_comp {G G' : Type} [Group G] [TopologicalSpace G] [Group G']
    [TopologicalSpace G'] (e : G ≃ₜ* G') {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}
    (h : IsSurfacePresentation a b c) : IsSurfacePresentation (e ∘ a) (e ∘ b) (e ∘ c) := by
  refine ⟨by simpa [surfaceWord, map_list_prod, comp_def] using congrArg e h.1,
    fun Q _ _ a' b' c' hw => ?_⟩
  obtain ⟨f, ⟨hf, rfl, rfl, rfl⟩, unique⟩ := h.2 Q a' b' c' hw
  refine ⟨f.comp (e.symm : G' →* G), ⟨hf.comp_continuous e.symm.continuous, ?_⟩, fun f' hf' => ?_⟩
  · simp [comp_def]
  · rw [← unique (f'.comp (e : G →* G')) ⟨hf'.1.comp_continuous e.continuous, hf'.2⟩]
    ext
    simp

theorem completeCurve_congr {Q Q' E k κ κ' : Type} [Group Q] [TopologicalSpace Q] [Group Q']
    [TopologicalSpace Q'] [Group E] [TopologicalSpace E] [Field k] [Field κ] [Algebra k κ]
    [Field κ'] [Algebra k κ'] {p : ℕ} {P : Set ℕ} {j : Q →* E} {j' : Q' →* E}
    {π : E →* (κ ≃ₐ[k] κ)} {π' : E →* (κ' ≃ₐ[k] κ')} (e : Q ≃ₜ* Q') (τ : κ' ≃ₐ[k] κ)
    (hj : ∀ q, j' (e q) = j q) (hπ : ∀ x y, τ (π' x y) = π x (τ y))
    (H : ProPGrothendieck.SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P {{1}} j π) : ProPGrothendieck.SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P {{1}} j' π' := by
  obtain ⟨Ω, _, _, _, M, C, θ, h, i, ⟨curve, hc, hs, hk, hyperbolic, inertia⟩, ic, is, hi, hθ⟩ := H
  refine ⟨Ω, _, _, ‹_›, M, C, θ.comp τ, (e : Q →* Q').comp h, i,
    ⟨curve, e.continuous.comp hc, e.surjective.comp hs, ?_, hyperbolic, ?_⟩, ic, is,
    fun s => (hj _).trans (hi s), fun s y => (congrArg θ (hπ _ y)).trans (hθ s _)⟩
  · rw [← hk]
    ext
    simp
  · rw [show ({{1}} : Set (Set Q')) = Set.image e '' {{1}} by simp, inertia]
    ext H
    constructor
    · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
      exact ⟨V, hV, Set.image_image _ _ _⟩
    · rintro ⟨V, hV, rfl⟩
      exact ⟨_, ⟨V, hV, rfl⟩, Set.image_image _ _ _⟩

theorem exists_equiv_of_range {P E : Type} [Group P] [TopologicalSpace P] [CompactSpace P] [Group E]
    [TopologicalSpace E] [T2Space E] {j : P →* E} (hc : Continuous j) (hi : Injective j)
    {N : Subgroup E} (hN : N = j.range) : ∃ e : P ≃ₜ* N, ∀ q, (e q : E) = j q := by
  subst hN
  have h : Continuous (MonoidHom.ofInjective hi).toEquiv := hc.subtype_mk _
  exact ⟨⟨MonoidHom.ofInjective hi, h, h.continuous_symm_of_equiv_compact_to_t2⟩, fun _ => rfl⟩

theorem ker_eq_closure {K : Type} [Field K] {X : Extension K} (hX : X.IsHyperbolic)
    {P' E' : Type} [Group P'] [TopologicalSpace P'] [Group E'] [TopologicalSpace E'] [T1Space E']
    {O : OpenSubgroup X.Δ} {R : OpenSubgroup X.E} {r : O.toSubgroup →* P'} {j : P' →* E'}
    {m : R →* E'} (hr : ProPGrothendieck.MotivicMarkedExtensions.T1.K.FillsCusps X.inertiaSets r) (hj : Injective j) (hm : Continuous m)
    (hO : ∀ q : X.Δ, (q : X.E) ∈ R ↔ q ∈ O) (hmr : ∀ (u : O) (e : R), e.1 = u.1.1 → m e = j (r u))
    (hΔ : ∀ e, m e = 1 → e.1 ∈ X.Δ) :
    (m.ker : Set R) = closure (Subgroup.closure {e : R | (e : X.E) ∈ X.cuspidal}) := by
  let i : O.toSubgroup →* R := .mk' (fun u => ⟨u.1.1, (hO _).2 u.2⟩) fun _ _ => rfl
  have hi : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have onto (e : R) (h : e.1 ∈ X.Δ) : ∃ u, i u = e := ⟨⟨⟨e.1, h⟩, (hO _).1 e.2⟩, rfl⟩
  have ker (u : O.toSubgroup) : m (i u) = 1 ↔ u ∈ (r.ker : Set O.toSubgroup) := by
    rw [hmr u (i u) rfl]
    exact map_eq_one_iff j hj
  rw [hr.2.2] at ker
  refine subset_antisymm (fun e he => ?_)
    (closure_minimal ((Subgroup.closure_le m.ker).2 fun e he => ?_) (isClosed_singleton.preimage hm))
  · obtain ⟨u, rfl⟩ := onto e (hΔ e he)
    suffices h : Subgroup.closure {u : O.toSubgroup | u.1 ∈ ⋃₀ X.inertiaSets} ≤
        (Subgroup.closure {e : R | (e : X.E) ∈ X.cuspidal}).comap i from
      map_mem_closure hi ((ker u).1 he) fun _ hv => h hv
    refine (Subgroup.closure_le _).2 fun v hv => ?_
    rcases (Extension.mem_sUnion_inertiaSets v.1).1 hv with h | h
    · rw [show v = 1 from Subtype.ext h]
      exact Subgroup.one_mem _
    · exact Subgroup.mem_comap.2 (Subgroup.subset_closure h)
  · obtain ⟨u, rfl⟩ := onto e (let ⟨_, hI, h⟩ := he; (hX.cuspGroup_spec hI).1 h)
    exact (ker u).2 (subset_closure (Subgroup.subset_closure
      ((Extension.mem_sUnion_inertiaSets u.1).2 (.inr he))))

theorem completeCurve_of_fillings {K : Type} [Field K] {X : Extension K}
    (H : ∀ (Y : X.Level) (X' : Extension Y.L), Y.Filling X' → X'.IsClosedSurface →
      Nonempty (X'.Model Y.L))
    {L P' E' : Type} [Field L] [NumberField L] [Algebra K L] [Algebra L (AlgebraicClosure K)]
    [IsScalarTower K L (AlgebraicClosure K)] [IsAlgClosure L (AlgebraicClosure K)] [Group P']
    [TopologicalSpace P'] [CompactSpace P'] [Group E'] [TopologicalSpace E'] [ProPGrothendieck.MeasureValuedCocycles.Pf E']
    {j : P' →* E'} {π : E' →* (AlgebraicClosure K ≃ₐ[L] AlgebraicClosure K)}
    (hE : ProPGrothendieck.MotivicMarkedExtensions.T1.IsGaloisExtensionByGroup j π) {R : OpenSubgroup X.E} {m : R →* E'} (hc : Continuous m)
    (hs : Surjective m) (hπ : ∀ e y, π (m e) y = X.proj e.1 y)
    (hk : (m.ker : Set R) = closure (Subgroup.closure {e : R | (e : X.E) ∈ X.cuspidal})) {g : ℕ}
    (hg : 2 ≤ g) {a b : Fin g → P'} {c : Fin 0 → P'} (hP : IsSurfacePresentation a b c) {p : ℕ}
    (hp : p.Prime) : ProPGrothendieck.SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π := by
  obtain ⟨jc, ji, -, πs, ker⟩ := hE
  have τ : AlgebraicClosure K ≃ₐ[L] AlgebraicClosure L := IsAlgClosure.equiv L _ _
  let proj : E' →* GaloisGroup L := τ.autCongr.toMonoidHom.comp π
  have onto : Surjective proj := τ.autCongr.surjective.comp πs
  let Y : X.Level :=
    { R, L, τ := τ.symm.restrictScalars K, proj := proj.comp m, surjective := onto.comp hs
      proj_apply := fun r x => (τ.symm_apply_apply _).trans (hπ r _) }
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  let X' : Extension L :=
    { E := E', proj, surjective := onto, cuspGroups := ∅
      continuous := (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.2 Y.continuous_proj }
  obtain ⟨e, he⟩ := exists_equiv_of_range jc ji (N := proj.ker)
    ((MonoidHom.ker_comp_of_injective π _ τ.autCongr.injective).trans ker)
  have closed : X'.IsClosedSurface :=
    ⟨g, hg, _, _, _, isSurfacePresentation_comp e hP, by simp [X']⟩
  have curve := (closed.isHyperbolic.nonempty_model_iff hp).1
    (H Y X' ⟨m, hc, hs, fun _ => rfl, hk, rfl⟩ closed)
  rw [Extension.inertiaSets_of_empty (X := X') rfl] at curve
  exact completeCurve_congr (j := proj.ker.subtype) (π := proj) e.symm τ (fun q => by simp [← he])
    (fun x y => by simp [proj]) curve

end FillingCurve

theorem curveOfFillings : CurveOfFillings := by
  intro K _ _ X hX H
  obtain ⟨g, n, hyperbolic, type⟩ := hX.type
  obtain ⟨a, b, c, presentation, cusps⟩ := type.exists_presentation
  have riemann : ProPGrothendieck.MotivicMarkedExtensions.T1.K.IsHyperbolicCurveGroup₂ 3 X.inertiaSets := by
    rw [cusps]
    exact ProPGrothendieck.MotivicMarkedExtensions.T1.K.surface_group_is_curve_group 3 K _ X.Δ X.E X.inertiaSets X.Δ.subtype X.proj (by decide) X.exact
      hX.conj_mem_inertiaSets g n a b c hyperbolic presentation
  refine (hX.nonempty_model_iff Nat.prime_three).2 <|
    ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.Q.curveOfFilledLayers_of_padicSubfieldFreeCriterion ProPGrothendieck.MotivicMarkedExtensions.T1.K.filledLayersClosedSurfaces_holds 3 K _ X.Δ X.E X.inertiaSets X.Δ.subtype X.proj (by decide)
      X.exact hX.conj_mem_inertiaSets riemann ?_
  intro O P' E' _ _ _ _ _ _ r L _ j π R m g' a' b' _ hr hE hc hs hO hmr hπ hg hP
  refine ⟨3, FillingCurve.completeCurve_of_fillings H hE hc hs hπ ?_ hg
    ((Extension.isSurfacePresentation_iff _ _ _).2 hP) Nat.prime_three⟩
  refine FillingCurve.ker_eq_closure hX hr hE.2.1 hc hO hmr fun e he => AlgEquiv.ext fun y => ?_
  rw [← hπ, he, map_one]
  rfl

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
