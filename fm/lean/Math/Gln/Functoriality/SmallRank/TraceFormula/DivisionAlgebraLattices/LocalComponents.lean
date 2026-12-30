import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.TwistedTraceData
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.MultiplicitySpace
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.LocalAlgebras
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
open scoped NumberField Matrix Topology Classical ENNReal NNReal InnerProductSpace
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ConjSelfDualComponents
open SimpleTraceFormula LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormula.GlobalJacquetLanglandsLemmas SimpleTraceFormula.SmoothConvolutionOperator
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  {i : G →* H}
def Eqv (π : UnitaryContinuousRep H) (i : G →* H) (V : Submodule ℂ π.E) (ρ : Rp G) : Prop := ρ.Good ∧
  ∃ φ : ρ.Y →ₗ[ℂ] π.E, φ ≠ 0 ∧ (∀ y, φ y ∈ V) ∧ ∀ g y, φ (ρ.π g y) = π.ρ (i g) (φ y)
theorem iso_adm (P : TotallyDisconnectedFactor H G i) {π : UnitaryContinuousRep H} {V} (hV : π.IrrSub V) {ρ ρ' : Rp G} (ha : Admis ρ.π) (h : Eqv π i V ρ)
    (h' : Eqv π i V ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨K, f⟩ := P.fl
  obtain ⟨hρ, φ, h0, hm, hφ⟩ := h
  obtain ⟨hρ', φ', h0', hm', hφ'⟩ := h'
  let ψ : K → ρ.Y →ₗ[ℂ] π.E := fun a => (π.L (K.subtype a)).toLinearMap ∘ₗ φ
  have hψ : ∀ a g y, ψ a (ρ.π g y) = (π.comp i f.c2).ρ g (ψ a y) := fun a g y => by
    change π.ρ _ (φ _) = π.ρ (i g) (π.ρ _ _)
    rw [hφ, ← π.mul, ← π.mul, f.comm]
  obtain ⟨y', hy⟩ := not_forall.1 fun e => h0' (LinearMap.ext e)
  by_contra n
  exact hy (inner_self_eq_zero.1 (dense f.toGen2 hV h0 hm hφ (innerSL ℂ (φ' y')) 0 (fun a y => by_contra fun ne =>
    n (iso_of_pair P.lg hρ ha hρ' (π.comp i f.c2) (ψ a) φ' (hψ a) hφ' ne)) _ (hm' y')))
end abs
section iso
variable {G : Type} [Group G] {ρ ρ' ρ'' : Rp G}
theorem iso_symm (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun g y => e.injective (by simp [he])⟩
theorem iso_trans (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (h' : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ'') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun g y => by simp [he, he']⟩
theorem iso_good [TopologicalSpace G] (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (g : ρ.Good) : ρ'.Good := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun y => ?_, ?_, fun W hW => ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective y
    simpa only [← he, e.injective.eq_iff] using g.1 y
  · have := g.2.1; exact e.injective.nontrivial
  · rcases g.2.2 (W.comap e.toLinearMap) (fun h y hy => by
      show e _ ∈ W
      rw [he]; exact hW h _ hy) with b | b
    · refine .inl (eq_bot_iff.2 fun y hy => ?_)
      obtain ⟨y, rfl⟩ := e.surjective y
      have : y ∈ W.comap e.toLinearMap := hy
      rw [b] at this
      simp [show y = 0 from this]
    · refine .inr (eq_top_iff.2 fun y _ => ?_)
      obtain ⟨y, rfl⟩ := e.surjective y
      exact (b.ge trivial : y ∈ W.comap e.toLinearMap)
theorem iso_map (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') {V : Type} [AddCommGroup V] [Module ℂ V] (j : ρ.Y →ₗ[ℂ] V) (j0 : j ≠ 0) :
    ∃ j' : ρ'.Y →ₗ[ℂ] V, j' ≠ 0 ∧ (∀ y', ∃ y, j' y' = j y ∧ ∀ g, j' (ρ'.π g y') = j (ρ.π g y)) := by
  obtain ⟨e, he⟩ := h
  refine ⟨j ∘ₗ e.symm.toLinearMap, fun z => j0 (LinearMap.ext fun y => by simpa using DFunLike.congr_fun z (e y)),
    fun y' => ⟨e.symm y', rfl, fun g => ?_⟩⟩
  obtain ⟨y, rfl⟩ := e.surjective y'
  simp [← he]
end iso
section l2
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [IsTwoSidedHaarMeasure μ] {D : Set H} {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
  (hD : IsFundamentalDomain Γ D μ) (h : CuspRep Γ 𝒩 μ D σ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
  (ca : CompactApproximateIdentity (LC 𝒩 hD) μ) {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {i : G →* H}
def EmbedsEquivariantly (i : G →* H) (σ : Submodule ℂ (H → ℂ)) (ρ : Rp G) : Prop := ρ.Good ∧
  ∃ j : ρ.Y →ₗ[ℂ] (H → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧ ∀ g y, j (ρ.π g y) = rt (i g) (j y)
include h hΓ in
theorem EmbedsEquivariantly.eqv {ρ : Rp G} (a : EmbedsEquivariantly i σ ρ) : Eqv (LC 𝒩 hD) i (fwd (cuspidalL2Space_closed_invariant hD) σ) ρ := by
  obtain ⟨g, j, j0, jm, je⟩ := a
  obtain ⟨ψ, a, b, c⟩ := GlobalJacquetLanglandsLemmas.toH hD h hΓ j0 jm
  exact ⟨g, ψ, a, b, fun g y => c _ _ _ (je g y)⟩
include h hΓ ca in
theorem ex_adm (P : TotallyDisconnectedFactor H G i) : ∃ ρ : Rp G, Admis ρ.π ∧ EmbedsEquivariantly i σ ρ := by
  obtain ⟨K, f⟩ := P.fl
  obtain ⟨Y, _, _, τ, ad, ir, ⟨j, j0, jm, je⟩, -⟩ := (md hD h hΓ ca).loc f
  exact ⟨⟨Y, τ⟩, ad, ⟨ad.1, ir⟩, j, j0, jm, je⟩
include h hΓ ca in
theorem Eqv.eqF (P : TotallyDisconnectedFactor H G i) {ρ : Rp G} (a : Eqv (LC 𝒩 hD) i (fwd (cuspidalL2Space_closed_invariant hD) σ) ρ) : EmbedsEquivariantly i σ ρ := by
  obtain ⟨τ, ad, b⟩ := ex_adm hD h hΓ ca P
  have q := iso_adm P (CuspidalSpectrum.fwd_irr hD h hΓ) ad (b.eqv hD h hΓ) a
  obtain ⟨-, j, j0, jm, je⟩ := b
  obtain ⟨j', j0', k⟩ := iso_map q j j0
  refine ⟨a.1, j', j0', fun y => ?_, fun g y => ?_⟩
  · obtain ⟨y, e, -⟩ := k y; rw [e]; exact jm y
  · obtain ⟨y, e, e'⟩ := k y; rw [e, e', je]
include hΓ ca in
theorem unq (P : TotallyDisconnectedFactor H G i) {V} (hV : (LC 𝒩 hD).IrrSub V) {ρ ρ' : Rp G} (a : Eqv (LC 𝒩 hD) i V ρ)
    (a' : Eqv (LC 𝒩 hD) i V ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  have h := back_cusp (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD hΓ hV
  obtain ⟨τ, ad, b⟩ := ex_adm hD h hΓ ca P
  have c := b.eqv hD h hΓ
  rw [fwd_back _ hD hΓ hV.1] at c
  exact iso_trans (iso_symm (iso_adm P hV ad c a)) (iso_adm P hV ad c a')
end l2
section fr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} (Z : Fr E n 𝔅) (g : Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅))
abbrev jw (w : Pl E) : (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ →* g.H := g.j2.comp (Z.inc w)
include Z in
theorem locallyProfinite_localUnits (w : Pl E) : HasCompactOpenSubgroupBasis (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ := fun U hU => by
  have := (Sf.locallyCompactGroup_finiteAdelicUnits (E := E) (𝔅 := 𝔅)).toT2Space
  obtain ⟨J, o, c, s⟩ := Sf.locallyProfinite_finAdelicUnits (E := E) (𝔅 := 𝔅) (prW w ⁻¹' U) ((Z.cont w).continuousAt.preimage_mem_nhds (by simpa using hU))
  refine ⟨J.comap (Z.inc w), o.preimage (Z.inc_cont w), ?_, fun x hx => by simpa [Z.inc_self] using s hx⟩
  exact (Function.LeftInverse.isClosedEmbedding (Z.inc_self w) (Z.cont w) (Z.inc_cont w)).isCompact_preimage c
theorem e_j2 (x) : g.e (g.j2 x) = (1, x) := g.e.apply_symm_apply _
theorem e_j1 (x) : g.e (g.j1 x) = (x, 1) := g.e.apply_symm_apply _
theorem localUnits_placeDecomposition (w : Pl E) : TotallyDisconnectedFactor g.H (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ (jw Z g w) := by
  refine ⟨(g.e.symm.continuous.comp (continuous_const.prodMk continuous_id)).comp (Z.inc_cont w), locallyProfinite_localUnits Z w,
    (prW w).comp ((MonoidHom.snd _ _).comp g.e.toMulEquiv.toMonoidHom), (Z.cont w).comp g.e.continuous.snd,
    fun x => ?_, fun x y hx => g.e.injective ?_⟩
  · show prW w (g.e (g.j2 _)).2 = x
    rw [e_j2, Z.inc_self]
  · have hx : prW w (g.e x).2 = 1 := hx
    simp only [map_mul, MonoidHom.comp_apply, e_j2]
    refine Prod.ext (by simp) (Z.ext _ _ fun u => ?_)
    by_cases e : u = w
    · subst e; simp [hx]
    · simp [Z.inc_ne _ _ _ e]
theorem placeInclusion_placeProj {w : Pl E} {x : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅} (hx : ∀ u, u ≠ w → prW u x = 1) : Z.inc w (prW w x) = x :=
  Z.ext _ _ fun u => by
    by_cases e : u = w
    · subst e; rw [Z.inc_self]
    · rw [Z.inc_ne _ _ _ e, hx u e]
theorem isL2LocalComponent_iff {Y w} {ρ : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ} : IsL2LocalComponent g Y w ρ ↔ Eqv g.π (jw Z g w) Y ρ := by
  constructor
  · rintro ⟨s, i, j, j0, jN, jh⟩
    refine ⟨⟨s, i⟩, j, j0, jN, fun a y => ?_⟩
    have := jh (Z.inc w a) (fun u hu => Z.inc_ne w a u hu) y
    rw [Z.inc_self] at this
    rw [this, MonoidHom.comp_apply]
  · rintro ⟨⟨s, i⟩, j, j0, jN, jh⟩
    refine ⟨s, i, j, j0, jN, fun x hx y => ?_⟩
    rw [jh, MonoidHom.comp_apply, placeInclusion_placeProj Z hx]
end fr
end UnitaryBaseChange.ConjSelfDualComponents
