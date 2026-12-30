import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.CocompactLatticeData
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.HarmonicCochains
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.ConjugateRepresentation
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.TwistedTraceData
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.ComponentAtInfinity
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.CuspFormsFromIsobaric
section
open scoped NumberField Matrix Topology Classical ENNReal NNReal InnerProductSpace
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ConjSelfDualComponents
open SimpleTraceFormula LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormula.GlobalJacquetLanglandsLemmas
section abs
variable {H : Type} [Group H] [TopologicalSpace H] {π : UnitaryContinuousRep H}
theorem Eqv.iso {G : Type} [Group G] [TopologicalSpace G] {i : G →* H} {V} {ρ ρ' : Rp G} (a : Eqv π i V ρ)
    (q : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : Eqv π i V ρ' := by
  obtain ⟨gd, j, j0, jm, je⟩ := a
  obtain ⟨j', j0', k⟩ := iso_map q j j0
  refine ⟨iso_good q gd, j', j0', fun y => ?_, fun g y => ?_⟩
  · obtain ⟨y, e, -⟩ := k y; rw [e]; exact jm y
  · obtain ⟨y, e, e'⟩ := k y; rw [e, e', je]
theorem Eqv.of_not_orth {G : Type} [Group G] [TopologicalSpace G] {i : G →* H} {V V'} {ρ : Rp G} (a : Eqv π i V ρ)
    (hV : π.IrrSub V) (hV' : π.IsClosedInvariant V') (n : ¬ V' ⟂ V) : Eqv π i V' ρ := by
  obtain ⟨gd, j, j0, jm, je⟩ := a
  haveI := hV'.hop
  let P := V'.starProjection
  have inj : V ⊓ LinearMap.ker P.toLinearMap = ⊥ := (hV.2.2 _ inf_le_left ⟨hV.1.1.inter (ContinuousLinearMap.isClosed_ker P),
    fun g x hx => ⟨hV.1.2 g x hx.1, by
      show P _ = 0
      rw [hV'.proj, show P x = 0 from hx.2, map_zero]⟩⟩).resolve_right fun e => n (Submodule.IsOrtho.symm fun x hx => by
    have : P x = 0 := (e.ge hx).2
    exact (Submodule.starProjection_apply_eq_zero_iff V').1 this)
  refine ⟨gd, P.toLinearMap ∘ₗ j, fun z => j0 (LinearMap.ext fun y => ?_), fun y => V'.starProjection_apply_mem _,
    fun g y => ?_⟩
  · exact (Submodule.mem_bot ℂ).1 (inj.le ⟨jm y, DFunLike.congr_fun z y⟩)
  · show P _ = π.ρ _ (P _)
    rw [je, hV'.proj]
theorem irr_map {V} (hV : π.IrrSub V) (I : π.E ≃ₗᵢ[ℂ] π.E) (θ : H ≃ₜ* H) (h : ∀ g v, I (π.ρ (θ g) v) = π.ρ g (I v)) :
    π.IrrSub (V.map I.toLinearEquiv.toLinearMap) := by
  have m : ∀ (W : Submodule ℂ π.E) x, x ∈ W.map I.toLinearEquiv.toLinearMap ↔ I.symm x ∈ W := fun W x =>
    ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx => ⟨_, hx, I.apply_symm_apply x⟩⟩
  refine ⟨⟨?_, ?_⟩, fun e => hV.2.1 (eq_bot_iff.2 fun x hx => ?_), fun W le ci => ?_⟩
  · rw [show ((V.map I.toLinearEquiv.toLinearMap : Submodule ℂ π.E) : Set π.E) = I.symm ⁻¹' V from Set.ext (m V)]
    exact hV.1.1.preimage I.symm.continuous
  · rintro g _ ⟨y, hy, rfl⟩
    exact ⟨_, hV.1.2 (θ g) y hy, h g y⟩
  · have : I x = 0 := (Submodule.mem_bot ℂ).1 (e.le ⟨x, hx, rfl⟩)
    simpa using this
  · rcases hV.2.2 (W.comap I.toLinearEquiv.toLinearMap) (fun x hx => by simpa using (m V _).1 (le hx))
      ⟨ci.1.preimage I.continuous, fun g x hx => by
        obtain ⟨g, rfl⟩ := θ.surjective g
        show I _ ∈ W
        rw [h]; exact ci.2 g _ hx⟩ with e | e
    · refine .inl (eq_bot_iff.2 fun x hx => ?_)
      have : I.symm x ∈ W.comap I.toLinearEquiv.toLinearMap := by simpa using hx
      rw [e] at this
      simpa using this
    · refine .inr (le_antisymm le ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact (e.ge hy :)
theorem Eqv.tw {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] {i : G →* H} {i' : G' →* H} {V : Submodule ℂ π.E} {ρ : Rp G'}
    (t : G →* G') (gd : Rp.Good ⟨ρ.Y, ρ.π.comp t⟩) (j : ρ.Y →ₗ[ℂ] π.E) (j0 : j ≠ 0) (jm : ∀ y, j y ∈ V)
    (je : ∀ g y, j (ρ.π g y) = π.ρ (i' g) (j y)) (I : π.E ≃ₗᵢ[ℂ] π.E)
    (h : ∀ b v, I (π.ρ (i' (t b)) v) = π.ρ (i b) (I v)) :
    Eqv π i (V.map I.toLinearEquiv.toLinearMap) ⟨ρ.Y, ρ.π.comp t⟩ :=
  ⟨gd, I.toLinearEquiv.toLinearMap ∘ₗ j,
    fun z => j0 (LinearMap.ext fun y => I.injective ((DFunLike.congr_fun z y).trans (map_zero I).symm)),
    fun y => ⟨_, jm y, rfl⟩, fun b y => (congrArg I (je (t b) y)).trans (h b _)⟩
end abs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} (Z : Fr E n 𝔅)
variable {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
include Z in
theorem placeProj_starInv_eq_one_of_ne {w u : Pl E} (h : cP w = u) {x : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅} (hx : ∀ t, t ≠ w → prW t x = 1) (t) (ht : t ≠ u) :
    prW t (thF x) = 1 := by
  rw [← placeInclusion_placeProj Z hx]
  show prW t (star _)⁻¹ = 1
  rw [map_inv, LocB.star_inc Z w _ t (h ▸ ht), inv_one]
theorem finiteStarInv_involutive (x : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅) : thF (thF x) = x := by
  show (star (star x)⁻¹)⁻¹ = x
  rw [star_inv, inv_inv, star_star]
theorem placeInclusion_localStarInv {w u : Pl E} (h : cP w = u) (a) : Z.inc u (thW Z w u a) = thF (Z.inc w a) :=
  placeInclusion_placeProj Z (placeProj_starInv_eq_one_of_ne Z h (Z.inc_ne w a))
theorem good_starInvTwist {w u : Pl E} (h : cP w = u) {ρ : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 u)ˣ} (g : ρ.Good) : (thR Z w ρ).Good := by
  refine good_comp ρ _ ((Z.cont u).comp ((Sf.star_cont_HF.comp (Z.inc_cont w)).inv)) (fun y => ⟨thW Z u w y, ?_⟩) g
  show prW u (thF (Z.inc w _)) = y
  rw [placeInclusion_localStarInv Z (h ▸ AutomorphyLiftingStatement.cPl_cPl w), finiteStarInv_involutive, Z.inc_self]
theorem moduleLocalComponent_iff {M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)} {N w} {ρ : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ} : IsUnitsLocalComponent M N w ρ ↔ ρ.Good ∧ ∃ j : ρ.Y →ₗ[ℂ] M.Y, j ≠ 0 ∧
    (∀ y, j y ∈ N) ∧ ∀ a y, j (ρ.π a y) = M.π (Z.inc w a) (j y) :=
  (LocB.localComponent_units_iff_occurs Z M N w ρ).trans ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨a, c⟩ => ⟨a.1, a.2, c⟩⟩
include Z in
theorem moduleLocalComponent_of_iso {M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)} {N w} {ρ ρ' : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ} (a : IsUnitsLocalComponent M N w ρ) (q : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') :
    IsUnitsLocalComponent M N w ρ' := by
  obtain ⟨gd, j, j0, jm, je⟩ := (moduleLocalComponent_iff Z).1 a
  obtain ⟨j', j0', k⟩ := iso_map q j j0
  refine (moduleLocalComponent_iff Z).2 ⟨iso_good q gd, j', j0', fun y => ?_, fun g y => ?_⟩
  · obtain ⟨y, e, -⟩ := k y; rw [e]; exact jm y
  · obtain ⟨y, e, e'⟩ := k y; rw [e, e', je]
theorem moduleLocalComponent_starInvTwist {M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)} {N} (hN : IsIrreducibleSubrepresentation M N) {k} (hk : ThSt M N k) {y₀} (m0 : y₀ ∈ N) (k0 : k y₀ ≠ 0)
    {w u : Pl E} (h : cP w = u) {ρ : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 u)ˣ} (a : IsUnitsLocalComponent M N u ρ) : IsUnitsLocalComponent M N w (thR Z w ρ) := by
  obtain ⟨gd, j, j0, jm, je⟩ := (moduleLocalComponent_iff Z).1 a
  have inj := HarmonicDataCorrespondence.irr_inj hN k (fun x => (star x)⁻¹) (fun x y hy => (hk y hy).2 x) m0 k0
  refine (moduleLocalComponent_iff Z).2 ⟨good_starInvTwist Z h gd, k ∘ₗ j, fun z => j0 (LinearMap.ext fun y => inj _ (jm y) (DFunLike.congr_fun z y)),
    fun y => (hk _ (jm y)).1, fun b y => ?_⟩
  show k (j (ρ.π (thW Z w u b) y)) = M.π _ (k (j y))
  rw [je, (hk _ (jm y)).2, placeInclusion_localStarInv Z h]
  exact congrArg (fun t => M.π t (k (j y))) (finiteStarInv_involutive _)
variable {g : Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)} [LG A.ArchimedeanGLProduct] [LG (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)] {S : Sym A.ArchimedeanGLProduct A' ι κ} {w₀ : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct}
theorem isL2LocalComponent_map_starInvTwist (ht : g.Th S s₀ fun y => (star y)⁻¹) {I₀} (hI : IsCompositionOperator g.𝒩 g.hD g.θ I₀) {Y} {w u : Pl E} (h : cP w = u)
    {ρ : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 u)ˣ} (a : IsL2LocalComponent g Y u ρ) : IsL2LocalComponent g (Y.map I₀.toLinearEquiv.toLinearMap) w (thR Z w ρ) := by
  obtain ⟨gd, j, j0, jm, je⟩ := (isL2LocalComponent_iff Z g).1 a
  have e : ∀ x, g.θ (g.j2 x) = g.j2 (thF x) := fun x => g.e.injective (by
    rw [ht.1, e_j2, e_j2]; simp [thF])
  rw [isL2LocalComponent_iff Z g]
  refine Eqv.tw (thW Z w u) (good_starInvTwist Z h gd) j j0 jm je I₀ fun b v => ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, placeInclusion_localStarInv Z h, ← e]
  exact hI.int _ v
variable {M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y} (h : IsHarm g w₀ s₀ M i I)
include h Z
theorem emb_loc {N Y} (hE : EmbedsInCochains₃ g M i N Y) {w} {ρ : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ} (a : IsUnitsLocalComponent M N w ρ) : IsL2LocalComponent g Y w ρ := by
  obtain ⟨gd, j, j0, jm, je⟩ := (moduleLocalComponent_iff Z).1 a
  obtain ⟨e, he⟩ := hE
  obtain ⟨y₀, y0⟩ := DFunLike.ne_iff.1 j0
  have : i (e (j y₀)) ≠ 0 := fun z => y0 ((he _ (jm y₀)).2.1 (h.inj (z.trans (map_zero i).symm)))
  obtain ⟨p, hp⟩ := Function.ne_iff.1 this
  refine (isL2LocalComponent_iff Z g).2 ⟨gd, LinearMap.proj p ∘ₗ i ∘ₗ e ∘ₗ j, fun z => hp (DFunLike.congr_fun z y₀),
    fun y => (FlathDecompositionLemmas.mem_part g).1 (he _ (jm y)).1 p, fun b y => ?_⟩
  show i (e (j _)) p = g.π.ρ (g.j2 (Z.inc w b)) (i (e (j y)) p)
  rw [je, (he _ (jm y)).2.2, h.eqv]
end UnitaryBaseChange.ConjSelfDualComponents
end
end
section
open scoped NumberField Matrix Topology Classical ENNReal NNReal InnerProductSpace
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ConjSelfDualComponents
open SimpleTraceFormula LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormula.GlobalJacquetLanglandsLemmas
theorem isArchComponent_of_ueq {G Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group Gf] [TopologicalSpace Gf]
    [MeasurableSpace Gf] [LG Gf] {g : Glob G Gf} {X X' : URep G} {Y} (q : UEq X X') (h : IsArchComponent g X' Y) : IsArchComponent g X Y := by
  obtain ⟨e, he⟩ := q
  obtain ⟨T, m, T0, z⟩ := h
  refine ⟨T ∘L e.toContinuousLinearEquiv.toContinuousLinearMap, fun a u => ?_, fun c => T0 (ContinuousLinearMap.ext fun u => ?_),
    fun u => z _⟩
  · show T (e _) = g.π.ρ _ (T (e u))
    rw [he]; exact m a _
  · simpa using DFunLike.congr_fun c (e.symm u)
theorem correspondenceFromDictionary_holds : CorrespondenceFromDictionary := by
  intro hSoft hLOC hFLA hS hC hJ hA hMS hH2 E _ _ _ n B _ _ _ _ _ A Z hs hne hE hn _ A' ι κ δ _ _ _ _ _ _ _ _ _ S w₀ g s₀
    II ht D M i I h
  have f := sf Z hs hn
  haveI := Sf.locallyCompactGroup_finiteAdelicUnits (E := E) (𝔅 := B)
  have lg := Sf.locallyProfinite_finAdelicUnits (E := E) (𝔅 := B)
  have loc := (hLOC hSoft E n B A Z hE hn).2 M
  have uq : ∀ {Y w} {ρ ρ' : Rp (UnitaryBaseChange.LocalisedAlgebra B w)ˣ}, g.π.IrrSub Y → IsL2LocalComponent g Y w ρ → IsL2LocalComponent g Y w ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
    fun {Y w ρ ρ'} hY a b => by
      letI : MeasurableSpace (UnitaryBaseChange.LocalisedAlgebra B w)ˣ := borel _
      haveI := f.lgw w
      exact unq g.hD g.disc g.compactApproximateIdentity₂ (localUnits_placeDecomposition Z g w) hY ((isL2LocalComponent_iff Z g).1 a) ((isL2LocalComponent_iff Z g).1 b)
  have le : ∀ {Y N w} {ρ : Rp (UnitaryBaseChange.LocalisedAlgebra B w)ˣ}, g.π.IrrSub Y → IsIrreducibleSubrepresentation M N → EmbedsInCochains₃ g M i N Y → IsL2LocalComponent g Y w ρ → IsUnitsLocalComponent M N w ρ :=
    fun {Y N w ρ} hY hN e a => by
      obtain ⟨ρ', b, -⟩ := (loc N h.hm hN w).1
      exact moduleLocalComponent_of_iso Z b (uq hY (emb_loc Z h e b) a)
  have nS : ∀ {w}, w ∉ Z.SB → cP w ∉ Z.SB := fun {w} hw m => hw (AutomorphyLiftingStatement.cPl_cPl w ▸ (Z.Conj_ne_and_conj_mem _ m).2)
  have ty : ∀ {Y N}, EmbedsInCochains₃ g M i N Y → HasJacquetLanglandsSupercuspidalType Z M N → ∃ w ∈ Z.SB, ∃ ρ σ, IsL2LocalComponent g Y w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ := by
    rintro Y N e (t | ⟨w, hw, ρ, σ, a, b⟩)
    · exact absurd t hne.ne_empty
    · exact ⟨w, hw, ρ, σ, emb_loc Z h e a, b⟩
  have ar : ∀ {Y Pi X}, g.π.IrrSub Y → HasSameLocalComponents Z hs g Y Pi → IsArchComponent g X Y → UnitaryTraceComparison.ArchGL (tA hs) Pi X := by
    rintro Y Pi X hY ⟨-, -, X₀, a, μ, D, b, c, d⟩ o
    obtain ⟨e, he⟩ := FlathDecompositionLemmas.isArchComponent_unique g lg hY o a
    exact ⟨μ, D, b, c, d.iso e he⟩
  have arb := fun Pi X => hA hMS hH2 E (2 * n + 1) B (tA hs) Pi X (by omega)
  refine ⟨fun Y Pi => g.π.IrrSub Y ∧ Pi.Unitary ∧ HasSameLocalComponents Z hs g Y Pi, fun Y hY N hN e t => ?_, fun Y Pi c => ⟨c.1, c.2.1⟩,
    fun Y Pi c N hN e => ⟨fun w hw => le c.1 hN e (c.2.2.1 w hw), fun w hw ρ σ a b => c.2.2.2.1 w hw ρ σ (emb_loc Z h e a) b⟩,
    fun Y Pi c N hN e ⟨k, hk, y, m, k0⟩ => ?_, fun Pi u cs sc => ?_,
    fun Y Pi c cs X o => (arb Pi X c.2.1 cs (ar c.1 c.2.2 o)).2.1, fun Y Y' Pi Pi' a c c' cs cs' e e' X o => ?_,
    fun Y Pi c cs X o => (arb Pi X c.2.1 cs (ar c.1 c.2.2 o)).1⟩
  · obtain ⟨Pi, a, b⟩ := D.ex Y hY (ty e t)
    exact ⟨Pi, hY, a, b⟩
  · obtain ⟨Pi', -, a, b⟩ := hC E n B A Z hE hn Pi c.2.1
    refine a.1 (hS _ _ _ _ (Z.SB.finite_toSet.eventually_cofinite_notMem.mono fun w hw => iso_isoOfPullbackFstId Z hw ?_))
    exact iso_trans (b w _ hw (nS hw) rfl) ((loc N h.hm hN w).2 _ _
      (moduleLocalComponent_starInvTwist Z hN hk m k0 rfl (le c.1 hN e (c.2.2.1 _ (nS hw)))) (le c.1 hN e (c.2.2.1 w hw)))
  · obtain ⟨Y, hY, r, t⟩ := D.surj Pi (ConjugateCoefficientVector.centralExponent_zero_of_isConjugateSelfDual cs) sc
    have tA : ∀ w ∈ Z.SB, ∃ ρ σ, IsL2LocalComponent g Y w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ := fun w hw => let ⟨ρ, a, b⟩ := t w hw; ⟨ρ, _, a, b⟩
    obtain ⟨w₁, hw₁⟩ := hne
    refine ⟨Y, ⟨hY, u, r⟩, fun N hN e w hw => ?_, fun I₀ hI z hz => ?_, fun Y' hY' ne => by_contra fun no => ne ?_,
      fun Y' N hY' hN e r' t' => (D.uniq Y Y' hY hY' tA (ty e t') fun w hw => ⟨_, r.1 w hw, emb_loc Z h e (r'.1 w hw)⟩).symm⟩
    · obtain ⟨ρ, a, b⟩ := t w hw
      exact ⟨ρ, le hY hN e a, b⟩
    · obtain ⟨Pi', -, a, b⟩ := hC E n B A Z hE hn Pi u
      obtain rfl := a.2 cs
      obtain ⟨ρ, c, d⟩ := t _ (Z.Conj_ne_and_conj_mem _ hw₁).2
      obtain ⟨σ, d'⟩ := hJ E n B A Z hE hn w₁ _ rfl hw₁ ρ _ d
      have := D.uniq Y _ hY (irr_map hY I₀ g.θ hI.int) tA ⟨w₁, hw₁, _, σ, isL2LocalComponent_map_starInvTwist Z ht hI rfl c, d'⟩ fun w hw =>
        ⟨_, r.1 w hw, (isL2LocalComponent_iff Z g).2 (((isL2LocalComponent_iff Z g).1 (isL2LocalComponent_map_starInvTwist Z ht hI rfl (r.1 _ (nS hw)))).iso
          (iso_symm (b w _ hw (nS hw) rfl)))⟩
      exact this.ge ⟨z, hz, rfl⟩
    · have k : ∀ {w} {ρ : Rp (UnitaryBaseChange.LocalisedAlgebra B w)ˣ}, IsL2LocalComponent g Y w ρ → IsL2LocalComponent g Y' w ρ := fun a =>
        (isL2LocalComponent_iff Z g).2 (((isL2LocalComponent_iff Z g).1 a).of_not_orth hY hY'.1 no)
      obtain ⟨ρ, σ, c, d⟩ := tA w₁ hw₁
      exact (D.uniq Y Y' hY hY' tA ⟨w₁, hw₁, ρ, σ, k c, d⟩ fun w hw => ⟨_, r.1 w hw, k (r.1 w hw)⟩).symm
  · obtain ⟨X', o', a'⟩ := c'.2.2.2.2
    exact isArchComponent_of_ueq ((arb Pi X c.2.1 cs (ar c.1 c.2.2 o)).2.2 Pi' X' c'.2.1 cs' a' fun τ => (e τ).2.trans (e' τ).2.symm) o'
end UnitaryBaseChange.ConjSelfDualComponents
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP cL cL_cont cL_cL' completionConj_embedding)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.JacquetLanglandsTwist
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {w u : Pl E}
def sB (h : cP w = u) : Fv E w →+ 𝔅 →+ LocalisedAlgebra 𝔅 u :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => cL h a ⊗ₜ[E] star b) fun b b' => by
    rw [star_add, TensorProduct.tmul_add]) fun a a' => by
    ext b; simp [TensorProduct.add_tmul]
def S (h : cP w = u) : LocalisedAlgebra 𝔅 w →+ LocalisedAlgebra 𝔅 u := TensorProduct.liftAddHom (sB h) fun r a b => by
  show cL h (r • a) ⊗ₜ[E] star b = cL h a ⊗ₜ[E] star (r • b)
  rw [star_smul, Algebra.smul_def, map_mul, TensorProduct.tmul_smul]
  have : cL h (algebraMap E (Fv E w) r) = algebraMap E (Fv E u) (star r) := completionConj_embedding h r
  rw [this, ← Algebra.smul_def, TensorProduct.smul_tmul']
theorem S_tmul (h : cP w = u) (a : Fv E w) (b : 𝔅) : S h (a ⊗ₜ[E] b) = cL h a ⊗ₜ[E] star b := rfl
theorem S_one (h : cP w = u) : S h (1 : LocalisedAlgebra 𝔅 w) = 1 := by
  rw [Algebra.TensorProduct.one_def, S_tmul, map_one, star_one]; rfl
theorem S_mul (h : cP w = u) (x y : LocalisedAlgebra 𝔅 w) : S h (x * y) = S h y * S h x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, mul_add, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [add_mul, mul_add, map_add, hy, hy']
    | tmul a' b' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, S_tmul, S_tmul, S_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_mul,
        star_mul, mul_comm]
theorem S_smul (h : cP w = u) (a : Fv E w) (x : LocalisedAlgebra 𝔅 w) : S h (a • x) = cL h a • S h x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [smul_add, map_add, hx, hx']
  | tmul a' b => rw [TensorProduct.smul_tmul', S_tmul, S_tmul, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
theorem S_pow (h : cP w = u) (x : LocalisedAlgebra 𝔅 w) (k : ℕ) : S h (x ^ k) = S h x ^ k := by
  induction k with
  | zero => simp [S_one]
  | succ k i => rw [pow_succ', S_mul, i, pow_succ]
theorem S_aeval (h : cP w = u) (x : LocalisedAlgebra 𝔅 w) (P : (Fv E w)[X]) :
    aeval (S h x) (P.map (cL h)) = S h (aeval x P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial k a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, S_smul, S_pow]
theorem ev_star (h : cP w = u) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : DefiniteUnitaryGroup.ev u (star a) = cL h (DefiniteUnitaryGroup.ev w a) := DefiniteUnitaryGroup.c_apply _ h a
theorem map_ev_star (h : cP w = u) (X : FiniteAdelicAlgebra E 𝔅) :
    Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev u) (AlgHom.id E 𝔅) (star X) =
      S h (Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id E 𝔅) X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [star_add, map_add, hx, hy]
  | tmul a b =>
    rw [TensorProduct.star_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, S_tmul, ev_star h]; rfl
theorem placeProj_star_val (h : cP w = u) (X : FiniteAdelicUnits₃ E 𝔅) : (prW u (star X)).val = S h (prW w X).val := map_ev_star h X.val
theorem localStarInv_val (Z : Fr E n 𝔅) (h : cP w = u) (g : (LocalisedAlgebra 𝔅 w)ˣ) : (ConjSelfDualComponents.thW Z w u g).val = S h (g⁻¹).val := by
  rw [← Z.inc_self w g⁻¹, ← placeProj_star_val h, map_inv, star_inv, map_inv]
  rfl
section min
variable (hd : ∀ x : LocalisedAlgebra 𝔅 w, x ≠ 0 → IsUnit x) (hN : Nontrivial (LocalisedAlgebra 𝔅 w))
theorem dom (D : Type) [Ring D] [Nontrivial D] (hd : ∀ x : D, x ≠ 0 → IsUnit x) : IsDomain D :=
  have : NoZeroDivisors D := ⟨fun {a b} e => by
    by_cases ha : a = 0
    · exact .inl ha
    · exact .inr (((hd a ha).mul_right_eq_zero).1 e)⟩
  NoZeroDivisors.to_isDomain D
theorem minpoly_S (h : cP w = u) (h' : cP u = w) [Nontrivial (LocalisedAlgebra 𝔅 w)] [Nontrivial (LocalisedAlgebra 𝔅 u)]
    (hd : ∀ x : LocalisedAlgebra 𝔅 w, x ≠ 0 → IsUnit x) (x : LocalisedAlgebra 𝔅 w) :
    minpoly (Fv E u) (S h x) = (minpoly (Fv E w) x).map (cL h) := by
  have := dom _ hd
  let e : Fv E w ≃+* Fv E u := RingEquiv.ofRingHom (cL h) (cL h')
    (RingHom.ext fun a => cL_cL' h' h a) (RingHom.ext fun a => cL_cL' h h' a)
  have i : IsIntegral (Fv E w) x := Algebra.IsIntegral.isIntegral x
  have ir : Irreducible (minpoly (Fv E w) x) := minpoly.irreducible i
  have ir' : Irreducible ((minpoly (Fv E w) x).map (cL h)) :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).2 ir
  refine (minpoly.eq_of_irreducible_of_monic ir' ?_ ((minpoly.monic i).map _)).symm
  rw [S_aeval, minpoly.aeval, map_zero]
end min
end UnitaryBaseChange.JacquetLanglandsTwist
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP cL cL_cont cL_cL')
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.JacquetLanglandsTwist
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {w u : Pl E}
theorem exists_place_not_mem_ramified (Z : Fr E n 𝔅) : ∃ w, w ∉ Z.SB := Infinite.exists_notMem_finset Z.SB
theorem fr_dim (Z : Fr E n 𝔅) : Module.finrank E 𝔅 = (2 * n + 1) ^ 2 := by
  obtain ⟨w, h⟩ := exists_place_not_mem_ramified Z
  have e := (Z.ψ w h).toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_matrix] at e
  simpa [sq] using e
theorem fr_cen (Z : Fr E n 𝔅) : Algebra.IsCentral E 𝔅 := by
  obtain ⟨w, h⟩ := exists_place_not_mem_ramified Z
  have c : Algebra.IsCentral (Fv E w) (LocalisedAlgebra 𝔅 w) := Algebra.IsCentral.of_algEquiv _ _ _ (Z.ψ w h).symm
  refine ⟨fun x hx => ?_⟩
  have hm : (1 : Fv E w) ⊗ₜ[E] x ∈ Subalgebra.center (Fv E w) (LocalisedAlgebra 𝔅 w) := Subalgebra.mem_center_iff.2 fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [add_mul, mul_add, ha, hb]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, (Subalgebra.mem_center_iff.1 hx) b]
  obtain ⟨l, hl⟩ := Algebra.mem_bot.1 (c.out hm)
  by_contra hb
  have hb' : x ∉ Submodule.span E {(1 : 𝔅)} := fun m => hb (by
    obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 m
    exact Algebra.mem_bot.2 ⟨e, Algebra.algebraMap_eq_smul_one e⟩)
  obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem hb'
  have f0 : f 1 = 0 := f2 (Submodule.mem_span_singleton_self 1)
  have hl' : l ⊗ₜ[E] (1 : 𝔅) = (1 : Fv E w) ⊗ₜ[E] x := hl
  have := congrArg (fun t => TensorProduct.rid E (Fv E w) (LinearMap.lTensor (Fv E w) f t)) hl'
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, f0, zero_smul] at this
  exact f1 (by simpa using this.symm)
theorem isCentral_localisedAlgebra (Z : Fr E n 𝔅) (w : Pl E) : Algebra.IsCentral (Fv E w) (LocalisedAlgebra 𝔅 w) := by
  have c := fr_cen Z
  refine ⟨fun x hx => ?_⟩
  have m : x ∈ Subalgebra.centralizer E
      ((Algebra.TensorProduct.includeRight : 𝔅 →ₐ[E] Fv E w ⊗[E] 𝔅).range : Set (Fv E w ⊗[E] 𝔅)) :=
    (Subalgebra.mem_centralizer_iff E).2 fun y _ => Subalgebra.mem_center_iff.1 hx y
  rw [Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct E (Fv E w) 𝔅] at m
  obtain ⟨t, rfl⟩ := m
  have : ∀ t : Fv E w ⊗[E] Subalgebra.center E 𝔅, ∃ l : Fv E w,
      Algebra.TensorProduct.map (AlgHom.id E (Fv E w)) (Subalgebra.center E 𝔅).val t = l ⊗ₜ[E] (1 : 𝔅) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨l, hl⟩ := ha
      obtain ⟨m, hm⟩ := hb
      exact ⟨l + m, by rw [map_add, hl, hm, TensorProduct.add_tmul]⟩
    | tmul a b =>
      obtain ⟨e, he⟩ := Algebra.mem_bot.1 (c.out b.2)
      refine ⟨e • a, ?_⟩
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.coe_val, ← he, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
  obtain ⟨l, hl⟩ := this t
  exact Algebra.mem_bot.2 ⟨l, hl.symm⟩
section grp
variable {N : ℕ}
def cG (h : cP w = u) : GLv (Fin N) w →* GLv (Fin N) u := GeneralLinearGroup.map (cL h)
theorem cG_val (h : cP w = u) (g : GLv (Fin N) w) : (cG h g).val = g.val.map (cL h) := rfl
theorem cG_cG (h : cP w = u) (h' : cP u = w) (g : GLv (Fin N) w) : cG h' (cG h g) = g :=
  Units.ext (Matrix.ext fun a b => cL_cL' h h' _)
def ConjTransposeInvHom (h : cP w = u) : GLv (Fin N) w →* GLv (Fin N) u := AutomorphicRepresentationsGL.Red.it.comp (cG h)
theorem conjTransposeInv_apply (h : cP w = u) (g : GLv (Fin N) w) (a b) : (ConjTransposeInvHom h g).val a b = cL h ((g⁻¹).val b a) := by
  show ((cG h g)⁻¹).val b a = _
  rw [← map_inv]; rfl
theorem Ph_Ph_eq_self (h : cP w = u) (h' : cP u = w) (g : GLv (Fin N) w) : ConjTransposeInvHom h' (ConjTransposeInvHom h g) = g := by
  have : (ConjTransposeInvHom h g)⁻¹ = ConjTransposeInvHom h g⁻¹ := (map_inv _ _).symm
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [conjTransposeInv_apply, this, conjTransposeInv_apply, inv_inv, cL_cL' h h']
theorem continuous_conjTransposeInv (h : cP w = u) : Continuous (ConjTransposeInvHom (N := N) h) := AutomorphicRepresentationsGL.Red.continuous_invTranspose₃.comp (SymplecticTransfer.glMap_cont (cL_cont h))
def PhE (h : cP w = u) (h' : cP u = w) : GLv (Fin N) w ≃ₜ* GLv (Fin N) u where
  toFun := ConjTransposeInvHom h
  invFun := ConjTransposeInvHom h'
  left_inv := Ph_Ph_eq_self h h'
  right_inv := Ph_Ph_eq_self h' h
  map_mul' := map_mul _
  continuous_toFun := continuous_conjTransposeInv h
  continuous_invFun := continuous_conjTransposeInv h'
theorem Ph_mem_radGL (h' : cP u = w) {wt : Fin N → ℤ} {t : GLv (Fin N) u} (ht : t ∈ SymplecticTransfer.unipotentRadicalGL (-wt) (Fv E u)) :
    ConjTransposeInvHom h' t ∈ SymplecticTransfer.unipotentRadicalGL wt (Fv E w) := SymplecticTransfer.mem_unipotentRadicalGL.2 fun a b l => by
  rw [conjTransposeInv_apply, SymplecticTransfer.mem_unipotentRadicalGL.1 (inv_mem ht) b a (by simpa using l)]
  by_cases e : a = b
  · subst e; simp
  · simp [e, Ne.symm e]
theorem charpoly_Ph (h : cP w = u) (g : GLv (Fin N) w) :
    (ConjTransposeInvHom h g).val.charpoly = (g⁻¹).val.charpoly.map (cL h) := by
  show ((cG h g)⁻¹).valᵀ.charpoly = _
  rw [Matrix.charpoly_transpose, ← map_inv, cG_val, Matrix.charpoly_map]
def dT (h : cP w = u) (σ : Rp (GLv (Fin N) u)) : Rp (GLv (Fin N) w) := ⟨σ.Y, σ.π.comp (ConjTransposeInvHom h)⟩
theorem SC_dT_of_SC (h : cP w = u) (h' : cP u = w) {σ : Rp (GLv (Fin N) u)} (c : AutomorphicRepresentationsGL.SC σ) : AutomorphicRepresentationsGL.SC (dT h σ) := by
  have e : ∀ g, σ.π (ConjTransposeInvHom h (ConjTransposeInvHom h' g)) = σ.π g := fun g => by rw [Ph_Ph_eq_self h' h]
  refine ⟨c.1, ⟨fun y => (c.2.1.1 y).preimage (continuous_conjTransposeInv h), c.2.1.2.1, fun W hW => c.2.1.2.2 W fun g y hy => ?_⟩,
    fun a ⟨b, hb⟩ y => ?_⟩
  · have := hW (ConjTransposeInvHom h' g) y hy
    rwa [show (dT h σ).π (ConjTransposeInvHom h' g) = σ.π g from e g] at this
  · have m : y ∈ SymplecticTransfer.LB.cv σ.π (SymplecticTransfer.unipotentRadicalGL (-fun i => if i ≤ a then (1 : ℤ) else 0) (Fv E u)) :=
      (AutomorphicRepresentationsGL.Red.cusp_fin c.2.2 (-fun i => if i ≤ a then (1 : ℤ) else 0) trivial fun e => by
        simpa [hb.not_ge] using e a b trivial).ge Submodule.mem_top
    refine Submodule.span_mono ?_ m
    rintro _ ⟨t, ht, ξ, rfl⟩
    exact ⟨ConjTransposeInvHom h' t, Ph_mem_radGL h' ht, ξ, by rw [show (dT h σ).π (ConjTransposeInvHom h' t) = σ.π t from e t]; rfl⟩
end grp
theorem match_conjTransposeInv (Z : Fr E n 𝔅) (h : cP w = u) (h' : cP u = w) (hw : w ∈ Z.SB) (hu : u ∈ Z.SB)
    {g : GLv (Fin (2 * n + 1)) w} {g' : (LocalisedAlgebra 𝔅 w)ˣ} (m : DefiniteUnitaryGroup.Match g g') :
    DefiniteUnitaryGroup.Match (ConjTransposeInvHom h g) (ConjSelfDualComponents.thW Z w u g') := by
  have dw : Module.finrank (Fv E w) (LocalisedAlgebra 𝔅 w) = (2 * n + 1) ^ 2 := by rw [Module.finrank_baseChange, fr_dim Z]
  have du : Module.finrank (Fv E u) (LocalisedAlgebra 𝔅 u) = (2 * n + 1) ^ 2 := by rw [Module.finrank_baseChange, fr_dim Z]
  have : Nontrivial (LocalisedAlgebra 𝔅 w) := Module.nontrivial_of_finrank_pos (R := Fv E w) (by rw [dw]; positivity)
  have : Nontrivial (LocalisedAlgebra 𝔅 u) := Module.nontrivial_of_finrank_pos (R := Fv E u) (by rw [du]; positivity)
  have : IsModuleTopology (Fv E w) (LocalisedAlgebra 𝔅 w) := ⟨rfl⟩
  have : IsModuleTopology (Fv E u) (LocalisedAlgebra 𝔅 u) := ⟨rfl⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, mw, mi, -⟩ :=
    SimpleTraceFormula.div E w (2 * n + 1) (LocalisedAlgebra 𝔅 w) (by omega) (Z.div w hw) (isCentral_localisedAlgebra Z w) dw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, mu, -⟩ :=
    SimpleTraceFormula.div E u (2 * n + 1) (LocalisedAlgebra 𝔅 u) (by omega) (Z.div u hu) (isCentral_localisedAlgebra Z u) du
  obtain ⟨e1, e2⟩ := (mw _ _).1 (mi g g' m).2.1
  refine (mu _ _).2 ⟨?_, ?_⟩
  · show (minpoly (Fv E u) (ConjSelfDualComponents.thW Z w u g').val).natDegree = _
    rw [localStarInv_val Z h, minpoly_S h h' (Z.div w hw), Polynomial.natDegree_map]
    exact e1
  · rw [charpoly_Ph, e2, localStarInv_val Z h, minpoly_S h h' (Z.div w hw)]
end UnitaryBaseChange.JacquetLanglandsTwist
namespace UnitaryBaseChange.ConjSelfDualComponents
theorem jlt : TwistPreservesJacquetLanglands := by
  intro E _ _ _ n 𝔅 _ _ _ _ _ A Z _ _ w u h hw ρ σ hJ
  obtain ⟨hs, d, r, ⟨e, he⟩, a, ha, hc⟩ := hJ
  have h' : UnitaryLift.cP u = w := by rw [← h]; exact AutomorphyLiftingStatement.cPl_cPl w
  have hu : u ∈ Z.SB := h ▸ (Z.Conj_ne_and_conj_mem w hw).2
  refine ⟨JacquetLanglandsTwist.dT h σ, JacquetLanglandsTwist.SC_dT_of_SC h h' hs, d, r.comp (thW Z w u), ⟨e, fun g y => he _ y⟩, a, ha, fun g g' m => ?_⟩
  have := DefiniteUnitaryGroup.HasChar.tr (σ' := JacquetLanglandsTwist.dT h σ) (JacquetLanglandsTwist.PhE h h').symm (RingEquiv.refl ℂ) (AddEquiv.refl _) (fun _ _ => rfl)
    (Filter.Eventually.of_forall fun k y => by
      show σ.π (JacquetLanglandsTwist.ConjTransposeInvHom h (JacquetLanglandsTwist.ConjTransposeInvHom h' k)) y = σ.π k y
      rw [JacquetLanglandsTwist.Ph_Ph_eq_self h' h]) (g' := g) (c := 1) (fun y => by simp; rfl) (hc _ _ (JacquetLanglandsTwist.match_conjTransposeInv Z h h' hw hu m))
  simpa using this
end UnitaryBaseChange.ConjSelfDualComponents
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open SimpleTraceFormula
namespace HarmonicDataCorrespondence
open UnitaryBaseChange.FlathDecompositionLemmas UnitaryBaseChange.ConjSelfDualComponents
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅}
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
theorem exists_harmonic_data_of_correspondence [LG A.ArchimedeanGLProduct] [LG (FiniteAdelicUnits₃ E 𝔅)] (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicUnits₃ E 𝔅)) (fa : FiniteLevelHarmonicStatement) (l : AlgebraicWeight A) (S : Sym A.ArchimedeanGLProduct A' ι κ)
    (w : S.CoefficientSystem δ) (g : Glob A.ArchimedeanGLProduct (FiniteAdelicUnits₃ E 𝔅)) (s₀ : A.ArchimedeanGLProduct) (sa : GeneralLinearSymmetricSpaceData l.ξ S w) (sw : ArchimedeanWeightProperties (fun i => l.a (A.φ i)) S w)
    (st : TwistedSetting A g S w s₀ fun i x => (l.ξ i x).trace) (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E 𝔅)) (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E))
    (I : Module.End ℂ M.Y) (h : IsHarm g w s₀ M i I)
    (cor : Submodule ℂ g.π.E → Cusp E (Fin (2 * n + 1)) → Prop) (br : HarmonicCuspCorrespondence Z g M i cor) :
    ∃ m s, UnitsSideCuspidalDecomposition Z l.a M I m s ∧ (l.a = 0 → m ≤ 2 ^ ((2 * n + 1) * Fintype.card A.I)) := by
  obtain ⟨F1, F2, F3⟩ := fa _ _ _ _ _ _ g S w lg sa.II s₀ _ st.th M i I h
  have noZ : ∀ {N} {Zs}, IsIrreducibleSubrepresentation M N → EmbedsInCochains₃ g M i N Zs → ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Zs := fun {N Zs} hN hE => by
    obtain ⟨y₀, m0, y0⟩ := (Submodule.ne_bot_iff _).1 hN.1
    obtain ⟨e, he⟩ := hE
    exact ⟨e y₀, fun z => y0 ((he _ m0).2.1 z), (mem_part g).1 (he _ m0).1⟩
  have pne : ∀ {N} {Zs}, IsIrreducibleSubrepresentation M N → EmbedsInCochains₃ g M i N Zs → part g i Zs ≠ ⊥ := fun {N Zs} hN hE z => by
    obtain ⟨y, y0, hy⟩ := noZ hN hE
    have : y ∈ part g i Zs := (mem_part g).2 hy
    rw [z] at this
    exact y0 this
  have wtL : ∀ {N} {Zs} {Pi : Cusp E (Fin (2 * n + 1))}, IsIrreducibleSubrepresentation M N → EmbedsInCochains₃ g M i N Zs → cor Zs Pi → IsConjugateSelfDual₂ Pi → Pi.Wt l.a := by
    intro N Zs Pi hN hE hc conjSelfDual₂
    have hZ := (br.irr _ _ hc).1
    obtain ⟨X, o, -⟩ := F1 Zs hZ
    obtain ⟨y, y0, hy⟩ := noZ hN hE
    obtain ⟨ip, P⟩ := pk' g lg hZ o
    obtain ⟨Tn, ne⟩ := decomp hZ h lg P y0 hy
    have c0 : w.RelativeLieCochains (LocalHarmonicAnalysis.ur X) ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨_, adj_co hZ Tn (h_co h y), ne⟩
    refine wt_of l Pi fun j => ?_
    obtain ⟨Y, oY, u₀, u0, φ, hφ⟩ := br.occ Zs Pi hc conjSelfDual₂ X o j
    obtain ⟨a1, a2⟩ := sw.wt X c0 (fun c hc' sm => closedX h lg hZ o (noZ hN hE) hc' sm) j Y oY u₀ u0 φ hφ
    obtain ⟨b1, b2, -⟩ := br.inf Zs Pi hc conjSelfDual₂ X o j Y oY u₀ u0 φ hφ
    exact ⟨b1.trans a1, b2.trans a2⟩
  have upL : ∀ N, IsIrreducibleSubrepresentation M N → (∃ k, ThSt M N k ∧ ∃ y ∈ N, k y ≠ 0) → HasJacquetLanglandsSupercuspidalType Z M N → ∃ Pi, Coh l.a Pi ∧ HasCuspFormFiniteComponents Z M N Pi := by
    intro N hN hk ty
    obtain ⟨Zs, hZ, hE⟩ := F2 N hN
    obtain ⟨Pi, hc⟩ := br.ex Zs hZ N hN hE ty
    have conjSelfDual₂ := br.conjSelfDual₂ Zs Pi hc N hN hE hk
    exact ⟨Pi, ⟨(br.irr _ _ hc).2, conjSelfDual₂, wtL hN hE hc conjSelfDual₂⟩, br.loc Zs Pi hc N hN hE⟩
  by_cases hC : ∃ Pi, Coh l.a Pi ∧ ∀ w ∈ Z.SB, AutomorphicRepresentationsGL.SC (Pi.loc w)
  swap
  · refine ⟨0, 1, ⟨by simp, upL, fun Pi c sc hm => absurd hm (lt_irrefl _), fun _ N Pi _ c _ hj => hC ⟨Pi, c, fun w hw => ?_⟩⟩,
      fun _ => Nat.zero_le _⟩
    obtain ⟨ρ, -, hρ⟩ := hj w hw
    exact hρ.1
  obtain ⟨Pi₀, c₀, sc₀⟩ := hC
  obtain ⟨Z₀, h₀, -, stb₀, -, -⟩ := br.surj Pi₀ c₀.1 c₀.2.1 sc₀
  have hZ₀ := (br.irr _ _ h₀).1
  obtain ⟨X, o₀, -⟩ := F1 Z₀ hZ₀
  obtain ⟨m, s, ss, fd, F⟩ := F3 X
  have occ : ∀ {Zs} {Pi : Cusp E (Fin (2 * n + 1))}, cor Zs Pi → Coh l.a Pi → IsArchComponent g X Zs := fun {Zs Pi} hc c =>
    br.same Z₀ Zs Pi₀ Pi l.a h₀ hc c₀.2.1 c.2.1 c₀.2.2 c.2.2 X o₀
  refine ⟨m, s, ⟨ss, upL, fun Pi c sc hm => ?_, fun m0 N Pi hN c r hj => ?_⟩, fun ha => ?_⟩
  · obtain ⟨Zs, hc, L, stb, orth, uq⟩ := br.surj Pi c.1 c.2.1 sc
    have hZ := (br.irr _ _ hc).1
    obtain ⟨N, k, e, hN, hk, he, ind, Ie, pt⟩ := (F Zs hZ (occ hc c) stb).2 hm
    have inj : ∀ y ∈ N, e ⟨0, hm⟩ y = 0 → y = 0 := fun y hy ey => by
      have := ind (_root_.Pi.single ⟨0, hm⟩ y) (fun t => by
        by_cases e' : t = ⟨0, hm⟩
        · subst e'; simpa using hy
        · simp [_root_.Pi.single_eq_of_ne e']) (by
          rw [Finset.sum_eq_single ⟨0, hm⟩ (fun b _ hb => by simp [_root_.Pi.single_eq_of_ne hb]) (by simp)]
          simpa using ey)
      simpa using congrFun this ⟨0, hm⟩
    have emb : EmbedsInCochains₃ g M i N Zs := ⟨e ⟨0, hm⟩, fun y hy => ⟨by
      rw [pt]; exact Submodule.mem_iSup_of_mem _ ⟨y, hy, rfl⟩, inj y hy, fun x => he _ x y hy⟩⟩
    refine ⟨N, k, e, hN, br.loc Zs Pi hc N hN emb, L N hN emb,
      fun y hy => ⟨(hk y hy).1, fun x => (hk y hy).2.2 x⟩, fun y hy => (hk y hy).2.1, he, ind, Ie, ?_⟩
    intro N' hN' r ty
    obtain ⟨Z', hZ', hE'⟩ := F2 N' hN'
    obtain rfl := uq Z' N' hZ' hN' hE' r ty
    have := le_part h hN' hZ hE' orth fun Z'' hZ'' emb' => uq Z'' N' hZ'' hN' emb' r ty
    rwa [pt] at this
  · have sc : ∀ w ∈ Z.SB, AutomorphicRepresentationsGL.SC (Pi.loc w) := fun w hw => by
      obtain ⟨ρ, -, hρ⟩ := hj w hw
      exact hρ.1
    have ty : HasJacquetLanglandsSupercuspidalType Z M N := by
      rcases Z.SB.eq_empty_or_nonempty with e | ⟨w, hw⟩
      · exact Or.inl e
      · obtain ⟨ρ, a1, a2⟩ := hj w hw
        exact Or.inr ⟨w, hw, ρ, _, a1, a2⟩
    obtain ⟨Zs, hc, L, stb, orth, uq⟩ := br.surj Pi c.1 c.2.1 sc
    obtain ⟨Z', hZ', hE'⟩ := F2 N hN
    obtain rfl := uq Z' N hZ' hN hE' r ty
    exact pne hN hE' ((F Z' hZ' (occ hc c) stb).1 m0)
  · rcases Nat.eq_zero_or_pos m with e | hm
    · simp [e]
    obtain ⟨-, fd2⟩ := fd hm
    rw [fd2]
    have hy : ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z₀ := by
      obtain ⟨N, k, e, hN, -, -, ind, -, pt⟩ := (F Z₀ hZ₀ o₀ stb₀).2 hm
      obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hN.1
      refine ⟨e ⟨0, hm⟩ y, fun ey => y0 ?_, (mem_part g).1 (by rw [pt]; exact Submodule.mem_iSup_of_mem _ ⟨y, hy, rfl⟩)⟩
      have := ind (_root_.Pi.single ⟨0, hm⟩ y) (fun t => by
        by_cases e' : t = ⟨0, hm⟩
        · subst e'; simpa using hy
        · simp [_root_.Pi.single_eq_of_ne e']) (by
          rw [Finset.sum_eq_single ⟨0, hm⟩ (fun b _ hb => by simp [_root_.Pi.single_eq_of_ne hb]) (by simp)]
          simpa using ey)
      simpa using congrFun this ⟨0, hm⟩
    exact (sw.bd (fun j => by rw [ha]; rfl) X (fun c hc' sm => closedX h lg hZ₀ o₀ hy hc' sm)
      (br.occ Z₀ Pi₀ h₀ c₀.2.1 X o₀) fun j Y oY u₀ u0 φ hφ p hp =>
      (br.inf Z₀ Pi₀ h₀ c₀.2.1 X o₀ j Y oY u₀ u0 φ hφ).2.2 p hp).2
end HarmonicDataCorrespondence
theorem ConjSelfDualComponents.harmonicDataAnyAlgebra_holds : ConjSelfDualComponents.HarmonicDataAnyAlgebra := by
  intro soft fa E _ _ _ n 𝔅 _ _ _ _ _ A Z l _ hn _ A' ι κ δ _ _ _ _ _ _ _ _ _ S w g s₀ sa sw st M i I h II Iπ cor br
  obtain ⟨-, -, lgH, -, lg, -⟩ := soft E 𝔅 (2 * n + 1) A (by omega)
  haveI := lgH
  exact HarmonicDataCorrespondence.exists_harmonic_data_of_correspondence lg fa l S w g s₀ sa sw st M i I h cor br
end UnitaryBaseChange
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open SimpleTraceFormula
namespace HarmonicDataCorrespondence
open UnitaryBaseChange.FlathDecompositionLemmas UnitaryBaseChange.ConjSelfDualComponents
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅}
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
theorem harmonicCuspCorrespondence_of_cuspidalSpectrum [LG A.ArchimedeanGLProduct] [LG (FiniteAdelicUnits₃ E 𝔅)] {S : Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {g : Glob A.ArchimedeanGLProduct (FiniteAdelicUnits₃ E 𝔅)} {s₀ : A.ArchimedeanGLProduct}
    {M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E 𝔅)} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
    {cor : Submodule ℂ g.π.E → Cusp E (Fin (2 * n + 1)) → Prop} (q : MatFr A Z) (h : IsHarm g w s₀ M i I) (II : I * I = 1)
    (Iπ : ∀ x, I * M.π x = M.π (star x)⁻¹ * I) (hT : g.Th S s₀ fun y => (star y)⁻¹) (br : CuspidalSpectrumCorrespondence Z g M i cor) :
    HarmonicCuspCorrespondence Z g M i cor where
  ex Zs hZ _ _ _ _ := br.ex Zs hZ
  irr := br.irr
  loc := br.loc
  conjSelfDual₂ Zs Pi hc N hN hE hk := by
    obtain ⟨k, hk, y₀, m0, k0⟩ := hk
    have hZ := (br.irr _ _ hc).1
    obtain ⟨I₀, hI, act⟩ := h.act
    have emb2 := emb_tw hT hI II Iπ act hN hk m0 k0 hZ.1 hE
    have eq := br.smo Zs _ hZ (irrSub_comapIsometry hT hI hZ) N hN hE emb2
    refine (br.θ I₀ hI Zs Pi hc).1 fun z hz => ?_
    have : z ∈ cI I₀ Zs := eq ▸ hz
    exact this
  surj Pi u c sc := by
    obtain ⟨Zs, hc⟩ := br.surj Pi u c
    refine ⟨Zs, hc, fun N _ _ w hw => by simp [q.SB] at hw, fun I₀ hI => (br.θ I₀ hI Zs Pi hc).2 c,
      fun Z' hZ' ne => br.orth _ _ hZ' (br.irr _ _ hc).1 ne, fun Z' N hZ' hN hE r _ => ?_⟩
    obtain ⟨Pi', hc'⟩ := br.ex Z' hZ'
    have e1 := br.rel Z' Pi' hc' N hN hE Pi u r
    exact br.inj _ _ _ (e1 ▸ hc') hc
  inf Zs Pi hc _ := br.inf Zs Pi hc
  same Zs Zs' Pi Pi' a hc hc' _ _ := br.same Zs Zs' Pi Pi' a hc hc'
  occ Zs Pi hc _ := br.occ Zs Pi hc
end HarmonicDataCorrespondence
theorem hpk : ArchimedeanComponentReduction := by
  intro soft fa E _ _ _ n 𝔅 _ _ _ _ _ A Z l q _ hn _ A' ι κ δ _ _ _ _ _ _ _ _ _ S w g s₀ sa sw gm M i I h II Iπ cor br
  obtain ⟨-, -, lgH, -, lg, -⟩ := soft E 𝔅 (2 * n + 1) A (by omega)
  haveI := lgH
  exact HarmonicDataCorrespondence.exists_harmonic_data_of_correspondence lg fa l S w g s₀ sa sw gm.set M i I h cor (HarmonicDataCorrespondence.harmonicCuspCorrespondence_of_cuspidalSpectrum q h II Iπ gm.set.th br)
end UnitaryBaseChange
end
end
section
open scoped NumberField Matrix Topology Classical ENNReal NNReal InnerProductSpace
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ConjSelfDualComponents
open SimpleTraceFormula LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormula.GlobalJacquetLanglandsLemmas
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} (Z : Fr E n 𝔅)
variable {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
theorem twistedTrace_of_kernel_integral_eq (hGeo : Geo) (hlef : EulerPoincareLefschetz) (hSoft : Soft) (hEllipticOrbitsProper : EllipticOrbitsProper) (hREG : RegularVanishing) (hAM : AdelicMatchingOfLocalMatching) (hLM : InertPointwiseMatching)
    (hSCO : SimpleTraceFormula.SupercuspidalCoefficients) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) [LG A.ArchimedeanGLProduct] [LG A.ArchimedeanUnitaryProduct] (l : AlgebraicWeight A) (c : Finset (Pl E))
    (hc : Case Z A c) (g : Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (h0 : g.𝒩 = ∅)
    (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) (s₀ : A.ArchimedeanGLProduct) (hset : TwistedSetting A g S w s₀ fun i x => (l.ξ i x).trace)
    (M : AutomorphicComparison.Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (I : Module.End ℂ M.Y) (hM : IsSmoothAdmissibleUnitarisable M) (II : I * I = 1)
    (hint : ∀ x, I * M.π x = M.π (star x)⁻¹ * I)
    (htr : ∀ V, IsOpen V → (S.K : Set A.ArchimedeanGLProduct) ⊆ V → ∃ Φ, EulerPoincareKernel S g.μG Φ ∧ (∀ x ∉ V, Φ x = 0) ∧ ∀ f, IsLocallyConstantCompactSupport₂ f →
      CuspFn g.𝒩 (g.tensorTestFunction₂ (fun x => w.φ Φ (s₀⁻¹ * x)) f) →
      ∫ x in g.D, AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => w.φ Φ (s₀⁻¹ * x)) f) (g.θ x) x ∂g.μ = finiteRankTrace₃ (I * opR g.μf M f)) :
    TrH Z l c M I := by
  have hN : 0 < 2 * n + 1 := by omega
  obtain ⟨-, -, lgH, lgG, tdH, -, -, -, -, -⟩ := hSoft E 𝔅 (2 * n + 1) A hN
  haveI := g.hf
  refine ⟨hM, II, hint, fun μ hμ => ?_⟩
  obtain ⟨r, hr, rfl⟩ := haar_eq g.μf μ
  refine ⟨inferInstance, fun W u L τ hok => ?_⟩
  have hlcc : IsLocallyConstantCompactSupport₂ τ.φ := (hAM hLM hSoft E n 𝔅 A Z hE hn L W τ).2.2.2.2.1
  obtain ⟨reg, -, van, -⟩ := hREG hSoft hAM hLM hEllipticOrbitsProper hSCO E n 𝔅 A Z hE hn W u c L τ hok hc
  obtain ⟨prp, fin⟩ := hEllipticOrbitsProper hSoft E n 𝔅 A Z hE hn (hc.imp (fun h => h.1) fun h => ⟨h.1, h.2.2⟩)
  obtain ⟨V, hV, hKV, hgeo⟩ := (hGeo hlef hSoft E 𝔅 (2 * n + 1) A hN prp fin A' ι κ δ).1 g S w s₀ _ hset τ.φ hlcc reg
    (fun b hb he hg => van g.μf inferInstance inferInstance b hb he hg)
  obtain ⟨Φ, hΦ, hsupp, hid⟩ := htr V hV hKV
  have key := (hid τ.φ hlcc (fun U hU => by rw [h0] at hU; exact hU.elim)).symm.trans (hgeo Φ hΦ hsupp)
  rw [HaarMeasureScaling.convolutionOperator_smul_measure g.μf tdH M hM.1 τ.φ hlcc r hr, mul_smul_comm, finiteTrace_smul_of_ne_zero _ _ (by exact_mod_cast hr), key,
    twistedOrbitalSum_smul_measure]
  simp only [AlgebraicWeight.χ]
  ring
end UnitaryBaseChange.ConjSelfDualComponents
namespace UnitaryBaseChange
open SimpleTraceFormula ConjSelfDualComponents
section
variable (hAUT : HarmonicModuleStatement) (hex : EulerPoincareExists) (hspec : EulerPoincareCasimirEigenvalue) (hid : EulerPoincareHomotopicToIdentity) (hdec : EulerPoincareDecomposition) (hlef : EulerPoincareLefschetz) (hGeo : Geo)
    (hEllipticOrbitsProper : EllipticOrbitsProper) (hREG : RegularVanishing) (hFLA : FiniteLevelHarmonicStatement) (hSoft : Soft) (hAM : AdelicMatchingOfLocalMatching) (hLM : InertPointwiseMatching) (hLOC : LocalComponentProperty)
    (hSCO : SimpleTraceFormula.SupercuspidalCoefficients) (hSMO : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (hSG : BaseChangeAndInduction.Glob) (hMS : RankinSelbergTheory.ArchimedeanComponentProperty) (hH2 : RankinSelbergTheory.H2) (hJ : SimpleTraceFormula.GlobalJacquetLanglandsTransfer) (hSY : ∀ N, ExistsGeneralLinearSymmetricSpace N)
include hAUT hex hspec hid hdec hlef hGeo hEllipticOrbitsProper hREG hFLA hSoft hAM hLM hLOC hSCO hSMO hSG hMS hH2 hJ hSY
theorem hpD : ForAllDivisionAlgebraData₂ fun _ _ _ _ n _ _ _ _ _ _ A Z _ => ∀ l : AlgebraicWeight A, ∃ M I m s, UnitsSideCuspidalDecomposition Z l.a M I m s ∧
    (l.a = 0 → m ≤ 2 ^ ((2 * n + 1) * Fintype.card A.I)) ∧ ∀ c, Case Z A c → TrH Z l c M I := by
  intro E _ _ _ n B _ _ _ _ _ A Z hs hne hE hn l
  obtain ⟨A', ι, κ, δ, _, _, _, _, _, _, _, _, _, S, w, hA, hW⟩ :=
    hSY (2 * n + 1) A.I l.d l.ξ (fun i => l.a (A.φ i)) fun i => l.hw i
  haveI := locallyCompactGroup_archLinear A
  haveI := locallyCompactGroup_archUnitary A
  obtain ⟨-, -, lgHF, -, tdH, -, -, -, -, -⟩ := hSoft E B (2 * n + 1) A (by omega)
  have f := sf Z hs hn
  have smo := SimpleTraceFormula.strongMultiplicityOne_of_isobaric₄ hSMO hSG
  have set := setH_gB_trace hs S f hA.θ hA
  obtain ⟨M, i, I, hH, II, hint, htr⟩ := hAUT hex hspec hid hdec A.ArchimedeanGLProduct A' ι κ (UnitaryBaseChange.FiniteAdelicUnits₃ E B) δ (gB hs S f hA.θ) S w tdH
    (smt_gB hs S f hA.θ) hA.II 1 _ set.th
  obtain ⟨cor, hbr⟩ := correspondenceFromDictionary_holds hSoft hLOC hFLA smo localComponents_statement_holds jlt arb hMS hH2 E n B A Z hs hne hE hn A' ι κ δ S w _ 1 hA.II set.th
    (dic Z hs S f hA.θ hJ smo hne hn) M i I hH
  obtain ⟨m, s, hP, hb⟩ := harmonicDataAnyAlgebra_holds hSoft hFLA E n B A Z l hE hn A' ι κ δ S w _ 1 hA hW set M i I hH II hint cor hbr
  exact ⟨M, I, m, s, hP, hb, fun c hc => twistedTrace_of_kernel_integral_eq Z hGeo hlef hSoft hEllipticOrbitsProper hREG hAM hLM hSCO hE hn l c hc _ rfl S w 1
    set M I hH.hm II hint htr⟩
theorem hpB {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [r : Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (l : AlgebraicWeight A)
    (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (hd : ∀ x : 𝔅, x ≠ 0 → IsUnit x) (hne : Z.SB.Nonempty) (hs : ∀ i p, A.sg i p = 1) :
    ∃ M I m s, UnitsSideCuspidalDecomposition Z l.a M I m s ∧ (l.a = 0 → m ≤ 2 ^ ((2 * n + 1) * Fintype.card A.I)) ∧
      ∀ c, Case Z A c → TrH Z l c M I := by
  haveI := A.simple
  let d : DivisionRing 𝔅 := DivisionRing.ofIsUnitOrEqZero fun x => (em (x = 0)).symm.imp_left (hd x)
  exact @hpD hAUT hex hspec hid hdec hlef hGeo hEllipticOrbitsProper hREG hFLA hSoft hAM hLM hLOC hSCO hSMO hSG hMS hH2 hJ hSY
    E _ _ _ n 𝔅 d _ _ _ _ A Z hs hne hE hn l
theorem hp (hTS : SimpleTraceFormula.AdelicGroupProperties) (secondHypothesis : SimpleTraceFormula.SmoothedCuspFormsBounded₂) (hBRG : SimpleTraceFormula.CuspidalModelComparison) (hARC : SimpleTraceFormula.UnitaryComponentDeterminesModule) (hAP : SimpleTraceFormula.AdelicToriProperties) (hW5 : Wt.W5) (hGM : GeneralLinearLatticeDatum) : UnitsCuspidalMultiplicityBound := by
  intro E _ _ n 𝔅 _ _ _ _ _ A Z l hE hn
  by_cases hc : ∃ c, Case Z A c
  · obtain ⟨c, ⟨⟨q⟩, -⟩ | ⟨hd, hne, hs⟩⟩ := hc
    · exact hpM hAUT hex hspec hid hdec hlef hGeo hEllipticOrbitsProper hREG hFLA hSoft hAM hLM hTS secondHypothesis hBRG hARC hAP hSCO hSMO hSG hMS
        hH2 hW5 hSY hGM hpk A Z l hE hn q
    · exact hpB hAUT hex hspec hid hdec hlef hGeo hEllipticOrbitsProper hREG hFLA hSoft hAM hLM hLOC hSCO hSMO hSG hMS hH2 hJ hSY
        A Z l hE hn hd hne hs
  · have z : ∀ N, ¬ IsIrreducibleSubrepresentation (⟨PUnit, 1⟩ : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) N := fun N h => h.1 (Subsingleton.elim _ _)
    exact ⟨⟨PUnit, 1⟩, 0, 0, 0, ⟨Subsingleton.elim _ _, fun N h => (z N h).elim, fun _ _ _ h => absurd h (lt_irrefl 0),
      fun _ N _ h => (z N h).elim⟩, fun _ => Nat.zero_le _, fun c h => (hc ⟨c, h⟩).elim⟩
end
end UnitaryBaseChange
end
end
