import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.DecompositionImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Statement
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GraphOfPuncturedCurves.UniversalProPCoverDefinitions

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Graph
open Filter Topology MulAction AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open Forms.Rigidity (Place IsFunctionField)
open scoped Pointwise

variable {p g : ℕ} [Fact p.Prime] {D D₀ E J J₀ : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [CompactSpace D] [TotallyDisconnectedSpace D] [Group D₀] [TopologicalSpace D₀] [IsTopologicalGroup D₀] [Group E]
  [TopologicalSpace E] {C : MarkedGraphOfGroups.Cv p D₀ E J₀} {ε : ℕ → PadicAlgCl p} {ι : D₀ →* E} {pr : E →* padicAbsGaloisGroup p} {y : J₀ → D₀}
  {u : ℤ_[p]ˣ}

def placeOver {k M : Type} [Field k] [Field M] [Algebra k M] {v : ResiduesAndForms.C.Res.Place k M}
    {V : ValuationSubring (AlgebraicClosure M)} (h : V.comap (algebraMap M _) = v.1) : Place k (AlgebraicClosure M) :=
  ⟨V, fun e => v.2.2 (h ▸ top_unique fun _ _ => e.ge trivial), fun c => h.ge (v.2.1 c)⟩

theorem exists_place (hC : C.IsCurveGaloisGroup ε ι pr y u g) (hε : CurveSurfaceGroup.Eps p ε)
    (hD : ∀ N : OpenNormalSubgroup D, IsPGroup p (D ⧸ N.toSubgroup)) (φ : D₀ ≃ₜ* D) (c : J₀) :
    ∃ V : ValuationSubring (AlgebraicClosure C.M), V.comap (algebraMap C.M _) = (C.b c).1 ∧
      (stabilizer _ V).map (φ.toMonoidHom.comp C.π) = procyclicSubgroup (φ (y c)) := by
  obtain ⟨-, -, -, ⟨continuous, surjective, -⟩, -, -, -, -, -, -, cusps⟩ := hC
  obtain ⟨γ, w, ⟨V, hV⟩, power, conj⟩ := cusps c
  obtain ⟨s, rfl⟩ := surjective.exists.1 (isConj_iff.1 conj)
  have generator : CurveSurfaceGroup.NuO p ε (C.b c) (s • V) (s * γ * s⁻¹) := ProPCurveIsomorphisms.PlaceStabilisers.canonicalGenerator_conj_of_mem_iff hV (smul_eq_iff.1 rfl)
  have eq : ProcyclicUniformWeights.Cyc (φ.toMonoidHom.comp C.π (s * γ * s⁻¹)) = procyclicSubgroup (φ (y c)) :=
    MarkedGraphOfGroups.cyc_eq_of_padicPower_unit (u := u) (MarkedGraphOfGroups.padicPower_map φ.toMonoidHom φ.continuous (by simpa using power))
  have proP : SecondMomentDistributions.ProP p D := fun N isOpen normal =>
    have := N.quotient_finite_of_isOpen isOpen
    IsPGroup.iff_card.1 (hD ⟨⟨N, isOpen⟩, normal⟩)
  refine ⟨s • V, generator.1.1, Subgroup.ext fun x => ?_⟩
  rw [← eq, ProPCurveIsomorphisms.PlaceStabilisers.mem_cyc_iff_exists_inertia (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p) (show Continuous (φ.toMonoidHom.comp C.π) from φ.continuous.comp continuous)
    proP hε generator]
  exact exists_congr fun t => and_congr_left' (smul_eq_iff.trans (and_iff_right generator.1.1).symm)

theorem exists_puncturedCurve [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]
    (curves : CoversAreCurves p) (hC : C.IsCurveGaloisGroup ε ι pr y u g) (hε : CurveSurfaceGroup.Eps p ε) (hι : IsClosedEmbedding ι) (continuous : Continuous pr)
    (isOpen : IsOpen (pr.range : Set (padicAbsGaloisGroup p))) (ker : pr.ker = ι.range) {z : J → D} (hz : IsPuncturedGroup p z)
    (φ : D ≃ₜ* D₀) (σ : J ≃ J₀) (h : ∀ j, φ (z j) = y (σ j)) :
    ∃ (A : PuncturedCurve p z) (f : A.E →* E), Continuous f ∧ (∀ x, f (A.incl x) = ι (φ x)) ∧
      ∀ e, pr (f e) = A.proj e := by
  choose O lies image using fun j => exists_place hC hε hz.1 φ.symm (σ j)
  obtain ⟨-, -, cusps, quotient, base, -, isOpen_fixed, deck, extension, -⟩ := hC
  have : IsFunctionField (PadicAlgCl p) (RatFunc (PadicAlgCl p)) :=
    ⟨_, RatFunc.transcendental_X, by rw [RatFunc.adjoin_X]; exact .of_finrank_eq_succ IntermediateField.finrank_top⟩
  have : IsFunctionField (PadicAlgCl p) C.M := .of_finite _ (RatFunc (PadicAlgCl p)) _
  let _ := MulSemiringAction.compHom (CrossedProductExtension.Fx C.π) (C.Φ.comp (ι.comp φ.toMonoidHom))
  have one (s) : φ.symm.toMonoidHom.comp C.π s = 1 ↔ C.π s = 1 := map_eq_one_iff φ.symm φ.symm.injective
  have mem (v) : v ∉ C.S ↔ ∀ j, (O j).comap (algebraMap C.M _) ≠ v.1 := by
    simp only [cusps, lies, σ.surjective.exists, not_exists]
    exact forall_congr' fun _ => not_congr Subtype.ext_iff
  have cover : IsCover p (CrossedProductExtension.Fx C.π) z (φ.symm.toMonoidHom.comp C.π) fun j => placeOver (lies j) :=
    { continuous := φ.symm.continuous.comp quotient.1
      surjective := φ.symm.surjective.comp quotient.2.1
      eq_one_iff s := (one s).trans <| (quotient.2.2 s).trans <| forall₄_congr fun N _ _ _ => imp_congr_left
        ⟨fun le V hV t ht => le ⟨V.ring.comap (algebraMap C.M _), V.algebraMap_mem, fun top => V.ne_top <|
          top_unique fun x _ => AnabelianReciprocityLaw.Layers.Places.mem_of_isAlgebraic (V := V.ring)
            (fun a => top.ge (ValuationSubring.mem_top a)) (Algebra.IsAlgebraic.isAlgebraic x)⟩ V.ring t
          ((mem _).2 hV) ⟨rfl, smul_eq_iff.1 ht⟩,
        fun le v V t hv ht => le (placeOver ht.1) (fun j e => (mem v).1 hv j (e.trans ht.1)) (smul_eq_iff.2 ht.2)⟩
      map_stabilizer j := (image j).trans (by rw [← h, φ.symm_apply_apply])
      mem_range x hx := ⟨⟨x, fun s => hx ⟨s, (one s).2 s.2⟩⟩, rfl⟩
      map_smul s x := (congrArg (fun d => (C.Φ (ι d) x).1) (φ.apply_symm_apply _)).trans (deck s x) }
  refine curves (ι.comp φ.toMonoidHom) pr C.Φ cover hz (hι.comp φ.toHomeomorph.isClosedEmbedding)
    continuous isOpen (ker.trans (SetLike.coe_injective (φ.surjective.range_comp ι).symm)) (fun _ _ => rfl)
    (fun e c => (extension e _).trans (congrArg _ ((base e).1 c))) (fun x => (isOpen_fixed x).mem_nhds (by simp))
    fun e j a => ?_
  have := (base e).2 (σ j) a
  rw [extension]
  rwa [← lies] at this

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Graph
