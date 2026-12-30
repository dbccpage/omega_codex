import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.GaussPlace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Homomorphisms.GeometricKernelField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.LargestUnramifiedQuotient

noncomputable section
namespace ProPGrothendieck
open IntermediateField

theorem homReductionFirst_main : TrivialCaseSourceDescends := by
  classical
  intro p _ K K1 Ω Ω' E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L L' C' A e φ j vt vh cv ⟨B, hB⟩ h1
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have := cv.2.2.2.1
  have := isGalois_curveField_algClosure L
  have rs := restrictToConstants_surjective₂ L cv.2.2.1
  obtain ⟨φ1, c1, c2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift (restrictToConstants L) φ (continuous_restrictToConstants₂ L) rs vh.pc fun s hs => h1 s ((hm_mem s).2 fun x hx =>
    (congrArg Subtype.val (DFunLike.congr_fun hs ⟨x, mem_algebraicClosure_iff.2 hx⟩) :))
  have c3 : ∀ (s : Ω ≃ₐ[L] Ω) σ, (∀ c : algebraicClosure K1 Ω, s (c : Ω) = (σ c : Ω)) → φ1 σ = φ s := fun s σ h => by
    rw [← c2, show restrictToConstants L s = σ from AlgEquiv.ext fun c => Subtype.ext (h c)]
  obtain ⟨A1, hA⟩ := gz K1 Ω L A cv fun x hx => by
    obtain ⟨y, rfl⟩ : x ∈ Set.range (algebraMap L Ω) := vh.gen ▸ subset_adjoin K _ hx
    exact y.2
  let e1 : algebraicClosure K Ω' →ₐ[K] algebraicClosure K1 Ω := ⟨e.toRingHom.codRestrict _ fun x =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := K) x).algHom e).tower_top K1),
    fun c => Subtype.ext (e.commutes c)⟩
  refine ⟨(A1 ∪ B).image (algebraMap K1 _), e1, φ1, ⟨?_, c1, ?_, fun W hK hW σ hσ => ?_, fun σ t h x y hy => ?_⟩, fun _ => rfl, c3⟩
  · have h2 : adjoin K ((A1 ∪ B : Finset K1) : Set K1) = ⊤ :=
      eq_top_iff.2 (hB ▸ adjoin.mono _ _ _ (Finset.coe_subset.2 Finset.subset_union_right))
    have h3 := adjoin_map K ((A1 ∪ B : Finset K1) : Set K1) (IsScalarTower.toAlgHom K K1 (algebraicClosure K1 Ω))
    rw [h2, ← AlgHom.fieldRange_eq_map] at h3
    rw [Finset.coe_image]
    exact congrArg SetLike.coe h3
  · convert vh.po using 1
    ext x
    refine ⟨fun ⟨σ, h⟩ => ?_, fun ⟨s, h⟩ => ⟨_, (c2 s).trans h⟩⟩
    obtain ⟨s, rfl⟩ := rs σ
    exact ⟨s, (c2 s).symm.trans h⟩
  · obtain ⟨V, s, rfl, b2, b3, b4⟩ := hA W (fun c hc => hW (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hc))) σ hσ
    exact (c3 s σ b4).trans (vh.unr V hK b2 s b3)
  · obtain ⟨s, rfl⟩ := rs σ
    exact Subtype.ext (vh.cmp s t ((c2 s).symm.trans h) x y hy)
end ProPGrothendieck
