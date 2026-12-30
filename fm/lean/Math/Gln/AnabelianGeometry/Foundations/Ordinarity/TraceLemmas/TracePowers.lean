import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.ValueStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem coe_pow_apply_eq_iterate {k F : Type u} [Field k] [Field F] [Algebra k F] (E : HDiv k F)
    (U : KaehlerDifferential k F → KaehlerDifferential k F) (L : BoundedPoleForms k F E →ₗ[k] BoundedPoleForms k F E)
    (hL : ∀ ω, (L ω : KaehlerDifferential k F) = U ω) (n : ℕ) (ω : BoundedPoleForms k F E) :
    ((L ^ n) ω : KaehlerDifferential k F) = U^[n] ω := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, hL, ih, Function.iterate_succ_apply']

theorem traceFormulaPowersOfStages_holds (q : ℕ) : TraceFormulaPowersOfStages.{u} q := by
  intro hCa hFin hPD hPiEx hPC hOne _ _ hPowPi hFixedPointSumPushforward hPowOp hPowDiv hPowVal
    k F _ _ _ _ _ hq hk hF g hg hg2 hgq m C P hC hP M D a hT hdeg hprin L hL i hi hig
  classical
  obtain ⟨P', hP', hPP'⟩ := hPowPi k F hq hk hF g hg hg2 hgq m P hP i hi
  obtain ⟨P₁, hP₁⟩ := hPiEx k F hq hk hF g hg hg2 hgq m m.pi.inv
  have hfin := hFin k F hq hk hF g hg hg2 hgq m i hi
  set S' := hfin.toFinset with hS'
  have hSmem : ∀ V, V ∈ S' ↔ HPlace.push (m.pow i hi).pi V = V := by
    intro V
    rw [hS', Set.Finite.mem_toFinset, hFixedPointSumPushforward k F hq hk hF g hg hg2 hgq m i hi V]
    rfl
  obtain ⟨hne', hdiv'⟩ := hPowDiv k F hq hk hF g hg hg2 hgq m hCa D a i hi hT.ne hT.div
  have hoffS : ∀ V ∈ S', D V = 0 := by
    intro V hV
    exact hT.off i V hi hig ((Set.Finite.mem_toFinset hfin).1 hV)
  have hone := hOne k F hq hk hF g hg hg2 hgq (m.pow i hi) C P' hC hP' S' hSmem D (m.powFn a i)
    hne' hdiv' hoffS hdeg hprin
  have hLi : ∀ ω, ((L ^ i) ω : KaehlerDifferential k F) =
      TwistedCartierOperator C P' (m.pow i hi).s (m.powFn a i) ω := by
    intro ω
    rw [coe_pow_apply_eq_iterate D _ L hL i ω]
    exact hPowOp k F hq hk hF g hg hg2 hgq m hCa hPC C P hC hP P₁ hP₁ i hi P' hP' hPP' a ω
  have hex : ∃ L' : BoundedPoleForms k F D →ₗ[k] BoundedPoleForms k F D, ∀ ω, (L' ω : KaehlerDifferential k F) =
      TwistedCartierOperator C P' (m.pow i hi).s (m.powFn a i) ω := ⟨L ^ i, hLi⟩
  have htr : DifferentialSpaceTrace (TwistedCartierOperator C P' (m.pow i hi).s (m.powFn a i)) D = LinearMap.trace k _ (L ^ i) := by
    unfold DifferentialSpaceTrace
    rw [dif_pos hex]
    congr 1
    exact LinearMap.ext fun ω => Subtype.ext ((hex.choose_spec ω).trans (hLi ω).symm)
  rw [← htr, hone]
  have hset : {x : HPlace k F | (HPlace.push m.pi)^[i] x = x} = (S' : Set (HPlace k F)) := by
    rw [hS', Set.Finite.coe_toFinset]
  rw [hset, finsum_mem_coe_finset]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxf : (HPlace.push m.pi)^[i] x = x := (Set.Finite.mem_toFinset hfin).1 hx
  refine hPowVal k F hq hk hF g hg hg2 hgq m hPD hCa D a hT.ne hT.div i x hi hxf fun j _ => ?_
  apply hT.off i _ hi hig
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hxf]

end O
end PadicSections
