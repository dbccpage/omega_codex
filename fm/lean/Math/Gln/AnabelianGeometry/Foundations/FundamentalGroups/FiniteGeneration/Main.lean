import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.Part01
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusPoints.ConjugatePoints
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteGeneration.Tower
noncomputable section
open Classical Filter PadicSections.B Matrix
namespace PadicSections.G.FunctionFieldLanglands
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity SpecializationCocycleGluing LocalSystemEquidistribution HE
theorem LocalSystemEquidistribution.zFg_holds : PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ZFg := by
  intro ka kb _ _ _ l _ A B _ _ _ _ _ _ _ _ b R e h
  letI := e.toAlgebra
  have : CompactSpace (FractionFieldGaloisGroup B) := absoluteGaloisCompact_holds _
  obtain ⟨x, hx, hct, hL⟩ := chart h
  obtain ⟨U, hUn, hUo, hUk, hUs⟩ := small R.ρ R.cont
  obtain ⟨L, hF, hcl, hxL, hBL, hLU, hfin⟩ := hL U hUo
  have := isAlgClosure_of_isAlgebraic hcl
  obtain ⟨⟨hka, hkb, hl⟩, -, ⟨hb, hB, -⟩, he, -, -, hR⟩ := h
  have := hkb.isAlgClosed
  obtain ⟨p, -, hp, _, -⟩ := PtsA.chr (ka := ka)
  have : CharP (FractionFieldClosure A) p := charP_of_injective_ringHom ((algebraMap A _).comp (algebraMap ka A)).injective p
  have hx' : Transcendental (FractionFieldClosure A) (⟨x, hxL⟩ : L) := (transcendental_algebraMap_iff (algebraMap L (FractionFieldClosure B)).injective).1 hx
  have hS : {V : HPlace (FractionFieldClosure A) L | (⟨x, hxL⟩ : L) ∉ V.1}.Finite :=
    (finite_zeros_of_transcendental hF (z := (⟨x, hxL⟩ : L)⁻¹) (fun h => hx' (IsAlgebraic.inv_iff.1 h))).subset fun V hV => (SpecializationValuationComparison.lt_iff _ _).2 (Or.inr (by rwa [inv_inv]))
  have htop : ∀ V : ValuationSubring (FractionFieldClosure B), (∀ c, e c ∈ V) → (x ∈ V ↔ IsValuationCenteredAtZeroLocus b V) := fun V hV => ev_top hct (fun _ => trivial) V fun c _ => hV c
  have hup := up (L := L) fun y => ⟨⟨_, hBL y⟩, rfl⟩
  let H : Subgroup (FractionFieldGaloisGroup B) := fx (algebraMap L (FractionFieldClosure B))
  have hH : ∀ g, g ∈ H ↔ g ∈ ImageFixingElements e ∧ g ∈ U := fun g => ⟨fun h => ⟨fun c => h (algebraMap _ L c), hLU g fun t ht => h ⟨t, ht⟩⟩, fun h t => by
    obtain ⟨s, hs⟩ := hfin t t.2; exact hs g h.2 fun c _ => h.1 c⟩
  have hHH : H ≤ H := le_rfl
  have : CompactSpace H := isCompact_iff_compactSpace.1 (isClosed_fixing_set _).isCompact
  have hop : ∀ y, IsOpen {g : H | dn (L := L) H hHH g y = y} := fun y => (stab_open y).preimage continuous_subtype_val
  have hs : Function.Surjective (dn (L := L) H hHH) := fun τ => by
    obtain ⟨g, hg⟩ := hup τ
    exact ⟨⟨g, fun t => (hg _).trans (τ.commutes t)⟩, AlgEquiv.ext hg⟩
  have hT1 := SpecializationFixedPointsVariant.t1 (k := FractionFieldClosure A) l {V | (⟨x, hxL⟩ : L) ∉ V.1} (dn (L := L) H hHH) hop hs
  obtain ⟨X, hX, hgen⟩ := FiniteGenerationTower.tw l p hp (by rintro rfl; exact hl (CharP.cast_eq_zero ka l)) hF _ hS _ (SpecializationFixedPointsVariant.cont _ hop) hs
  have hHN : ∀ g : H, g.1 ∈ ImageFixingElements e := fun g => ((hH g).1 g.2).1
  let N : Subgroup (FractionFieldGaloisGroup B) := fx e
  have := U.quotient_finite_of_isOpen hUo
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hY : (Set.range fun q : N ⧸ U.subgroupOf N => q.out.1).Finite := Set.finite_range _
  refine ⟨((hX.image Subtype.val).union hY).toFinset, ?_, fun c hc h0 => ?_⟩
  · rw [Set.Finite.coe_toFinset]
    rintro _ (⟨g, -, rfl⟩ | ⟨q, rfl⟩)
    exacts [hHN g, q.out.2]
  simp only [Set.Finite.mem_toFinset] at h0
  have hcc : Continuous fun g : H => c g := (hc.1.mono fun g hg => hHN ⟨g, hg⟩).restrict
  have h1 : c 1 = 0 := by simpa using hc.2.1 1 N.one_mem 1 N.one_mem
  let K : Subgroup H :=
    { carrier := {g | c g = 0}
      one_mem' := h1
      mul_mem' := fun {a a'} ha ha' => (hc.2.1 _ (hHN a) _ (hHN a')).trans (by rw [ha, ha']; simp)
      inv_mem' := fun {a} ha => by
        have := hc.2.1 _ (hHN a⁻¹) _ (hHN a)
        rw [ha, Subgroup.coe_inv, inv_mul_cancel, h1] at this
        simpa using this.symm }
  have hK := hgen K (isClosed_eq hcc continuous_const) (fun g hg => h0 _ (Or.inl ⟨g, hg, rfl⟩)) fun n hn =>
    (SpecializationMatrixCocycle.rep_eq_one_and_cocycle_eq_zero (R.ρ.comp H.subtype) (fun i j => (R.cont i j).comp continuous_subtype_val) (fun g => hUs _ ((hH _).1 g.2).2) (fun g => c g)
      hcc (fun g h => hc.2.1 _ (hHN g) _ (hHN h)) n fun V a1 a2 a3 a4 => hT1 V a2 a3 (fun g W b1 b2 b3 b4 => by
        have hW := (htop W b1).1 ((not_over_iff_algebraMap_mem _ W b1).1 b2)
        exact a4 g (unr hR hW ⟨b3, b4⟩) (hc.2.2 _ (Or.inl ⟨W, le_top, hW, eq_top_iff.2 fun c _ => b1 c, b3, b4⟩))) _ hn).2
  funext g
  by_cases hg : g ∈ ImageFixingElements e
  · obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf N) ⟨g, hg⟩
    have h2 := h0 _ (Or.inr ⟨(QuotientGroup.mk ⟨g, hg⟩ : N ⧸ U.subgroupOf N), rfl⟩)
    have h3 : c u.1.1 = 0 := hK ⟨u.1.1, (hH _).2 ⟨u.1.2, u.2⟩⟩
    simp only [hu, Subgroup.coe_mul] at h2
    rw [hc.2.1 g hg _ u.1.2, h3] at h2
    simpa using h2
  · exact hc.2.2 g (Or.inr hg)
end PadicSections.G.FunctionFieldLanglands
