import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
section loc
variable {x : Pt} {ψ : AddChar x.K Circle}
theorem irr_coarse (G : GoodPsi x ψ) {D : Multiset (Cl x)} (h : AllClassesGenericPosDim ψ D)
    (hF : ∀ a ∈ D, ∃ M, IsUnlinkedSegmentProduct a M ∧ ∀ p ∈ M, p.2 = 0) (i : BaseChangeAndInduction.IrrM ψ (D.bind supp)) : BaseChangeAndInduction.IrrM ψ D := by
  choose! F f z using hF
  have cb := cuspidal_bind_support fun a m => (h a m).1
  have g' : AllClassesGenericPosDim ψ (D.bind supp) := fun e m => ⟨(cb e m).pos, (cb e m).gp G⟩
  have f' : ∀ e ∈ D.bind supp, IsUnlinkedSegmentProduct e ((fun e => ({(e, 0)} : Multiset (Cl x × ℕ))) e) := fun e m => by
    have c : Cu (e, 0).1 := cb e m
    have := isUnlinkedSegmentProduct_qs_singleton c
    rwa [segmentClass_zero c] at this
  have u := (irrM_iff_unlinked_bind G g' f').1 i
  have mem : ∀ p ∈ D.bind F, p ∈ (D.bind supp).bind fun e => ({(e, 0)} : Multiset (Cl x × ℕ)) := fun p hp => by
    obtain ⟨a, ha, hm⟩ := Multiset.mem_bind.1 hp
    refine Multiset.mem_bind.2 ⟨_, Multiset.mem_bind.2 ⟨a, ha, ?_⟩, Multiset.mem_singleton.2 (Prod.ext rfl (z a ha _ hm))⟩
    rw [(f a ha).supp]
    refine Multiset.mem_bind.2 ⟨_, hm, ?_⟩
    rw [str_zero _ (z a ha _ hm)]
    exact Multiset.mem_singleton_self _
  exact (irrM_iff_unlinked_bind G h f).2 fun p hp q hq => u p (mem p hp) q (mem q hq)
end loc
variable {k : Fld} [NumberField k]
theorem tenL_twI_eq_map_tw (I : In) {X Z : Isob k} {v : Pl k} (μ : Hecke k) (hX : SphI X v) :
    localTensorMultiset (twI μ X) Z v = (localTensorMultiset X Z v).map (tw (lch μ v)) := by
  rw [localTensorMultiset, localTensorMultiset, isobaricSupport_twist I, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun c hc => ?_
  obtain ⟨z, rfl⟩ := exists_eq_ch_nu_of_mem_supI I hX c hc
  have kα : Continuous (lch μ v * nu (ptV k v) z : Chr (ptV k v)) := cont_mul (continuous_localHeckeChar μ v) (nu_cont z)
  rw [twist_charClass, centralChar_charClass kα, centralChar_charClass (nu_cont z), Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => (tw_tw _ _ _).symm
theorem segments_are_points_of_mem_tenL (I : In) {X Z : Isob k} {v : Pl k} (hZ : SphI Z v) :
    ∀ d ∈ localTensorMultiset X Z v, ∃ M, IsUnlinkedSegmentProduct d M ∧ ∀ p ∈ M, p.2 = 0 := by
  intro d hd
  obtain ⟨c, hc, ζ, hζ, rfl⟩ := exists_eq_tw_of_mem_tenL hd
  obtain ⟨gd, ge, G, dζ, -⟩ := I.glob k ζ.rk ζ.f v ζ.2
  obtain ⟨M, hM, h0⟩ := spherical_segments_are_points G ζ.2 gd ge (hZ ζ hζ)
  have kc := cc_cont (cuspidal_of_mem_isobaric_support I hc).pos
  refine ⟨_, hM.tw (dζ.symm ▸ ζ.2) kc, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  exact h0 q hq
theorem satake_eq_tens_of_support_eq (I : In) {X Z B : Isob k} {v : Pl k} (hsX : SphI X v) (hsZ : SphI Z v) (hsB : SphI B v)
    (e1 : isobaricSupport B v = (localTensorMultiset X Z v).bind supp) : satI B v = tens (satI X v) (satI Z v) := by
  rw [isobaric_satake_eq_map_support I B v hsB, isobaric_satake_eq_map_support I X v hsX, isobaric_satake_eq_map_support I Z v hsZ, e1, localTensorMultiset, Multiset.bind_assoc, Multiset.map_bind, tens,
    Multiset.bind_map]
  refine Multiset.bind_congr fun c hc => ?_
  obtain ⟨z, rfl⟩ := exists_eq_ch_nu_of_mem_supI I hsX c hc
  have kc : Continuous (cc (ch (nu (ptV k v) z))) := cc_cont (by rw [dim_charClass (nu_cont z)]; exact one_pos)
  rw [bind_tw kc (fun a m => (gn_locI_isobaric I Z v a m).1), ← isobaric_support_eq_bind, Multiset.map_map, Multiset.map_map,
    Function.comp_def]
  refine Multiset.map_congr rfl fun e he => ?_
  obtain ⟨w, rfl⟩ := exists_eq_ch_nu_of_mem_supI I hsZ e he
  simp only [Function.comp_apply]
  exact gv_tw_cc_eq_mul kc (dim_charClass (nu_cont w))
theorem isobaric_twist_twist_inv (μ : Hecke k) (A : Isob k) : twI μ (twI (μ.pow (-1)) A) = A := by
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricTwist_isobaricTwist]
  exact (Multiset.map_congr rfl fun π _ => by
    rw [Cusp.tw_triv π.f (χ := (μ.pow (-1)).mul μ) fun x => by simp [Hecke.mul, Hecke.pow]]; rfl).trans (Multiset.map_id' A)
theorem dat_concl' (I : In) (hA : GenericClassSegments) (hB : SegmentPairLFactors) (hC : IrreducibleProductProperties) (hG : UnitaryCuspSmallCentres) {S : Finset (Pl k)} {X Z : Isob k}
    {μ : Hecke k} (hμ : Fin0 μ) (hX : Unit X) (hZ : Unit Z) (hsX : ∀ v ∉ S, SphI X v) (φ : CD S (rank X * rank Z))
    (hφ : φ.D = TwistedTensorDatum X Z μ) {B' : Isob k} (hc : φ.Concl B') (hr : rank B' = rank X * rank Z) :
    IsConverseTensorProduct S X Z (twI (μ.pow (-1)) B') := by
  have main : ∀ v ∉ S, isobaricSupport (twI (μ.pow (-1)) B') v = (localTensorMultiset X Z v).bind supp ∧
      (Unit (twI (μ.pow (-1)) B') → BaseChangeAndInduction.IrrM (ψv v) (localTensorMultiset X Z v)) := by
    intro v hv
    obtain ⟨e1, -, e3⟩ := hc v hv
    have G := standardAddChar_good v
    have hT := tenL_twI_eq_map_tw I (Z := Z) μ (hsX v hv)
    have gT := gn_tenL_isobaric I X Z v
    have gT' := gn_tenL_isobaric I (twI μ X) Z v
    have kχ := continuous_localHeckeChar μ v
    have el : lch (μ.pow (-1)) v = (lch μ v)⁻¹ := (localCharacter_zpow μ (-1) v).trans (zpow_neg_one (lch μ v))
    rw [hφ] at e1 e3
    constructor
    · have e2 : (TwistedTensorDatum X Z μ v).bind supp = (localTensorMultiset (twI μ X) Z v).bind supp := by
        unfold TwistedTensorDatum; split_ifs
        · exact bind_support_of_cuspidal (cuspidal_bind_support fun a m => (gT' a m).1)
        · rfl
      rw [isobaricSupport_twist I, e1, e2, hT, bind_tw kχ fun a m => (gT a m).1, el, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id ((localTensorMultiset X Z v).bind supp)]
      exact Multiset.map_congr rfl fun a _ => tw_inv _ _
    · intro u
      have u' : Unit B' := by rw [← isobaric_twist_twist_inv μ B']; exact unit_tw I hμ u
      have i0 : BaseChangeAndInduction.IrrM (ψv v) (localTensorMultiset (twI μ X) Z v) := by
        have i1 := e3 u'
        unfold TwistedTensorDatum at i1; split_ifs at i1 with hs
        · exact irr_coarse G gT' (segments_are_points_of_mem_tenL I hs.1) i1
        · exact i1
      have i2 := irreducible_multiset_twist G gT' i0 (χ := (lch μ v)⁻¹) kχ.inv
      rw [hT, Multiset.map_map] at i2
      rwa [show (tw (lch μ v)⁻¹ ∘ tw (lch μ v) : Cl (ptV k v) → _) = id from funext (tw_inv _), Multiset.map_id] at i2
  refine ⟨by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_isobaricTwist, hr], ?_, main⟩
  filter_upwards [sph_ev' I X, sph_ev' I Z, sph_ev' I (twI (μ.pow (-1)) B'), S.finite_toSet.compl_mem_cofinite]
    with v a b c d
  exact satake_eq_tens_of_support_eq I a b c (main v d).1
end AutomorphicTensorProduct.TensorLocalData
