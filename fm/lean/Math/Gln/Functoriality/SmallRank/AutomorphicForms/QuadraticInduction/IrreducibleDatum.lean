import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.SplitLocalIdentities
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.LocalPadding
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem exists_small_unlinkedSegmentProduct {x : Pt} {χ : Chr x} (k : Continuous χ) {t : ℝ}
    (h : ∀ u : x.Kˣ, ‖(χ u : ℂ)‖ = ‖(u : x.K)‖ ^ t) (ht : |t| < 1 / 2) : ∃ M, IsUnlinkedSegmentProduct (ch χ) M ∧ Sm M := by
  have c := cuspidal_charClass k
  have s := AutomorphicTensorProduct.isUnlinkedSegmentProduct_qs_singleton (x := x) (p := (ch χ, 0)) c
  rw [AutomorphicTensorProduct.segmentClass_zero c] at s
  refine ⟨_, s, fun p hp => ?_⟩
  rw [Multiset.mem_singleton.1 hp]
  exact ⟨c, t, fun u => by rw [centralChar_charClass k, dim_charClass k, Nat.cast_one, one_mul]; exact h u, ht⟩
theorem abs_re_unramifiedExponent_lt_half (hg : Glob) (he : LocalExponentBounds) {k : Fld} [NumberField k] (b : CF k) (ub : b.f.Unitary) (w : AutomorphicTensorProduct.Pl k)
    (hs : (b.f.loc w).Sph) {z : ℂ} (hz : z ∈ Ai.Zs (localComponentClass b.f w)) : |z.re| < 1 / 2 := by
  obtain ⟨g, wg, G, hdm, hgp, -⟩ := hg k b.rk b.f w b.2
  obtain ⟨M, s, z0⟩ := AutomorphicTensorProduct.spherical_segments_are_points G b.2 g wg hs
  obtain ⟨M', s', sm⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global hg he k b w ub
  have e : M' = M := s.uniq s'
  subst e
  have m : ch (nu _ z) ∈ supp (localComponentClass b.f w) := by
    rw [Ai.support_eq_map_classUnramifiedExponents hg b w hs]; exact Multiset.mem_map_of_mem (fun z => ch (nu _ z)) hz
  have m' := m
  erw [s.supp] at m'
  obtain ⟨p, hp, hq⟩ := Multiset.mem_bind.1 m'
  have e0 : p.1 = ch (nu _ z) := by
    have := z0 p hp
    simp [AutomorphicTensorProduct.str, this] at hq
    rw [hq]
    simp [BaseChangeAndInduction.nu_zero, tw_one]
  obtain ⟨c, t, et, lt⟩ := sm p hp
  rw [e0] at et
  have k0 := nu_cont (x := ptV k w) z
  have : z.re = t := by
    have u := et (SymplecticTransfer.unif (ptV k w).v)
    rw [centralChar_charClass k0, dim_charClass k0, Cv.norm_nu, Nat.cast_one, one_mul] at u
    have q1 := SymplecticTransfer.one_lt_residueCard₇ (ptV k w).v
    have n1 : ‖((SymplecticTransfer.unif (ptV k w).v : (ptV k w).Kˣ) : (ptV k w).K)‖ = (SymplecticTransfer.qv (ptV k w).v)⁻¹ := by
      simpa using SymplecticTransfer.norm_unif_zpow (ptV k w).v 1
    rw [n1] at u
    exact (Real.rpow_right_inj (inv_pos.2 (by linarith)) (inv_ne_one.2 q1.ne')).1 u
  rwa [this]
theorem induction_datum_irreducible_of (hg : Glob) (he : LocalExponentBounds) (P : AutomorphicTensorProduct.Places) : InductionDatumIrreducible := by
  intro k k' _ _ _ s σ η C tr b v ub gv
  have G := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v
  obtain ⟨dg, -⟩ := Ai.dat_gen P hg C Nat.prime_two b v gv
  refine AutomorphicTensorProduct.irreducible_multiset_of_small_segments G dg fun a ha => ?_
  obtain ⟨w, hw, ha'⟩ := Ai.exists_mem_of_mem_finset_sum ha
  have hu := BaseChangeAndInduction.mem_placesOver₆.1 hw
  unfold Ai.InductionLocalDatum at ha'
  by_cases hs : SplitIn C.le v
  · obtain ⟨e, he'⟩ := exists_isSplitCompletionIso_of_splitIn P C Nat.prime_two hu hs
    have tp := splE_incl he' (fd_split P C Nat.prime_two hu hs)
    rw [if_pos hs] at ha'
    by_cases hsph : (b.f.loc w).Sph
    · rw [if_pos hsph] at ha'
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ha'
      exact exists_small_unlinkedSegmentProduct (nu_cont z) (fun u => Cv.norm_nu z u) (abs_re_unramifiedExponent_lt_half hg he b ub w hsph hz)
    · have hx : ∃ e, IsSplitCompletionIso (incl C.le) v w e := ⟨e, he'⟩
      rw [if_neg hsph, dif_pos hx, isSplitCompletionIso_unique hx.choose_spec he'] at ha'
      rw [Multiset.mem_singleton.1 ha']
      obtain ⟨M, sM, mM⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global hg he k' b w ub
      obtain ⟨-, -, -, hdm, hgp, -⟩ := hg k' b.rk b.f w b.2
      refine exists_small_segments_pull tp G (by rw [hdm]; exact b.2) ?_ sM mM
      have := generic_pull_class tp hgp
      rwa [Ai.psi_pull_eq he'] at this
  · have hsph := gv.resolve_left hs w hw
    rw [if_neg hs, if_pos hsph] at ha'
    obtain ⟨z, hz, ha2⟩ := Multiset.mem_bind.1 ha'
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 ha2
    have hc : Continuous ⇑(nu (ptV k v) z * lch η v ^ j) := by
      refine (continuous_congr fun x => ?_).1 ((nu_cont z).mul ((continuous_heckeChar_localChar η v).pow j))
      simp
    refine exists_small_unlinkedSegmentProduct hc (fun u => ?_) (abs_re_unramifiedExponent_lt_half hg he b ub w hsph hz)
    have uη := norm_localCharacter_eq_one (isUnitaryHeckeCharacter_of_cyclic_prime C Nat.prime_two) v u
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, uη,
      one_pow, mul_one, Cv.norm_nu]
end TotallyRealFunctoriality
