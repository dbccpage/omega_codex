import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.LocalIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.SimpleSupercuspidalFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.IrreducibleDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.TwistLifting
open NumberField Filter
open scoped Classical SimpleTraceFormula.SpectralComparison
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out ClassSubquotientOfProduct)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂ BaseChangeAndInduction.Ai.SimpleSupercuspidalChoice BaseChangeAndInduction.InductionLocalClassLemmas
open TotallyRealFunctoriality (GoodAt)
open TotallyRealFunctoriality.SimpleSupercuspidalFactors
theorem locO : CyclicInductionLocalCompatibility := by
  intro k k' _ _ d s σ η C hd b n hn ρ T c ub G PK PdK εK J v hv P Pd ε L t
  have gl : Glob := BaseChangeAndInduction.Main.glob
  have g1 : G1L := BaseChangeAndInduction.Main.g1L
  have P' : AutomorphicTensorProduct.Places := AutomorphicTensorProduct.places
  obtain ⟨uρ, uT, W, X, c0, c1, loc, -⟩ := G
  have hg := (Ai.dat_gen P' gl C hd b v hv).1
  by_cases hs : SplitIn C.le v
  · have cv1 : c v = 1 := c_split gl P' C hd hs ρ T hn X (c v) (loc v 1 continuous_const)
    have per := fun (w : AutomorphicTensorProduct.Pl k') (m : w ∈ ov C.le v) =>
      local_factors_prod_of_split gl P' C hd (BaseChangeAndInduction.mem_placesOver₆.1 m) hs ρ T hn X b (Pf := P) (Pdf := Pd) (εf := ε)
        (fun a h => hg a (Multiset.mem_sum.2 ⟨w, m, h⟩)) (fun a h => L a (Multiset.mem_sum.2 ⟨w, m, h⟩)) (J w)
    have ev : ∀ w ∈ ov C.le v, ∀ Q : Polynomial ℂ, evq w Q t = evq v Q t := fun w m Q => by
      have hu := BaseChangeAndInduction.mem_placesOver₆.1 m
      have hq : SymplecticTransfer.qv w = SymplecticTransfer.qv v := by
        rw [qv_eq_qv_placeUnder_pow_residueDegree C.le w, hu, fd_split P' C hd hu hs, pow_one]
      simp only [evq, hq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Ai.Dat, sum_map_prod]
      refine Finset.prod_congr rfl fun w m => ?_
      rw [(per w m).1, ev w m, BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂]
    · rw [Ai.Dat, sum_map_prod]
      refine Finset.prod_congr rfl fun w m => ?_
      rw [(per w m).2.1, ev w m, BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂]
    · rw [Ai.Dat, sum_map_prod, cv1, one_pow, one_mul]
      exact Finset.prod_congr rfl fun w m => (congrFun (per w m).2.2 t).symm
  · obtain ⟨w, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton P' C hd v).1 hs
    have sph := (hv.resolve_left hs) w (by rw [hw]; exact Finset.mem_singleton_self w)
    have eD : Ai.Dat C.le η d b v = Ai.InductionLocalDatum C.le η d b v w := by simp [Ai.Dat, hw]
    rw [eD] at hg L ⊢
    simp only [hw, Finset.prod_singleton]
    obtain ⟨e1, e2, e3⟩ := local_identity_at_nonsplit_place gl g1 C hd hw hs ρ hn uρ T uT (c v) (c0 v) (loc v) b sph hg L (J w) t
    refine ⟨e1, e2, ?_⟩
    rw [e3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (c0 v), one_pow, one_mul]
theorem monomial_local_factors : CyclicInductionMonomialFactors := by
  intro k k' _ _ d s σ η C hd b n hn v t ub hcop hbn
  have hSS : SimpleTraceFormula.SimpleSupercuspidalProperties := SimpleTraceFormula.simpleSupercuspidal_types
  have gl : Glob := BaseChangeAndInduction.Main.glob
  have LN : WeakLiftNonSplitProperties := BaseChangeAndInduction.Main.locN
  by_cases hex : ∃ ρ T c l, IsCyclicBaseChangePair C.le η d hn ρ T c ∧ t.In (ρ.loc v) l
  swap
  · exact ⟨1, 0, one_ne_zero, fun ρ T c l G hin => absurd ⟨ρ, T, c, l, G, hin⟩ hex⟩
  obtain ⟨ρ₀, T₀, c₀, l₀, ⟨u₀, uT₀, W₀, X₀, c₀0, -, loc₀, -⟩, hin₀⟩ := hex
  obtain ⟨l₀0, cu₀, -⟩ := unramified_twist_of_same_type hSS hn t ρ₀ ρ₀ hin₀ hin₀
  have S₀ := fun w (hu : und C.le w = v) => sup_one LN C hd hcop hn u₀ uT₀ W₀ X₀ hu cu₀
  have hw : ∀ w, ∃ (f : ℤ) (a : ℂ), w ∈ ov C.le v → a ≠ 0 ∧
      MeromorphicEq (multisetGammaFactor (isobaricSupport {cf T₀ hn} w) (isobaricSupport {b} w) (ψv w)) fun s => a * (SymplecticTransfer.qv w : ℂ) ^ (-(f * s)) := fun w => by
    by_cases m : w ∈ ov C.le v
    · obtain ⟨a, ha⟩ := (S₀ w (BaseChangeAndInduction.mem_placesOver₆.1 m)).1
      obtain ⟨f, c, c0, e⟩ := mono_of b hn T₀ hbn ha
      exact ⟨f, c, fun _ => ⟨c0, e⟩⟩
    · exact ⟨0, 0, fun h => absurd h m⟩
  choose f a hf using hw
  set F : ℤ := ∑ w ∈ ov C.le v, (fd C.le w : ℤ) * f w with hF
  set A : ℂ := ∏ w ∈ ov C.le v, a w with hA
  have A0 : A ≠ 0 := Finset.prod_ne_zero_iff.2 fun w m => (hf w m).1
  refine ⟨A * (l₀ ^ F)⁻¹ * (c₀ v ^ b.rk)⁻¹, F,
    mul_ne_zero (mul_ne_zero A0 (inv_ne_zero (zpow_ne_zero _ l₀0))) (inv_ne_zero (pow_ne_zero _ (c₀0 v))),
    fun ρ T c l G hin PK PdK εK J => ?_⟩
  obtain ⟨uρ, uT, W, X, c0, -, loc, -⟩ := G
  obtain ⟨l0, cu, Δ, eΔ, el⟩ := unramified_twist_of_same_type hSS hn t ρ ρ₀ hin hin₀
  have S := fun w (hu : und C.le w = v) => sup_one LN C hd hcop hn uρ uT W X hu cu
  have E := fun w (m : w ∈ ov C.le v) =>
    let ⟨_, ha⟩ := (S w (BaseChangeAndInduction.mem_placesOver₆.1 m)).1
    eps_of b hn T hbn ha (J w)
  have cc : c v = c₀ v := by
    by_cases hs : SplitIn C.le v
    · rw [c_split gl AutomorphicTensorProduct.places C hd hs ρ T hn X (c v) (loc v 1 continuous_const),
        c_split gl AutomorphicTensorProduct.places C hd hs ρ₀ T₀ hn X₀ (c₀ v) (loc₀ v 1 continuous_const)]
    · obtain ⟨w, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd v).1 hs
      exact (gamma_const_eq_of_nonsplit gl LN C hd hw ρ₀ ρ T₀ T hn u₀ uρ uT₀ uT W₀ W Δ eΔ (c₀ v) (c v) (loc₀ v 1 continuous_const)
        (loc v 1 continuous_const)).symm
  refine ⟨fun w m => ⟨(E w m).1, (E w m).2.1⟩, fun s => ?_⟩
  obtain ⟨-, -, ct⟩ := eps_fin RankinSelbergTheory.Main.sha hn b.2 J
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v
  have Ew : ∀ w ∈ ov C.le v, εK w s = a w * (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * (s + Δ))) := fun w m => by
    have hu := BaseChangeAndInduction.mem_placesOver₆.1 m
    have sh := (S₀ w hu).2 ρ T Δ uρ uT W X eΔ
    have e1 := (E w m).2.2
    rw [sh] at e1
    have e2 := e1.trans (BaseChangeAndInduction.Ai.gam_shift (f := f w) (psi_good w) (allCuspidal_isobaricSupport _ w) (allCuspidal_isobaricSupport _ w) Δ ⟨a w, (hf w m).1, (hf w m).2⟩)
    have e3 : MeromorphicEq (εK w) fun t => a w * (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * (t + Δ))) :=
      e2.trans (((hf w m).2.mul (MeromorphicEq.rfl (f := fun _ => (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * Δ))))).trans (MeromorphicEq.of_eq fun t => by
        show a w * _ * _ = _
        rw [Ai.cpow_neg_mul_add_eq_mul _ (SymplecticTransfer.residueCard_ne_zero₄ w)]; ring))
    have qw : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
    exact congrFun (e3.eq_of_cont (ct w) (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl qw)))) s
  have z : ((SymplecticTransfer.qv v : ℂ) ^ (-Δ) * l₀ * (SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ F = l₀ ^ F * (SymplecticTransfer.qv v : ℂ) ^ (-((F : ℂ) * (s + Δ))) := by
    have z1 : (SymplecticTransfer.qv v : ℂ) ^ (-Δ) * l₀ * (SymplecticTransfer.qv v : ℂ) ^ (-s) = l₀ * (SymplecticTransfer.qv v : ℂ) ^ (-(s + Δ)) := by
      rw [neg_add, Complex.cpow_add _ _ q0]; ring
    rw [z1, mul_zpow, ← Complex.cpow_int_mul, mul_neg]
  rw [Finset.prod_congr rfl Ew, Finset.prod_mul_distrib, Ai.prod_placesAbove_residueCard_cpow C.le f v (s + Δ), cc, el, z, ← hF, ← hA]
  have l1 : l₀ ^ F ≠ 0 := zpow_ne_zero _ l₀0
  have c1 : c₀ v ^ b.rk ≠ 0 := pow_ne_zero _ (c₀0 v)
  field_simp
theorem irrO : CyclicInductionLocalIrreducibility := by
  intro k k' _ _ d s σ η C hd b v ub gv
  have hg : Glob := BaseChangeAndInduction.Main.glob
  have he : LocalExponentBounds := BaseChangeAndInduction.Main.exponentBounds_holds
  have P : AutomorphicTensorProduct.Places := AutomorphicTensorProduct.places
  have G := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v
  obtain ⟨dg, -⟩ := Ai.dat_gen P hg C hd b v gv
  refine AutomorphicTensorProduct.irreducible_multiset_of_small_segments G dg fun a ha => ?_
  obtain ⟨w, hw, ha'⟩ := Ai.exists_mem_of_mem_finset_sum ha
  have hu := BaseChangeAndInduction.mem_placesOver₆.1 hw
  unfold Ai.InductionLocalDatum at ha'
  by_cases hs : SplitIn C.le v
  · obtain ⟨e, he'⟩ := exists_isSplitCompletionIso_of_splitIn P C hd hu hs
    have tp := splE_incl he' (fd_split P C hd hu hs)
    rw [if_pos hs] at ha'
    by_cases hsph : (b.f.loc w).Sph
    · rw [if_pos hsph] at ha'
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ha'
      exact TotallyRealFunctoriality.exists_small_unlinkedSegmentProduct (nu_cont z) (fun u => Cv.norm_nu z u) (TotallyRealFunctoriality.abs_re_unramifiedExponent_lt_half hg he b ub w hsph hz)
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
      refine (continuous_congr fun x => ?_).1 ((nu_cont z).mul ((BaseChangeAndInduction.continuous_heckeChar_localChar η v).pow j))
      simp
    refine TotallyRealFunctoriality.exists_small_unlinkedSegmentProduct hc (fun u => ?_) (TotallyRealFunctoriality.abs_re_unramifiedExponent_lt_half hg he b ub w hsph hz)
    have uη := norm_localCharacter_eq_one (isUnitaryHeckeCharacter_of_cyclic_prime C hd) v u
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, uη,
      one_pow, mul_one, Cv.norm_nu]
end UnitaryConverseTheorem.SolubleBaseChangeInduction
