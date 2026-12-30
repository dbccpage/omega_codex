import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.IwahoriLevelLocal
section
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu)
variable {x y : Pt} {s : CharactersWithLocalConditions.G}
theorem fixes_iwahori_of_spherical {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (h : ρ.Sph) : Fixes ρ (AutomorphicRepresentationsGL.Iw x.v n) := by
  obtain ⟨z, z0, hz⟩ := h
  rw [AutomorphicTensorProduct.ParahoricSubgroups.iwahori_eq_parahoricSubgroup]
  exact ⟨z, z0, fun k hk => hz k (AutomorphicTensorProduct.ParahoricSubgroups.parahoricSubgroup_le_integralGL hk)⟩
theorem fixes_iwahori_of_unramified₂ {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (hn : 0 < n) (g : ρ.Good)
    (u : ∀ a ∈ rec' x _ ρ, IsUnramifiedIrreducible a.1.1) : Fixes ρ (AutomorphicRepresentationsGL.Iw x.v n) := by
  have L := LocalLanglandsCorrespondence.recs.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have W := LocalCoefficients.wlf
  obtain ⟨β, σ, c, m⟩ := AutomorphicRepresentationsGL.Lc.emb_sc W L g
  have h : AutomorphicRepresentationsGL.Lc.IsCuspidalSupport (rec' x _ ρ) (∑ i, rec' x _ (σ i)) := ⟨n, ρ, β, σ, g, rfl, c, m.subquotient_of_embedding, rfl⟩
  have e := AutomorphicRepresentationsGL.Lc.cs_sup W L h
  have q : LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct (cl ρ) (List.ofFn fun i => cl (σ i)) := ⟨n, ρ, β, σ, g, rfl, ⟨fun i => (c i).1, rfl⟩, m.subquotient_of_embedding⟩
  have cu : ∀ i, Cu (cl (σ i)) := fun i => LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal (AutomorphicRepresentationsGL.Lc.ne_B β i) (c i).1 (c i).2
  rw [AutomorphicTensorProduct.ParahoricSubgroups.iwahori_eq_parahoricSubgroup, AutomorphicTensorProduct.ParahoricSubgroups.iwahori_fixed_iff_unramified_support hn g, q.supp_eq_of_subquotient_supercuspidal (List.forall_mem_ofFn_iff.2 cu)]
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 ha)
  have U : Unr (rec' x _ (σ i)) := fun b hb => by
    have : b ∈ sup (rec' x _ ρ) := e ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, hb⟩
    obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 this
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hb
    exact ⟨rfl, u a ha⟩
  obtain ⟨z, z0, hz⟩ := (L.cas x _ _ (c i).1).2 U
  exact AutomorphicTensorProduct.ParahoricSubgroups.cusp_fix (μ := fun _ => 0) (cu i) ⟨z, z0, fun k hk => hz k (AutomorphicTensorProduct.ParahoricSubgroups.parahoricSubgroup_le_integralGL hk)⟩
def KillsInertialType (x : Pt) (φ : Par x) (N : Fld) : Prop := ∀ a ∈ φ, ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N → a.1.1.1 g = a.1.1.1 1
theorem KillsInertialType.mono {φ : Par x} {N N' : Fld} (h : KillsInertialType x φ N) (l : Gal N' ≤ Gal N) : KillsInertialType x φ N' :=
  fun a ha g hg b => h a ha g hg (l b)
theorem ex_kl (x : Pt) (φ : Par x) : ∃ N : Fld, FiniteDimensional ℚ N ∧ KillsInertialType x φ N := by
  have k : ∀ a : BoundedIrreducibleWeilCharacter x.k x.P, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N → a.1 g = a.1 1 := fun a => by
    obtain ⟨n, ρ, ⟨N, fd, h⟩, -, -, e⟩ := a.2
    refine ⟨N, fd, fun g hg b => ?_⟩
    have hw := (weil.le x).1 hg
    rw [e, ch, subgroupExtendByZero_of_mem₂ _ hw, subgroupExtendByZero_of_mem₂ _ (one_mem _), h ⟨g, hw⟩ hg b, h ⟨1, one_mem _⟩ (one_mem _) (one_mem _)]
  choose N a b using k
  obtain ⟨M, fd, -, l⟩ := exists_big (fun c : φ.toFinset => N c.1.1.1) fun c => a _
  exact ⟨M, fd, fun c hc g hg e => b _ g hg (l ⟨c, Multiset.mem_toFinset.2 hc⟩ e)⟩
theorem res_unr {φ : Par x} {N : Fld} (o : Ov x y s) (nm : (Gal N).Normal) (h : KillsInertialType x φ N) (l : LocalInertiaGroup y.k y.P ≤ Gal N) :
    ∀ a ∈ resP x y s φ, IsUnramifiedIrreducible a.1.1 := fun a ha => by
  obtain ⟨b, hb, ha⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hc
  obtain ⟨n, -, B⟩ := b.1.1.isB (b := True)
  refine ClassFieldsTheory.G.unr_all (o.res weil B) (fun g hg => ?_) d hd
  rw [restrictConjCharacter_of_mem ((weil.le y).1 hg), h b hb _ (o.memI.1 (o.leI hg)) (by simpa using nm.conj_mem _ (l hg) s⁻¹), B.one]
theorem small {N : Fld} (o : Ov x y s) (e : LocalInertiaGroup y.k y.P ≤ LocalInertiaGroup x.k y.P) (nm : (Gal N).Normal) (l : LocalInertiaGroup x.k x.P ≤ Gal N) :
    LocalInertiaGroup y.k y.P ≤ Gal N := fun g hg => by
  simpa [mul_assoc] using nm.conj_mem _ (l (o.memI.1 (e hg))) s
end
section
open AutomorphicRepresentationsGL TotallyRealModularity.CentralCharacterSatake
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem sat_prod (π : Cusp K (Fin n)) (hω : π.IsCC (Hecke.one K)) (v) (hs : (π.loc v).Sph) : (RamanujanSelberg.satR π v).prod = 1 := by
  obtain ⟨-, -, hS, hM⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hS.1 hs
  have hc : IsLocalCentralCharacter (π.loc v) ((Hecke.one K).loc v) := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.2.2.2.1 _ hω
  rw [hM α hα]
  obtain ⟨y, y0, hy⟩ := hs
  obtain ⟨hK, -, -, hH⟩ := RamanujanSelberg.hkL K n v
  have hy' : ∀ k ∈ RamanujanSelberg.KO v n, (π.loc v).π k y = y := fun k hk => hy k (hK ▸ hk)
  have key := (hH (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif n le_rfl).2 (π.loc v) α y hα hy'
  rw [dia_eq_scalar] at key
  set T : GLv (Fin n) v := GeneralLinearGroup.scalar (Fin n) (SymplecticTransfer.unif v) with hT
  have orb : MulAction.orbit (RamanujanSelberg.KO v n) ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = {((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)} := by
    ext h
    simp only [Set.mem_singleton_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = _
      rw [show k.1 * T = T * k.1 from sc_comm _ _]
      exact QuotientGroup.eq.2 (by rw [show (T * k.1)⁻¹ * T = k.1⁻¹ by group]; exact (RamanujanSelberg.KO v n).inv_mem k.2)
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  rw [orb, finsum_mem_singleton] at key
  have hm := (RamanujanSelberg.KO v n).inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)))
  generalize hO : Quotient.out ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = O at key hm
  have e1 : O = T * (O⁻¹ * T)⁻¹ := by group
  rw [e1, map_mul, Module.End.mul_apply, hy' _ hm, hc (SymplecticTransfer.unif v), esymm_card_eq_prod₂] at key
  have e2 : (Hecke.one K).loc v (SymplecticTransfer.unif v) = 1 := by simp [Hecke.loc_apply, Hecke.one]
  rw [e2] at key
  exact smul_left_injective ℂ y0 (by simpa using key.symm)
end
end TotallyRealModularity.IwahoriLevelLocal
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp UC incl)
open AutomorphicTensorProduct (cf und fd)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector)
theorem iwahoriLevelBaseChange_holds (T : CyclicBaseChange.ExactCuspidalBaseChange) : IwahoriLevelBaseChange := by
  intro k _ _ π₀ ⟨hw, hc⟩
  let u : UC k := ⟨⟨2, π₀⟩, two_pos, hw.1⟩
  have fin : {v | ¬ (π₀.loc v).Sph}.Finite := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π₀
  haveI := fin.to_subtype
  choose N₀ a b using fun v => IwahoriLevelLocal.ex_kl (ptV k v) ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters u).fin v)
  obtain ⟨N, fN, nm, l⟩ := exists_big (fun v : {v | ¬ (π₀.loc v).Sph} => N₀ v) fun v => a v
  refine ⟨N, fN, fun K _ _ h => ?_⟩
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace k) := inferInstance
  obtain ⟨⟨⟨n, π⟩, hn, uπ⟩, r, wb, hR⟩ := T k K h u Nat.prime_two ⟨w₀.embedding, 1 / 2, by
    show _ ∈ π₀.inf _
    rw [(weightTwoIffInfinitesimalCharacter_holds k π₀ hw.1).1 hw]; simp, by norm_num⟩
  obtain rfl : n = 2 := r
  letI := (incl h).toAlgebra
  have e : ∀ w : AutomorphicTensorProduct.Pl K, w.under (𝓞 k) = und h w := fun w => HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl)
  have ov : ∀ w : AutomorphicTensorProduct.Pl K, AutomorphicRepresentationsGL.PlaceLiesOver₆ h (und h w) w := fun w => e w ▸ (RamanujanSelberg.unramifiedParameterRestriction_holds k K h (fun _ => rfl) w).1
  have sp : ∀ w : AutomorphicTensorProduct.Pl K, (π₀.loc (und h w)).Sph → (π.loc w).Sph := fun w s => by
    obtain ⟨o, r⟩ := RamanujanSelberg.unramifiedParameterRestriction_holds k K h (fun _ => rfl) w
    have r1 := (r _ ((RamanujanSelberg.parU k u _).1.1 (e w ▸ s))).1
    exact (RamanujanSelberg.parU K ⟨⟨2, π⟩, hn, uπ⟩ w).1.2 (hR.1 _ w o ▸ r1)
  refine ⟨π, ⟨⟨uπ, fun w => ?_⟩, cc K 2 π two_pos uπ ?_⟩, wb, fun P hP => ?_⟩
  · exact (hR.2.1 ⟨w.1.comap (incl h), IsTotallyReal.isReal _⟩ w rfl).trans (hw.2 _)
  · filter_upwards [wb, BaseChangeAndInduction.eventually_placeUnder (h := h) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π₀)] with w b s
    have t : RamanujanSelberg.satR π w = (RamanujanSelberg.satR π₀ (und h w)).map (· ^ fd h w) :=
      (Bx.satI_singleton₂ π hn w).symm.trans (b.trans (congrArg _ (Bx.satI_singleton₂ π₀ two_pos _)))
    rw [t, Multiset.prod_map_pow, Multiset.map_id', IwahoriLevelLocal.sat_prod π₀ hc _ s, one_pow]
  have eu : und h (pt K P hP).v = (pt k P hP).v := CMBaseChange.und_eq_of_under_eq h P _ _ rfl rfl
  refine ⟨fun ⟨_, s⟩ => ⟨hP, sp _ (eu ▸ s)⟩, fun hI => ⟨hP, ?_⟩⟩
  obtain ⟨w, hw', ew⟩ : ∃ w : AutomorphicTensorProduct.Pl K, P.under (𝓞 K) = w.asIdeal ∧ w = (pt K P hP).v := ⟨_, rfl, rfl⟩
  refine ew ▸ ?_
  by_cases s : (π₀.loc (und h w)).Sph
  · exact IwahoriLevelLocal.fixes_iwahori_of_spherical (x := ptV K w) (sp w s)
  have m := weil.mv (pt K P hP) (ptV K w) le_rfl (ew ▸ (ptV K w).ov)
  have sm := IwahoriLevelLocal.small (x := pt K P hP) (y := ptV K w) ⟨le_rfl, m.1, m.2⟩ le_rfl nm hI
  refine IwahoriLevelLocal.fixes_iwahori_of_unramified₂ (x := ptV K w) two_pos (LocalHarmonicAnalysis.locAll.1 _ _ π w).1.1 ?_
  have t := IwahoriLevelLocal.res_unr (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (ov w)) nm ((b _).mono (l ⟨_, s⟩)) sm
  rw [← hR.1 _ w (ov w)] at t
  exact t
end TotallyRealModularity
end
end
