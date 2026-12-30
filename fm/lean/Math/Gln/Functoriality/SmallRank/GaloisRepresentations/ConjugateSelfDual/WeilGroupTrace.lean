import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.KernelIndex
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.FromSplitPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)
variable {N l : ℕ} [Fact l.Prime]

theorem normPowCharacter_placeBelow_eq {k : Fld} [NumberField k] {P : Ideal Zb} (hP : P.IsMaximal) (z : ℂ) :
    BaseChangeAndInduction.nu (ptV k (pk k P hP).v) z = BaseChangeAndInduction.nu (pk k P hP) z :=
  MonoidHom.ext fun a => Units.ext (by
    have : ((ptV k (pk k P hP).v).q : ℂ) = ((pk k P hP).q : ℂ) := by rw [BaseChangeAndInduction.SupportCharacterSeparation.qc, BaseChangeAndInduction.SupportCharacterSeparation.qc]; rfl
    exact (E.coe_normQuasicharacter (x := ptV k (pk k P hP).v) z a).trans
      ((congrArg (· ^ (-(E.F.od a : ℂ) * z)) this).trans (E.coe_normQuasicharacter (x := pk k P hP) z a).symm))

lemma zp {q : ℂ} (q0 : q ≠ 0) (m : ℕ) (z : ℂ) (j : ℤ) :
    (q ^ m * q ^ (-z)) ^ (-j) = q ^ ((j : ℂ) * z) * q ^ ((j : ℂ) * (-(m : ℂ))) := by
  have e : q ^ m * q ^ (-z) = q ^ ((m : ℂ) - z) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ q0, Complex.cpow_natCast]
  rw [e, ← Complex.cpow_int_mul, ← Complex.cpow_add _ _ q0]
  congr 1; push_cast; ring

def weilGroupComplexRep {k : Fld} [NumberField k] {P : Ideal Zb} (hP : P.IsMaximal) (ι : Ql l ≃+* ℂ) {r : Rep N (Ol l)}
    (ir : IsRep (Gal k) r) : (pk k P hP).W →* Matrix (Fin N) (Fin N) ℂ where
  toFun w := (gen r w).val.map ι
  map_one' := by
    have := (GaloisRepresentationBasics.toH (hom_gen ir.1)).map_one
    have e : (gen r 1).val = 1 := this
    simp [e]
  map_mul' a b := by
    have mem : ∀ w : (pk k P hP).W, (w : G) ∈ Gal k := fun w => ((WeilGroupRankOne.weil.le _).2 w.2).2
    have e : (gen r (a * b : (pk k P hP).W)).val = (gen r a).val * (gen r b).val := by
      rw [Subgroup.coe_mul, hom_gen ir.1 _ (mem a) _ (mem b)]; rfl
    rw [e]
    exact Matrix.map_mul

lemma trace_rho {k : Fld} [NumberField k] {P : Ideal Zb} (hP : P.IsMaximal) (ι : Ql l ≃+* ℂ) {r : Rep N (Ol l)}
    (ir : IsRep (Gal k) r) (w) : (weilGroupComplexRep hP ι ir w).trace = ι (gen r w).val.trace := by
  simp [weilGroupComplexRep, Matrix.trace, map_sum]

variable {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ}

theorem tr_sph (I : AutomorphicTensorProduct.In) (hO : Odd N) {π : Cusp k (Fin N)} {P : Ideal Zb} (hP : P.IsMaximal)
    {r : Rep N (Ol l)} (ir : IsRep (Gal k) r) (fr : HasFrobeniusCharpoly ι k P r (Pol k π P hP))
    (sph : (π.loc (pk k P hP).v).Sph) (ξ : Fin N → BaseChangeAndInduction.Chr (pk k P hP))
    (hs : supp (cl (x := pk k P hP) (π.loc (pk k P hP).v)) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξ i))
    (g : (pk k P hP).W) :
    ι (gen r g).val.trace = ∑ i, chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g := by
  have hN : 0 < N := hO.pos
  obtain ⟨-, Z, e1, e2⟩ := (I.glob k N π (pk k P hP).v hN).2.2.2.2.2.2.2.2.2.1 sph
  obtain ⟨m, hm⟩ := hO
  have e2' : Finset.univ.val.map ξ = Z.map (BaseChangeAndInduction.nu (pk k P hP)) := by
    apply Multiset.map_injective (BaseChangeAndInduction.charClass_injective (x := pk k P hP))
    rw [Multiset.map_map, Multiset.map_map]
    refine (hs.symm.trans e2).trans (Multiset.map_congr rfl fun z _ => ?_)
    rw [normPowCharacter_placeBelow_eq]; rfl
  obtain ⟨p1, p2, -, -⟩ := WeilGroupRankOne.weil.phi (pk k P hP)
  have hF : IsFrob k P (Phi k P)⁻¹ := by
    have d1 := (WeilGroupRankOne.weil.ker (pk k P hP) 1 (one_mem _)).1.2 (one_mem _)
    have d2 := WeilGroupRankOne.weil.mul (pk k P hP) _ p1 _ (inv_mem p1)
    rw [mul_inv_cancel, d1, p2] at d2
    exact (WeilGroupRankOne.weil.ker (pk k P hP) _ (inv_mem p1)).2.1 (by linarith)
  have hu : ∀ g : (pk k P hP).W, (g : G) ∈ LocalInertiaGroup (pk k P hP).k (pk k P hP).P → weilGroupComplexRep hP ι ir g = 1 := fun g hg => by
    show (gen r g).val.map ι = 1
    have : r g = 1 := fr.1 g hg
    simp [gen, this]
  have R := GaloisRepresentationBasics.rho_eq (weilGroupComplexRep hP ι ir) hu g
  have hc : ((weilGroupComplexRep hP ι ir).toHomUnits ⟨_, p1⟩).val.charpoly = GaloisRepresentationBasics.pol ((AutomorphicTensorProduct.sat (π.loc (pk k P hP).v)).map
      fun a => (SymplecticTransfer.qv (pk k P hP).v : ℂ) ^ ((N - 1) / 2) * a) := by
    have e : ((weilGroupComplexRep hP ι ir).toHomUnits ⟨_, p1⟩).val = (gen r (Phi k P)).val.map ι.toRingHom := rfl
    have f := fr.2 _ hF
    rw [inv_inv] at f
    rw [e, Matrix.charpoly_map, f, Pol, GaloisRepresentationBasics.pol, Multiset.map_map]
    rfl
  rw [← trace_rho hP ι ir, R, GaloisRepresentationBasics.tr_zpow hc, e1, Multiset.map_map, Multiset.map_map]
  show _ = (Finset.univ.val.map fun i => chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g).sum
  have e3 : (Finset.univ.val.map fun i => chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g) =
      (Finset.univ.val.map ξ).map fun χ => chQ (pk k P hP) (χ * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g := by
    rw [Multiset.map_map]; rfl
  rw [e3, e2', Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  have hq : (SymplecticTransfer.qv (pk k P hP).v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ (pk k P hP).v).ne'
  have c1 : (1 - (N : ℂ)) / 2 = -(m : ℂ) := by rw [hm]; push_cast; ring
  have c2 : (N - 1) / 2 = m := by omega
  simp only [Function.comp_apply]
  rw [c1, c2]
  refine (zp hq m z _).trans ?_
  rw [chQ, subgroupExtendByZero_coe, MonoidHom.mul_apply, Units.val_mul]
  have o := fun s => ClassFieldsTheory.X.om_recL_eq_nrm ClassFieldsTheory.classFieldTheory_of_reciprocity (y := pk k P hP) s g
  have e4 := o z
  have e5 := o (-(m : ℂ))
  rw [nrm] at e4 e5
  have qc := BaseChangeAndInduction.SupportCharacterSeparation.qc (pk k P hP)
  rw [show (GaloisComparison.qq (pk k P hP).k (pk k P hP).P : ℂ) = (SymplecticTransfer.qv (pk k P hP).v : ℂ) from qc] at e4 e5
  exact (congrArg₂ (· * ·) e4 e5).symm
end UnitarySimilitudeShimura.FromSplitPrimes
end
end
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.FromSplitPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)

section
variable {x : Pt}

theorem unr_small {χ : BaseChangeAndInduction.Chr x} (h : ∀ u ∈ WeilDeligneTheory.F.CompletionUnits x.v, χ u = 1) {t : ℝ}
    (ht : ∀ a, ‖(χ a : ℂ)‖ = ‖(BaseChangeAndInduction.nu x t a : ℂ)‖) : ∃ z : ℂ, χ = BaseChangeAndInduction.nu x z ∧ z.re = t := by
  obtain ⟨z, rfl⟩ := BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.2 h
  refine ⟨z, rfl, ?_⟩
  have e := ht (SymplecticTransfer.unif x.v)
  rw [BaseChangeAndInduction.SupportCharacterSeparation.nu_unif, BaseChangeAndInduction.SupportCharacterSeparation.nu_unif] at e
  have q0 := SymplecticTransfer.residueCard_pos₃ x.v
  have q1 := SymplecticTransfer.one_lt_residueCard₇ x.v
  rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.norm_cpow_eq_rpow_re_of_pos q0] at e
  have := (Real.rpow_right_inj q0 q1.ne').1 e
  simpa using this

theorem exists_eta (H : Subgroup x.Kˣ) (ho : IsOpen (H : Set x.Kˣ)) (hi : H.index ≠ 0) (ht : H ≠ ⊤) :
    ∃ (d : ℕ) (η : BaseChangeAndInduction.Chr x), d.Prime ∧ Continuous η ∧ η ≠ 1 ∧ η ^ d = 1 ∧ H ≤ η.ker := by
  have : H.FiniteIndex := ⟨hi⟩
  obtain ⟨a, ha⟩ : ∃ a, a ∉ H := by
    by_contra n
    push Not at n
    exact ht ((Subgroup.eq_top_iff' H).2 n)
  have ne : (QuotientGroup.mk a : x.Kˣ ⧸ H) ≠ 1 := fun e => ha ((QuotientGroup.eq_one_iff a).1 e)
  have : NeZero (Monoid.exponent (x.Kˣ ⧸ H)) := ⟨by exact Monoid.exponent_ne_zero_of_finite (G := x.Kˣ ⧸ H)⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (x.Kˣ ⧸ H) ℂ ne
  have p1 : φ ^ Nat.card (x.Kˣ ⧸ H) = 1 := MonoidHom.ext fun q => by
    rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one']; simp
  have m0 : orderOf φ ≠ 0 := fun e =>
    (Nat.card_pos (α := x.Kˣ ⧸ H)).ne' (Nat.eq_zero_of_zero_dvd (e ▸ orderOf_dvd_of_pow_eq_one p1))
  have m1 : orderOf φ ≠ 1 := fun e => hφ (by rw [orderOf_eq_one_iff.1 e]; rfl)
  have dp := Nat.minFac_prime m1
  have dd := Nat.minFac_dvd (orderOf φ)
  have od := orderOf_pow_orderOf_div m0 dd
  set ψ := φ ^ (orderOf φ / (orderOf φ).minFac) with hψ
  refine ⟨(orderOf φ).minFac, ψ.comp (QuotientGroup.mk' H), dp, ?_, fun e => ?_, ?_, ?_⟩
  · refine continuous_of_continuousAt_one _ ?_
    refine (continuousAt_const (y := (1 : ℂˣ))).congr ?_
    filter_upwards [ho.mem_nhds (one_mem H)] with g hg
    have : (QuotientGroup.mk g : x.Kˣ ⧸ H) = 1 := (QuotientGroup.eq_one_iff g).2 hg
    show (1 : ℂˣ) = ψ (QuotientGroup.mk g)
    rw [this, map_one]
  · have : ψ = 1 := MonoidHom.ext fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact congrArg (fun f : x.Kˣ →* ℂˣ => f g) e
    rw [this, orderOf_one] at od
    exact dp.one_lt.ne od
  · ext g
    have := congrArg (fun f : (x.Kˣ ⧸ H) →* ℂˣ => f (QuotientGroup.mk' H g))
      (show ψ ^ (orderOf φ).minFac = 1 by rw [← od]; exact pow_orderOf_eq_one ψ)
    simpa using congrArg Units.val this
  · intro u hu
    have : (QuotientGroup.mk u : x.Kˣ ⧸ H) = 1 := (QuotientGroup.eq_one_iff u).2 hu
    refine MonoidHom.mem_ker.2 ?_
    show ψ (QuotientGroup.mk u) = 1
    rw [this, map_one]

theorem index_comap_lt_and_ne_zero {A B : Type} [CommGroup A] [CommGroup B] (H K : Subgroup A) (f : B →* A) (hr : f.range = K)
    (hl : H ≤ K) (hK : K ≠ ⊤) (hi : H.index ≠ 0) : (H.comap f).index < H.index ∧ (H.comap f).index ≠ 0 := by
  rw [Subgroup.index_comap, hr]
  have e := Subgroup.relIndex_mul_index hl
  have a : H.relIndex K ≠ 0 := fun z => hi (by rw [← e, z, zero_mul])
  have b : K.index ≠ 0 := fun z => hi (by rw [← e, z, mul_zero])
  have c : K.index ≠ 1 := fun z => hK (Subgroup.index_eq_one.1 z)
  refine ⟨?_, a⟩
  rw [← e]
  exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero a) (by omega)

theorem exists_H {ι : Type} [Fintype ι] (a : x.Kˣ) (ha : WeilDeligneTheory.F.od a ≠ 0) (ξ : ι → BaseChangeAndInduction.Chr x)
    (c : ∀ i, Continuous (ξ i)) : ∃ H : Subgroup x.Kˣ, IsOpen (H : Set x.Kˣ) ∧ H.index ≠ 0 ∧ a ∈ H ∧
      ∀ u ∈ H, u ∈ WeilDeligneTheory.F.CompletionUnits x.v → ∀ i, ξ i u = 1 := by
  choose n hn using fun i => WeilDeligneTheory.F.exists_principalUnits_le_ker (x := x) (ξ i) (c i)
  obtain ⟨n₀, h1, h2⟩ : ∃ n₀ : ℤ, n₀ ≤ 0 ∧ ∀ i, n₀ ≤ n i :=
    ⟨-∑ i, |n i|, by simpa using Finset.sum_nonneg fun i _ => abs_nonneg (n i), fun i => by
      have := Finset.single_le_sum (f := fun i => |n i|) (fun i _ => abs_nonneg (n i)) (Finset.mem_univ i)
      have := neg_abs_le (n i)
      linarith⟩
  have hPO : ∀ p ∈ WeilDeligneTheory.F.PrincipalUnits₅ x.v n₀, p ∈ WeilDeligneTheory.F.CompletionUnits x.v := fun p hp => WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 hp.1
  set H : Subgroup x.Kˣ := Subgroup.closure {a} ⊔ WeilDeligneTheory.F.PrincipalUnits₅ x.v n₀ with hH
  have oH : IsOpen (H : Set x.Kˣ) := Subgroup.isOpen_mono le_sup_right (WeilDeligneTheory.F.isOpen_principalUnits₃ _ _)
  have aH : a ∈ H := (le_sup_left : _ ≤ H) (Subgroup.mem_closure_singleton.2 ⟨1, by simp⟩)
  refine ⟨H, oH, ?_, aH, fun u hu hO i => ?_⟩
  · set O := WeilDeligneTheory.F.CompletionUnits x.v
    have hc : CompactSpace O := isCompact_iff_compactSpace.1 (WeilDeligneTheory.F.isCompact_completionUnits x.v)
    have r1 : H.relIndex O ≠ 0 := by
      have := Subgroup.quotient_finite_of_isOpen (H.subgroupOf O) (oH.preimage continuous_subtype_val)
      exact Subgroup.index_ne_zero_of_finite
    have e1 : H.relIndex (H ⊔ O) = H.relIndex O := Subgroup.relIndex_sup_left O H
    have : NeZero (WeilDeligneTheory.F.od a).natAbs := ⟨Int.natAbs_ne_zero.2 ha⟩
    let f : x.Kˣ →* Multiplicative (ZMod (WeilDeligneTheory.F.od a).natAbs) :=
      MonoidHom.mk' (fun u => Multiplicative.ofAdd ((WeilDeligneTheory.F.od u : ℤ) : ZMod (WeilDeligneTheory.F.od a).natAbs)) fun u w => by
        rw [WeilDeligneTheory.F.completion_ord_mul, Int.cast_add]; rfl
    have kf : f.ker ≤ H ⊔ O := fun u hu => by
      have h0 : ((WeilDeligneTheory.F.od u : ℤ) : ZMod (WeilDeligneTheory.F.od a).natAbs) = 0 := hu
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
      rw [Int.natCast_natAbs] at ht
      obtain ⟨s, hs⟩ : WeilDeligneTheory.F.od a ∣ WeilDeligneTheory.F.od u := (abs_dvd _ _).1 ⟨t, ht⟩
      have hu' : u * a ^ (-s) ∈ O := WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 (by rw [WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, hs]; ring)
      have : u = a ^ s * (u * a ^ (-s)) := by rw [mul_comm u, ← mul_assoc, ← zpow_add]; simp
      rw [this]
      exact mul_mem ((le_sup_left : H ≤ H ⊔ O) (zpow_mem aH s)) ((le_sup_right : O ≤ H ⊔ O) hu')
    have r2 : (H ⊔ O).index ≠ 0 := fun z => by
      have d := Subgroup.index_dvd_of_le kf
      rw [z] at d
      have : f.ker.index ≠ 0 := by
        rw [Subgroup.index_ker]; exact Nat.card_pos.ne'
      exact this (Nat.eq_zero_of_zero_dvd d)
    rw [← Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ O), e1]
    exact mul_ne_zero r1 r2
  · obtain ⟨y, hy, p, hp, rfl⟩ := Subgroup.mem_sup.1 hu
    obtain ⟨t, rfl⟩ := Subgroup.mem_closure_singleton.1 hy
    have o1 : WeilDeligneTheory.F.od (a ^ t * p) = 0 := WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hO
    rw [WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 (hPO p hp), add_zero] at o1
    have t0 : t = 0 := (mul_eq_zero.1 o1).resolve_right ha
    subst t0
    simpa using hn i p (ClassFieldsTheory.D.principalUnits_mono (h2 i) hp)
end
end UnitarySimilitudeShimura.FromSplitPrimes
end
end
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.FromSplitPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)
variable {N l : ℕ} [Fact l.Prime]

def Small (x : Pt) (χ : BaseChangeAndInduction.Chr x) : Prop := ∃ t : ℝ, |t| < 1 / 2 ∧ ∀ a, ‖(χ a : ℂ)‖ = ‖(BaseChangeAndInduction.nu x t a : ℂ)‖

lemma hom_pow {H : Subgroup G} {r : Rep N (Ol l)} (h : IsHom H r) {g : G} (hg : g ∈ H) (n : ℕ) :
    r (g ^ n) = r g ^ n := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, h _ (pow_mem hg n) _ hg, ih, pow_succ]

section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {t : G} {σ : k' ≃+* k'} {η : Hecke k} {P : Ideal Zb}

abbrev completionNorm (h : k ≤ k') (hP : P.IsMaximal) : (pk k' P hP).Kˣ →* (pk k P hP).Kˣ := LocalCoefficients.BaseChangeRankOne.nmP (pk k P hP) (pk k' P hP) h

lemma placeBelow_le_placeBelow (h : k ≤ k') (hP : P.IsMaximal) : (pk k P hP).IsLocalExtension (pk k' P hP) := ⟨h, rfl⟩

theorem mem_of_loc (c : CycExt k k' d t σ η) (hP : P.IsMaximal) (w : (pk k P hP).W)
    (h : η.loc (pk k P hP).v (weilReciprocityMap (pk k P hP) w) = 1) : (w : G) ∈ Gal k' := by
  obtain ⟨χ, hχ, hη⟩ := c.eta
  have cont := AutomorphicTensorProduct.chi_cont hχ
  have mem : (w : G) ∈ Gal k := ((WeilGroupRankOne.weil.le _).2 w.2).2
  have h2 := (Hecke.loc_apply η (pk k P hP).v (weilReciprocityMap (pk k P hP) w)).symm.trans h
  have e := WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity cont (pk k P hP).v P hP rfl w ⟨w, mem⟩ _ rfl (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele _ _)
  exact (hχ _).1 (e.symm.trans ((hη _).symm.trans ((congrArg η.χ (LocalCoefficients.BaseChangeRankOne.atI_eq_jI _ _)).trans h2)))

theorem small_up (h : k ≤ k') (hP : P.IsMaximal) {χ : BaseChangeAndInduction.Chr (pk k P hP)} (s : Small _ χ) :
    Small (pk k' P hP) (χ.comp (completionNorm h hP)) := by
  obtain ⟨t, a, b⟩ := s
  refine ⟨t, a, fun y => ?_⟩
  rw [← BaseChangeAndInduction.SupportCharacterSeparation.absValuePow_comp_localNorm (placeBelow_le_placeBelow h hP)]
  exact b _

theorem transfer (c : CycExt k k' d t σ η) (hd : d.Prime) (hP : P.IsMaximal) {ι : Ql l ≃+* ℂ} {r : Rep N (Ol l)}
    (ir : IsRep (Gal k) r) (ξ : Fin N → BaseChangeAndInduction.Chr (pk k P hP)) (H : Subgroup (pk k P hP).Kˣ)
    (hH : ∀ a ∈ H, η.loc (pk k P hP).v a = 1) (A : ∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k', r g ^ e = 1)
    (B : ∀ g : (pk k' P hP).W, weilReciprocityMap (pk k' P hP) g ∈ H.comap (completionNorm c.le hP) → ι (gen r g).val.trace =
      ∑ i, chQ (pk k' P hP) ((ξ i).comp (completionNorm c.le hP) * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g) :
    (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k, r g ^ e = 1) ∧ ∀ g : (pk k P hP).W, weilReciprocityMap (pk k P hP) g ∈ H →
      ι (gen r g).val.trace = ∑ i, chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g := by
  constructor
  · obtain ⟨e, e0, he⟩ := A
    refine ⟨d * e, Nat.mul_pos hd.pos e0, fun g hg => ?_⟩
    obtain ⟨ξ₀, hξ, -⟩ := c.hom
    have m : g ^ d ∈ Gal k' := by
      have := (hξ (⟨g, hg.2⟩ ^ d)).1 (by
        rw [map_pow]
        show Multiplicative.ofAdd (d • (ξ₀ ⟨g, hg.2⟩).toAdd) = 1
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)
      simpa using this
    rw [pow_mul, ← hom_pow ir.1 hg.2]
    exact he _ ⟨pow_mem hg.1 d, m⟩
  · intro g hm
    have m := mem_of_loc c hP g (hH _ hm)
    have l := placeBelow_le_placeBelow c.le hP
    have hD := (WeilGroupRankOne.weil.le _).2 g.2
    let g' : (pk k' P hP).W := ⟨g, (E.memW l).2 ⟨g.2, hD.1, m⟩⟩
    have rn : completionNorm c.le hP (weilReciprocityMap (pk k' P hP) g') = weilReciprocityMap (pk k P hP) g := BaseChangeAndInduction.SupportCharacterSeparation.localNorm_reciprocity l g' g.2
    have b := B g' (by show completionNorm c.le hP _ ∈ H; rw [rn]; exact hm)
    refine b.trans (Finset.sum_congr rfl fun i _ => ?_)
    have e1 : chQ (pk k' P hP) ((ξ i).comp (completionNorm c.le hP) * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g =
        chQ (pk k' P hP) ((ξ i).comp (completionNorm c.le hP) * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) (g' : G) := rfl
    rw [e1, chQ, subgroupExtendByZero_coe, chQ, subgroupExtendByZero_coe, ← BaseChangeAndInduction.SupportCharacterSeparation.absValuePow_comp_localNorm l, MonoidHom.mul_apply, MonoidHom.mul_apply]
    simp only [MonoidHom.comp_apply]
    rw [show LocalCoefficients.BaseChangeRankOne.nmP (pk k P hP) (pk k' P hP) l.1 (weilReciprocityMap (pk k' P hP) g') = weilReciprocityMap (pk k P hP) g from rn]

variable [IsCMField k] [IsCMField k']

set_option maxHeartbeats 1000000 in
theorem supp_up (I : AutomorphicTensorProduct.In) (c : CycExt k k' d t σ η) (hd : d.Prime) (hN : 0 < N) {π : Cusp k (Fin N)}
    {π' : Cusp k' (Fin N)} (u : π.Unitary) (u' : π'.Unitary) (wbc : AutomorphicTensorProduct.WBC c.le {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN})
    (hP : P.IsMaximal) (hov : BaseChangeAndInduction.ov c.le (pk k P hP).v = {(pk k' P hP).v}) {ξ : Fin N → BaseChangeAndInduction.Chr (pk k P hP)}
    (hc : ∀ i, Continuous (ξ i))
    (hs : supp (cl (x := pk k P hP) (π.loc (pk k P hP).v)) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξ i)) :
    supp (cl (x := pk k' P hP) (π'.loc (pk k' P hP).v)) =
      Finset.univ.val.map fun i => BaseChangeAndInduction.ch ((ξ i).comp (completionNorm c.le hP)) := by
  have L := ((I.locN k k' d t σ η c hd (pk k P hP).v (pk k' P hP).v hov).1 {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN}
    (by simpa [AutomorphicTensorProduct.Unit] using u) (by simpa [AutomorphicTensorProduct.Unit] using u') wbc).1
  have hs' : supp (AutomorphicTensorProduct.localComponentClass π (pk k P hP).v) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (x := ptV k (pk k P hP).v) (ξ i) := hs
  have s1 : AutomorphicTensorProduct.isobaricSupport {AutomorphicTensorProduct.cf π hN} (pk k P hP).v = supp (AutomorphicTensorProduct.localComponentClass π (pk k P hP).v) := by simp [AutomorphicTensorProduct.isobaricSupport]
  have s2 : AutomorphicTensorProduct.isobaricSupport {AutomorphicTensorProduct.cf π' hN} (pk k' P hP).v = supp (AutomorphicTensorProduct.localComponentClass π' (pk k' P hP).v) := by simp [AutomorphicTensorProduct.isobaricSupport]
  obtain ⟨X, -, e1, e2⟩ := L (fun a ha => by
    rw [s1, hs'] at ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact BaseChangeAndInduction.dim_charClass (hc i))
  have e3 : X = Finset.univ.val.map ξ := by
    apply Multiset.map_injective (BaseChangeAndInduction.charClass_injective (x := ptV k (pk k P hP).v))
    exact (e1.symm.trans (s1.trans hs')).trans (Multiset.map_map (BaseChangeAndInduction.ch (x := ptV k (pk k P hP).v)) ξ Finset.univ.val).symm
  have e5 : supp (AutomorphicTensorProduct.localComponentClass π' (pk k' P hP).v) = Finset.univ.val.map fun i =>
      BaseChangeAndInduction.ch (x := ptV k' (pk k' P hP).v) (BaseChangeAndInduction.cN c.le (pk k' P hP).v (ξ i)) := by
    rw [← s2, e2, e3]
    exact Multiset.map_map _ _ _
  exact e5
end
end UnitarySimilitudeShimura.FromSplitPrimes
end
end
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.FromSplitPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)
variable {N l : ℕ} [Fact l.Prime]

theorem sph_of_unr {k : Fld} [NumberField k] (I : AutomorphicTensorProduct.In) (hN : 0 < N) {π : Cusp k (Fin N)} {P : Ideal Zb}
    (hP : P.IsMaximal) {ξ : Fin N → BaseChangeAndInduction.Chr (pk k P hP)}
    (hs : supp (cl (x := pk k P hP) (π.loc (pk k P hP).v)) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξ i))
    (sm : ∀ i, Small _ (ξ i)) (h : ∀ u ∈ WeilDeligneTheory.F.CompletionUnits (pk k P hP).v, ∀ i, ξ i u = 1) :
    (π.loc (pk k P hP).v).Sph := by
  have e : ∀ i, ∃ z : ℂ, ξ i = BaseChangeAndInduction.nu _ z ∧ |z.re| < 1 / 2 := fun i => by
    obtain ⟨t, ht, hb⟩ := sm i
    obtain ⟨z, e1, e2⟩ := unr_small (fun u hu => h u hu i) hb
    exact ⟨z, e1, e2 ▸ ht⟩
  choose z hz hr using e
  refine ((I.glob k N π (pk k P hP).v hN).2.2.2.2.2.2.2.2.2.2.1 (Finset.univ.val.map z) ?_ ?_).1
  · have a : supp (AutomorphicTensorProduct.localComponentClass π (pk k P hP).v) =
        Finset.univ.val.map fun i => BaseChangeAndInduction.ch (x := ptV k (pk k P hP).v) (ξ i) := hs
    refine a.trans ((Multiset.map_congr rfl fun i _ => ?_).trans (Multiset.map_map _ _ _).symm)
    simp only [Function.comp_apply]
    rw [normPowCharacter_placeBelow_eq]
    exact congrArg (BaseChangeAndInduction.ch (x := ptV k (pk k P hP).v)) (hz i)
  · intro a ha b hb
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hb
    have := hr i
    have := hr j
    rw [Complex.sub_re, abs_lt]
    rw [abs_lt] at *
    constructor <;> linarith

def PS (ι : Ql l ≃+* ℂ) (N n : ℕ) : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (π : Cusp k (Fin N))
  (r : Rep N (Ol l)), Adm k E₀ π l → IsRep (Gal k) r → IsSemisimpleOn₂ (Gal k) (gen r) → U ι k π r →
  ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∉ P → ExistsPlaceOverOtherPrime π l P → ∀ ξ : Fin N → BaseChangeAndInduction.Chr (pk k P hP),
  (∀ i, Continuous (ξ i)) →
  supp (cl (x := pk k P hP) (π.loc (pk k P hP).v)) = (Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξ i)) →
  (∀ i, Small _ (ξ i)) → ∀ H : Subgroup (pk k P hP).Kˣ, IsOpen (H : Set (pk k P hP).Kˣ) → H.index = n → n ≠ 0 →
  (∀ u ∈ H, u ∈ WeilDeligneTheory.F.CompletionUnits (pk k P hP).v → ∀ i, ξ i u = 1) →
  (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k, r g ^ e = 1) ∧ ∀ g : (pk k P hP).W, weilReciprocityMap (pk k P hP) g ∈ H →
    ι (gen r g).val.trace = ∑ i, chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g

lemma base_mono {k k' E₀ : Fld} (b : Base k E₀) (h : k ≤ k') : Base k' E₀ :=
  ⟨b.iq, b.le.trans h, by obtain ⟨m, x, a, c, d⟩ := b.rq; exact ⟨m, x, a, h c, d⟩, b.two⟩

lemma ne_place {k : Fld} [NumberField k] [IsCMField k] {v s : AutomorphicTensorProduct.Pl k} {p : ℕ} (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (hs : (p : 𝓞 k) ∉ s.asIdeal) : AutomorphicTensorProduct.cv v ≠ s ∧ v ≠ s := by
  refine ⟨fun e => hs (e ▸ ?_), fun e => hs (e ▸ hv)⟩
  rw [AutomorphicTensorProduct.conjPlace_asIdeal_eq_comap]
  refine Ideal.mem_comap.2 ?_
  simpa using hv

theorem ps_step (G0 : GaloisRepAtSplitPlaces₂) (Q : StQ) (Bc : BaseChangePreservesAdmissible) (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (Cr : CrystallineSemisimplificationTwist) (ι : Ql l ≃+* ℂ) (n : ℕ)
    (IH : ∀ m < n, PS ι N m) : PS ι N n := by
  intro k E₀ _ _ π r h ir ss hU P hP hl ho ξ hc hs sm H oH iH hn hH
  have hN : 0 < N := lt_trans one_pos h.one
  by_cases sph : (π.loc (pk k P hP).v).Sph
  · have fr := (hU P hP ho sph).1 hl
    exact ⟨⟨1, one_pos, fun g hg => by simp [fr.1 g hg]⟩, fun g _ => tr_sph I h.odd hP ir fr sph ξ hs g⟩
  have sp : AutomorphicTensorProduct.Split (k := k) (pk k P hP).v := (h.sph _).resolve_right sph
  have ht : H ≠ ⊤ := fun e => sph (sph_of_unr I hN hP hs sm fun u hu i => hH u (e ▸ Subgroup.mem_top u) hu i)
  obtain ⟨d, η₁, hd, cη, ne, pw, hle⟩ := exists_eta H oH (iH ▸ hn) ht
  obtain ⟨s, hs1, hs2⟩ := id ho
  have := hP
  obtain ⟨p, pp, pP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have hv : (p : 𝓞 k) ∈ (show AutomorphicTensorProduct.Pl k from (pk k P hP).v).asIdeal := (natCast_mem_placeBelow_iff hP).2 pP
  obtain ⟨c1, c2⟩ := ne_place hv (hs2 p pp pP)
  let v : AutomorphicTensorProduct.Pl k := (pk k P hP).v
  let η₀ : ∀ v' : AutomorphicTensorProduct.Pl k, BaseChangeAndInduction.Chr (ptV k v') := Function.update (fun _ => 1) v η₁
  have e0 : η₀ v = η₁ := Function.update_self _ _ _
  have e1 : ∀ v', v' ≠ v → η₀ v' = 1 := fun v' e => Function.update_of_ne e _ _
  obtain ⟨k', nk, ck, t, σ, ξ₁, C, ok, -, loc⟩ := F.a21 k d k {v, s} η₀ h.unr hd inferInstance
    ⟨le_rfl, fun g hg h' hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ (fun v' hv' => by
      rcases Finset.mem_insert.1 hv' with rfl | hv'
      · exact ⟨e0 ▸ cη, e0 ▸ pw, fun _ => ⟨sp, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨sp, c1⟩⟩⟩
      · obtain rfl := Finset.mem_singleton.1 hv'
        rw [e1 _ (Ne.symm c2)]
        exact ⟨continuous_const, MonoidHom.ext fun a => by simp [MonoidHom.pow_apply], fun e => absurd rfl e⟩)
  have PL := F.places k k' d t σ ξ₁ C hd
  have el : ξ₁.loc v = η₁ := (loc v (by simp)).trans e0
  have hSs : AutomorphicTensorProduct.SplitIn C.le s := (PL s).2.1.2 ((loc s (by simp)).trans (e1 s (Ne.symm c2)))
  have hNv : ¬ AutomorphicTensorProduct.SplitIn C.le v := fun e => ne (el.symm.trans ((PL v).2.1.1 e))
  obtain ⟨w₀, hw₀⟩ := (PL v).2.2.1.1 hNv
  let w : AutomorphicTensorProduct.Pl k' := (pk k' P hP).v
  have ew : AutomorphicTensorProduct.und C.le w = v := und_pk_eq C.le hP
  have hov : BaseChangeAndInduction.ov C.le v = {w} := by
    have hm : w ∈ BaseChangeAndInduction.ov C.le v := AutomorphicTensorProduct.mem_placesOver₅.2 ew
    rw [hw₀] at hm ⊢
    rw [Finset.mem_singleton.1 hm]
  have bk := base_mono h.base C.le
  obtain ⟨un, -, bc⟩ := Bc k E₀ N π l h
  obtain ⟨π', a', -, wbc, sc⟩ := bc k' E₀ d t σ ξ₁ C hd bk ok.1 ⟨s, hs1, hSs⟩
  obtain ⟨un', -, -⟩ := Bc k' E₀ N π' l a'
  obtain ⟨s', es'⟩ := AutomorphicTensorProduct.exists_placeUnder_eq C.le s
  have hs' : ScAt π' l s' := sc s' (es' ▸ hs1) (es' ▸ hSs)
  obtain ⟨ir', ss', U'⟩ := isRep_and_semisimple_restrict G0 Q Bc I Cr ι C hd h a' hN wbc hs1 hs' es' ir ss hU
  have oth' : ExistsPlaceOverOtherPrime π' l P := ⟨s', hs', fun q hq hqP hh => hs2 q hq hqP (by
    rw [← es', AutomorphicTensorProduct.placeBelow_asIdeal_eq]
    exact Ideal.mem_comap.2 (by simpa using hh))⟩
  have L := placeBelow_le_placeBelow C.le hP
  have sup' := supp_up I C hd hN un un' wbc hP hov hc hs
  have rng : (completionNorm C.le hP).range = η₁.ker := by
    ext a
    have key := AutomorphicTensorProduct.mem_ker_iff C hd v w ew a
    rw [el] at key
    exact ⟨fun ⟨b, hb⟩ => key.2 ⟨b, hb.symm⟩, fun hh => by obtain ⟨b, hb⟩ := key.1 hh; exact ⟨b, hb.symm⟩⟩
  obtain ⟨lt, ne0⟩ := index_comap_lt_and_ne_zero H η₁.ker (completionNorm C.le hP) rng hle (fun e => ne (MonoidHom.ext fun a => by
    have : a ∈ η₁.ker := e ▸ Subgroup.mem_top a
    exact this)) (iH ▸ hn)
  have R := IH _ (iH ▸ lt) k' E₀ π' r a' ir' ss' U' P hP hl oth' (fun i => (ξ i).comp (completionNorm C.le hP))
    (fun i => (hc i).comp (LocalCoefficients.BaseChangeRankOne.continuous_nmP L)) sup' (fun i => small_up C.le hP (sm i)) (H.comap (completionNorm C.le hP))
    (oH.preimage (LocalCoefficients.BaseChangeRankOne.continuous_nmP L)) rfl ne0 (fun u hu hO i => hH _ hu (WeilDeligneTheory.F.mem_completionUnits_iff_ord.2
      ((AutomorphicTensorProduct.order_localNorm_eq_inertiaDegree_mul C.le v w ew u).trans (mul_eq_zero_of_right _ (WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hO)))) i)
  exact transfer C hd hP ir ξ H (fun a ha => (congrArg (fun f : BaseChangeAndInduction.Chr (ptV k v) => f a) el).trans (hle ha)) R.1 R.2
end UnitarySimilitudeShimura.FromSplitPrimes
end
end
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.FromSplitPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)
variable {N l : ℕ} [Fact l.Prime]

theorem nu_norm (x : Pt) (t : ℝ) (u : x.Kˣ) : ‖(BaseChangeAndInduction.nu x t u : ℂ)‖ = ‖(u : x.K)‖ ^ t := by
  have q0 := SymplecticTransfer.residueCard_pos₃ x.v
  have e : (BaseChangeAndInduction.nu x t u : ℂ) = (SymplecticTransfer.qv x.v : ℂ) ^ (-(WeilDeligneTheory.E.F.od u : ℂ) * t) := by
    rw [← BaseChangeAndInduction.SupportCharacterSeparation.qc]; exact E.coe_normQuasicharacter _ _
  have n1 : ‖(u : x.K)‖ = SymplecticTransfer.qv x.v ^ (-WeilDeligneTheory.F.od u) := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ u)
  rw [e, Complex.norm_cpow_eq_rpow_re_of_pos q0, n1, ← Real.rpow_intCast, ← Real.rpow_mul q0.le]
  congr 1
  have : WeilDeligneTheory.E.F.od u = WeilDeligneTheory.F.od u := rfl
  rw [this]
  simp

theorem small_of_cuspidal_support {k : Fld} [NumberField k] (I : AutomorphicTensorProduct.In) (hN : 0 < N) {π : Cusp k (Fin N)} (u : π.Unitary)
    {P : Ideal Zb} (hP : P.IsMaximal) {ξ : Fin N → BaseChangeAndInduction.Chr (pk k P hP)} (hc : ∀ i, Continuous (ξ i))
    (hs : supp (cl (x := pk k P hP) (π.loc (pk k P hP).v)) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξ i))
    (hun : ∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu _ 1) : ∀ i, Small _ (ξ i) := by
  obtain ⟨M, hM, hSm⟩ := AutomorphicTensorProduct.segment_global_statement_of_inputs I k (AutomorphicTensorProduct.cf π hN) (pk k P hP).v u
  have G := I.glob k N π (pk k P hP).v hN
  have hM' : AutomorphicTensorProduct.IsUnlinkedSegmentProduct (AutomorphicTensorProduct.localComponentClass π (pk k P hP).v) M := hM
  have B := ((AutomorphicTensorProduct.segment_first_statement_holds (ptV k (pk k P hP).v) (AutomorphicTensorProduct.ψv (pk k P hP).v) (AutomorphicTensorProduct.localComponentClass π (pk k P hP).v) G.2.2.1
    (by rw [G.2.2.2.1]; exact hN) G.2.2.2.2.1).2.1 M hM').1
  have hs' : supp (AutomorphicTensorProduct.localComponentClass π (pk k P hP).v) =
      Finset.univ.val.map fun i => BaseChangeAndInduction.ch (x := ptV k (pk k P hP).v) (ξ i) := hs
  let ξ' : Fin N → BaseChangeAndInduction.Chr (ptV k (pk k P hP).v) := ξ
  have mem : ∀ a ∈ M.bind AutomorphicTensorProduct.str, ∃ i, a = BaseChangeAndInduction.ch (ξ' i) := fun a ha => by
    rw [← B, hs'] at ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨i, rfl⟩
  have z : ∀ p ∈ M, p.2 = 0 := fun p hp => by
    by_contra n
    have m0 : BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ (((0 : ℕ) : ℂ) - (p.2 : ℂ) / 2)) p.1 ∈ AutomorphicTensorProduct.str p :=
      Multiset.mem_map.2 ⟨0, Finset.mem_def.1 (Finset.mem_range.2 (by omega)), rfl⟩
    have m1 : BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ (((1 : ℕ) : ℂ) - (p.2 : ℂ) / 2)) p.1 ∈ AutomorphicTensorProduct.str p :=
      Multiset.mem_map.2 ⟨1, Finset.mem_def.1 (Finset.mem_range.2 (by omega)), rfl⟩
    obtain ⟨i, hi⟩ := mem _ (Multiset.mem_bind.2 ⟨p, hp, m0⟩)
    obtain ⟨j, hj⟩ := mem _ (Multiset.mem_bind.2 ⟨p, hp, m1⟩)
    have e : BaseChangeAndInduction.ch (ξ' j) = BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (ptV k (pk k P hP).v) 1 * ξ' i) := by
      rw [← hj, ← BaseChangeAndInduction.twist_charClass, ← hi, BaseChangeAndInduction.tw_tw, ← BaseChangeAndInduction.nu_add]
      congr 2
      push_cast; ring
    have e2 := BaseChangeAndInduction.charClass_injective e
    have e3 : BaseChangeAndInduction.nu (ptV k (pk k P hP).v) 1 * ξ' i = ξ' i * BaseChangeAndInduction.nu (ptV k (pk k P hP).v) 1 :=
      MonoidHom.ext fun a => mul_comm _ _
    exact hun j i ((e2.trans e3).trans (congrArg (fun c : BaseChangeAndInduction.Chr (ptV k (pk k P hP).v) => ξ' i * c) (normPowCharacter_placeBelow_eq hP 1)))
  intro i
  have mi : BaseChangeAndInduction.ch (x := ptV k (pk k P hP).v) (ξ i) ∈ M.bind AutomorphicTensorProduct.str := by
    rw [← B, hs']; exact Multiset.mem_map.2 ⟨i, by simp, rfl⟩
  obtain ⟨p, hp, hi⟩ := Multiset.mem_bind.1 mi
  obtain ⟨j, hj, e⟩ := Multiset.mem_map.1 hi
  have j0 : j = 0 := by
    have := Multiset.mem_range.1 hj
    rw [z p hp] at this
    omega
  subst j0
  have e' : p.1 = BaseChangeAndInduction.ch (x := ptV k (pk k P hP).v) (ξ i) := by
    rw [← e, z p hp]; simp [BaseChangeAndInduction.nu_zero, BaseChangeAndInduction.tw_one]
  obtain ⟨-, t, hE, ht⟩ := hSm p hp
  refine ⟨t, ht, fun a => ?_⟩
  have c1 : BaseChangeAndInduction.cc p.1 = ξ' i := by rw [e']; exact BaseChangeAndInduction.centralChar_charClass (hc i)
  have c2 : dm p.1 = 1 := by rw [e']; exact BaseChangeAndInduction.dim_charClass (hc i)
  have := hE a
  rw [c1, c2] at this
  rw [nu_norm]
  simp only [Nat.cast_one, one_mul] at this
  exact this

theorem ps_all (G0 : GaloisRepAtSplitPlaces₂) (Q : StQ) (Bc : BaseChangePreservesAdmissible) (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (Cr : CrystallineSemisimplificationTwist) (ι : Ql l ≃+* ℂ) (n : ℕ) :
    PS ι N n :=
  Nat.strong_induction_on n fun n IH => ps_step G0 Q Bc I F Cr ι n IH

theorem ps_final (G0 : GaloisRepAtSplitPlaces₂) (Q : StQ) (Bc : BaseChangePreservesAdmissible) (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (Cr : CrystallineSemisimplificationTwist) (ι : Ql l ≃+* ℂ)
    {k E₀ : Fld} [NumberField k] [IsCMField k] {π : Cusp k (Fin N)} {r : Rep N (Ol l)} (h : Adm k E₀ π l)
    (ir : IsRep (Gal k) r) (ss : IsSemisimpleOn₂ (Gal k) (gen r)) (hU : U ι k π r) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (ho : ExistsPlaceOverOtherPrime π l P) {ξ : Fin N → BaseChangeAndInduction.Chr (pk k P hP)} (hc : ∀ i, Continuous (ξ i))
    (hs : supp (cl (x := pk k P hP) (π.loc (pk k P hP).v)) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξ i))
    (hun : ∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu _ 1) :
    (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k, r g ^ e = 1) ∧ ∀ g : (pk k P hP).W,
      ι (gen r g).val.trace = ∑ i, chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g := by
  have hN : 0 < N := lt_trans one_pos h.one
  obtain ⟨un, -, -⟩ := Bc k E₀ N π l h
  have sm := small_of_cuspidal_support I hN un hP hc hs hun
  have key : ∀ g : (pk k P hP).W, WeilDeligneTheory.F.od (weilReciprocityMap (pk k P hP) g) ≠ 0 →
      (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k, r g ^ e = 1) ∧
      ι (gen r g).val.trace = ∑ i, chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g := fun g hg => by
    obtain ⟨H, oH, iH, aH, uH⟩ := exists_H (weilReciprocityMap (pk k P hP) g) hg ξ hc
    have R := ps_all G0 Q Bc I F Cr ι H.index k E₀ π r h ir ss hU P hP hl ho ξ hc hs sm H oH rfl iH uH
    exact ⟨R.1, R.2 g aH⟩
  let Φ : (pk k P hP).W := ⟨_, ClassFieldsTheory.D.phi_W _⟩
  have o1 : WeilDeligneTheory.F.od (weilReciprocityMap (pk k P hP) Φ) = 1 := ClassFieldsTheory.D.order_localReciprocity_frobenius ClassFieldsTheory.classFieldTheory_of_reciprocity _
  refine ⟨(key Φ (by rw [o1]; exact one_ne_zero)).1, fun g => ?_⟩
  by_cases h0 : WeilDeligneTheory.F.od (weilReciprocityMap (pk k P hP) g) = 0
  · let θ : Fin N → BaseChangeAndInduction.Chr (pk k P hP) := fun i => ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)
    have ch : ∀ i (w : (pk k P hP).W), chQ (pk k P hP) (θ i) w = (θ i (weilReciprocityMap (pk k P hP) w) : ℂ) :=
      fun i w => by rw [chQ, subgroupExtendByZero_coe]
    have R := rec0 (weilGroupComplexRep hP ι ir g) (weilGroupComplexRep hP ι ir Φ) ((weilGroupComplexRep hP ι ir).toHomUnits Φ).isUnit
      (fun i => (θ i (weilReciprocityMap (pk k P hP) Φ) : ℂ)) (fun i => (θ i (weilReciprocityMap (pk k P hP) g) : ℂ))
      (fun i => Units.ne_zero _) (fun m hm => by
        rw [← map_pow, ← map_mul, trace_rho hP ι ir]
        have od : WeilDeligneTheory.F.od (weilReciprocityMap (pk k P hP) (g * Φ ^ m)) ≠ 0 := by
          rw [map_mul, map_pow, WeilDeligneTheory.F.completion_ord_mul, h0, ← zpow_natCast, WeilDeligneTheory.F.completion_ord_zpow, o1]
          simpa using hm.ne'
        rw [(key _ od).2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ch i, map_mul, map_pow, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val])
    rw [← trace_rho hP ι ir, R]
    exact Finset.sum_congr rfl fun i _ => (ch i g).symm
  · exact (key g h0).2
end UnitarySimilitudeShimura.FromSplitPrimes
namespace UnitarySimilitudeShimura
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

theorem galoisRep_cuspidal_GL_of_split : GaloisRepAtSplitPlaces₂ → StQ → BaseChangePreservesAdmissible → AutomorphicTensorProduct.In → AutomorphicTensorProduct.Fl → CrystallineSemisimplificationTwist → GaloisRepOfCuspidalGL :=
  fun G0 Q Bc I F Cr k E₀ _ _ N π l _ ι base unr odd one ra sph sc wt => by
    have h : Adm k E₀ π l := ⟨base, unr, odd, one, ra, sph, sc, wt⟩
    obtain ⟨r, ir, ss, cs, fr⟩ := G0 k E₀ N π l ι h
    have hU := FromSplitPrimes.lemA G0 Q Bc I Cr ι π h ir ss fr
    exact ⟨r, ir, ss, cs, fun P hP ho => ⟨fun hl sph => (hU P hP ho sph).1 hl,
      fun hl ξ hc hs hun => FromSplitPrimes.ps_final G0 Q Bc I F Cr ι h ir ss hU hP hl ho hc hs hun,
      fun hl w sph => (hU P hP ho sph).2 hl w⟩⟩
end UnitarySimilitudeShimura
end
end
