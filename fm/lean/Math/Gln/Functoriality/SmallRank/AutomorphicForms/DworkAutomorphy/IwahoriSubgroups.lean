import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TrivialCharacter

open scoped NumberField Classical Matrix Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace DworkFamily.IwahoriCongruence
noncomputable section
open TameTaylorWilesSystems TameTaylorWilesSystems.A2
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T : Finset (Ideal Zb)}

theorem frob_iter {z : Qb} {φ : G} {q : ℕ} (h : φ z = z ^ q) (i : ℕ) : (φ ^ i) z = z ^ (q ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, h, ← pow_mul, pow_succ']

theorem inj_pow {x : ZMod l} (hx : 0 < orderOf x) :
    Set.InjOn (fun i : ℕ => x ^ i) (Set.Iio (orderOf x)) := by
  have hfo : IsOfFinOrder x := orderOf_pos_iff.1 hx
  obtain ⟨v, rfl⟩ := hfo.isUnit
  rw [orderOf_units]
  intro i hi j hj e
  refine pow_injOn_Iio_orderOf hi hj ?_
  apply Units.ext
  simpa using e

theorem lt_relIndex {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (hq : n < orderOf (GaloisComparison.qq K P : ZMod l)) : n < (Gal (cyc l)).relIndex (Gal K) := by
  have hp : l.Prime := Fact.out
  have lpos : 0 < l := hp.pos
  have : NeZero (l : Qb) := ⟨by exact_mod_cast hp.ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l Qb)
    (Polynomial.degree_cyclotomic_pos l Qb lpos).ne.symm
  have hz' : IsPrimitiveRoot z l := (Polynomial.isRoot_cyclotomic_iff).1 hz
  have hst : MulAction.stabilizer (Gal K) z = (Gal (cyc l)).subgroupOf (Gal K) := by
    ext g
    rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, mem_Gal_cyc]
    constructor
    · intro h y hy
      obtain ⟨i, -, rfl⟩ := hz'.eq_pow_of_pow_eq_one hy
      rw [map_pow]
      exact congrArg (· ^ i) h
    · intro h
      exact h z hz'.pow_eq_one
  have hfin : (MulAction.orbit (Gal K) z).Finite := by
    refine (Polynomial.nthRootsFinset l (1 : Qb)).finite_toSet.subset ?_
    rintro _ ⟨g, rfl⟩
    have : ((g : G) z) ^ l = 1 := by rw [← map_pow, hz'.pow_eq_one, map_one]
    exact (Polynomial.mem_nthRootsFinset lpos 1).2 this
  rw [Subgroup.relIndex, ← hst, MulAction.index_stabilizer]
  have := hP
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob K P
  obtain ⟨p, hp', hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have h1 : φ z = z ^ TameTaylorWilesSystems.residueFieldCard₃ K P :=
    LocalLiftingRing.B.pow_fix hP hp' hpP (LocalLiftingRing.B.cop_l hl hp' hpP) hz'.pow_eq_one hφ.2
  have hqq : TameTaylorWilesSystems.residueFieldCard₃ K P = GaloisComparison.qq K P := rfl
  rw [hqq] at h1
  set q := GaloisComparison.qq K P with hqdef
  set x : ZMod l := (q : ZMod l) with hx
  have hxo : 0 < orderOf x := by omega
  obtain ⟨u, hu⟩ := hz'.isUnit lpos.ne'
  have hord : orderOf u = l := by
    have : IsPrimitiveRoot u l := IsPrimitiveRoot.coe_units_iff.1 (by rw [hu]; exact hz')
    exact this.eq_orderOf.symm
  have hinj : Set.InjOn (fun i : ℕ => z ^ (q ^ i)) (Set.Iio (orderOf x)) := by
    intro i hi j hj e
    refine inj_pow hxo hi hj ?_
    have e' : u ^ (q ^ i) = u ^ (q ^ j) := by
      apply Units.ext
      simpa [hu] using e
    have := (pow_eq_pow_iff_modEq.1 e')
    rw [hord] at this
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 this
    simpa [hx] using this
  have hsub : ((fun i : ℕ => z ^ (q ^ i)) '' (Set.Iio (orderOf x))) ⊆ MulAction.orbit (Gal K) z := by
    rintro _ ⟨i, -, rfl⟩
    exact ⟨⟨φ ^ i, pow_mem hφ.1 i⟩, frob_iter h1 i⟩
  have := Set.ncard_le_ncard hsub hfin
  rw [hinj.ncard_image] at this
  have h3 : (Set.Iio (orderOf x)).ncard = orderOf x := by
    rw [← Finset.coe_Iio (orderOf x) , Set.ncard_coe_finset]
    simp
  omega

theorem small_U' (𝒢 : DefiniteUnitaryGroupDatum l n K T) (h : n < (Gal (cyc l)).relIndex (Gal K)) :
    Small (Ol l) 𝒢.Δ 𝒢.U := by
  refine ⟨𝒢.cls, fun x => ⟨?_, 𝒢.fin x⟩⟩
  apply isUnit_natCast_of_not_dvd₂
  intro hd
  have := 𝒢.fin x
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' l hd
  obtain ⟨δ, hδ, e⟩ := Subgroup.mem_map.1 g.2.2
  have ho : orderOf δ = l := by
    have h1 : orderOf (g : 𝒢.Γ) = l := by rw [Subgroup.orderOf_coe, hg]
    rw [← e] at h1
    rwa [orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective δ] at h1
  have h1 := 𝒢.tors δ hδ l Fact.out ho
  omega

theorem small_lev' (𝒢 : DefiniteUnitaryGroupDatum l n K T) (h : n < (Gal (cyc l)).relIndex (Gal K))
    (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w n))
    (hQ : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T w) (hO : ∀ w ∈ Q, IsOpen (J w : Set (Gv w n))) :
    Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) :=
  IntegralTwistedLevel.small_sub (RingHom.id _) inf_le_left (lev_fin 𝒢 Q J hQ hO) (small_U' 𝒢 h)

theorem automorphic_iwahori_le_iwahori {v : HeightOneSpectrum (𝓞 K)} : AutomorphicRepresentationsGL.Iw v n ≤ IwahoriSubgroup₃ v n :=
  (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure
    ⟨fun i j => ⟨(UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 ((SymplecticTransfer.mem_integralGLSubgroup.1 hg.1).1 i j), (UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 ((SymplecticTransfer.mem_integralGLSubgroup.1 hg.1).2 i j)⟩,
      fun i j h => (UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).1 (hg.2 i j h)⟩

def PlacesOverPrime₆ (l : ℕ) : Set (Ideal Zb) := {P | P.IsMaximal ∧ (l : Zb) ∈ P}

theorem splitPlaces_union {U : Set (Ideal Zb)} (hU : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K U)
    (hs : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P) : IsStableSplitPrimeSet K (U ∪ PlacesOverPrime₆ l) := by
  obtain ⟨B, hB⟩ := hU.fin
  refine ⟨?_, ?_, ⟨insert l B, ?_⟩, ?_⟩
  · rintro P (h | h)
    · exact hU.max P h
    · exact h.1
  · rintro P (h | h)
    · exact hU.spl P h
    · exact hs P h.1 h.2
  · rintro P (h | h) ho
    · exact hB P h fun p hp => ho p (Finset.mem_insert_of_mem hp)
    · exact ho l (Finset.mem_insert_self _ _) Fact.out h.2
  · rintro P (h | h) g hg
    · exact .inl (hU.inv P h g hg)
    · exact .inr ⟨WeilDeligneTheory.max_smul g h.1, (PolarisedDeformation.hi.nat_smul_mem g l).2 h.2⟩

theorem mem_asIdeal_iff_mem_of_liesOver {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (o : Ov w P) : (l : 𝓞 K) ∈ w.asIdeal ↔ (l : Zb) ∈ P := by
  rw [← o.2, Ideal.under_def, Ideal.mem_comap, map_natCast]

end
end DworkFamily.IwahoriCongruence
