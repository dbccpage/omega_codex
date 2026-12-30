import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelHeckeMatrices
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GaloisConjugacy
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels

theorem dvd_of_frob {l n : ℕ} (hl : l.Prime) {L : Fld} {P : Ideal Zb} (hlP : (l : Zb) ∉ P) {φ : G}
    (h : IsFrob L P φ) (hc : φ ∈ Gal (cyc (l ^ n))) : l ^ n ∣ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) - 1 := by
  rcases hq : Nat.card (𝓞 L ⧸ P.under (𝓞 L)) with _ | d
  · simp
  rw [Nat.add_sub_cancel]
  by_contra hd
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hd (by simp))
  have hm : 0 < l ^ n := pow_pos hl.pos n
  have : NeZero (l ^ n) := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ n)
  obtain ⟨z, rfl, hz⟩ := LocalLiftingRing.B.root_int hm hζ.pow_eq_one
  have hz' : IsPrimitiveRoot z (l ^ n) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap Zb Qb) (hf := FaithfulSMul.algebraMap_injective _ _) hζ
  have hfix : φ • z = z := NumberField.RingOfIntegers.ext (mem_Gal_cyc.1 hc _ hζ.pow_eq_one)
  have h1 := h.2 z
  rw [hfix, hq] at h1
  set u : Zb ⧸ P := Ideal.Quotient.mk P z with hu
  have hum : u ^ (l ^ n) = 1 := by rw [hu, ← map_pow, hz, map_one]
  have hu1 : u = u ^ (d + 1) := by
    have := Ideal.Quotient.eq.2 h1
    rwa [map_pow] at this
  have hud : u ^ d = 1 := by
    have hunit : IsUnit u := IsUnit.of_pow_eq_one hum hm.ne'
    apply hunit.mul_left_cancel
    rw [mul_one, ← pow_succ']
    exact hu1.symm
  have ho : orderOf u ∣ l ^ n := orderOf_dvd_of_pow_eq_one hum
  obtain ⟨s, hs, e⟩ := (Nat.dvd_prime_pow hl).1 ho
  have hsn : s < n := by
    refine lt_of_le_of_ne hs ?_
    rintro rfl
    exact hd (e ▸ orderOf_dvd_of_pow_eq_one hud)
  have hy1 : u ^ (l ^ (n - 1)) = 1 := by
    refine orderOf_dvd_iff_pow_eq_one.1 ?_
    rw [e]
    exact pow_dvd_pow l (by omega)
  have hy : IsPrimitiveRoot (z ^ (l ^ (n - 1))) l :=
    hz'.pow hm (by rw [← pow_succ, Nat.sub_add_cancel hn])
  have hs0 := hy.geom_sum_eq_zero hl.one_lt
  have hs1 := congrArg (Ideal.Quotient.mk P) hs0
  simp only [map_sum, map_pow, map_zero] at hs1
  rw [← hu] at hs1
  simp only [hy1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs1
  exact hlP (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using hs1))

theorem same_of_over {L : Fld} [NumberField L] {w : Pl L} {P P' : Ideal Zb} (o : Ov w P) (o' : Ov w P') :
    Same L P P' := by
  have := o.1; have := o'.1
  exact trans_primes L P P' (o.2.trans o'.2.symm)

theorem same_mono {F L : Fld} (le : F ≤ L) {P P' : Ideal Zb} (h : Same L P P') : Same F P P' :=
  let ⟨g, hg, e⟩ := h; ⟨g, Gal_anti le hg, e⟩

theorem good_of_over_of_local_le {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} (le : F ≤ L) {w : Pl L} {P : Ideal Zb}
    (o : Ov w P) (ho : PolarisedDeformation.GreenbergWilesCohomology.Out F T P) (hs : loc F P ≤ Gal L) : Gd F T w := by
  intro P' o'
  obtain ⟨g, hg, rfl⟩ := same_of_over o o'
  refine ⟨fun P0 h0 n => ho P0 h0 (n.trans (same_mono le ⟨g⁻¹, inv_mem hg, by simp⟩)), ?_⟩
  rintro h ⟨h1, h2⟩
  have hgF : g ∈ Gal F := Gal_anti le hg
  have h2' : h ∈ Gal F := h2
  have h4 : g⁻¹ * h * g ∈ Gal F := mul_mem (mul_mem (inv_mem hgF) h2') hgF
  have h3 : g⁻¹ * h * g ∈ loc F P :=
    ⟨MulAction.mem_stabilizer_iff.2 (by
      rw [mul_smul, mul_smul, MulAction.mem_stabilizer_iff.1 h1, inv_smul_smul]), h4⟩
  have := mul_mem (mul_mem hg (hs h3)) (inv_mem hg)
  simpa [mul_assoc] using this

theorem apart_of {F L : Fld} [NumberField L] (le : F ≤ L) {w w' : Pl L} {P P' : Ideal Zb}
    (o : Ov w P) (o' : Ov w' P') (n : ¬ Same F P P') : Apart F w w' := fun _ _ o1 o2 s =>
  n (((same_mono le (same_of_over o o1)).trans s).trans (same_mono le (same_of_over o2 o')))

theorem galQ : GalQ := by
  intro l a _ E F L _ T ρb q N Q hR hQ
  have le : F ≤ L := hR.cm.le
  have : FiniteDimensional ℚ F := have := hR.cm.fd
    FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
      (IntermediateField.inclusion le).injective
  have := nf F
  refine ⟨fun i => ?_, fun P hP ho hn hs => ?_⟩
  · have hP := hQ.max i
    have o : Ov (PolarisedDeformation.pt L _ hP).v (Q.P i) := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists _ _).2 ⟨hP, rfl⟩
    have hs := (hQ.split i)
    have hsL : loc F (Q.P i) ≤ Gal L := hs.trans inf_le_left
    have hD : Q.φ i ∈ loc F (Q.P i) := ⟨frob_Dec (hQ.frob i), (hQ.frob i).1⟩
    have hf : IsFrob L (Q.P i) (Q.φ i) := TotallyRealAndCMFunctoriality.CharacterBounds.frob_up WeilDeligneTheory.weil le hP (hQ.frob i) (hsL hD)
    refine ⟨_, o, good_of_over_of_local_le le o (hQ.out i) hsL, hf, ?_, fun j hj w' o' =>
      apart_of le o o' fun s => hj (hQ.inj i j s).symm⟩
    have := dvd_of_frob (n := N + 2) (Fact.out : l.Prime) (hR.ell _ hP (hQ.out i)) hf (hs hD).2
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact this
  · have o : Ov (PolarisedDeformation.pt L _ hP).v P := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists _ _).2 ⟨hP, rfl⟩
    exact ⟨_, o, good_of_over_of_local_le le o ho hs, fun i w' o' =>
      apart_of le o o' fun s => hn i s.symm⟩
end TameTaylorWilesSystems.TaylorWilesLevels
