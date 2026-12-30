import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.RamanujanSums
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.Existence
import Gln.AnabelianGeometry.Foundations.Algebra.Powers.CoprimePart
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

private theorem exists_frobenius_pow_card_residueField {K : Type} [Field K] (F : IntermediateField K (HE.Cl K))
    (w : ValuationSubring (HE.Cl K)) (v : ValuationSubring F)
    (hv : w.comap (algebraMap F (HE.Cl K)) = v) [Finite (IsLocalRing.ResidueField v)] (k : ℕ) :
    ∃ g ∈ F.fixingSubgroup, (∀ a, g a ∈ w ↔ a ∈ w) ∧ ∀ a ∈ w,
      w.valuation (g a - a ^ (Nat.card (IsLocalRing.ResidueField v) ^ k)) < 1 := by
  obtain ⟨φ, hφ, Φ, -, -, hΦ⟩ := galois_group_transport K F F (RingEquiv.refl _)
  let s : ValuationSubring (HE.Cl F) := w.comap (φ : HE.Cl F →+* HE.Cl K)
  have hb : HE.below s = v := by
    rw [← hv]
    ext x
    simp only [HE.below, s, ValuationSubring.mem_comap, RingEquiv.coe_toRingHom]
    rw [hφ]; rfl
  have : Finite (IsLocalRing.ResidueField (HE.below s)) := by rw [hb]; infer_instance
  obtain ⟨g', h1, h2⟩ := exists_frobenius_algClosure_pow_card s k
  have hΦs : ∀ b : HE.Cl K, (Φ g' : HE.GK K) b = φ (g' (φ.symm b)) := fun b => by
    rw [hΦ, φ.apply_symm_apply]
  refine ⟨Φ g', (Φ g').2, fun a => ?_, fun a ha => ?_⟩
  · rw [hΦs]
    have := h1 (φ.symm a)
    simp only [s, ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, φ.apply_symm_apply] at this
    exact this
  · have ha' : φ.symm a ∈ s := by
      simp only [s, ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, φ.apply_symm_apply]; exact ha
    have := h2 _ ha'
    rw [comap_valuation_lt_one_iff_map, map_sub, map_pow] at this
    simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at this
    rw [hb] at this
    rw [hΦs]; exact this

theorem frobeniusDegreesAtPlace_holds : FrobeniusDegreesAtPlace := by
  intro p l _ _ _ ka K _ _ _ _ _ hK F w hfd hw
  classical
  have hp : p.Prime := Fact.out
  have hvt : w.comap (algebraMap F (HE.Cl K)) ≠ ⊤ := ComapCoprimePartFixed.comap_ne_top F w hw
  let X : Cv K := ⟨F, ∅⟩
  haveI : Finite (IsLocalRing.ResidueField (w.comap (algebraMap F (HE.Cl K)))) :=
    (exists_place_over_and_frobenius_element p hK X hfd _ hvt).1
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (w.comap (algebraMap F (HE.Cl K))))
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  haveI : CharP (IsLocalRing.ResidueField (w.comap (algebraMap F (HE.Cl K)))) p := by
    rw [CharP.charP_iff_prime_eq_zero hp]
    have h0' : (p : w.comap (algebraMap F (HE.Cl K))) = 0 := by
      apply Subtype.ext
      simp [CharP.cast_eq_zero]
    rw [← map_natCast (IsLocalRing.residue (w.comap (algebraMap F (HE.Cl K)))), h0', map_zero]
  obtain ⟨N, -, hN⟩ := FiniteField.card (IsLocalRing.ResidueField (w.comap (algebraMap F (HE.Cl K)))) p
  have hq : Nat.card (IsLocalRing.ResidueField (w.comap (algebraMap F (HE.Cl K)))) = p ^ (N : ℕ) := by
    rw [Nat.card_eq_fintype_card, hN]
  refine ⟨N, N.pos, hq, fun n hn => ⟨?_, ?_⟩⟩
  · rintro ⟨g, hg, hFr⟩
    set v := w.comap (algebraMap F (HE.Cl K))
    have hroot : ∀ r : IsLocalRing.ResidueField v, r ^ p ^ n = r := by
      intro r
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      have hx : (x : F) ∈ v := x.2
      have hfix : g ((x : F) : HE.Cl K) = ((x : F) : HE.Cl K) :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ (x : F).2
      have h2 := hFr.2.2 ((x : F) : HE.Cl K) hx
      rw [hfix] at h2
      have h3 : v.valuation ((x : F) - (x : F) ^ p ^ n) < 1 := by
        rw [comap_valuation_lt_one_iff_map]
        simpa using h2
      have h4 : x - x ^ p ^ n ∈ IsLocalRing.maximalIdeal v := by
        rw [ValuationSubring.valuation_lt_one_iff]; simpa using h3
      rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      exact h4
    have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
    have hu : ∀ u : (IsLocalRing.ResidueField v)ˣ, u ^ (p ^ n - 1) = 1 := by
      intro u
      have h1 := hroot u
      apply Units.ext
      have h5 : (u : IsLocalRing.ResidueField v) ^ (p ^ n - 1) * u = 1 * u := by
        rw [← pow_succ, Nat.sub_add_cancel hpn, h1, one_mul]
      simpa using mul_right_cancel₀ u.ne_zero h5
    have hd : Nat.card (IsLocalRing.ResidueField v)ˣ ∣ p ^ n - 1 := by
      rw [← IsCyclic.exponent_eq_card]
      exact Monoid.exponent_dvd_of_forall_pow_eq_one hu
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hq] at hd
    have hg2 := Nat.gcd_eq_left hd
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg2
    have hpe : p ^ Nat.gcd (N : ℕ) n = p ^ (N : ℕ) := by
      have h1 : 1 ≤ p ^ Nat.gcd (N : ℕ) n := Nat.one_le_pow _ _ hp.pos
      have h2 : 1 ≤ p ^ (N : ℕ) := Nat.one_le_pow _ _ hp.pos
      omega
    have hge := Nat.pow_right_injective hp.two_le hpe
    rw [← hge]
    exact Nat.gcd_dvd_right _ _
  · rintro ⟨k, rfl⟩
    obtain ⟨g, hg, h1, h2⟩ := exists_frobenius_pow_card_residueField F w _ rfl k
    refine ⟨g, hg, hn, h1, fun a ha => ?_⟩
    have := h2 a ha
    rwa [hq, ← pow_mul] at this

end AffineCurveCorrespondences
end G
end PadicSections
