import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlacesOfBoundedDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.ResidueAutomorphismLift
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.FrobeniusPower

noncomputable section

namespace PadicSections.G.ResidueFrobeniusExponent

open HE PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory PadicSections.G.FrobeniusCongruenceExponent PadicSections.G.InertiaSubgroupAtPlace PadicSections.G.ValuationActionOrbits

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [CharP (Cl K) p]

theorem res_eq (s : ClosureValuationSubring K) (x y : s) :
    IsLocalRing.residue s x = IsLocalRing.residue s y ↔ s.valuation ((x : Cl K) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, s.valuation_lt_one_iff]
  rfl

theorem exists_frobenius_exponent_on_residues (s : ClosureValuationSubring K) [Finite (IsLocalRing.ResidueField (below s))] (g : GK K)
    (hg : ∀ a, g a ∈ s ↔ a ∈ s) a (ha1 : 1 ≤ a)
    (ha : Nat.card (IsLocalRing.ResidueField (below s)) = p ^ a) (N : ℕ) (hN : 1 ≤ N) (haN : a ∣ N) :
    ∃ m : ℕ, ∀ c ∈ s, s.valuation (c ^ (p ^ N) - c) < 1 →
      s.valuation (g c - c ^ (p ^ (a * m))) < 1 := by
  classical
  have hp : p.Prime := Fact.out
  let R0 := IsLocalRing.ResidueField (below s)
  haveI : Fintype R0 := Fintype.ofFinite R0
  have h0 : ((p : ℕ) : below s) = 0 := Subtype.ext (by simp)
  haveI : CharP R0 p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (algebraMap (below s) R0) p, h0, map_zero])
  rw [Nat.card_eq_fintype_card] at ha
  let Rs := IsLocalRing.ResidueField s
  have h0s : ((p : ℕ) : s) = 0 := Subtype.ext (by simp)
  haveI : CharP Rs p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (algebraMap s Rs) p, h0s, map_zero])
  let gs : s →+* s := ((g : Cl K →+* Cl K).comp s.subtype).codRestrict s (fun x => (hg x).2 x.2)
  have hgs : Ideal.map gs (IsLocalRing.maximalIdeal s) ≤ IsLocalRing.maximalIdeal s := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hx' := (s.valuation_lt_one_iff x).1 hx
    exact (s.valuation_lt_one_iff (gs x)).2 ((lt_map hg x).2 hx')
  let gbar : Rs →+* Rs := Ideal.quotientMap _ gs (Ideal.map_le_iff_le_comap.1 hgs)
  have hgbar : ∀ x : s, gbar (IsLocalRing.residue s x) = IsLocalRing.residue s (gs x) :=
    fun x => rfl
  obtain ⟨k, hk⟩ := PadicSections.G.EndomorphismIsFrobeniusPower.frob_pow (R := Rs) p N hN gbar
  let ι : below s →+* s := ((algebraMap K (Cl K)).comp (below s).subtype).codRestrict s (fun x => x.2)
  have hι : Ideal.map ι (IsLocalRing.maximalIdeal (below s)) ≤ IsLocalRing.maximalIdeal s := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hx' := ((below s).valuation_lt_one_iff x).1 hx
    exact (s.valuation_lt_one_iff (ι x)).2 ((PadicSections.G.comap_valuation_lt_one_iff_map (algebraMap K (Cl K)) s x).1 hx')
  let ιbar : R0 →+* Rs := Ideal.quotientMap _ ι (Ideal.map_le_iff_le_comap.1 hι)
  have hιinj : Function.Injective ιbar := ιbar.injective
  have hpowq : ∀ r : R0, r ^ (p ^ a) = r := fun r => by rw [← ha]; exact FiniteField.pow_card r
  have hiter : ∀ (x : Rs) (e n : ℕ), x ^ (p ^ e) = x → x ^ (p ^ (e * n)) = x := by
    intro x e n hx
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]
  have hfix : ∀ r : R0, gbar (ιbar r) = ιbar r := by
    intro r
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
    change gbar (IsLocalRing.residue s (ι c)) = IsLocalRing.residue s (ι c)
    rw [hgbar]; congr 1
    exact Subtype.ext (g.commutes _)
  have hkr : ∀ r : R0, (ιbar r) ^ (p ^ k) = ιbar r := by
    intro r
    have e1 : (ιbar r) ^ (p ^ a) = ιbar r := by rw [← map_pow, hpowq]
    obtain ⟨n', hn'⟩ := haN
    have h1 : (ιbar r) ^ (p ^ N) = ιbar r := by rw [hn']; exact hiter _ _ n' e1
    rw [← hk _ h1, hfix]
  have hak : a ∣ k := by
    by_contra hdiv
    set r0 := k % a
    have hr0 : 1 ≤ r0 := Nat.one_le_iff_ne_zero.2 (fun h => hdiv (Nat.dvd_of_mod_eq_zero h))
    have hr1 : r0 < a := Nat.mod_lt _ (by omega)
    have hroot : ∀ r : R0, (ιbar r) ^ (p ^ r0) = ιbar r := by
      intro r
      have h1 := hkr r
      have e1 : (ιbar r) ^ (p ^ a) = ιbar r := by rw [← map_pow, hpowq]
      have h2 : (ιbar r) ^ (p ^ (a * (k / a))) = ιbar r := hiter _ _ _ e1
      calc ιbar r ^ p ^ r0 = (ιbar r ^ (p ^ (a * (k / a)))) ^ p ^ r0 := by rw [h2]
        _ = ιbar r ^ (p ^ (a * (k / a)) * p ^ r0) := (pow_mul _ _ _).symm
        _ = ιbar r ^ p ^ k := by rw [← pow_add, Nat.div_add_mod]
        _ = ιbar r := h1
    have hq1 : 1 < p ^ r0 := Nat.one_lt_pow (by omega) hp.one_lt
    have hne := FiniteField.X_pow_card_sub_X_ne_zero Rs hq1
    have hcard : Fintype.card R0 ≤ p ^ r0 := by
      classical
      calc Fintype.card R0 = (Finset.univ.image ιbar).card :=
            (Finset.card_image_of_injective _ hιinj).symm
        _ ≤ ((Polynomial.X ^ (p ^ r0) - Polynomial.X : Polynomial Rs).roots).toFinset.card := by
            refine Finset.card_le_card fun x hx => ?_
            obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hx
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
            simp [Polynomial.IsRoot, hroot r]
        _ ≤ Multiset.card ((Polynomial.X ^ (p ^ r0) - Polynomial.X : Polynomial Rs).roots) :=
            Multiset.toFinset_card_le _
        _ ≤ (Polynomial.X ^ (p ^ r0) - Polynomial.X : Polynomial Rs).natDegree := Polynomial.card_roots' _
        _ = p ^ r0 := FiniteField.X_pow_card_sub_X_natDegree_eq Rs hq1
    rw [ha] at hcard
    exact absurd (Nat.pow_lt_pow_right hp.one_lt hr1) (not_lt.2 hcard)
  obtain ⟨m, rfl⟩ := hak
  refine ⟨m, fun c hc hcN => ?_⟩
  let c' : s := ⟨c, hc⟩
  have hres : (IsLocalRing.residue s c') ^ (p ^ N) = IsLocalRing.residue s c' := by
    rw [← map_pow]
    refine (res_eq s _ _).2 ?_
    exact hcN
  have h1 := hk _ hres
  rw [hgbar, ← map_pow] at h1
  exact (res_eq s _ _).1 h1

end PadicSections.G.ResidueFrobeniusExponent
