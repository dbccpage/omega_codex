import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
section
open IsDedekindDomain NumberField CharactersWithLocalConditions
noncomputable section
namespace UnitarySimilitudeShimura.IntegralAtPlaceElements
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)

theorem rep (c : k) (hc : w.valuation k c ≤ 1) :
    ∃ a s : 𝓞 k, s ∉ w.asIdeal ∧ c * algebraMap (𝓞 k) k s = algebraMap (𝓞 k) k a := by
  obtain ⟨n, d, h | h⟩ := w.exists_primeCompl_mul_eq_or_mul_eq (K := k) c
  · exact ⟨n, d, d.2, h⟩
  · refine ⟨d, n, fun hn => ?_, ?_⟩
    · have h1 := congrArg (w.valuation k) h
      rw [map_mul] at h1
      have hd : w.valuation k (algebraMap (𝓞 k) k d) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]; exact (w.intValuation_eq_one_iff).2 d.2
      have hn' : w.valuation k (algebraMap (𝓞 k) k n) < 1 := (w.valuation_lt_one_iff_mem _).2 hn
      rw [hd] at h1
      have : w.valuation k c * w.valuation k (algebraMap (𝓞 k) k n) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' hc) hn'
      rw [h1] at this; exact lt_irrefl _ this
    · exact h

omit [NumberField k] in
theorem toQ_injective : Function.Injective (ClosureValuationRing.toQ v.P) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective v.P.primeCompl x
  have h1 := IsLocalization.mk'_spec (ClosureValuationRing v.P) a s
  have h2 := congrArg (ClosureValuationRing.toQ v.P) h1
  rw [map_mul, hx, zero_mul, ClosureValuationRing.toQ, IsLocalization.lift_eq] at h2
  have ha : a = 0 := (map_eq_zero_iff _ RingOfIntegers.coe_injective).1 h2.symm
  subst ha; exact IsLocalization.mk'_zero _

omit [NumberField k] in
theorem toQ_alg (z : Zb) : ClosureValuationRing.toQ v.P (algebraMap Zb (ClosureValuationRing v.P) z) = (z : Qb) := by
  rw [ClosureValuationRing.toQ, IsLocalization.lift_eq]

theorem exists_closureValuationRing_of_valuation_le_one (c : k) (hc : w.valuation k c ≤ 1) : ∃ x : ClosureValuationRing v.P, ClosureValuationRing.toQ v.P x = (c : Qb) ∧
    (w.valuation k c < 1 → x ∈ IsLocalRing.maximalIdeal (ClosureValuationRing v.P)) ∧ (w.valuation k c = 1 → IsUnit x) := by
  obtain ⟨a, s, hs, he⟩ := rep c hc
  have hsP : algebraMap (𝓞 k) Zb s ∉ v.P := by
    intro h; apply hs; rw [v.ov]; exact h
  let s' : v.P.primeCompl := ⟨algebraMap (𝓞 k) Zb s, hsP⟩
  refine ⟨IsLocalization.mk' (ClosureValuationRing v.P) (algebraMap (𝓞 k) Zb a) s', ?_, fun hl => ?_, fun h1 => ?_⟩
  · have h1 := congrArg (ClosureValuationRing.toQ v.P) (IsLocalization.mk'_spec (ClosureValuationRing v.P) (algebraMap (𝓞 k) Zb a) s')
    rw [map_mul, toQ_alg, toQ_alg] at h1
    have hs0 : ((algebraMap (𝓞 k) Zb s : Zb) : Qb) ≠ 0 := by
      intro h0; apply hsP; rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).1 h0]; exact v.P.zero_mem
    have he' := congrArg (fun t : k => (t : Qb)) he
    simp only [IntermediateField.coe_mul] at he'
    apply mul_right_cancel₀ hs0
    rw [h1]; exact he'.symm
  · rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (S := ClosureValuationRing v.P) (I := v.P)]
    have : w.valuation k (algebraMap (𝓞 k) k a) < 1 := by
      rw [← he, map_mul, HeightOneSpectrum.valuation_of_algebraMap, (w.intValuation_eq_one_iff).2 hs,
        mul_one]; exact hl
    have ha := (w.valuation_lt_one_iff_mem _).1 this
    rw [v.ov] at ha; exact ha
  · rw [IsLocalization.AtPrime.isUnit_mk'_iff (S := ClosureValuationRing v.P) (I := v.P)]
    intro ha
    have ha' : a ∈ w.asIdeal := by rw [v.ov]; exact ha
    have : w.valuation k (algebraMap (𝓞 k) k a) < 1 := (w.valuation_lt_one_iff_mem _).2 ha'
    rw [← he, map_mul, HeightOneSpectrum.valuation_of_algebraMap, (w.intValuation_eq_one_iff).2 hs,
      mul_one, h1] at this
    exact lt_irrefl _ this
end UnitarySimilitudeShimura.IntegralAtPlaceElements
end
end
section
open IsDedekindDomain NumberField CharactersWithLocalConditions Polynomial
noncomputable section
namespace UnitarySimilitudeShimura.IntegralAtPlaceElements
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)

theorem int_root (p : k[X]) (hp : p.Monic) (hc : ∀ i, w.valuation k (p.coeff i) ≤ 1) (μ : Qb)
    (hμ : aeval μ p = 0) : ∃ x : ClosureValuationRing v.P, ClosureValuationRing.toQ v.P x = μ := by
  have H : ∀ i, ∃ a s : 𝓞 k, s ∉ w.asIdeal ∧ p.coeff i * algebraMap (𝓞 k) k s = algebraMap (𝓞 k) k a :=
    fun i => rep (p.coeff i) (hc i)
  choose a s hs he using H
  set T := Finset.range (p.natDegree + 1)
  set S : 𝓞 k := ∏ i ∈ T, s i with hSdef
  have hS : S ∉ w.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := w.isPrime)).1 h
    exact hs i hi
  have hcS : ∀ i ∈ T, ∃ r : 𝓞 k, p.coeff i * algebraMap (𝓞 k) k S = algebraMap (𝓞 k) k r := by
    intro i hi
    refine ⟨a i * ∏ j ∈ T.erase i, s j, ?_⟩
    rw [hSdef, ← Finset.mul_prod_erase T s hi, map_mul, map_mul, ← mul_assoc, he]
  set q := p.scaleRoots (algebraMap (𝓞 k) k S)
  have hq : q ∈ lifts (algebraMap (𝓞 k) k) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with h | h | h
    · obtain ⟨r, hr⟩ := hcS i (Finset.mem_range.2 (by omega))
      refine ⟨r * S ^ (p.natDegree - i - 1), ?_⟩
      rw [map_mul, map_pow, ← hr, mul_assoc, ← pow_succ']
      congr 2; omega
    · subst h; rw [hp.coeff_natDegree, one_mul, Nat.sub_self, pow_zero]; exact ⟨1, map_one _⟩
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]; exact ⟨0, map_zero _⟩
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic hq ((monic_scaleRoots_iff _).2 hp)
  set y : Qb := algebraMap k Qb (algebraMap (𝓞 k) k S) * μ
  have hy : aeval y q = 0 := scaleRoots_aeval_eq_zero hμ
  have hint : IsIntegral (𝓞 k) y := by
    refine ⟨Q, hQm, ?_⟩
    rw [← aeval_def, ← aeval_map_algebraMap k, hQ, hy]
  have hintZ : IsIntegral ℤ y := isIntegral_trans (A := 𝓞 k) y hint
  let z : Zb := ⟨y, hintZ⟩
  have hSP : algebraMap (𝓞 k) Zb S ∉ v.P := by
    intro h; apply hS; rw [v.ov]; exact h
  let s' : v.P.primeCompl := ⟨algebraMap (𝓞 k) Zb S, hSP⟩
  refine ⟨IsLocalization.mk' (ClosureValuationRing v.P) z s', ?_⟩
  have h1 := congrArg (ClosureValuationRing.toQ v.P) (IsLocalization.mk'_spec (ClosureValuationRing v.P) z s')
  rw [map_mul, toQ_alg, toQ_alg] at h1
  have hs0 : ((algebraMap (𝓞 k) Zb S : Zb) : Qb) ≠ 0 := by
    intro h0; apply hSP; rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).1 h0]; exact v.P.zero_mem
  apply mul_right_cancel₀ hs0
  rw [h1, mul_comm]; rfl
end UnitarySimilitudeShimura.IntegralAtPlaceElements
end
end
section
open IsDedekindDomain NumberField CharactersWithLocalConditions Polynomial
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.IntegralAtPlaceElements
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)

theorem unit_root (n : ℕ) (p : k[X]) (hp : p.Monic) (hd : p.natDegree = n + 1)
    (h1 : w.valuation k (p.coeff n) = 1) (hlt : ∀ i < n, w.valuation k (p.coeff i) < 1) :
    ∃! μ : Qb, aeval μ p = 0 ∧ ∃ u : (ClosureValuationRing v.P)ˣ, μ = ClosureValuationRing.toQ v.P u := by
  have hc : ∀ i, w.valuation k (p.coeff i) ≤ 1 := by
    intro i
    rcases lt_trichotomy i n with h | rfl | h
    · exact (hlt i h).le
    · exact h1.le
    · rcases Nat.lt_or_ge (n + 1) i with h' | h'
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact zero_le
      · have : i = p.natDegree := by omega
        rw [this, hp.coeff_natDegree, map_one]
  set pQ := p.map (algebraMap k Qb)
  set R := pQ.roots
  have hpQ : pQ.Monic := hp.map _
  have hR : (R.map fun a => X - C a).prod = pQ :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpQ IsAlgClosed.card_roots_eq_natDegree
  have hmemR : ∀ μ, μ ∈ R ↔ aeval μ p = 0 := fun μ => by
    rw [mem_roots hpQ.ne_zero, IsRoot, eval_map_algebraMap]
  let g : Qb → ClosureValuationRing v.P := fun μ => if h : ∃ x, ClosureValuationRing.toQ v.P x = μ then h.choose else 0
  have hg : ∀ μ ∈ R, ClosureValuationRing.toQ v.P (g μ) = μ := fun μ hμ => by
    have h : ∃ x, ClosureValuationRing.toQ v.P x = μ := int_root v p hp hc μ ((hmemR μ).1 hμ)
    simp only [g, dif_pos h]; exact h.choose_spec
  set R' := R.map g
  have hR' : R'.map (ClosureValuationRing.toQ v.P) = R := by
    rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id R]
    exact Multiset.map_congr rfl fun μ hμ => hg μ hμ
  set P := (R'.map fun a => X - C a).prod
  have hP : P.map (ClosureValuationRing.toQ v.P) = pQ := by
    have e : P.map (ClosureValuationRing.toQ v.P) = ((R'.map (ClosureValuationRing.toQ v.P)).map fun a => X - C a).prod := by
      simp only [P, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
        Polynomial.map_sub, map_X, map_C]
    rw [e, hR', hR]
  have hPc : ∀ i, ClosureValuationRing.toQ v.P (P.coeff i) = (p.coeff i : Qb) := fun i => by
    rw [← coeff_map, hP, coeff_map]; rfl
  have hPcoef : ∀ i, w.valuation k (p.coeff i) ≤ 1 → ∀ x, ClosureValuationRing.toQ v.P x = (p.coeff i : Qb) → P.coeff i = x :=
    fun i _ x hx => toQ_injective v ((hPc i).trans hx.symm)
  obtain ⟨xn, hxn, -, hxnu⟩ := exists_closureValuationRing_of_valuation_le_one v (p.coeff n) (hc n)
  have hPn : IsUnit (P.coeff n) := by rw [hPcoef n (hc n) xn hxn]; exact hxnu h1
  have hPi : ∀ i < n, P.coeff i ∈ IsLocalRing.maximalIdeal (ClosureValuationRing v.P) := fun i hi => by
    obtain ⟨x, hx, hxm, -⟩ := exists_closureValuationRing_of_valuation_le_one v (p.coeff i) (hc i)
    rw [hPcoef i (hc i) x hx]; exact hxm (hlt i hi)
  have hPm : P.Monic := monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  have hPd : P.natDegree = n + 1 := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
    show pQ.roots.card = _
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective (algebraMap k Qb).injective, hd]
  set ρ := IsLocalRing.residue (ClosureValuationRing v.P)
  set t := ρ (P.coeff n)
  have ht : t ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hPn
  have hred : P.map ρ = X ^ n * (X + C t) := by
    ext i
    rw [coeff_map, mul_add, ← pow_succ, coeff_add, coeff_X_pow, mul_comm, coeff_C_mul_X_pow]
    rcases lt_trichotomy i n with h | rfl | h
    · rw [if_neg (by omega), if_neg (by omega), add_zero]
      exact (IsLocalRing.residue_eq_zero_iff _).2 (hPi i h)
    · rw [if_neg (by omega), if_pos rfl, zero_add]
    · rcases Nat.lt_or_ge (n + 1) i with h' | h'
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, if_neg (by omega), if_neg (by omega),
          add_zero]
      · have : i = n + 1 := by omega
        subst this
        rw [← hPd, hPm.coeff_natDegree, map_one, if_pos rfl, if_neg (by omega), add_zero]
  have hroots : R'.map ρ = n • {0} + {-t} := by
    have e1 : P.map ρ = ((R'.map ρ).map fun a => X - C a).prod := by
      simp only [P, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
        Polynomial.map_sub, map_X, map_C]
    have e2 := congrArg Polynomial.roots e1
    rw [roots_multiset_prod_X_sub_C, hred, roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (X_add_C_ne_zero t)), roots_X_pow, roots_X_add_C] at e2
    exact e2.symm
  have hcard : (R'.filter IsUnit).card = 1 := by
    have e : ∀ s : Multiset (ClosureValuationRing v.P), (s.filter IsUnit).map ρ = (s.map ρ).filter (· ≠ 0) := fun s => by
      rw [Multiset.filter_map]; congr 1; apply Multiset.filter_congr
      intro x _; exact (IsLocalRing.residue_ne_zero_iff_isUnit x).symm
    rw [← Multiset.card_map ρ, e R', hroots, Multiset.filter_add, Multiset.filter_nsmul]
    rw [Multiset.filter_singleton, Multiset.filter_singleton, if_neg (by simp), if_pos (neg_ne_zero.2 ht)]
    simp
  obtain ⟨x₀, hx₀⟩ := Multiset.card_eq_one.1 hcard
  have hx₀m : x₀ ∈ R'.filter IsUnit := by rw [hx₀]; exact Multiset.mem_singleton_self _
  rw [Multiset.mem_filter] at hx₀m
  refine ⟨ClosureValuationRing.toQ v.P x₀, ⟨?_, hx₀m.2.unit, rfl⟩, ?_⟩
  · obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hx₀m.1
    rw [hg μ hμ]; exact (hmemR μ).1 hμ
  · rintro μ ⟨hμ, u, rfl⟩
    have hμR := (hmemR _).2 hμ
    have e : g (ClosureValuationRing.toQ v.P u) = u := toQ_injective v (hg _ hμR)
    have hm : g (ClosureValuationRing.toQ v.P u) ∈ R'.filter IsUnit :=
      Multiset.mem_filter.2 ⟨Multiset.mem_map_of_mem g hμR, by rw [e]; exact u.isUnit⟩
    rw [hx₀, Multiset.mem_singleton, e] at hm
    rw [hm]
end UnitarySimilitudeShimura.IntegralAtPlaceElements
end
end
