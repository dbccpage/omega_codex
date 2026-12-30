import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.OrdersAtInfinity
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ArithmeticStepAssembly

noncomputable section

namespace PadicSections
namespace G
namespace ConjugatePointsOrders

open HE LineArithmeticStep PolynomialOrderFinitePlace ChebotarevFiniteFieldSplit SplitMonicPairAssembly Polynomial

variable (p : ℕ) [Fact p.Prime]

theorem fix_finite (q : ℕ) (hq : 1 < q) :
    {y : RatFuncZModClosure p | y ^ q = y}.Finite ∧ {y : RatFuncZModClosure p | y ^ q = y}.ncard ≤ q := by
  classical
  set F : Polynomial (RatFuncZModClosure p) := X ^ q - X
  have hF : F ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (RatFuncZModClosure p) hq
  have hd : F.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq (RatFuncZModClosure p) hq
  have e : {y : RatFuncZModClosure p | y ^ q = y} = ((F.roots.toFinset : Finset (RatFuncZModClosure p)) : Set (RatFuncZModClosure p)) := by
    ext y
    simp [F, mem_roots hF, sub_eq_zero]
  rw [e]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  calc F.roots.toFinset.card ≤ Multiset.card F.roots := Multiset.toFinset_card_le _
    _ ≤ F.natDegree := card_roots' F
    _ = q := hd

theorem fin_sub (k' : Subfield (RatFuncZModClosure p)) (hk' : (k' : Set (RatFuncZModClosure p)) ⊆ kA p) (T : Finset (RatFuncZModClosure p))
    (hT : ∀ x ∈ T, x ∈ k') :
    ∃ f : ℕ, 1 ≤ f ∧ (∀ x ∈ T, x ^ (p ^ f) = x) ∧ ∀ y : RatFuncZModClosure p, y ^ (p ^ f) = y → y ∈ k' := by
  classical
  have hex : ∀ x ∈ T, ∃ n, 1 ≤ n ∧ x ^ (p ^ n) = x := fun x hx => hk' (hT x hx)
  choose! nf hnf1 hnf using hex
  set M := ∏ x ∈ T, nf x
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun x hx => by
    have := hnf1 x hx; omega)
  have hTM : ∀ x ∈ T, x ^ (p ^ M) = x := fun x hx =>
    FrobeniusPeriodicSubfield.pow_dvd p (hnf x hx) (Finset.dvd_prod_of_mem _ hx)
  set E : Subfield (RatFuncZModClosure p) := RingHom.eqLocusField (iterateFrobenius (RatFuncZModClosure p) p M) (RingHom.id _)
  have hE : ∀ y, y ∈ E ↔ y ^ (p ^ M) = y := fun y => by
    show iterateFrobenius (RatFuncZModClosure p) p M y = y ↔ _
    rw [iterateFrobenius_def]
  set k'' := k' ⊓ E
  have hpM : 1 < p ^ M := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hfin : (k'' : Set (RatFuncZModClosure p)).Finite := (fix_finite p _ hpM).1.subset fun y hy => (hE y).1 hy.2
  have : Finite k'' := hfin.to_subtype
  let _ : Fintype k'' := Fintype.ofFinite k''
  obtain ⟨r, hr, n, hrp, hcard⟩ := FiniteField.card' k''
  have hrp' : r = p := by
    have h0 : ((r : k'') : RatFuncZModClosure p) = 0 := by rw [CharP.cast_eq_zero k'' r]; rfl
    push_cast at h0
    have := (CharP.cast_eq_zero_iff (RatFuncZModClosure p) p r).1 h0
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out) hrp).1 this).symm
  rw [hrp'] at hcard
  have hq1 : 1 < p ^ (n : ℕ) := Nat.one_lt_pow n.ne_zero (Fact.out : p.Prime).one_lt
  have hpow : ∀ x ∈ k'', x ^ (p ^ (n : ℕ)) = x := by
    intro x hx
    have := FiniteField.pow_card (⟨x, hx⟩ : k'')
    rw [hcard] at this
    exact congrArg Subtype.val this
  have hsub : (k'' : Set (RatFuncZModClosure p)) ⊆ {y | y ^ (p ^ (n : ℕ)) = y} := fun x hx => hpow x hx
  have hk''card : (k'' : Set (RatFuncZModClosure p)).ncard = p ^ (n : ℕ) := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact (Nat.card_coe_set_eq (k'' : Set (RatFuncZModClosure p))).symm
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [hk''card]; exact (fix_finite p _ hq1).2) (fix_finite p _ hq1).1
  refine ⟨n, n.pos, fun x hx => hpow x ⟨hT x hx, (hE x).2 (hTM x hx)⟩, fun y hy => ?_⟩
  have : y ∈ (k'' : Set (RatFuncZModClosure p)) := by rw [heq]; exact hy
  exact this.1

theorem mult_conj (k' : Subfield (RatFuncZModClosure p)) (hk' : (k' : Set (RatFuncZModClosure p)) ⊆ kA p) {c₀ c₁ : RatFuncZModClosure p}
    (hc₀ : c₀ ∈ kA p) (hcj : Conj p k' c₀ c₁) (R : Polynomial (RatFuncZModClosure p)) (hR : ∀ n, R.coeff n ∈ k') :
    R.rootMultiplicity c₀ = R.rootMultiplicity c₁ := by
  classical
  obtain ⟨f, hf, hfT, hfk⟩ := fin_sub p k' hk' R.coeffs fun x hx => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    exact hR n
  obtain ⟨n₀, hn₀, h₀⟩ := hc₀
  have hc0q : c₀ ^ ((p ^ f) ^ n₀) = c₀ := by
    rw [← pow_mul, mul_comm]; exact FrobeniusPeriodicSubfield.iter p h₀ f
  have hg0 : (gq (p ^ f) n₀ c₀).eval c₀ = 0 := by
    rw [frobeniusOrbitPolynomial_eval, Finset.prod_eq_zero_iff]
    exact ⟨0, Finset.mem_range.2 (by omega), by simp⟩
  have hgk : ∀ n, (gq (p ^ f) n₀ c₀).coeff n ∈ k' := fun n =>
    hfk _ (conjugatePoly_coeff_pow_eq p f n₀ c₀ hc0q n)
  obtain ⟨j, -, hj⟩ := exists_eq_pow_of_conjugatePoly_eval_eq_zero (hcj _ hgk hg0)
  set fr : RatFuncZModClosure p →+* RatFuncZModClosure p := iterateFrobenius (RatFuncZModClosure p) p (f * j) with hfr
  have hfrx : ∀ y, fr y = y ^ (p ^ (f * j)) := fun y => by rw [hfr, iterateFrobenius_def]
  have hfc : fr c₀ = c₁ := by rw [hfrx, hj, pow_mul]
  have hmap : R.map fr = R := by
    ext n
    rw [coeff_map, hfrx]
    by_cases hn : R.coeff n = 0
    · rw [hn]; simp [(Fact.out : p.Prime).ne_zero]
    · exact FrobeniusPeriodicSubfield.iter p (hfT _ (Polynomial.coeff_mem_coeffs hn)) j
  rw [eq_rootMultiplicity_map fr.injective c₀, hmap, hfc]

end ConjugatePointsOrders
end G
end PadicSections
