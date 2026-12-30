import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily
def Geo (g : GK) : Prop := Over g 1 ∧ g tt = tt

def DworkBigMonodromy : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (N u e p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p)
  (J : Jac p j) (F : Fam N n u p j J), Par N n u → e.Prime → e ∣ N → orderOf (u : ZMod e) = n → PolarisedDeformation.PrimeOrderBound n < e →
  ¬ n ∣ N → p ≡ 1 [MOD N] → C < p →
  ∃ X : GL (Fin n) (kl p), (∀ h : GL (Fin n) (kl p), M.HasFrobeniusFixedEntries p h → h.val.det = 1 →
      ∃ g, Geo g ∧ F.rhob g = X⁻¹ * h * X) ∧
    ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries p (c • (X * F.rhob g * X⁻¹))

def BigMonodromyGoursatTwoPrimes : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (N u e p l : ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp)
  (Fl : Fam N n u l jl Jl), Par N n u → e.Prime → e ∣ N → orderOf (u : ZMod e) = n → PolarisedDeformation.PrimeOrderBound n < e → ¬ n ∣ N →
  p ≡ 1 [MOD N] → l ≡ 1 [MOD N] → C < p → p ^ (n ^ 2) < l → ¬ p ≡ 1 [MOD n] →
  ∃ (Xp : GL (Fin n) (kl p)) (Xl : GL (Fin n) (kl l)),
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries p (c • (Xp * Fp.rhob g * Xp⁻¹))) ∧
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl l)ˣ, M.HasFrobeniusFixedEntries l (c • (Xl * Fl.rhob g * Xl⁻¹))) ∧
    (∀ h : GL (Fin n) (kl l), M.HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ g, Geo g ∧ Fl.rhob g = Xl⁻¹ * h * Xl) ∧
    ∀ h : GL (Fin n) (kl p), M.HasFrobeniusFixedEntries p h → ∃ g, Geo g ∧ (∃ c : (kl p)ˣ, Xp * Fp.rhob g * Xp⁻¹ = c • h) ∧
      ∃ c' : (kl l)ˣ, Fl.rhob g = c' • 1
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M
def rs (p : ℕ) [Fact p.Prime] (x : Ql p) : kl p := if h : x ∈ Ol p then IsLocalRing.residue (Ol p) ⟨x, h⟩ else 0
def om (p : ℕ) [Fact p.Prime] (g : G) : kl p := rs p (eps p g)

def IsAdaptedBasisAtZero {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb))
    (X0 : GL (Fin n) (kl p)) : Prop :=
  ∀ g (σ : G) (z : Qb), ScalesParameterByRootOfUnity N n u g → MoretBaillyTheory.DecOn p0 g Set.univ σ → g tt = kc z * tt →
    F.rhob g = X0 * rd (F.V0 σ z) * X0⁻¹

def CaseI : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)), Par N n u → ¬ p ∣ 2 * N → 8 * n + 8 < p → IsAdaptedBasisAtZero F p0 X0 →
  (∀ g, Geo g → IsDiagonalGL (X0⁻¹ * F.rhob g * X0)) → False

def CaseII : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)), Par N n u → ¬ p ∣ N → ¬ n ∣ N → IsAdaptedBasisAtZero F p0 X0 →
  (∀ g, Geo g → ∃ τ, LarsenPink.Mono (X0⁻¹ * F.rhob g * X0) τ) →
  (∀ i k : Fin n, ∃ g, Geo g ∧ ∃ τ, LarsenPink.Mono (X0⁻¹ * F.rhob g * X0) τ ∧ τ i = k) → False

def TrId : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)), Par N n u → ¬ p ∣ 2 * N → 8 * n + 8 < p → IsAdaptedBasisAtZero F p0 X0 →
  (∀ g, Geo g → IsDiagonalGL (X0⁻¹ * F.rhob g * X0)) →
  ∃ (θ : Fin n → G → (kl p)ˣ) (e : Fin n → ZMod N) (b : Fin n → ZMod (2 * N)) (B : Finset ℕ),
    (∀ i, IsHom (Gal (cyc N)) (θ i) ∧ Sm (Gal (cyc N)) (θ i) ∧ e i ≠ 0 ∧
      ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal (cyc N), ((θ i g * θ i (c * g * c⁻¹) : (kl p)ˣ) : kl p) * om p g ^ (N - 2) = 1) ∧
    ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (cyc N) P).Prime → IsFrob (cyc N) P φ →
      ∀ s ∈ FQx P (GaloisComparison.qq (cyc N) P), s ≠ 1 →
        rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
          ∑ i, ((θ i φ⁻¹ : (kl p)ˣ) : kl p) * rs p (j (chr N P (GaloisComparison.qq (cyc N) P) s)) ^ (e i).val *
            rs p (j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))) ^ (b i).val

def Kill : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j)
  (θ : Fin n → G → (kl p)ˣ) (e : Fin n → ZMod N) (b : Fin n → ZMod (2 * N)) (B : Finset ℕ),
  Par N n u → ¬ p ∣ 2 * N → 8 * n + 8 < p →
  (∀ i, IsHom (Gal (cyc N)) (θ i) ∧ Sm (Gal (cyc N)) (θ i) ∧ e i ≠ 0 ∧
    ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal (cyc N), ((θ i g * θ i (c * g * c⁻¹) : (kl p)ˣ) : kl p) * om p g ^ (N - 2) = 1) →
  (∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (cyc N) P).Prime → IsFrob (cyc N) P φ →
    ∀ s ∈ FQx P (GaloisComparison.qq (cyc N) P), s ≠ 1 →
      rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
        ∑ i, ((θ i φ⁻¹ : (kl p)ˣ) : kl p) * rs p (j (chr N P (GaloisComparison.qq (cyc N) P) s)) ^ (e i).val *
          rs p (j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))) ^ (b i).val) → False
end DworkFamily.M
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.DworkMonodromyPermutation

def ww (N : ℕ) : Kb := 1 - tt ^ N

lemma constEmbed_eq_algebraMap (x : Qb) : kc x = algebraMap Qb Kb x := by
  unfold kc
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma constEmbed_mul (x y : Qb) : kc (x * y) = kc x * kc y := by simp [constEmbed_eq_algebraMap]
lemma constEmbed_one : kc 1 = 1 := by simp [constEmbed_eq_algebraMap]
lemma constEmbed_pow (x : Qb) (m : ℕ) : kc (x ^ m) = kc x ^ m := by simp [constEmbed_eq_algebraMap]
lemma constEmbed_inj {x y : Qb} (h : kc x = kc y) : x = y := by
  rw [constEmbed_eq_algebraMap, constEmbed_eq_algebraMap] at h
  exact (algebraMap Qb Kb).injective h

lemma algebraMap_polynomial_injective : Function.Injective (algebraMap Qb[X] Kb) := MoretBaillyTheory.FunctionFieldPlaceExtension.polynomialEmbedding_injective

lemma tt_ne : tt ≠ 0 := by
  intro h
  have : algebraMap Qb[X] Kb X = algebraMap Qb[X] Kb 0 := by rw [map_zero]; exact h
  exact Polynomial.X_ne_zero (algebraMap_polynomial_injective this)

lemma aeval_tt (q : Qb[X]) : aeval tt q = algebraMap Qb[X] Kb q := by
  unfold tt
  rw [Polynomial.aeval_algebraMap_apply, aeval_X_left_apply]

lemma algebraMap_polynomial_mem_subring₃ (S : Subring Kb) (hc : ∀ c, kc c ∈ S) (ht : tt ∈ S) (q : Qb[X]) :
    algebraMap Qb[X] Kb q ∈ S := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact S.mul_mem (hc a) (S.pow_mem ht m)

lemma root_const {N : ℕ} (hN : 0 < N) {c : Kb} (hc : c ^ N = 1) : ∃ z : Qb, z ^ N = 1 ∧ c = kc z := by
  have hi : IsIntegral Qb c := IsIntegral.of_pow hN (by rw [hc]; exact isIntegral_one)
  obtain ⟨z, hz⟩ := minpoly.mem_range_of_degree_eq_one Qb c
    (IsAlgClosed.degree_eq_one_of_irreducible Qb (minpoly.irreducible hi))
  rw [← constEmbed_eq_algebraMap] at hz
  refine ⟨z, constEmbed_inj ?_, hz.symm⟩
  rw [constEmbed_pow, hz, hc, constEmbed_one]

def tg (g : Kb ≃ₐ[Qb] Kb) : GK := g.toRingEquiv
@[simp] lemma tg_apply_eq (g : Kb ≃ₐ[Qb] Kb) (x : Kb) : tg g x = g x := rfl
lemma tg_map_mul (a b : Kb ≃ₐ[Qb] Kb) : tg (a * b) = tg a * tg b := rfl
lemma toClosureAut_one : tg 1 = 1 := rfl
lemma eq_of_tg_eq {a b : Kb ≃ₐ[Qb] Kb} (h : tg a = tg b) : a = b := by
  ext x
  exact congrArg (fun f : GK => f x) h

lemma algEquiv_constEmbed (g : Kb ≃ₐ[Qb] Kb) (x : Qb) : g (kc x) = kc x := by
  rw [constEmbed_eq_algebraMap]; exact g.commutes x

lemma toClosureAut_over_one (g : Kb ≃ₐ[Qb] Kb) : Over (tg g) 1 := fun x => by
  rw [tg_apply_eq, algEquiv_constEmbed]; rfl

lemma fix_t {N : ℕ} (hN : 0 < N) {g : Kb ≃ₐ[Qb] Kb} (hg : g ∈ GaloisGroupFixing Qb Kb (ww N)) :
    ∃ z : Qb, z ^ N = 1 ∧ g tt = kc z * tt := by
  have h1 : g (ww N) = ww N := hg
  have h2 : (g tt) ^ N = tt ^ N := by
    unfold ww at h1
    rw [map_sub, map_one, map_pow] at h1
    exact sub_right_injective h1
  have h3 : (g tt / tt) ^ N = 1 := by
    rw [div_pow, h2, div_self (pow_ne_zero _ tt_ne)]
  obtain ⟨z, hz, hc⟩ := root_const hN h3
  refine ⟨z, hz, ?_⟩
  rw [← hc, div_mul_cancel₀ _ tt_ne]

lemma memPowersMod_one₅ (N n u : ℕ) (hn : 0 < n) : MemPowersMod N n u 1 := ⟨0, hn, by simp⟩

lemma actsOnRootsOfUnityByPow_one_of_fixed {N : ℕ} (h3 : 3 ≤ N) {σ : G} (h : ∀ z : Qb, z ^ N = 1 → σ z = z) : ActsOnRootsOfUnityByPow N σ 1 := by
  intro z hz
  have : Fact (1 < N) := ⟨by omega⟩
  rw [h z hz, ZMod.val_one, pow_one]

lemma scalesParameterByRootOfUnity_of_mem_fixing {N n u : ℕ} (P : Par N n u) {g : Kb ≃ₐ[Qb] Kb} (hg : g ∈ GaloisGroupFixing Qb Kb (ww N)) :
    ScalesParameterByRootOfUnity N n u (tg g) := by
  obtain ⟨z, hz, ht⟩ := fix_t (by have := P.three; omega) hg
  exact ⟨1, 1, z, toClosureAut_over_one g, memPowersMod_one₅ N n u P.np.pos, actsOnRootsOfUnityByPow_one_of_fixed P.three (fun _ _ => rfl), hz, ht⟩

lemma one_pi (N : ℕ) : (1 : Kb ≃ₐ[Qb] Kb) ∈ GaloisGroupFixing Qb Kb (ww N) := (GaloisGroupFixing Qb Kb (ww N)).one_mem

lemma geo_pi (N : ℕ) {g : GK} (h : Geo g) : ∃ a : Kb ≃ₐ[Qb] Kb, a ∈ GaloisGroupFixing Qb Kb (ww N) ∧ tg a = g := by
  have hc : ∀ x : Qb, g (algebraMap Qb Kb x) = algebraMap Qb Kb x := fun x => by
    rw [← constEmbed_eq_algebraMap, h.1 x]; rfl
  refine ⟨AlgEquiv.ofRingEquiv (f := g) hc, ?_, ?_⟩
  · show g (ww N) = ww N
    unfold ww
    rw [map_sub, map_one, map_pow, h.2]
  · ext x; rfl

lemma lineGeometric_geo {h : GK} (hh : MoretBaillyTheory.Geo h) : Geo h :=
  ⟨fun x => hh (C x), hh X⟩

lemma transc {N : ℕ} (hN : 0 < N) : Transcendental Qb (ww N) := by
  intro ⟨p, hp, h0⟩
  have hq : (1 - X ^ N : Qb[X]).natDegree ≠ 0 := by
    rw [show (1 - X ^ N : Qb[X]) = -(X ^ N - C 1) by simp, natDegree_neg, natDegree_X_pow_sub_C]
    omega
  have hc : p.comp (1 - X ^ N) ≠ 0 := by
    intro h
    rcases Polynomial.comp_eq_zero_iff.1 h with h | h
    · exact hp h
    · apply hq
      rw [h.2, natDegree_C]
  apply hc
  apply algebraMap_polynomial_injective
  rw [map_zero, ← aeval_tt, aeval_comp]
  have : aeval tt (1 - X ^ N : Qb[X]) = ww N := by simp [ww]
  rw [this]; exact h0

lemma alg {N : ℕ} (hN : 0 < N) : Algebra.IsAlgebraic (IntermediateField.adjoin Qb {ww N}) Kb := by
  set L := IntermediateField.adjoin Qb {ww N} with hL
  let A := algebraicClosure L Kb
  have hwL : ww N ∈ L := IntermediateField.subset_adjoin _ _ rfl
  have ht : tt ∈ A := by
    rw [mem_algebraicClosure_iff']
    apply IsIntegral.of_pow hN
    have : tt ^ N = algebraMap L Kb (1 - ⟨ww N, hwL⟩) := by
      simp [ww]
    rw [this]
    exact isIntegral_algebraMap
  have hc : ∀ c, kc c ∈ A := fun c => by
    rw [constEmbed_eq_algebraMap, mem_algebraicClosure_iff']
    have : algebraMap Qb Kb c = algebraMap L Kb (algebraMap Qb L c) := rfl
    rw [this]
    exact isIntegral_algebraMap
  have hF : ∀ y : FractionRing Qb[X], algebraMap (FractionRing Qb[X]) Kb y ∈ A := fun y => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Qb[X]) y
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (algebraMap_polynomial_mem_subring₃ A.toSubring hc ht a) (algebraMap_polynomial_mem_subring₃ A.toSubring hc ht b)
  let f : FractionRing Qb[X] →+* A := (algebraMap (FractionRing Qb[X]) Kb).codRestrict A.toSubring hF
  have hA : Algebra.IsAlgebraic A Kb := ⟨fun x => by
    obtain ⟨p, hp, h0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := FractionRing Qb[X]) x
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).2 hp, ?_⟩
    rw [aeval_def, eval₂_map]
    exact h0⟩
  exact Algebra.IsAlgebraic.trans L A Kb

end DworkFamily.M.DworkMonodromyPermutation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.DworkMonodromyPermutation

lemma root_of_lt (O : ValuationSubring Kb) (hA : ∀ q : Qb[X], algebraMap Qb[X] Kb q ∈ O) :
    ∀ (d : ℕ) (q : Qb[X]), q.natDegree = d → q ≠ 0 → O.valuation (algebraMap Qb[X] Kb q) < 1 →
      ∃ r, q.IsRoot r ∧ O.valuation (algebraMap Qb[X] Kb (X - C r)) < 1 := by
  intro d
  induction d with
  | zero =>
    intro q hd h0 hv
    exfalso
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hv h0
    have hc : q.coeff 0 ≠ 0 := fun h => h0 (by rw [h, C_0])
    have h1 : O.valuation (algebraMap Qb[X] Kb (C (q.coeff 0))) * O.valuation (algebraMap Qb[X] Kb (C (q.coeff 0)⁻¹)) = 1 := by
      rw [← map_mul, ← map_mul, ← C_mul, mul_inv_cancel₀ hc, C_1, map_one, map_one]
    have h2 := (O.valuation_le_one_iff _).2 (hA (C (q.coeff 0)⁻¹))
    have h3 : O.valuation (algebraMap Qb[X] Kb (C (q.coeff 0))) * O.valuation (algebraMap Qb[X] Kb (C (q.coeff 0)⁻¹)) < 1 :=
      mul_lt_one_of_lt_of_le hv h2
    rw [h1] at h3
    exact lt_irrefl _ h3
  | succ d ih =>
    intro q hd h0 hv
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (by
      rw [Polynomial.degree_eq_natDegree h0, hd]; exact_mod_cast Nat.succ_ne_zero d)
    obtain ⟨q1, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hr
    by_cases h1 : O.valuation (algebraMap Qb[X] Kb (X - C r)) < 1
    · exact ⟨r, hr, h1⟩
    have hq1 : q1 ≠ 0 := right_ne_zero_of_mul h0
    have h2 : O.valuation (algebraMap Qb[X] Kb (X - C r)) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (hA _)) (not_lt.1 h1)
    rw [map_mul, map_mul, h2, one_mul] at hv
    have hd1 : q1.natDegree = d := by
      rw [natDegree_mul (X_sub_C_ne_zero r) hq1, natDegree_X_sub_C] at hd
      omega
    obtain ⟨r', hr', hv'⟩ := ih q1 hd1 hq1 hv
    exact ⟨r', by simp [IsRoot, eval_mul, hr'.eq_zero], hv'⟩

lemma exists_place {N : ℕ} (hN : 0 < N) {a : Qb} {O : ValuationSubring Kb}
    (hO : IsPlaceOver Qb Kb (ww N) a O) : ∃ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0), t0 ^ N = 1 - a ∧ p.O = O := by
  obtain ⟨hc, hw, hv⟩ := hO
  have hc' : ∀ c, kc c ∈ O.toSubring := fun c => by rw [constEmbed_eq_algebraMap]; exact hc c
  have hN' : tt ^ N ∈ O := by
    have : tt ^ N = 1 - ww N := by simp [ww]
    rw [this]
    exact O.toSubring.sub_mem O.toSubring.one_mem hw
  have ht : tt ∈ O.toSubring := by
    show tt ∈ O
    rcases O.mem_or_inv_mem tt with h | h
    · exact h
    · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      have e : tt = tt⁻¹ ^ m * tt ^ (m + 1) := by
        rw [inv_pow, pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ tt_ne), one_mul]
      rw [e]
      exact O.toSubring.mul_mem (O.toSubring.pow_mem h m) hN'
  have hA : ∀ q : Qb[X], algebraMap Qb[X] Kb q ∈ O := algebraMap_polynomial_mem_subring₃ O.toSubring hc' ht
  have hdeg : (X ^ N - C (1 - a) : Qb[X]).natDegree = N := natDegree_X_pow_sub_C
  have h0 : (X ^ N - C (1 - a) : Qb[X]) ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hdeg; omega
  have hv2 : O.valuation (algebraMap Qb[X] Kb (X ^ N - C (1 - a))) < 1 := by
    have : algebraMap Qb[X] Kb (X ^ N - C (1 - a)) = -(ww N - algebraMap Qb Kb a) := by
      rw [map_sub, map_pow]
      have e : algebraMap Qb[X] Kb (C (1 - a)) = 1 - algebraMap Qb Kb a := by
        rw [show algebraMap Qb[X] Kb (C (1 - a)) = kc (1 - a) from rfl, constEmbed_eq_algebraMap, map_sub, map_one]
      rw [e]
      show tt ^ N - _ = _
      simp [ww]; ring
    rw [this, Valuation.map_neg]
    exact hv
  obtain ⟨r, hr, hrv⟩ := root_of_lt O hA N _ hdeg h0 hv2
  obtain ⟨p, hp⟩ := MoretBaillyTheory.FunctionFieldPlaceExtension.exists_place_of_valuationSubring r O hA ((ValuationSubring.mem_nonunits_iff O).2 hrv)
  refine ⟨r, p, ?_, hp⟩
  have := hr.eq_zero
  simp only [eval_sub, eval_pow, eval_X, eval_C] at this
  exact sub_eq_zero.1 this

lemma decOn_tg_one_of_mem_inertia {N : ℕ} {O : ValuationSubring Kb} {g : Kb ≃ₐ[Qb] Kb} (hg : g ∈ Ine Qb Kb (ww N) O)
    {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (hp : p.O = O) : MoretBaillyTheory.DecOn p (tg g) Set.univ ((1 : G) : Qb → Qb) :=
  ⟨fun z => by rw [hp]; exact hg.2.1 z, fun c _ => algEquiv_constEmbed g c⟩

lemma k0_fd (N n u : ℕ) (hN : 0 < N) : FiniteDimensional ℚ (K0 N n u) := by
  have hf : {z : Qb | z ^ N = 1}.Finite := by
    have := (nthRootsFinset N (1 : Qb)).finite_toSet
    refine this.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRootsFinset hN] using hz
  have hS : {y : Qb | ∃ z : Qb, z ^ N = 1 ∧ y = ∑ j ∈ Finset.range n, z ^ (u ^ j)}.Finite := by
    refine (hf.image fun z => ∑ j ∈ Finset.range n, z ^ (u ^ j)).subset ?_
    rintro y ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  have := hS.to_subtype
  exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)

section
variable {N n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J)
include F

lemma red_one (hN : 0 < N) (c τ : Qb) (hc : c ≠ 0) (hτ : τ ^ N ≠ c) : red (F.R c τ) 1 = 1 := by
  let k : Fld := K0 N n u ⊔ IntermediateField.adjoin ℚ {c, τ}
  have := k0_fd N n u hN
  have h2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({c, τ} : Set Qb)) := by
    have : Finite ({c, τ} : Set Qb) := (Set.toFinite _).to_subtype
    exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hk : FiniteDimensional ℚ k := inferInstance
  have hc' : c ∈ k := (le_sup_right : _ ≤ k) (IntermediateField.subset_adjoin _ _ (by simp))
  have hτ' : τ ∈ k := (le_sup_right : _ ≤ k) (IntermediateField.subset_adjoin _ _ (by simp))
  have hr := (F.rep k c τ hk le_sup_left hc' hτ' hc hτ).1
  have h1 : (1 : G) ∈ Gal k := (Gal k).one_mem
  have e := hr 1 h1 1 h1
  rw [mul_one] at e
  have e1 : F.R c τ 1 = 1 := by simpa using e
  unfold red
  rw [e1, map_one]

lemma residualRep_one₂ (P : Par N n u) : F.rhob 1 = 1 := by
  have h : ScalesParameterByRootOfUnity N n u (1 : GK) := by
    have := scalesParameterByRootOfUnity_of_mem_fixing P (one_pi N)
    rwa [toClosureAut_one] at this
  have e := F.mul 1 1 h h
  rw [mul_one] at e
  simpa using e

lemma residualRep_inertia_eq_one₂ (P : Par N n u) {a : Qb} (ha : a ≠ 0) {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (h0 : t0 ≠ 0)
    (h1 : t0 ^ N = 1 - a) {g : Kb ≃ₐ[Qb] Kb} (hg : g ∈ GaloisGroupFixing Qb Kb (ww N))
    (hd : MoretBaillyTheory.DecOn p (tg g) Set.univ ((1 : G) : Qb → Qb)) : F.rhob (tg g) = 1 := by
  have hN : 0 < N := by have := P.three; omega
  have hne : t0 ^ N ≠ 1 := fun h => ha (by rw [h] at h1; linear_combination h1)
  obtain ⟨X, hX⟩ := F.spec t0 p h0 hne
  rw [hX (tg g) 1 (scalesParameterByRootOfUnity_of_mem_fixing P hg) hd, red_one F hN _ _ (inv_ne_zero (pow_ne_zero _ h0)) (by
    rw [one_pow]; intro h; exact hne (by rw [← inv_inj, ← h, inv_one]))]
  simp

end
end DworkFamily.M.DworkMonodromyPermutation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.DworkMonodromyPermutation

section mono
variable {n : ℕ} {k : Type} [Field k]

lemma col_ne (g : GL (Fin n) k) (c : Fin n) : ∃ i, g.val i c ≠ 0 := by
  have e : (g⁻¹.val * g.val) c c = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; simp
  rw [Matrix.mul_apply] at e
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun i => g⁻¹.val c i * g.val i c) (by rw [e]; exact one_ne_zero)
  exact ⟨i, right_ne_zero_of_mul hi⟩

lemma mono_unique {g : GL (Fin n) k} {τ τ' : Equiv.Perm (Fin n)} (h : LarsenPink.Mono g τ) (h' : LarsenPink.Mono g τ') :
    τ = τ' := by
  ext1 c
  obtain ⟨i, hi⟩ := col_ne g c
  have a : i = τ c := by_contra fun e => hi (h i c e)
  have b : i = τ' c := by_contra fun e => hi (h' i c e)
  rw [← a, ← b]

lemma mono_mul {a b : GL (Fin n) k} {τ τ' : Equiv.Perm (Fin n)} (h : LarsenPink.Mono a τ) (h' : LarsenPink.Mono b τ') :
    LarsenPink.Mono (a * b) (τ * τ') := by
  intro i c hic
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : m = τ' c
  · subst hm
    rw [h i _ hic, zero_mul]
  · rw [h' m c hm, mul_zero]

lemma comm_diag {D A : GL (Fin n) k} (hD : LarsenPink.Mono D 1) (hi : Function.Injective fun i => D.val i i)
    (hc : A * D = D * A) : LarsenPink.Mono A 1 := by
  intro i c hic
  have e : D.val = Matrix.diagonal fun i => D.val i i := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.diagonal_apply_ne _ hab]; exact hD a b hab
  have h1 := congrArg (fun x : GL (Fin n) k => x.val i c) hc
  simp only [Units.val_mul] at h1
  rw [e, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  have hne : D.val i i ≠ D.val c c := fun h => hic (hi h)
  have h2 : A.val i c * (D.val c c - D.val i i) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h).symm hne
end mono

lemma zmod_pow_ne_pow_of_lt {N n u : ℕ} (P : Par N n u) {a b : ℕ} (hab : a < b) (hb : b < n) :
    (u : ZMod N) ^ a ≠ (u : ZMod N) ^ b := by
  intro h
  have : Fact (1 < N) := ⟨by have := P.three; omega⟩
  have hu : (u : ZMod N) ^ n = 1 := by rw [← P.ord]; exact pow_orderOf_eq_one _
  have h1 : (u : ZMod N) ^ a * (1 - (u : ZMod N) ^ (b - a)) = 0 := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hab.le, h, sub_self]
  have h2 : (u : ZMod N) ^ a = 0 := by
    have := (P.unit (b - a) (by omega) (by omega))
    exact (this.mul_left_eq_zero).1 h1
  have h3 : (u : ZMod N) ^ n = 0 := by
    rw [show n = a + (n - a) by omega, pow_add, h2, zero_mul]
  rw [hu] at h3
  exact one_ne_zero h3

section res
variable {l : ℕ} [Fact l.Prime]

lemma mem_padicIntegers_of_pow_eq_one {x : Ql l} {N : ℕ} (hN : 0 < N) (hx : x ^ N = 1) : x ∈ Ol l := by
  rcases (Ol l).mem_or_inv_mem x with h | h
  · exact h
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have h0 : x ≠ 0 := fun e => by simp [e] at hx
    have e : x = x⁻¹ ^ m := by
      rw [inv_pow]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ']; exact hx)
    rw [e]
    exact (Ol l).toSubring.pow_mem h m

lemma res_prim {N : ℕ} (hN : 0 < N) (hl : ¬ l ∣ N) {ξ : Ol l} (hξ : IsPrimitiveRoot ξ N) :
    IsPrimitiveRoot (IsLocalRing.residue (Ol l) ξ) N := by
  set r := IsLocalRing.residue (Ol l) ξ with hr
  have h1 : r ^ N = 1 := by rw [hr, ← map_pow, hξ.pow_eq_one, map_one]
  rw [IsPrimitiveRoot.iff_orderOf]
  have hd : orderOf r ∣ N := orderOf_dvd_of_pow_eq_one h1
  obtain ⟨e, he⟩ := hd
  by_contra hne
  have hd0 : 0 < orderOf r := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul] at he; omega
  have he1 : 1 < e := by
    rcases Nat.lt_or_ge 1 e with h | h
    · exact h
    · exfalso
      interval_cases e
      · omega
      · exact hne (by omega)
  have hy := hξ.pow hN he
  have g1 := hy.geom_sum_eq_zero he1
  have g2 := congrArg (IsLocalRing.residue (Ol l)) g1
  have hrd : IsLocalRing.residue (Ol l) (ξ ^ orderOf r) = 1 := by
    rw [map_pow, ← hr, pow_orderOf_eq_one]
  simp only [map_sum, map_pow (IsLocalRing.residue (Ol l)) (ξ ^ orderOf r), hrd, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, map_zero] at g2
  exact hl (dvd_trans ((CharP.cast_eq_zero_iff (kl l) l e).1 g2) ⟨_, by rw [he, mul_comm]⟩)
end res

section v0
variable {N n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J)
include F

lemma mono_v0 {z : Qb} (hz : z ^ N = 1) : LarsenPink.Mono (rd (F.V0 1 z)) 1 := by
  obtain ⟨e, -, hv⟩ := F.v0z
  intro i c hic
  have h1 := congrFun (congrFun (hv z hz) i) c
  have hic' : i ≠ c := hic
  rw [Matrix.diagonal_apply_ne _ hic'] at h1
  have h2 : (F.V0 1 z).val i c = 0 := Subtype.ext h1
  show IsLocalRing.residue (Ol l) ((F.V0 1 z).val i c) = 0
  rw [h2, map_zero]

lemma v0_inj (P : Par N n u) (hl : ¬ l ∣ N) {z : Qb} (hz : IsPrimitiveRoot z N) :
    Function.Injective fun i => (rd (F.V0 1 z)).val i i := by
  have hN : 0 < N := by have := P.three; omega
  have : Fact (1 < N) := ⟨by have := P.three; omega⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨e, he, hv⟩ := F.v0z
  have hx : (j z) ^ N = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
  have hxp : IsPrimitiveRoot (j z) N := hz.map_of_injective j.injective
  let ξ : Ol l := ⟨j z, mem_padicIntegers_of_pow_eq_one hN hx⟩
  have hξ : IsPrimitiveRoot ξ N := IsPrimitiveRoot.of_map_of_injective (f := (Ol l).subtype)
    hxp Subtype.val_injective
  have hr := res_prim hN hl hξ
  have hent : ∀ i : Fin n, (rd (F.V0 1 z)).val i i =
      IsLocalRing.residue (Ol l) ξ ^ (e * (u : ZMod N) ^ i.val).val := fun i => by
    have h1 := congrFun (congrFun (hv z hz.pow_eq_one) i) i
    rw [Matrix.diagonal_apply_eq] at h1
    have h2 : (F.V0 1 z).val i i = ξ ^ (e * (u : ZMod N) ^ i.val).val := Subtype.ext h1
    show IsLocalRing.residue (Ol l) ((F.V0 1 z).val i i) = _
    rw [h2, map_pow]
  intro a b hab
  simp only [hent] at hab
  have h3 := hr.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hab
  have h4 : (u : ZMod N) ^ a.val = (u : ZMod N) ^ b.val := he.mul_left_cancel (ZMod.val_injective N h3)
  rcases lt_trichotomy a.val b.val with h | h | h
  · exact absurd h4 (zmod_pow_ne_pow_of_lt P h b.2)
  · exact Fin.ext h
  · exact absurd h4.symm (zmod_pow_ne_pow_of_lt P h a.2)

lemma v0_comm {σ : G} (hσ : ∀ z : Qb, z ^ N = 1 → σ z = z) {z : Qb} (hz : z ^ N = 1) :
    rd (F.V0 σ 1) * rd (F.V0 1 z) = rd (F.V0 1 z) * rd (F.V0 σ 1) := by
  have hK : σ ∈ CharactersWithLocalConditions.Gal (K0 N n u) := by
    show σ ∈ (K0 N n u).fixingSubgroup
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    refine IntermediateField.adjoin_induction ℚ (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨z, hz, rfl⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, hσ z hz]
    · intro c; exact σ.commutes c
    · intro a b _ _ ha hb; rw [map_add, ha, hb]
    · intro a _ ha; rw [map_inv₀, ha]
    · intro a b _ _ ha hb; rw [map_mul, ha, hb]
  have h1 : (1 : G) ∈ CharactersWithLocalConditions.Gal (K0 N n u) := (CharactersWithLocalConditions.Gal _).one_mem
  have e1 := F.v0mul σ 1 1 z hK h1 (one_pow _) hz
  have e2 := F.v0mul 1 σ z 1 h1 hK hz (one_pow _)
  rw [mul_one, one_mul, hσ z hz] at e1
  rw [one_mul, map_one, mul_one] at e2
  rw [← map_mul, ← map_mul, ← e1, ← e2]
end v0

lemma exists_sigma {N n : ℕ} (hN : 0 < N) (hn : n.Prime) (h2 : n ≠ 2) (hd : ¬ n ∣ N) :
    ∃ σ : G, (∀ z : Qb, z ^ N = 1 → σ z = z) ∧ ∀ ζ : Qb, ζ ^ n = 1 → ζ ≠ 1 → σ ζ ≠ ζ := by
  have co : n.Coprime N := (Nat.Prime.coprime_iff_not_dvd hn).2 hd
  have hnN : 0 < n * N := Nat.mul_pos hn.pos hN
  have : NeZero (n * N) := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (n * N)
  obtain ⟨b, hb2, hb1⟩ := Nat.chineseRemainder co 2 1
  have hbn : Nat.Coprime b n := by
    have := hb2.gcd_eq
    rw [Nat.Coprime, this]
    exact (Nat.coprime_primes Nat.prime_two hn).2 (Ne.symm h2)
  have hbN : Nat.Coprime b N := by
    have := hb1.gcd_eq
    rw [Nat.Coprime, this]; simp
  have hb : Nat.Coprime b (n * N) := Nat.Coprime.mul_right hbn hbN
  have hζb := hζ.pow_of_coprime b hb
  have hconj : IsConjRoot ℚ (ζ ^ b) ζ := by
    unfold IsConjRoot
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hnN, ← Polynomial.cyclotomic_eq_minpoly_rat hζb hnN]
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.1 hconj
  have r1 : IsPrimitiveRoot (ζ ^ n) N := hζ.pow hnN rfl
  have r2 : IsPrimitiveRoot (ζ ^ N) n := hζ.pow hnN (mul_comm _ _)
  have hs : ∀ m, σ (ζ ^ m) = (ζ ^ m) ^ b := fun m => by
    rw [map_pow, hσ, ← pow_mul, ← pow_mul, mul_comm]
  refine ⟨σ, fun z hz => ?_, fun ζ' h1 hne h => ?_⟩
  · obtain ⟨i, -, rfl⟩ := r1.eq_pow_of_pow_eq_one hz
    rw [map_pow, hs n]
    congr 1
    rw [pow_eq_pow_mod b r1.pow_eq_one, hb1, ← pow_eq_pow_mod 1 r1.pow_eq_one, pow_one]
  · obtain ⟨i, -, rfl⟩ := r2.eq_pow_of_pow_eq_one h1
    have e : (ζ ^ N) ^ b = (ζ ^ N) ^ 2 := by
      rw [pow_eq_pow_mod b r2.pow_eq_one, hb2, ← pow_eq_pow_mod 2 r2.pow_eq_one]
    have h3 : σ ((ζ ^ N) ^ i) = ((ζ ^ N) ^ i) ^ 2 := by
      rw [map_pow, hs N, e]; ring
    rw [h3] at h
    have h0 : (ζ ^ N) ^ i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (hζ.ne_zero (by omega)))
    apply hne
    have : (ζ ^ N) ^ i * ((ζ ^ N) ^ i - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' h0
    · exact sub_eq_zero.1 h'

end DworkFamily.M.DworkMonodromyPermutation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.DworkMonodromyPermutation

lemma exists_dec {N : ℕ} (hN : 0 < N) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) {z : Qb} (hz : z ^ N = 1) :
    ∃ d : Kb ≃ₐ[Qb] Kb, d ∈ GaloisGroupFixing Qb Kb (ww N) ∧ MoretBaillyTheory.DecOn p0 (tg d) Set.univ ((1 : G) : Qb → Qb) ∧
      d tt = kc z * tt := by
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hz; exact zero_ne_one hz
  let := invertibleOfNonzero hz0
  let θ : Qb[X] ≃+* Qb[X] := (Polynomial.algEquivCMulXAddC z 0).toRingEquiv
  have hθ : ∀ q : Qb[X], (θ q).eval 0 = (RingEquiv.refl Qb) (q.eval 0) := fun q => by
    show ((Polynomial.algEquivCMulXAddC z 0) q).eval 0 = q.eval 0
    simp only [Polynomial.algEquivCMulXAddC, Polynomial.algEquivOfCompEqX]
    simp [← Polynomial.comp_eq_aeval, eval_comp]
  obtain ⟨g, h1, h2, -⟩ := MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds Qb 0 p0 (RingEquiv.refl Qb) θ hθ
  have hC : ∀ x : Qb, g (kc x) = kc x := fun x => by
    have := h1 (C x)
    rw [show θ (C x) = C x from (Polynomial.algEquivCMulXAddC z 0).commutes x] at this
    exact this
  have hc : ∀ x : Qb, g (algebraMap Qb Kb x) = algebraMap Qb Kb x := fun x => by
    rw [← constEmbed_eq_algebraMap, hC]
  have ht : g tt = kc z * tt := by
    have := h1 X
    have e : θ X = C z * X := by
      show (Polynomial.algEquivCMulXAddC z 0) X = _
      simp [Polynomial.algEquivCMulXAddC, Polynomial.algEquivOfCompEqX]
    rw [e, map_mul] at this
    exact this
  refine ⟨AlgEquiv.ofRingEquiv (f := g) hc, ?_, ⟨fun y => h2 y, fun c _ => hC c⟩, ht⟩
  show g (ww N) = ww N
  unfold ww
  rw [map_sub, map_one, map_pow, ht, mul_pow, ← constEmbed_pow, hz, constEmbed_one, one_mul]

lemma exists_s (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (σ : G) :
    ∃ s : GK, MoretBaillyTheory.DecOn p0 s Set.univ σ ∧ Over s σ ∧ s tt = tt := by
  let θ : Qb[X] ≃+* Qb[X] := Polynomial.mapEquiv σ.toRingEquiv
  have hθ : ∀ q : Qb[X], (θ q).eval 0 = σ.toRingEquiv (q.eval 0) := fun q => by
    show (q.map (σ.toRingEquiv : Qb →+* Qb)).eval 0 = _
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map]
    rfl
  obtain ⟨g, h1, h2, -⟩ := MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds Qb 0 p0 σ.toRingEquiv θ hθ
  have hC : ∀ x : Qb, g (kc x) = kc (σ x) := fun x => by
    have := h1 (C x)
    rw [show θ (C x) = C (σ x) from Polynomial.map_C _] at this
    exact this
  refine ⟨g, ⟨fun y => h2 y, fun c _ => hC c⟩, hC, ?_⟩
  have := h1 X
  rw [show θ X = X from Polynomial.map_X _] at this
  exact this

section
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)
  (X0 : GL (Fin n) (kl p))

def mm (g : GK) : GL (Fin n) (kl p) := X0⁻¹ * F.rhob g * X0

lemma monodromyMatrix_mul {g h : GK} (hg : ScalesParameterByRootOfUnity N n u g) (hh : ScalesParameterByRootOfUnity N n u h) :
    mm F X0 (g * h) = mm F X0 g * mm F X0 h := by
  unfold mm
  rw [F.mul g h hg hh]
  group

variable {F X0}
lemma mm_eq_rd_V0_at_zero {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} (hA : IsAdaptedBasisAtZero F p0 X0) {g : GK} {σ : G} {z : Qb} (hg : ScalesParameterByRootOfUnity N n u g)
    (hd : MoretBaillyTheory.DecOn p0 g Set.univ σ) (ht : g tt = kc z * tt) : mm F X0 g = rd (F.V0 σ z) := by
  unfold mm
  rw [hA g σ z hg hd ht]
  group

lemma mono_pi (P : Par N n u) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} (hA : IsAdaptedBasisAtZero F p0 X0)
    (hG : ∀ g, Geo g → ∃ τ, LarsenPink.Mono (mm F X0 g) τ) {a : Kb ≃ₐ[Qb] Kb} (ha : a ∈ GaloisGroupFixing Qb Kb (ww N)) :
    ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ := by
  have hN : 0 < N := by have := P.three; omega
  obtain ⟨z, hz, ht⟩ := fix_t hN ha
  obtain ⟨d, hd, hdd, hdt⟩ := exists_dec hN p0 hz
  have hb : d⁻¹ * a ∈ GaloisGroupFixing Qb Kb (ww N) := (GaloisGroupFixing Qb Kb (ww N)).mul_mem ((GaloisGroupFixing Qb Kb (ww N)).inv_mem hd) ha
  have hgeo : Geo (tg (d⁻¹ * a)) := by
    refine ⟨toClosureAut_over_one _, ?_⟩
    show d.symm (a tt) = tt
    rw [ht, ← hdt]
    exact d.symm_apply_apply tt
  obtain ⟨τ, hτ⟩ := hG _ hgeo
  have e : tg a = tg d * tg (d⁻¹ * a) := by
    rw [← tg_map_mul, mul_inv_cancel_left]
  refine ⟨1 * τ, ?_⟩
  rw [e, monodromyMatrix_mul F X0 (scalesParameterByRootOfUnity_of_mem_fixing P hd) (scalesParameterByRootOfUnity_of_mem_fixing P hb), mm_eq_rd_V0_at_zero hA (scalesParameterByRootOfUnity_of_mem_fixing P hd) hdd hdt]
  exact mono_mul (mono_v0 F hz) hτ

variable (F X0)
def monodromyPermHom (P : Par N n u) (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ) :
    GaloisGroupFixing Qb Kb (ww N) →* Equiv.Perm (Fin n) :=
  MonoidHom.mk' (fun a => (hM a).choose) fun a b => mono_unique (hM (a * b)).choose_spec (by
    have e : tg ((a * b : GaloisGroupFixing Qb Kb (ww N)) : Kb ≃ₐ[Qb] Kb) = tg a * tg b := rfl
    rw [e, monodromyMatrix_mul F X0 (scalesParameterByRootOfUnity_of_mem_fixing P a.2) (scalesParameterByRootOfUnity_of_mem_fixing P b.2)]
    exact mono_mul (hM a).choose_spec (hM b).choose_spec)

variable {F X0}
lemma monodromyPermHom_spec (P : Par N n u) (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ)
    (a : GaloisGroupFixing Qb Kb (ww N)) : LarsenPink.Mono (mm F X0 (tg a)) (monodromyPermHom F X0 P hM a) := (hM a).choose_spec

lemma monodromyPermHom_eq_of_monomial (P : Par N n u) (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ)
    (a : GaloisGroupFixing Qb Kb (ww N)) {τ : Equiv.Perm (Fin n)} (h : LarsenPink.Mono (mm F X0 (tg a)) τ) :
    monodromyPermHom F X0 P hM a = τ := mono_unique (monodromyPermHom_spec P hM a) h

lemma monodromyPermHom_inertia_eq_one (P : Par N n u) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} (hA : IsAdaptedBasisAtZero F p0 X0)
    (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ) {a : Qb} (ha : a ≠ 0)
    {O : ValuationSubring Kb} (hO : IsPlaceOver Qb Kb (ww N) a O) {g : Kb ≃ₐ[Qb] Kb}
    (hg : g ∈ Ine Qb Kb (ww N) O) : monodromyPermHom F X0 P hM ⟨g, hg.1⟩ = 1 := by
  have hN : 0 < N := by have := P.three; omega
  obtain ⟨t0, q, ht, hq⟩ := exists_place hN hO
  have hd := decOn_tg_one_of_mem_inertia hg q hq
  by_cases h0 : t0 = 0
  · subst h0
    obtain ⟨-, hI, -, -⟩ := MoretBaillyTheory.placeExtension_holds Qb
    obtain ⟨h, hh, hm, -⟩ := MoretBaillyTheory.ValuationIntegrality.conj hI p0 q
    obtain ⟨b, hb, rfl⟩ := geo_pi N (lineGeometric_geo hh)
    let b' : GaloisGroupFixing Qb Kb (ww N) := ⟨b, hb⟩
    let g' : GaloisGroupFixing Qb Kb (ww N) := b'⁻¹ * ⟨g, hg.1⟩ * b'
    have hg' : MoretBaillyTheory.DecOn p0 (tg g'.1) Set.univ ((1 : G) : Qb → Qb) := by
      refine ⟨fun z => ?_, fun c _ => algEquiv_constEmbed g'.1 c⟩
      have e : tg b (tg g'.1 z) = tg g (tg b z) := by
        show b (b.symm (g (b z))) = _
        exact b.apply_symm_apply _
      rw [← hm (tg g'.1 z), e, hd.1, hm]
    obtain ⟨z, hz, hzt⟩ := fix_t hN g'.2
    have h1 : monodromyPermHom F X0 P hM g' = 1 := by
      apply monodromyPermHom_eq_of_monomial
      rw [mm_eq_rd_V0_at_zero hA (scalesParameterByRootOfUnity_of_mem_fixing P g'.2) hg' hzt]
      exact mono_v0 F hz
    have e : (⟨g, hg.1⟩ : GaloisGroupFixing Qb Kb (ww N)) = b' * g' * b'⁻¹ := by
      simp only [g']; group
    rw [e, map_mul, map_mul, h1, mul_one, map_inv, mul_inv_cancel]
  · apply monodromyPermHom_eq_of_monomial
    have h1 := residualRep_inertia_eq_one₂ F P ha q h0 ht hg.1 hd
    have e : mm F X0 (tg g) = 1 := by
      unfold mm
      rw [h1]; group
    show LarsenPink.Mono (mm F X0 (tg g)) 1
    rw [e]
    intro i c hic
    exact Matrix.one_apply_ne hic
end

lemma exists_order {n : ℕ} [Fact n.Prime] (R : Subgroup (Equiv.Perm (Fin n)))
    (hT : ∀ i k : Fin n, ∃ τ ∈ R, τ i = k) : ∃ τ ∈ R, τ ≠ 1 ∧ τ ^ n = 1 := by
  have hn : n.Prime := Fact.out
  let i0 : Fin n := ⟨0, hn.pos⟩
  have horb : MulAction.orbit R i0 = Set.univ := by
    ext k
    simp only [Set.mem_univ, iff_true]
    obtain ⟨τ, hτ, h⟩ := hT i0 k
    exact ⟨⟨τ, hτ⟩, h⟩
  have hi : (MulAction.stabilizer R i0).index = n := by
    rw [MulAction.index_stabilizer, horb, Set.ncard_univ]; simp
  have hd : n ∣ Nat.card R := by
    have := Subgroup.index_dvd_card (MulAction.stabilizer R i0)
    rwa [hi] at this
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' n hd
  refine ⟨x.1, x.2, fun h => ?_, ?_⟩
  · have : x = 1 := Subtype.ext h
    rw [this, orderOf_one] at hx
    exact hn.one_lt.ne hx
  · have := pow_orderOf_eq_one x
    rw [hx] at this
    exact congrArg Subtype.val this

end DworkFamily.M.DworkMonodromyPermutation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.DworkMonodromyPermutation

lemma auxConstant_ne_zero {N : ℕ} (hN : 0 < N) : ww N ≠ 0 := fun h => transc hN (by rw [h]; exact isAlgebraic_zero)

lemma kummer {M N : ℕ} (hM : 0 < M) {y : Kb} (hy : y ^ M = ww N) (h0 : y ≠ 0) {c : Kb}
    (hc : c ^ M = ww N) : ∃ ξ : Qb, ξ ^ M = 1 ∧ c = kc ξ * y := by
  have h3 : (c / y) ^ M = 1 := by
    rw [div_pow, hc, ← hy, div_self (pow_ne_zero _ h0)]
  obtain ⟨z, hz, e⟩ := root_const hM h3
  exact ⟨z, hz, by rw [← e, div_mul_cancel₀ _ h0]⟩

lemma pow_act (h : Kb ≃ₐ[Qb] Kb) {y : Kb} {ξ : Qb} (hy : h y = kc ξ * y) (m : ℕ) :
    (h ^ m) y = kc (ξ ^ m) * y := by
  induction m with
  | zero => simp [constEmbed_one]
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, algEquiv_constEmbed, hy, pow_succ, constEmbed_mul]
    ring

lemma conj_act {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {y : Kb} (hy : y ^ M = ww N) (h0 : y ≠ 0)
    {σ : G} {s : GK} (ho : Over s σ) (hs : s tt = tt) {h : Kb ≃ₐ[Qb] Kb} (hPi : h ∈ GaloisGroupFixing Qb Kb (ww N)) {ξ : Qb}
    (hh : h y = kc ξ * y) :
    ∃ h' : Kb ≃ₐ[Qb] Kb, h' ∈ GaloisGroupFixing Qb Kb (ww N) ∧ tg h' * s = s * tg h ∧ h' y = kc (σ ξ) * y := by
  have hsw : s (ww N) = ww N := by
    unfold ww
    rw [map_sub, map_one, map_pow, hs]
  have hsw' : s.symm (ww N) = ww N := by
    rw [RingEquiv.symm_apply_eq, hsw]
  have hc : ∀ x : Qb, s (h (s.symm (algebraMap Qb Kb x))) = algebraMap Qb Kb x := fun x => by
    have e : s.symm (kc x) = kc (σ.symm x) := by
      rw [RingEquiv.symm_apply_eq, ho]
      simp
    rw [← constEmbed_eq_algebraMap, e, algEquiv_constEmbed, ho]
    simp
  let h' : Kb ≃ₐ[Qb] Kb := AlgEquiv.ofRingEquiv (f := (s.symm.trans (tg h)).trans s) hc
  have hap : ∀ z, h' z = s (h (s.symm z)) := fun _ => rfl
  refine ⟨h', ?_, ?_, ?_⟩
  · show h' (ww N) = ww N
    rw [hap, hsw', show h (ww N) = ww N from hPi, hsw]
  · ext z
    show h' (s z) = s (h z)
    rw [hap, s.symm_apply_apply]
  · obtain ⟨η, -, e⟩ := kummer hM hy h0 (c := s.symm y) (by
      rw [← map_pow, hy, hsw'])
    have e2 : y = kc (σ η) * s y := by
      have := congrArg s e
      rwa [s.apply_symm_apply, map_mul, ho] at this
    rw [hap, e, map_mul, algEquiv_constEmbed, hh, map_mul, map_mul, ho, ho]
    calc kc (σ η) * (kc (σ ξ) * s y) = kc (σ ξ) * (kc (σ η) * s y) := by ring
      _ = kc (σ ξ) * y := by rw [← e2]

section
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} {F : Fam N n u p j J}
  {X0 : GL (Fin n) (kl p)}

lemma monodromyPermHom_eq_one_of_rhob (P : Par N n u) (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ)
    (g : GaloisGroupFixing Qb Kb (ww N)) (h1 : F.rhob (tg g) = 1) : monodromyPermHom F X0 P hM g = 1 := by
  apply monodromyPermHom_eq_of_monomial
  have e : mm F X0 (tg g) = 1 := by
    unfold mm
    rw [h1]; group
  rw [e]
  intro i c hic
  exact Matrix.one_apply_ne hic

def PermutationCharKernel (P : Par N n u) (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ) :
    Subgroup (Kb ≃ₐ[Qb] Kb) := (monodromyPermHom F X0 P hM).ker.map (GaloisGroupFixing Qb Kb (ww N)).subtype

lemma mem_permutationCharKernel_iff (P : Par N n u) (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ)
    (a : Kb ≃ₐ[Qb] Kb) (ha : a ∈ GaloisGroupFixing Qb Kb (ww N)) : a ∈ PermutationCharKernel P hM ↔ monodromyPermHom F X0 P hM ⟨a, ha⟩ = 1 := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro h
    exact ⟨⟨a, ha⟩, h, rfl⟩

lemma sc_apply (sc : DworkFamily.M.CoversOfMultiplicativeGroup) (P : Par N n u) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} (hA : IsAdaptedBasisAtZero F p0 X0)
    (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ) :
    ∃ (M : ℕ) (y : Kb), 0 < M ∧ y ^ M = ww N ∧
      ∀ (g : Kb ≃ₐ[Qb] Kb) (hg : g ∈ GaloisGroupFixing Qb Kb (ww N)), monodromyPermHom F X0 P hM ⟨g, hg⟩ = 1 ↔ g y = y := by
  have hN : 0 < N := by have := P.three; omega
  obtain ⟨S, hS⟩ := F.cont
  have h1 : PermutationCharKernel P hM ≤ GaloisGroupFixing Qb Kb (ww N) := Subgroup.map_subtype_le _
  have h2 : ∀ g ∈ GaloisGroupFixing Qb Kb (ww N), ∀ h ∈ PermutationCharKernel P hM, g * h * g⁻¹ ∈ PermutationCharKernel P hM := fun g hg h hh => by
    have hh' := h1 hh
    have hm := (GaloisGroupFixing Qb Kb (ww N)).mul_mem ((GaloisGroupFixing Qb Kb (ww N)).mul_mem hg hh') ((GaloisGroupFixing Qb Kb (ww N)).inv_mem hg)
    refine (mem_permutationCharKernel_iff P hM _ hm).2 ?_
    have e : (⟨g * h * g⁻¹, hm⟩ : GaloisGroupFixing Qb Kb (ww N)) = ⟨g, hg⟩ * ⟨h, hh'⟩ * (⟨g, hg⟩ : GaloisGroupFixing Qb Kb (ww N))⁻¹ := rfl
    rw [e, map_mul, map_mul, (mem_permutationCharKernel_iff P hM h hh').1 hh, mul_one, map_inv, mul_inv_cancel]
  have h3 : ∀ g ∈ GaloisGroupFixing Qb Kb (ww N), (∀ y ∈ S, g y = y) → g ∈ PermutationCharKernel P hM := fun g hg hf => by
    refine (mem_permutationCharKernel_iff P hM g hg).2 (monodromyPermHom_eq_one_of_rhob P hM ⟨g, hg⟩ ?_)
    have h0 : ScalesParameterByRootOfUnity N n u (1 : GK) := by
      have := scalesParameterByRootOfUnity_of_mem_fixing P (one_pi N)
      rwa [toClosureAut_one] at this
    rw [hS (tg g) 1 (scalesParameterByRootOfUnity_of_mem_fixing P hg) h0 hf]
    exact residualRep_one₂ F P
  have h4 : ∀ (a : Qb) (O : ValuationSubring Kb), a ≠ 0 → IsPlaceOver Qb Kb (ww N) a O →
      Ine Qb Kb (ww N) O ⊆ PermutationCharKernel P hM := fun a O ha hO g hg =>
    (mem_permutationCharKernel_iff P hM g hg.1).2 (monodromyPermHom_inertia_eq_one P hA hM ha hO hg)
  obtain ⟨M, y, hM0, hy, hH⟩ := sc Qb Kb (ww N) (PermutationCharKernel P hM) S (transc hN) (alg hN) h1 h2 h3 h4
  exact ⟨M, y, hM0, hy, fun g hg => (mem_permutationCharKernel_iff P hM g hg).symm.trans (hH g hg)⟩

lemma core (P : Par N n u) (hpN : ¬ p ∣ N) (hnN : ¬ n ∣ N) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} (hA : IsAdaptedBasisAtZero F p0 X0)
    (hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ) {M : ℕ} {y : Kb} (hM0 : 0 < M)
    (hy : y ^ M = ww N)
    (hH : ∀ (g : Kb ≃ₐ[Qb] Kb) (hg : g ∈ GaloisGroupFixing Qb Kb (ww N)), monodromyPermHom F X0 P hM ⟨g, hg⟩ = 1 ↔ g y = y)
    (hv : GaloisGroupFixing Qb Kb (ww N)) (hne : monodromyPermHom F X0 P hM hv ≠ 1) (hpow : monodromyPermHom F X0 P hM hv ^ n = 1) : False := by
  have hN : 0 < N := by have := P.three; omega
  have hy0 : y ≠ 0 := fun e => auxConstant_ne_zero hN (by rw [← hy, e, zero_pow hM0.ne'])
  have hyy : (hv.1 y) ^ M = ww N := by
    rw [← map_pow, hy]; exact hv.2
  obtain ⟨ξ, -, hξ⟩ := kummer hM0 hy hy0 hyy
  have hξ1 : ξ ≠ 1 := fun e =>
    hne ((hH hv.1 hv.2).2 (by rw [hξ, e, constEmbed_one, one_mul]))
  have hξn : ξ ^ n = 1 := by
    have hm : hv.1 ^ n ∈ GaloisGroupFixing Qb Kb (ww N) := (GaloisGroupFixing Qb Kb (ww N)).pow_mem hv.2 n
    have h2 := (hH _ hm).1 (by
      have e : (⟨hv.1 ^ n, hm⟩ : GaloisGroupFixing Qb Kb (ww N)) = hv ^ n := rfl
      rw [e, map_pow, hpow])
    rw [pow_act hv.1 hξ n] at h2
    exact constEmbed_inj (by rw [constEmbed_one]; exact mul_right_cancel₀ hy0 (by rw [h2, one_mul]))
  obtain ⟨σ, hσ1, hσ2⟩ := exists_sigma hN P.np P.n2 hnN
  obtain ⟨s, hsd, hso, hst⟩ := exists_s p0 σ
  have hs0 : ScalesParameterByRootOfUnity N n u s := ⟨σ, 1, 1, hso, memPowersMod_one₅ N n u P.np.pos, actsOnRootsOfUnityByPow_one_of_fixed P.three hσ1, one_pow _, by
    rw [constEmbed_one, one_mul, hst]⟩
  have hms : mm F X0 s = rd (F.V0 σ 1) := mm_eq_rd_V0_at_zero hA hs0 hsd (by rw [constEmbed_one, one_mul, hst])
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨z0, hz0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have hd : LarsenPink.Mono (mm F X0 s) 1 := by
    rw [hms]
    exact comm_diag (mono_v0 F hz0.pow_eq_one) (v0_inj F P hpN hz0) (v0_comm F hσ1 hz0.pow_eq_one)
  obtain ⟨h', hp', hc, hact⟩ := conj_act hN hM0 hy hy0 hso hst hv.2 hξ
  have he : mm F X0 (tg h') * mm F X0 s = mm F X0 s * mm F X0 (tg hv.1) := by
    rw [← monodromyMatrix_mul F X0 (scalesParameterByRootOfUnity_of_mem_fixing P hp') hs0, ← monodromyMatrix_mul F X0 hs0 (scalesParameterByRootOfUnity_of_mem_fixing P hv.2), hc]
  have h3 : monodromyPermHom F X0 P hM ⟨h', hp'⟩ = monodromyPermHom F X0 P hM hv := by
    have a := mono_mul (monodromyPermHom_spec P hM ⟨h', hp'⟩) hd
    have b := mono_mul hd (monodromyPermHom_spec P hM hv)
    rw [he] at a
    simpa using mono_unique a b
  have hm4 : hv.1⁻¹ * h' ∈ GaloisGroupFixing Qb Kb (ww N) :=
    (GaloisGroupFixing Qb Kb (ww N)).mul_mem ((GaloisGroupFixing Qb Kb (ww N)).inv_mem hv.2) hp'
  have h5 : hv.1.symm (h' y) = y := (hH _ hm4).1 (by
    have e : (⟨hv.1⁻¹ * h', hm4⟩ : GaloisGroupFixing Qb Kb (ww N)) = hv⁻¹ * ⟨h', hp'⟩ := rfl
    rw [e, map_mul, map_inv, h3, inv_mul_cancel])
  have h6 : h' y = hv.1 y := (AlgEquiv.symm_apply_eq _).1 h5
  rw [hact, hξ] at h6
  exact hσ2 ξ hξn hξ1 (constEmbed_inj (mul_right_cancel₀ hy0 h6))
end
end DworkFamily.M.DworkMonodromyPermutation

namespace DworkFamily.M
open DworkMonodromyPermutation

theorem case2 (sc : DworkFamily.M.CoversOfMultiplicativeGroup) : DworkFamily.M.CaseII := by
  intro N n u p _ j J F p0 X0 P hpN hnN hA hG hT
  have : Fact n.Prime := ⟨P.np⟩
  have hG' : ∀ g, Geo g → ∃ τ, LarsenPink.Mono (mm F X0 g) τ := hG
  have hM : ∀ a : GaloisGroupFixing Qb Kb (ww N), ∃ τ, LarsenPink.Mono (mm F X0 (tg a)) τ := fun a => mono_pi P hA hG' a.2
  obtain ⟨M, y, hM0, hy, hH⟩ := sc_apply sc P hA hM
  have hT' : ∀ i k : Fin n, ∃ τ ∈ (monodromyPermHom F X0 P hM).range, τ i = k := fun i k => by
    obtain ⟨g, hg, τ, hτ, h⟩ := hT i k
    obtain ⟨a, ha, rfl⟩ := geo_pi N hg
    exact ⟨τ, ⟨⟨a, ha⟩, monodromyPermHom_eq_of_monomial P hM _ hτ⟩, h⟩
  obtain ⟨τ, ⟨hv, rfl⟩, hne, hpow⟩ := exists_order _ hT'
  exact core P hpN hnN hA hM hM0 hy hH hv hne hpow
end DworkFamily.M
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity

theorem constant_eq_algebraMap₂ (x : Qb) : kc x = algebraMap Qb Kb x := rfl

theorem constant_mul₃ (x y : Qb) : kc (x * y) = kc x * kc y := by simp [constant_eq_algebraMap₂]
theorem constant_one₃ : kc 1 = 1 := by simp [constant_eq_algebraMap₂]
theorem constant_inj₂ {x y : Qb} (h : kc x = kc y) : x = y := (algebraMap Qb Kb).injective h
theorem constant_pow₂ (x : Qb) (m : ℕ) : kc (x ^ m) = kc x ^ m := by simp [constant_eq_algebraMap₂]

theorem polynomial_algebraMap_closure_injective : Function.Injective (algebraMap Qb[X] Kb) := MoretBaillyTheory.ValuationIntegrality.inj

theorem aeval_tt (q : Qb[X]) : aeval tt q = algebraMap Qb[X] Kb q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rfl

theorem transc : Transcendental Qb tt := by
  rw [transcendental_iff]
  intro q hq
  rw [aeval_tt] at hq
  exact polynomial_algebraMap_closure_injective (hq.trans (map_zero _).symm)

theorem alg_tt : Algebra.IsAlgebraic Qb⟮tt⟯ Kb := by
  constructor
  intro z
  have h1 : IsAlgebraic (FractionRing Qb[X]) z := Algebra.IsAlgebraic.isAlgebraic z
  have h2 : IsAlgebraic Qb[X] z := (IsFractionRing.isAlgebraic_iff Qb[X] (FractionRing Qb[X]) Kb).2 h1
  obtain ⟨p, hp0, hp⟩ := h2
  let f : Qb[X] →+* Qb⟮tt⟯ := (aeval (AdjoinSimple.gen Qb tt)).toRingHom
  have hf : ∀ q, ((f q : Qb⟮tt⟯) : Kb) = algebraMap Qb[X] Kb q := fun q => by
    rw [← aeval_tt]
    exact (Polynomial.aeval_algHom_apply (Qb⟮tt⟯).val (AdjoinSimple.gen Qb tt) q).symm
  have hinj : Function.Injective f := fun a b hab => polynomial_algebraMap_closure_injective (by rw [← hf, ← hf, hab])
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hinj).2 hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  have : (algebraMap (Qb⟮tt⟯) Kb).comp f = algebraMap Qb[X] Kb := RingHom.ext hf
  rw [this]
  exact hp

theorem root_facts {a : Qb} {y : Kb} {M : ℕ} (hM : 0 < M) (hy : y ^ M = tt - algebraMap Qb Kb a) :
    Transcendental Qb y ∧ Algebra.IsAlgebraic Qb⟮y⟯ Kb := by
  have ht : tt = y ^ M + algebraMap Qb Kb a := by rw [hy]; ring
  refine ⟨fun hal => transc ?_, ?_⟩
  · rw [ht]
    exact (hal.pow M).add (isAlgebraic_algebraMap a)
  · have : tt ∈ Qb⟮y⟯ := by
      rw [ht]
      exact add_mem (pow_mem (mem_adjoin_simple_self Qb y) M) (_root_.algebraMap_mem _ _)
    have := alg_tt
    exact KummerLagrangeResolvent.alg_up ‹_›

section val
variable {Ω : Type*} [Field Ω] (O : ValuationSubring Ω)
theorem val_root {y f : Ω} {m : ℕ} (hm : 0 < m) (h : y ^ m = f) (hf : O.valuation f = 1) :
    O.valuation y = 1 := by
  have h1 : O.valuation y ^ m = 1 := by rw [← map_pow, h, hf]
  rcases lt_trichotomy (O.valuation y) 1 with h2 | h2 | h2
  · exact absurd h1 (pow_lt_one₀ zero_le' h2 hm.ne').ne
  · exact h2
  · exact absurd h1 (one_lt_pow₀ h2 hm.ne').ne'
theorem root_nonunit {y f : Ω} {m : ℕ} (hm : 0 < m) (h : y ^ m = f) (hf : f ∈ O.nonunits) :
    y ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hf ⊢
  by_contra h2
  have h3 := one_le_pow₀ (n := m) (not_lt.1 h2)
  rw [← map_pow, h] at h3
  exact absurd hf (not_lt.2 h3)
end val

section plc
variable {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a)
theorem constEmbed_mem_valuationRing (x : Qb) : kc x ∈ p.O := (p.pol (C x)).1
theorem alg_mem (x : Qb) : algebraMap Qb Kb x ∈ p.O := (p.pol (C x)).1
theorem residue_constEmbed (x : Qb) : p.π (kc x) = x := (p.pol (C x)).2.trans (eval_C)
theorem tt_mem : tt ∈ p.O := (p.pol X).1
theorem pi_tt : p.π tt = a := (p.pol X).2.trans (eval_X)
theorem le_one {z : Kb} (hz : z ∈ p.O) : p.O.valuation z ≤ 1 := (p.O.valuation_le_one_iff _).2 hz
theorem pi_mul {x y : Kb} (hx : x ∈ p.O) (hy : y ∈ p.O) : p.π (x * y) = p.π x * p.π y :=
  p.rd.mul _ _ (le_one p hx) (le_one p hy)
theorem pi_pow {x : Kb} (hx : x ∈ p.O) (m : ℕ) : p.π (x ^ m) = p.π x ^ m := by
  induction m with
  | zero => simpa using p.rd.one
  | succ m ih => rw [pow_succ, pow_succ, pi_mul p (pow_mem hx m) hx, ih]
theorem val_pol (q : Qb[X]) (h : q.eval a ≠ 0) : p.O.valuation (algebraMap Qb[X] Kb q) = 1 := by
  have h1 := le_one p (p.pol q).1
  refine le_antisymm h1 (not_lt.1 fun h2 => h ?_)
  rw [← (p.pol q).2]
  exact (p.rd.ker _ h1).2 h2
theorem sub_nonunit : tt - algebraMap Qb Kb a ∈ p.O.nonunits := by
  have h0 := (p.pol (X - C a))
  rw [ValuationSubring.mem_nonunits_iff]
  have h1 : algebraMap Qb[X] Kb (X - C a) = tt - algebraMap Qb Kb a := by
    rw [map_sub]; rfl
  rw [← h1]
  refine (p.rd.ker _ (le_one p h0.1)).1 ?_
  rw [h0.2]; simp
end plc

theorem exists_place_of_isPlaceOver₃ {a : Qb} {O : ValuationSubring Kb} (h : IsPlaceOver Qb Kb tt a O) : ∃ p : MoretBaillyTheory.PlaceOverPoint₂ a, p.O = O := by
  refine MoretBaillyTheory.FunctionFieldPlaceExtension.exists_place_of_valuationSubring a O (fun q => ?_) ?_
  · show algebraMap Qb[X] Kb q ∈ O
    rw [← aeval_tt]
    exact KummerLagrangeResolvent.aeval_mem O h.1 h.2.1 q
  · rw [ValuationSubring.mem_nonunits_iff]
    have : MoretBaillyTheory.FunctionFieldPlaceExtension.ph Qb (X - C a) = tt - algebraMap Qb Kb a := by
      show algebraMap Qb[X] Kb _ = _
      rw [map_sub]; rfl
    rw [this]
    exact h.2.2

def toAlg (g : GK) (h : Over g 1) : Kb ≃ₐ[Qb] Kb :=
  AlgEquiv.ofRingEquiv (f := g) (fun x => h x)
@[simp] theorem toAlg_apply (g : GK) (h : Over g 1) (z : Kb) : toAlg g h z = g z := rfl
theorem over_alg (A : Kb ≃ₐ[Qb] Kb) : Over (A.toRingEquiv : GK) 1 := fun x => A.commutes x

theorem exists_decomposition_elt_scaling {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (σ : G) (z : Qb) (hz : z ≠ 0) (h : z * a = σ a) :
    ∃ g : GK, Over g σ ∧ g tt = kc z * tt ∧ MoretBaillyTheory.DecOn p g Set.univ σ ∧ ∀ x ∈ p.O, p.π (g x) = σ (p.π x) := by
  haveI := invertibleOfNonzero hz
  let σ' : Qb ≃+* Qb := σ.toRingEquiv
  let θ : Qb[X] ≃+* Qb[X] := (mapEquiv σ').trans (algEquivCMulXAddC z 0).toRingEquiv
  have hθ : ∀ q : Qb[X], θ q = (q.map σ'.toRingHom).comp (C z * X + C 0) := fun q => rfl
  have hev : ∀ q : Qb[X], (θ q).eval a = σ' (q.eval a) := fun q => by
    rw [hθ, eval_comp]
    simp only [eval_add, eval_mul, eval_C, eval_X, add_zero, h]
    exact Polynomial.eval_map_apply (σ'.toRingHom) a
  obtain ⟨g, hg, hs, hπ⟩ := MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds Qb a p σ' θ hev
  have hov : Over g σ := fun x => by
    show g (algebraMap Qb[X] Kb (C x)) = algebraMap Qb[X] Kb (C (σ x))
    rw [hg, hθ]
    simp
    rfl
  refine ⟨g, hov, ?_, ⟨hs, fun c _ => hov c⟩, hπ⟩
  show g (algebraMap Qb[X] Kb X) = _
  rw [hg, hθ]
  simp [kc, tt]

end DworkFamily.M.MonodromyTraceIdentity
end
end
