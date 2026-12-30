import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.InertiaValues
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.OneDimensional
import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.RootsAtPlace
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.ArtinSchreierExistence
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RamifiedCharacter
open HE HR CongruenceComparison RootsAtPlace
variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
theorem ram (hF : DifferentInCovers) {p n : ℕ} [Fact p.Prime] [CharP K p] (hl : (l : ka) ≠ 0) (hK : B.IsFunField ka K) {V : P ka K} {t φ : K} (ht : B.IsUnif V t) {s : ClosureValuationSubring K} (hs : below s = V.1)
    {y : Cl K} (hy : y ^ p - y = algebraMap K _ φ) (hn : ¬ p ∣ n) (h : V.1.valuation φ * V.1.valuation t ^ n = 1) : ∃ g, InertAt g s ∧ g y ≠ y := by
  by_contra e
  push Not at e
  have hp : p.Prime := Fact.out
  have q := PurityGeneralLinear.FrobeniusValuationCriterion.eqv s
  rw [hs] at q
  have t1 : s.valuation (algebraMap K _ t) < 1 := q.lt_one_iff_lt_one.1 ht.1
  have h1 : s.valuation (y ^ p - y) * s.valuation (algebraMap K _ t) ^ n = 1 := by
    have := (q.eq_one_iff_eq_one (x := φ * t ^ n)).1 (by rw [map_mul, map_pow, h])
    simpa [hy] using this
  have n0 : n ≠ 0 := fun z => hn (z ▸ dvd_zero _)
  have sy : IsSeparable K y := by
    have h2 : (X ^ p - X - C φ).Separable := by
      rw [Separable]
      simp [derivative_X_pow, isCoprime_one_right.neg_right]
    exact h2.of_dvd (minpoly.dvd _ _ (by simp [hy]))
  generalize hτ : s.valuation (algebraMap K _ t) = τ at t1 h1
  have t0 : 0 < τ := zero_lt_iff.2 fun z => by simp [z, n0] at h1
  have y1 : 1 < s.valuation y := by
    by_contra z
    have z := not_lt.1 z
    have : s.valuation (y ^ p - y) ≤ 1 := s.valuation.map_sub_le (by rw [map_pow]; exact pow_le_one' z _) z
    exact (mul_lt_one_of_nonneg_of_lt_one_right this zero_le (pow_lt_one₀ zero_le t1 n0)).ne h1
  rw [Valuation.map_sub_eq_of_lt_left _ (by rw [map_pow]; exact lt_self_pow₀ y1 hp.one_lt), map_pow] at h1
  have d1 := Nat.div_add_mod n p
  have d2 := Nat.mod_lt n hp.pos
  have d3 : n % p ≠ 0 := fun z => hn (Nat.dvd_of_mod_eq_zero z)
  have u : s.valuation (y * algebraMap K _ (t ^ (n / p + 1))) ^ p = τ ^ (p - n % p) := by
    rw [map_mul, map_pow, map_pow, hτ, mul_pow, ← pow_mul, show (n / p + 1) * p = n + (p - n % p) by rw [add_mul, mul_comm]; omega, pow_add, ← mul_assoc, h1, one_mul]
  have := PurityGeneralLinear.InertiaValues.val hF l hl hK ht hs (Field.isSeparable_mul sy (isSeparable_algebraMap (t ^ (n / p + 1))))
    (fun g hg => by rw [map_mul, e g hg, g.commutes]) (lt_of_pow_lt_pow_left₀ p zero_le (by rw [u, one_pow]; exact pow_lt_one₀ zero_le t1 (by omega)))
  rw [hτ] at this
  have := pow_le_pow_left₀ zero_le this p
  rw [u] at this
  exact this.not_gt (pow_lt_pow_right_of_lt_one₀ t0 t1 (by omega))
theorem chi (hF : DifferentInCovers) (hl : (l : ka) ≠ 0) (hK : B.IsFunField ka K) (V : P ka K) : ∃ p r, IsFunctionFieldCharPrimeToEll l p ka K ∧ Nat.card ka = p ^ r ∧
    ∃ (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) 1) (c : GK K → PadicAlgClosure₃ l), IsEllAdicRepUnramifiedOff ⊤ {V.1} f ∧ (∀ g, f g = c g • 1 ∧ c g ^ p = 1) ∧ ∀ s, below s = V.1 → ∃ g, InertAt g s ∧ c g ≠ 1 := by
  have := Fintype.ofFinite ka
  obtain ⟨p, _, r, hp, hr⟩ := FiniteField.card' ka
  have := Fact.mk hp
  have hB : IsFunctionFieldCharPrimeToEll l p ka K := ⟨hp, fun e => hl (by rw [e]; exact CharP.cast_eq_zero _ _), ‹_›, ‹_›, hK⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective _
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K _).injective _
  obtain ⟨m, -, hm, φ, D, -, h3⟩ := ArtinSchreierExistence₃.fn (S := {V.1}) derivations_oneDimensional_holds hB (Set.finite_singleton _) V rfl ∅ 0 (by simp)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ p - X - Polynomial.C (algebraMap K (Cl K) φ) : (Cl K)[X]) fun h => by
    have h2 := natDegree_eq_of_degree_eq_some h
    rw [natDegree_sub_C, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt] at h2
    exact hp.ne_zero h2
  replace hy : y ^ p - y = algebraMap K _ φ := by simpa [sub_eq_zero] using hy
  have hne : NeZero (p : PadicAlgClosure₃ l) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic p (PadicAlgClosure₃ l)) (degree_cyclotomic_pos _ _ hp.pos).ne.symm
  have hzp : IsPrimitiveRoot z p := isRoot_cyclotomic_iff.1 hz
  obtain ⟨ψ, hψ⟩ := PoleOrderOfDerivation.psi p (Cl K) _ z hzp.pow_eq_one
  obtain ⟨c, c1, c2, c3⟩ := RankOneTwistsMain.c0 (S := {V.1}) hB ψ hy fun s hs => by
    obtain ⟨v, hv⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) hs.1
    obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hK).1 v
    have := ((h3 v t ht).2 (hv ▸ hs.2)).1
    rwa [hv] at this
  let ρ : GK K →* Matrix (Fin 1) (Fin 1) (PadicAlgClosure₃ l) := (algebraMap (PadicAlgClosureIntegers₅ l) (PadicAlgClosure₃ l)).mapMatrix.toMonoidHom.comp
    ⟨⟨fun g => o1 c g, c1.1.1⟩, fun a b => c1.1.2 _ trivial _ trivial⟩
  have h1 : ∀ g i j, ρ g i j = up _ c g := fun g i j => by simp [ρ, o1, up]
  have hk : ∀ g, o1 c g = 1 → ρ g = 1 := fun g h => (congrArg (algebraMap (PadicAlgClosureIntegers₅ l) (PadicAlgClosure₃ l)).mapMatrix h).trans (map_one _)
  have c4 : ∀ g, up (PadicAlgClosure₃ l) c g ^ p = 1 := fun g => by rw [up, ← map_pow, c2, map_one]
  refine ⟨p, r, hB, by rw [Nat.card_eq_fintype_card, hr], ρ, up _ c, ⟨⟨ρ.map_one, fun x _ b _ => ρ.map_mul x b⟩, Continuous.continuousOn ?_,
    ⟨IntermediateField.adjoin _ {z}, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z), fun g _ i j => ?_⟩,
    fun g a b => hk g (c1.2.2 g a b)⟩, fun g => ⟨?_, c4 g⟩, fun s hs => ?_⟩
  · refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g => ⟨_, c1.2.1.preimage (continuous_const_mul g⁻¹), by simpa using c1.1.1, fun h hh => ?_⟩)
    rw [← mul_inv_cancel_left g h, map_mul, hk (g⁻¹ * h) hh.2, mul_one]
  · obtain ⟨n, -, e⟩ := hzp.eq_pow_of_pow_eq_one (c4 g)
    rw [h1, ← e]; exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _
  · ext i j
    obtain rfl := Subsingleton.elim i j
    simp [h1]
  obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hK).1 V
  obtain ⟨g, g1, g2⟩ := ram hF hl hK ht hs hy hm ((h3 V t ht).1 rfl).2
  refine ⟨g, g1, fun e => g2 ?_⟩
  have w := FunctionFieldLFunctionRoots₂.galois_apply_eq_add_artinSchreierShift p φ y hy g
  rw [c3, sub_eq_of_eq_add' w, hψ] at e
  rw [w, (CharP.cast_eq_zero_iff _ p _).2 (hzp.dvd_of_pow_eq_one _ e), add_zero]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RamifiedCharacter
