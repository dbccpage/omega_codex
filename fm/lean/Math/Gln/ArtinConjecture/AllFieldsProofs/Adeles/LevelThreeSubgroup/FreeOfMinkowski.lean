import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.FiniteDomination.Statements

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.FreeActionOfMinkowski

open Matrix NumberField IsDedekindDomain ArtinSoluble.Z.K ArtinSoluble.Z.K.Ad ArtinAllFieldsProofs.Dim

theorem prime_three : Prime (3 : 𝓞 ℚ) := by
  refine (MulEquiv.prime_iff Rat.ringOfIntegersEquiv).1 ?_
  rw [map_ofNat]
  exact Int.prime_three

def w3 : Pl ℚ where
  asIdeal := Ideal.span {(3 : 𝓞 ℚ)}
  isPrime := (Ideal.span_singleton_prime prime_three.ne_zero).2 prime_three
  ne_bot := by simp [prime_three.ne_zero]

abbrev R3 : Type := w3.adicCompletionIntegers ℚ

theorem v_three : Valued.v (3 : w3.adicCompletion ℚ) = WithZero.exp (-1 : ℤ) := by
  have h := v_alg (w := w3) (algebraMap (𝓞 ℚ) ℚ 3)
  rw [w3.valuation_of_algebraMap, w3.intValuation_singleton prime_three.ne_zero rfl] at h
  simpa only [map_ofNat] using h

theorem coe_three : ((3 : R3) : w3.adicCompletion ℚ) = 3 :=
  map_ofNat (w3.adicCompletionIntegers ℚ).subtype 3

theorem dvd_pow_iff (x : R3) (k : ℕ) :
    (3 : R3) ^ k ∣ x ↔ Valued.v (x : w3.adicCompletion ℚ) ≤ WithZero.exp (-1 : ℤ) ^ k := by
  constructor
  · rintro ⟨c, rfl⟩
    push_cast
    rw [coe_three, map_mul, map_pow, v_three]
    exact mul_le_of_le_one_right' c.2
  · intro h
    have h0 : (3 : w3.adicCompletion ℚ) ≠ 0 := by
      intro e
      have := v_three
      simp [e] at this
      exact WithZero.exp_ne_zero this.symm
    refine ⟨⟨(x : w3.adicCompletion ℚ) / 3 ^ k, ?_⟩, ?_⟩
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀, map_pow, v_three]
      exact div_le_one_of_le₀ h zero_le
    · apply Subtype.ext
      push_cast
      rw [coe_three, mul_div_cancel₀ _ (pow_ne_zero k h0)]

theorem three_dvd_iff (x : R3) :
    (3 : R3) ∣ x ↔ Valued.v (x : w3.adicCompletion ℚ) < 1 := by
  rw [← pow_one (3 : R3), dvd_pow_iff, pow_one]
  rcases eq_or_ne (Valued.v (x : w3.adicCompletion ℚ)) 0 with h | h
  · simp [h]
  · obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.1 h
    rw [← hn, ← WithZero.exp_zero]
    change WithZero.exp n.toAdd ≤ _ ↔ WithZero.exp n.toAdd < _
    rw [WithZero.exp_le_exp, WithZero.exp_lt_exp]
    omega

theorem prime_three_adicIntegers : Prime (3 : R3) := by
  have key : ¬ (3 : R3) ∣ 1 := by
    rw [three_dvd_iff]
    simp
  refine ⟨?_, fun h => key h.dvd, fun x y h => ?_⟩
  · intro e
    have h := v_three
    have e' := congrArg (fun z : R3 => (z : w3.adicCompletion ℚ)) e
    rw [coe_three, ZeroMemClass.coe_zero] at e'
    rw [e', map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  · rw [three_dvd_iff] at h ⊢
    rw [three_dvd_iff]
    push_cast at h
    rw [map_mul] at h
    by_contra hc
    push Not at hc
    exact absurd h (one_le_mul hc.1 hc.2).not_gt

theorem eq_zero_of_forall_three_pow_dvd (x : R3) (h : ∀ k : ℕ, (3 : R3) ^ k ∣ x) : x = 0 := by
  by_contra hx
  have h0 : Valued.v (x : w3.adicCompletion ℚ) ≠ 0 := by simpa using hx
  obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.1 h0
  have hk := (dvd_pow_iff x (n.toAdd.natAbs + 1)).1 (h _)
  rw [← hn, ← WithZero.exp_nsmul] at hk
  change WithZero.exp n.toAdd ≤ _ at hk
  rw [WithZero.exp_le_exp, nsmul_eq_mul] at hk
  omega

def toThreeAdicIntegers : integralFiniteAdeles₈ ℚ →+* R3 :=
  ((ev w3).comp (integralFiniteAdeles₈ ℚ).subtype).codRestrict (w3.adicCompletionIntegers ℚ) fun x => x.2 w3

theorem subtype_comp_toThreeAdicIntegers :
    (w3.adicCompletionIntegers ℚ).subtype.comp toThreeAdicIntegers = (ev w3).comp (integralFiniteAdeles₈ ℚ).subtype := rfl

theorem free (hM : MinkowskiLevelThreeTorsionFree) : U3Free := by
  intro N γ b hb hfin
  obtain ⟨g, hg, hgb⟩ := Subgroup.mem_map.1 hb
  obtain ⟨m, hm, hγ⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have hgm : g ^ m = 1 := by
    have hinj : Function.Injective (GeneralLinearGroup.map (n := Fin N) (integralFiniteAdeles₈ ℚ).subtype) := by
      intro x y e
      apply Units.ext
      refine Matrix.ext fun i j => Subtype.ext ?_
      exact congrArg (fun z : GL (Fin N) (Af ℚ) => z.1 i j) e
    apply hinj
    have hc := conj_pow (i := m) (a := b⁻¹)
      (b := GeneralLinearGroup.map (algebraMap ℚ (Af ℚ)) γ)
    rw [inv_inv] at hc
    rw [map_pow, hgb, map_one, hc, ← map_pow, hγ, map_one, mul_one, inv_mul_cancel]
  have hdiv : ∀ i j, ∃ a : R3, toThreeAdicIntegers (g.1 i j) - (1 : Matrix (Fin N) (Fin N) R3) i j = 3 * a := by
    intro i j
    have e := congrArg (fun z : GL (Fin N) (integralFiniteAdeles₈ ℚ ⧸ Ideal.span {(3 : integralFiniteAdeles₈ ℚ)}) => z.1 i j)
      (MonoidHom.mem_ker.1 hg)
    have e' : g.1 i j - (1 : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ ℚ)) i j ∈ Ideal.span {(3 : integralFiniteAdeles₈ ℚ)} := by
      rw [← Ideal.Quotient.eq]
      refine e.trans ?_
      rw [Units.val_one, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 e'
    refine ⟨toThreeAdicIntegers c, ?_⟩
    have := congrArg toThreeAdicIntegers hc
    rw [map_sub, map_mul, map_ofNat] at this
    rw [← this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  choose A hA using hdiv
  have hA' : (1 : Matrix (Fin N) (Fin N) R3) + (3 : R3) • Matrix.of A = g.1.map toThreeAdicIntegers := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.map_apply, smul_eq_mul]
    rw [← hA i j]
    ring_nf
  have hpow : ((GeneralLinearGroup.map toThreeAdicIntegers g : GL (Fin N) R3).1) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hgm, map_one, Units.val_one]
  have hzero : Matrix.of A = 0 :=
    hM R3 prime_three_adicIntegers eq_zero_of_forall_three_pow_dvd N m _ hm (by rw [hA']; exact hpow)
  have hg1 : GeneralLinearGroup.map toThreeAdicIntegers g = 1 := by
    apply Units.ext
    change g.1.map toThreeAdicIntegers = 1
    rw [← hA', hzero, smul_zero, add_zero]
  have hev : GeneralLinearGroup.map (ev w3)
      (b⁻¹ * GeneralLinearGroup.map (algebraMap ℚ (Af ℚ)) γ * b) = 1 := by
    rw [← hgb]
    have h1 := congrArg (GeneralLinearGroup.map (w3.adicCompletionIntegers ℚ).subtype) hg1
    rw [map_one] at h1
    exact h1
  rw [map_mul, map_mul, map_inv] at hev
  have hΓ : GeneralLinearGroup.map (ev w3) (GeneralLinearGroup.map (algebraMap ℚ (Af ℚ)) γ) = 1 := by
    rw [mul_assoc, inv_mul_eq_one] at hev
    exact right_eq_mul.1 hev
  ext i j
  apply (algebraMap ℚ (w3.adicCompletion ℚ)).injective
  have e := congrArg (fun z : GL (Fin N) (w3.adicCompletion ℚ) => z.1 i j) hΓ
  refine Eq.trans ?_ (e.trans ?_)
  · rfl
  · simp only [Units.val_one, Matrix.one_apply]
    split_ifs <;> simp

end ArtinAllFieldsLemmas.FreeActionOfMinkowski

theorem ArtinAllFieldsProofs.Dim.freeActionOfMinkowskiThree_holds : ArtinAllFieldsProofs.Dim.FreeActionOfMinkowskiThree := by
  unfold ArtinAllFieldsProofs.Dim.FreeActionOfMinkowskiThree
  exact ArtinAllFieldsLemmas.FreeActionOfMinkowski.free

end
