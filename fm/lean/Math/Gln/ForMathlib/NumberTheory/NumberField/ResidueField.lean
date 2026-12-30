import Gln.ForMathlib.NumberTheory.NumberField.PrimesAbove

noncomputable section
namespace AlgebraicNumberTheory
open NumberField IsDedekindDomain
open scoped Classical Pointwise

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem pow_absNorm_eq_self (w : NonzeroPrime L) (x : 𝓞 L ⧸ w.asIdeal) : x ^ Ideal.absNorm w.asIdeal = x := by
  let _ := Ideal.Quotient.field w.asIdeal
  have := Fintype.ofFinite (𝓞 L ⧸ w.asIdeal)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem mk_algebraMap_pow_card (v : NonzeroPrime K) (w : NonzeroPrime L) (hw : w.under (𝓞 K) = v) (a : 𝓞 K) :
    (Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 K) (𝓞 L) a)) ^ Nat.card (𝓞 K ⧸ v.asIdeal)
      = Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 K) (𝓞 L) a) := by
  subst hw
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq, ← map_sub]
  exact Ideal.Quotient.eq.1 (pow_absNorm_eq_self (w.under (𝓞 K)) (Ideal.Quotient.mk _ a))

theorem coe_gal_smul (σ : Gal(L/K)) (x : 𝓞 L) : ((σ • x : 𝓞 L) : L) = σ (x : L) := rfl

omit [NumberField K] [NumberField L] in
theorem mk_pow_smul_of_isArithFrobAt {Q : Ideal (𝓞 L)} {σ : Gal(L/K)} (h : IsArithFrobAt (𝓞 K) σ Q) (k : ℕ) (x : 𝓞 L) :
    Ideal.Quotient.mk Q (σ ^ k • x) = Ideal.Quotient.mk Q x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have h1 : Ideal.Quotient.mk Q (σ • x) = Ideal.Quotient.mk Q x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) :=
      AlgHom.IsArithFrobAt.mk_apply h x
    rw [pow_succ, mul_smul, ih, h1, ← pow_mul, pow_succ, mul_comm]

theorem inertiaDeg_le_of_forall_pow_eq (w : NonzeroPrime L) (k : ℕ) (hk : 0 < k)
    (h : ∀ x : 𝓞 L ⧸ w.asIdeal, x ^ (Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ k) = x) : w.asIdeal.inertiaDeg (𝓞 K) ≤ k := by
  let _ := Ideal.Quotient.field w.asIdeal
  have := Fintype.ofFinite (𝓞 L ⧸ w.asIdeal)
  have h0 := NumberField.HeightOneSpectrum.one_lt_absNorm (w.under (𝓞 K))
  set q := Ideal.absNorm (w.under (𝓞 K)).asIdeal
  have h1 : 1 < q ^ k := Nat.one_lt_pow (by omega) h0
  have hne : (Polynomial.X ^ (q ^ k) - Polynomial.X : Polynomial (𝓞 L ⧸ w.asIdeal)) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ h1
  have h2 := Polynomial.card_le_degree_of_subset_roots
    (p := (Polynomial.X ^ (q ^ k) - Polynomial.X : Polynomial (𝓞 L ⧸ w.asIdeal)))
    (Z := Finset.univ) (by
      intro x _
      rw [Polynomial.mem_roots hne]
      simp [h x])
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ h1, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
    ← Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 K)).asIdeal] at h2
  exact (Nat.pow_le_pow_iff_right h0).mp h2

theorem mul_inv_mem_inertia_of_mk_smul_eq {w : NonzeroPrime L} {σ τ : Gal(L/K)}
    (h : ∀ x : 𝓞 L, Ideal.Quotient.mk w.asIdeal (σ • x) = Ideal.Quotient.mk w.asIdeal (τ • x)) :
    σ * τ⁻¹ ∈ w.asIdeal.inertia Gal(L/K) := by
  intro x
  have := Ideal.Quotient.eq.mp (h (τ⁻¹ • x))
  rwa [smul_inv_smul, ← mul_smul] at this

section
variable [IsGalois K L]

theorem card_inertia_eq_ramificationIdx (w : NonzeroPrime L) :
    Nat.card (w.asIdeal.inertia Gal(L/K)) = w.asIdeal.ramificationIdx (𝓞 K) := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (w.under (𝓞 K)).asIdeal w.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx (w.under (𝓞 K)).asIdeal w.asIdeal Gal(L/K)]

theorem isUnramifiedIn_under_iff_ramificationIdx_eq_one (w : NonzeroPrime L) : Algebra.IsUnramifiedIn (𝓞 L) (w.under (𝓞 K)).asIdeal ↔ w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  rw [isUnramifiedIn_iff]
  refine ⟨fun h => h w rfl, fun h w' hw' => ?_⟩
  have : w'.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := hw' ▸ liesOver_under w'
  rw [Ideal.ramificationIdx_eq_of_isGaloisGroup (w.under (𝓞 K)).asIdeal w'.asIdeal w.asIdeal Gal(L/K), h]

theorem isUnramifiedIn_under_iff_inertia_eq_bot (w : NonzeroPrime L) : Algebra.IsUnramifiedIn (𝓞 L) (w.under (𝓞 K)).asIdeal ↔ w.asIdeal.inertia Gal(L/K) = ⊥ := by
  rw [isUnramifiedIn_under_iff_ramificationIdx_eq_one, ← card_inertia_eq_ramificationIdx, Subgroup.card_eq_one]

theorem eq_of_mk_smul_eq {w : NonzeroPrime L} (hv : Algebra.IsUnramifiedIn (𝓞 L) (w.under (𝓞 K)).asIdeal) {σ τ : Gal(L/K)}
    (h : ∀ x : 𝓞 L, Ideal.Quotient.mk w.asIdeal (σ • x) = Ideal.Quotient.mk w.asIdeal (τ • x)) :
    σ = τ := by
  have := mul_inv_mem_inertia_of_mk_smul_eq h
  rwa [(isUnramifiedIn_under_iff_inertia_eq_bot w).1 hv, Subgroup.mem_bot, mul_inv_eq_one] at this

theorem card_stabilizer_eq_inertiaDeg {w : NonzeroPrime L} (hv : Algebra.IsUnramifiedIn (𝓞 L) (w.under (𝓞 K)).asIdeal) :
    Nat.card (MulAction.stabilizer Gal(L/K) w.asIdeal) = w.asIdeal.inertiaDeg (𝓞 K) := by
  rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank (w.under (𝓞 K)).asIdeal w.asIdeal, card_inertia_eq_ramificationIdx,
    isUnramifiedIn_iff.1 hv w rfl, one_mul]

end

section
variable {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem restrictScalars_smul_ringOfIntegers (τ : Gal(M/L)) (x : 𝓞 M) : τ.restrictScalars K • x = τ • x := rfl

theorem gal_smul_algebraMap_eq_restrictNormal [Normal K L] (σ : Gal(M/K)) (a : 𝓞 L) :
    σ • (algebraMap (𝓞 L) (𝓞 M) a) = algebraMap (𝓞 L) (𝓞 M) (σ.restrictNormal L • a) := by
  apply Subtype.ext
  exact (AlgEquiv.restrictNormal_commutes σ L (a : L)).symm

theorem mk_algebraMap_eq_mk_algebraMap_iff {u : NonzeroPrime M} {a b : 𝓞 L} :
    Ideal.Quotient.mk u.asIdeal (algebraMap (𝓞 L) (𝓞 M) a) = Ideal.Quotient.mk u.asIdeal (algebraMap (𝓞 L) (𝓞 M) b) ↔
      Ideal.Quotient.mk (u.under (𝓞 L)).asIdeal a = Ideal.Quotient.mk (u.under (𝓞 L)).asIdeal b := by
  rw [Ideal.Quotient.eq, Ideal.Quotient.eq, ← map_sub]
  rfl

theorem card_quotient_under_eq_pow_inertiaDeg (u : NonzeroPrime M) : Nat.card (𝓞 L ⧸ u.asIdeal.under (𝓞 L)) =
    Nat.card (𝓞 K ⧸ u.asIdeal.under (𝓞 K)) ^ (u.under (𝓞 L)).asIdeal.inertiaDeg (𝓞 K) :=
  (Ideal.absNorm_pow_inertiaDeg (u.asIdeal.under (𝓞 K)) (u.asIdeal.under (𝓞 L))).symm

theorem exists_gal_mk_smul_eq [IsGalois L M] (u : NonzeroPrime M) (g : Gal(M/K)) (hg : g • u.asIdeal = u.asIdeal)
    (hgL : ∀ a : 𝓞 L, Ideal.Quotient.mk u.asIdeal (g • algebraMap (𝓞 L) (𝓞 M) a) =
      Ideal.Quotient.mk u.asIdeal (algebraMap (𝓞 L) (𝓞 M) a)) :
    ∃ h : Gal(M/L), ∀ x : 𝓞 M, Ideal.Quotient.mk u.asIdeal (h • x) = Ideal.Quotient.mk u.asIdeal (g • x) := by
  let e : (𝓞 M ⧸ u.asIdeal) ≃+* (𝓞 M ⧸ u.asIdeal) :=
    Ideal.quotientEquiv u.asIdeal u.asIdeal (MulSemiringAction.toRingEquiv _ (𝓞 M) g)
      (by exact hg.symm)
  have he : ∀ x : 𝓞 M, e (Ideal.Quotient.mk u.asIdeal x) = Ideal.Quotient.mk u.asIdeal (g • x) :=
    fun x => rfl
  let l : (𝓞 M ⧸ u.asIdeal) ≃ₐ[𝓞 L ⧸ (u.under (𝓞 L)).asIdeal] (𝓞 M ⧸ u.asIdeal) :=
    AlgEquiv.ofRingEquiv (f := e) (fun r => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      change e (Ideal.Quotient.mk u.asIdeal (algebraMap (𝓞 L) (𝓞 M) a)) = _
      rw [he, hgL]
      rfl)
  obtain ⟨h, hh⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(M/L) (u.under (𝓞 L)).asIdeal u.asIdeal l
  exact ⟨h.1, fun x => DFunLike.congr_fun hh (Ideal.Quotient.mk u.asIdeal x)⟩

end

scoped instance galMulActionPrimes : MulAction Gal(L/K) (NonzeroPrime L) where
  smul τ w := ⟨τ • w.asIdeal, inferInstance, fun h => w.ne_bot <| by
    rw [← inv_smul_smul τ w.asIdeal, h, Ideal.smul_bot]⟩
  one_smul w := HeightOneSpectrum.ext (one_smul _ w.asIdeal)
  mul_smul a b w := HeightOneSpectrum.ext (mul_smul a b w.asIdeal)

theorem asIdeal_gal_smul (τ : Gal(L/K)) (w : NonzeroPrime L) : (τ • w).asIdeal = τ • w.asIdeal := rfl

theorem under_gal_smul (τ : Gal(L/K)) (w : NonzeroPrime L) : HeightOneSpectrum.under (𝓞 K) (τ • w) = w.under (𝓞 K) :=
  HeightOneSpectrum.ext (Ideal.under_smul ..)

theorem exists_gal_smul_eq_of_under_eq [IsGalois K L] {w w' : NonzeroPrime L} (h : w'.under (𝓞 K) = w.under (𝓞 K)) : ∃ g : Gal(L/K), g • w = w' := by
  have : w'.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := h ▸ liesOver_under w'
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (w.under (𝓞 K)).asIdeal w.asIdeal w'.asIdeal Gal(L/K)
  exact ⟨g, HeightOneSpectrum.ext hg⟩

theorem valuation_gal_smul (τ : Gal(L/K)) (w : NonzeroPrime L) (x : L) : (τ • w).valuation L (τ x) = w.valuation L x := by
  set w' := τ • w
  have hint : ∀ a : 𝓞 L, w'.intValuation (τ • a) = w.intValuation a := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have ha' : τ • a ≠ 0 := by rwa [ne_eq, smul_eq_zero_iff_eq]
    have key : ∀ n : ℕ, w'.intValuation (τ • a) ≤ WithZero.exp (-(n : ℤ)) ↔ w.intValuation a ≤ WithZero.exp (-(n : ℤ)) := by
      intro n
      rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem]
      change τ • a ∈ (τ • w.asIdeal) ^ n ↔ _
      rw [← smul_pow', Ideal.smul_mem_pointwise_smul_iff]
    have h1 := w'.intValuation_eq_exp_neg_multiplicity ha'
    have h2 := w.intValuation_eq_exp_neg_multiplicity ha
    refine le_antisymm ?_ ?_
    · rw [h2, key, h2]
    · rw [h1, ← key, h1]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 L) x
  rw [map_div₀ τ, map_div₀ (w'.valuation L), map_div₀ (w.valuation L)]
  have e : ∀ c : 𝓞 L, w'.valuation L (τ (algebraMap (𝓞 L) L c)) = w.valuation L (algebraMap (𝓞 L) L c) := by
    intro c
    rw [show τ (algebraMap (𝓞 L) L c) = algebraMap (𝓞 L) L (τ • c) from rfl,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, hint]
  rw [e, e]

theorem exists_valuation_gal_apply_eq (w : NonzeroPrime L) (σ : Gal(L/K)) :
    ∃ w' : NonzeroPrime L, w'.under (𝓞 K) = w.under (𝓞 K) ∧ ∀ y : L, w.valuation L (σ y) = w'.valuation L y :=
  ⟨σ⁻¹ • w, under_gal_smul _ w, fun y => by
    rw [← valuation_gal_smul σ⁻¹ w, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]⟩

theorem valuation_algebraMap_of_isUnramifiedIn (v : NonzeroPrime K) (hv : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) (w : NonzeroPrime L) (hw : w.under (𝓞 K) = v) (x : K) :
    w.valuation L (algebraMap K L x) = v.valuation K x := by
  rw [valuation_algebraMap_eq_under_pow, isUnramifiedIn_iff.1 hv w hw, pow_one, hw]

lemma valuation_apply_of_mem_stabilizer (g : Gal(L/K)) (w : NonzeroPrime L) (hg : g ∈ MulAction.stabilizer Gal(L/K) w.asIdeal) (x : L) :
    w.valuation L (g x) = w.valuation L x := by
  simpa only [show g • w = w from HeightOneSpectrum.ext hg] using valuation_gal_smul g w x

theorem finite_setOf_not_isUnramifiedIn : {v : NonzeroPrime K | ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal}.Finite := by
  refine Set.Finite.subset (Set.Finite.image (HeightOneSpectrum.under (𝓞 K)) (Ideal.finite_factors (R := 𝓞 L)
    (I := differentIdeal (𝓞 K) (𝓞 L)) differentIdeal_ne_bot)) ?_
  intro v hv
  simp only [isUnramifiedIn_iff, Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨w, hw, hr⟩ := hv
  refine ⟨w, ?_, hw⟩
  by_contra hd
  have := not_dvd_differentIdeal_iff.mp hd
  exact hr (Ideal.ramificationIdx_eq_one _ _)

theorem restrictNormal_eq_one_of_mem_inertia {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [IsGalois K L] (w : NonzeroPrime M) (σ : Gal(M/K))
    (h : σ ∈ w.asIdeal.inertia Gal(M/K)) (hu : Algebra.IsUnramifiedIn (𝓞 L) (w.under (𝓞 K)).asIdeal) : σ.restrictNormal L = 1 := by
  have hu' : Algebra.IsUnramifiedIn (𝓞 L) (HeightOneSpectrum.under (𝓞 K) (w.under (𝓞 L))).asIdeal := by rwa [under_under_eq]
  rw [isUnramifiedIn_under_iff_inertia_eq_bot] at hu'
  rw [← Subgroup.mem_bot, ← hu']
  intro x
  change algebraMap (𝓞 L) (𝓞 M) (σ.restrictNormal L • x - x) ∈ w.asIdeal
  rw [map_sub, ← gal_smul_algebraMap_eq_restrictNormal]
  exact h _

theorem isUnramifiedIn_tower_iff {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] (v : NonzeroPrime K) :
    Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal ↔ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ ∀ w : NonzeroPrime L, w.under (𝓞 K) = v → Algebra.IsUnramifiedIn (𝓞 M) w.asIdeal := by
  have key : ∀ u : NonzeroPrime M, u.asIdeal.ramificationIdx (𝓞 K) =
      (u.under (𝓞 L)).asIdeal.ramificationIdx (𝓞 K) * u.asIdeal.ramificationIdx (𝓞 L) :=
    fun u => Ideal.ramificationIdx_tower _ _
  constructor
  · simp only [isUnramifiedIn_iff]
    refine fun h => ⟨fun w hw => ?_, fun w hw u hu => ?_⟩
    · obtain ⟨u, rfl⟩ := exists_under_eq (L := M) w
      rw [under_under_eq] at hw
      exact Nat.eq_one_of_mul_eq_one_right ((key u).symm.trans (h u hw))
    · subst hu
      rw [under_under_eq] at hw
      exact Nat.eq_one_of_mul_eq_one_left ((key u).symm.trans (h u hw))
  · simp only [isUnramifiedIn_iff]
    rintro ⟨h1, h2⟩ u hu
    rw [← under_under_eq (L := L)] at hu
    rw [key u, h1 _ hu, h2 _ hu u rfl]

theorem isUnramifiedIn_under_of_tower (K : Type) {L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (W : NonzeroPrime M) (hv : Algebra.IsUnramifiedIn (𝓞 M) (W.under (𝓞 K)).asIdeal) : Algebra.IsUnramifiedIn (𝓞 M) (W.under (𝓞 L)).asIdeal :=
  ((isUnramifiedIn_tower_iff (L := L) (W.under (𝓞 K))).1 hv).2 _ (under_under_eq W)

theorem exists_ideal_dvd_iff_not_isUnramifiedIn : ∃ m : Ideal (𝓞 K), m ≠ ⊥ ∧ ∀ v : NonzeroPrime K, v.asIdeal ∣ m ↔ ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  obtain ⟨s, hs⟩ := Set.Finite.exists_finset (finite_setOf_not_isUnramifiedIn (K := K) (L := L))
  refine ⟨∏ v ∈ s, v.asIdeal, Finset.prod_ne_zero_iff.mpr fun v _ => v.ne_bot, fun v => ?_⟩
  have hp : Prime v.asIdeal := v.prime
  rw [hp.dvd_finsetProd_iff, ← (hs v).trans (c := ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) Iff.rfl]
  refine ⟨fun ⟨a, ha, hd⟩ => ?_, fun h => ⟨v, h, dvd_rfl⟩⟩
  rwa [HeightOneSpectrum.ext (associated_iff_eq.mp (hp.associated_of_dvd a.prime hd))]

theorem exists_eq_ramified_mul_unramified (m₀ : Ideal (𝓞 K)) (h : m₀ ≠ ⊥) : ∃ m t : Ideal (𝓞 K), m₀ = m * t ∧
    (∀ v : NonzeroPrime K, v.asIdeal ∣ m → ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) ∧ (∀ v : NonzeroPrime K, v.asIdeal ∣ t → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) := by
  induction m₀ using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl h
  | h₂ x hx =>
    exact ⟨x, 1, (mul_one x).symm, fun v hv => absurd (isUnit_of_dvd_unit hv hx) v.prime.not_isUnit,
      fun v hv => absurd (isUnit_of_dvd_unit hv isUnit_one) v.prime.not_isUnit⟩
  | h₃ a p ha hp ih =>
    obtain ⟨m, t, hmt, h1, h2⟩ := ih ha
    let u : NonzeroPrime K := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    have key : ∀ (v : NonzeroPrime K) (q : Ideal (𝓞 K)), v.asIdeal ∣ p * q → v = u ∨ v.asIdeal ∣ q := by
      intro v q hq
      rcases v.prime.dvd_mul.1 hq with h | h
      · exact Or.inl (HeightOneSpectrum.ext (associated_iff_eq.1 (v.prime.associated_of_dvd hp h)))
      · exact Or.inr h
    by_cases hu : Algebra.IsUnramifiedIn (𝓞 L) u.asIdeal
    · refine ⟨m, p * t, by rw [hmt, mul_left_comm], h1, fun v hv => ?_⟩
      rcases key v t hv with rfl | h
      · exact hu
      · exact h2 v h
    · refine ⟨p * m, t, by rw [hmt, mul_assoc], fun v hv => ?_, h2⟩
      rcases key v m hv with rfl | h
      · exact hu
      · exact h1 v h

theorem exists_isArithFrobAt [IsGalois K L] (w : NonzeroPrime L) : ∃ σ : Gal(L/K), IsArithFrobAt (𝓞 K) σ w.asIdeal :=
  IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) w.asIdeal

theorem orderOf_eq_inertiaDeg_of_isArithFrobAt [IsGalois K L] (w : NonzeroPrime L) (hv : Algebra.IsUnramifiedIn (𝓞 L) (w.under (𝓞 K)).asIdeal) (σ : Gal(L/K)) (h : IsArithFrobAt (𝓞 K) σ w.asIdeal) :
    orderOf σ = w.asIdeal.inertiaDeg (𝓞 K) ∧ MulAction.stabilizer Gal(L/K) w.asIdeal = Subgroup.zpowers σ ∧
    orderOf σ * Nat.card {w' : NonzeroPrime L // w'.under (𝓞 K) = w.under (𝓞 K)} = Nat.card Gal(L/K) := by
  have hmem : σ ∈ MulAction.stabilizer Gal(L/K) w.asIdeal := h.mem_stabilizer
  have hc := card_stabilizer_eq_inertiaDeg hv
  have hpos : 0 < orderOf σ := orderOf_pos σ
  have hge : w.asIdeal.inertiaDeg (𝓞 K) ≤ orderOf σ := by
    refine inertiaDeg_le_of_forall_pow_eq w _ hpos fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (mk_pow_smul_of_isArithFrobAt h _ a).symm.trans (by rw [pow_orderOf_eq_one, one_smul])
  have hsub : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(L/K) w.asIdeal := Subgroup.zpowers_le.mpr hmem
  have hle : orderOf σ ≤ w.asIdeal.inertiaDeg (𝓞 K) := by
    rw [← Nat.card_zpowers, ← hc]
    exact Subgroup.card_le_of_le hsub
  have hord : orderOf σ = w.asIdeal.inertiaDeg (𝓞 K) := le_antisymm hle hge
  refine ⟨hord, (Subgroup.eq_of_le_of_card_ge hsub ?_).symm, ?_⟩
  · rw [hc, Nat.card_zpowers, hord]
  · have h1 := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(L/K)) (w.under (𝓞 K)).asIdeal w.asIdeal
    rw [card_inertia_eq_ramificationIdx, isUnramifiedIn_iff.1 hv w rfl, mul_one] at h1
    rw [hord, ← h1, mul_comm, ← Nat.card_coe_set_eq]
    congr 1
    refine Nat.card_eq_of_bijective (fun w' => ⟨w'.1.asIdeal, w'.1.isPrime, ⟨?_⟩⟩) ⟨?_, ?_⟩
    · exact congrArg HeightOneSpectrum.asIdeal w'.2.symm
    · intro a b hab
      exact Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val hab))
    · rintro ⟨P, hP1, hP2⟩
      have hne : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (w.under (𝓞 K)).ne_bot ⟨hP1, hP2⟩
      exact ⟨⟨⟨P, hP1, hne⟩, HeightOneSpectrum.ext hP2.over.symm⟩, rfl⟩

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

variable (K) in
omit [NumberField K] [NumberField L] [NumberField M] in
theorem orderOf_restrictScalars (τ : Gal(M/L)) : orderOf (τ.restrictScalars K) = orderOf τ :=
  orderOf_injective (AlgEquiv.restrictScalarsHom K) (AlgEquiv.restrictScalarsHom_injective K) τ

end AlgebraicNumberTheory
