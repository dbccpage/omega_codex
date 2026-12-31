import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.SectionOfExactOrder

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClassGroupPTorsion.C Finsupp
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
variable {k : Type} [Field k] [IsAlgClosed k] {Y T : Fn k} (m : CurveMapWithPlaces k Y.F T.F)
theorem exists_deck_root_eq_rootOfUnity_smul {n : ℕ} (n0 : n ≠ 0) {γ : T.F ≃ₐ[k] T.F} (hγ : ∀ a, γ (m.ψ a) = m.ψ a) {y : T.F} {f : Y.F} (y0 : y ≠ 0) (e : y ^ n = m.ψ f) : ∃ c : k, c ^ n = 1 ∧ γ y = c • y := by
  have f0 : m.ψ f ≠ 0 := e ▸ pow_ne_zero _ y0
  have p1 : (γ y / y) ^ n = 1 := by rw [div_pow, ← map_pow, e, hγ, div_self f0]
  have hz : ∀ V : Place k T.F, 0 ≤ ord V (γ y / y) := fun V => by
    have h := ord_pow V (γ y / y) n
    rw [p1, ord_one] at h
    exact ((mul_eq_zero.1 h.symm).resolve_left (Nat.cast_ne_zero.2 n0)).ge
  obtain ⟨c, hc⟩ := const_of_regular hz
  exact ⟨c, (algebraMap k T.F).injective (by rw [map_pow, ← hc, p1, map_one]), by rw [Algebra.smul_def, ← hc, div_mul_cancel₀ _ y0]⟩
theorem lb_pow {n : ℕ} (n0 : n ≠ 0) (fu : CoveringFullnessCondition m.ψ n) {γ : T.F ≃ₐ[k] T.F} (hγ : ∀ a, γ (m.ψ a) = m.ψ a) : γ ^ n = 1 := by
  refine algEquiv_eq_one_of_fixes_generators _ fu.2 ?_
  rintro y ⟨f, -, e⟩
  by_cases y0 : y = 0
  · rw [y0, map_zero]
  obtain ⟨c, c1, h⟩ := exists_deck_root_eq_rootOfUnity_smul m n0 hγ y0 e
  have : ∀ j : ℕ, (γ ^ j) y = c ^ j • y := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  rw [this, c1, one_smul]
theorem lb_card (p : ℕ) [hp : Fact p.Prime] [CharP k p] {n : ℕ} (hn : n.Prime) (np : n ≠ p) (fu : CoveringFullnessCondition m.ψ n) [FiniteDimensional m.ψ.fieldRange T.F] : (Fintype.card (T.F ≃ₐ[m.ψ.fieldRange] T.F) : k) ≠ 0 := fun h => by
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card p ((CharP.cast_eq_zero_iff k p _).1 h)
  have rs : ∀ (j : ℕ) a, ((σ.restrictScalars k) ^ j) a = (σ ^ j) a := fun j => by
    induction j with
    | zero => intro a; rfl
    | succ j ih => intro a; rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]; rfl
  have e : σ ^ n = 1 := AlgEquiv.ext fun a => by
    rw [← rs, lb_pow m hn.ne_zero fu fun a => σ.commutes ⟨m.ψ a, AlgHom.mem_fieldRange.2 ⟨a, rfl⟩⟩]
    rfl
  have := orderOf_dvd_of_pow_eq_one e
  rw [hσ] at this
  exact np ((Nat.prime_dvd_prime_iff_eq hp.out hn).1 this).symm
variable (ho : ∀ τ a, ord τ (m.ψ a) = ord (m.π τ) a)
include ho
theorem lb_K {d : Derivation k Y.F Y.F} {K : Dv k Y.F} {d' : Derivation k T.F T.F} {K' : Dv k T.F} (kn : IsDivisorOfDualForm d K) (ex : DerivationExtends (d := d) m.ψ d' K') (τ : Place k T.F) : K' τ = K (m.π τ) := by
  obtain ⟨u, hu⟩ := exists_isUnif_thm (m.π τ)
  rw [(ex.2 τ _ (isUnif_of_ord τ (by rw [ho, ord_unif _ hu]))).2, ex.1, ho, (kn _ u hu).2]
theorem ord_root_eq_divisor_proj {n : ℕ} (n0 : n ≠ 0) {f : Y.F} {y : T.F} {E : Dv k Y.F} (hf : ∀ V, ord V f = n * E V) (hy : y ^ n = m.ψ f) (τ : Place k T.F) : ord τ y = E (m.π τ) := by
  have := ord_pow τ y n
  rw [hy, ho, hf] at this
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 n0) this).symm
theorem ord_mul_pullback {y : T.F} {s : Y.F} (y0 : y ≠ 0) (s0 : s ≠ 0) (τ : Place k T.F) : ord τ (y * m.ψ s) = ord τ y + ord (m.π τ) s := by
  rw [ord_mul τ y0 ((map_ne_zero _).2 s0), ho]
theorem no_exact_regular_form_along_root_powers (hs : HS) (pb : CurvePullbackStatement) {p : ℕ} [hp : Fact p.Prime] [CharP k p] {d : Derivation k Y.F Y.F} {x : Y.F} (dx : d x = 1) {K : Dv k Y.F} (kn : IsDivisorOfDualForm d K) {d' : Derivation k T.F T.F} {K' : Dv k T.F} (ex : DerivationExtends (d := d) m.ψ d' K')
    {n : ℕ} (hn : n.Prime) (np : n ≠ p) (fu : CoveringFullnessCondition m.ψ n) {E : Dv k Y.F} {f : Y.F} {y : T.F} (f0 : f ≠ 0) (hf : ∀ V, ord V f = n * E V) (hy : y ^ n = m.ψ f) (l0 : dm k (LL (-E)) = 0)
    (gd : ∀ j : ℕ, ¬ n ∣ j → ¬ HasExactFormWithPoles p d K (j • E)) : NoExactRegularFormAlongRoot d' K' m.ψ n y := by
  have y0 : y ≠ 0 := fun q => (map_ne_zero m.ψ).2 f0 (by rw [← hy, q, zero_pow hn.ne_zero])
  have nk : (n : k) ≠ 0 := fun q => np ((Nat.prime_dvd_prime_iff_eq hp.out hn).1 ((CharP.cast_eq_zero_iff k p n).1 q)).symm
  refine ⟨?_, ⟨f, hy.symm⟩, fun i φ ni reg rg => by_contra fun ne => ?_⟩
  · rintro ⟨b, rfl⟩
    have bn : b ^ n = f := m.ψ.injective (by rw [map_pow]; exact hy)
    have b0 : b ≠ 0 := fun q => f0 (by rw [← bn, q, zero_pow hn.ne_zero])
    have := (riemannRochDim_pos_iff (-E)).2 ⟨b, b0, fun V => by
      have h := ord_pow V b n
      rw [bn, hf] at h
      rw [Finsupp.neg_apply, neg_neg, mul_left_cancel₀ (Nat.cast_ne_zero.2 hn.ne_zero) h]⟩
    omega
  obtain ⟨s, hsφ⟩ := rg
  obtain ⟨i', q, hq, ni'⟩ : ∃ i' q : ℕ, p * i' = i + n * q ∧ ¬ n ∣ i' := by
    obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((Nat.coprime_primes hp.out hn).2 np.symm) hn.one_lt
    have e := Nat.div_add_mod (p * u) n
    rw [hu] at e
    obtain ⟨r, hr⟩ : ∃ r, n * r + 1 = p * u := ⟨_, e⟩
    have e' : p * (u * i) = i + n * (r * i) := by rw [← mul_assoc, ← hr]; ring
    exact ⟨u * i, _, e', fun h => ni ((Nat.dvd_add_left (dvd_mul_right n _)).1 (e' ▸ Dvd.dvd.mul_left h p))⟩
  choose u hu using fun V : Place k Y.F => exists_isUnif_thm V
  obtain ⟨sj, d0, -, -⟩ := (pb k Y T).2 m u hu
  have := isGalois_fieldRange_of_coveringFullness m.ψ nk fu
  have fd : FiniteDimensional m.ψ.fieldRange T.F := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero d0)
  have : CharP T.F p := charP_of_injective_algebraMap (algebraMap k T.F).injective p
  obtain ⟨w, hw⟩ : ∃ w, w = y ^ (p * i') := ⟨_, rfl⟩
  have w0 : w ≠ 0 := hw ▸ pow_ne_zero _ y0
  have dw : d' w = 0 := by rw [hw, mul_comm, pow_mul, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have we : w = y ^ i * m.ψ (f ^ q) := by rw [hw, hq, pow_add, pow_mul, hy, map_pow]
  obtain ⟨s', hs'⟩ : ∃ s', m.ψ s' = d' φ / w := ⟨s / f ^ q, by rw [map_div₀, we, ← div_div]; exact congrArg (· / _) hsφ⟩
  have s0 : s' ≠ 0 := fun z => div_ne_zero ne w0 (by rw [← hs', z, map_zero])
  obtain ⟨b, hb⟩ : ∃ b, m.ψ b = ∑ σ : T.F ≃ₐ[m.ψ.fieldRange] T.F, σ (φ / w) := by
    rw [← trace_eq_sum_automorphisms]
    exact AlgHom.mem_fieldRange.1 (Algebra.trace m.ψ.fieldRange T.F (φ / w)).2
  have fx : ∀ (σ : T.F ≃ₐ[m.ψ.fieldRange] T.F) a, σ (m.ψ a) = m.ψ a := fun σ a => σ.commutes ⟨m.ψ a, AlgHom.mem_fieldRange.2 ⟨a, rfl⟩⟩
  have x1 : d' (m.ψ x) = 1 := by rw [ex.1, dx, map_one]
  have cm : ∀ (σ : T.F ≃ₐ[m.ψ.fieldRange] T.F) a, d' (σ a) = σ (d' a) := fun σ a => by
    have := ((hs p k T d' (m.ψ x) x1).2.2.2.1 T.F).2 (σ.restrictScalars k : T.F →ₐ[k] T.F) d' a
    rw [show (σ.restrictScalars k : T.F →ₐ[k] T.F) (m.ψ x) = m.ψ x from fx σ x, x1, mul_one] at this
    exact this
  have dq : d' (φ / w) = m.ψ s' := by
    rw [hs', div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, dw, smul_zero, smul_zero, zero_add, smul_eq_mul, mul_comm, div_eq_mul_inv]
  have db : d b = (Fintype.card (T.F ≃ₐ[m.ψ.fieldRange] T.F) : k) • s' := m.ψ.injective (by
    show m.ψ (d b) = m.ψ _
    rw [← ex.1, hb, map_sum, Finset.sum_congr rfl fun σ _ => (cm σ _).trans (by rw [dq, fx]), Finset.sum_const, Finset.card_univ, map_smul, Nat.cast_smul_eq_nsmul])
  have ck := lb_card m p hn np fu
  refine gd i' ni' ⟨b, by rw [db]; exact smul_ne_zero ck s0, Or.inr fun V => ?_⟩
  obtain ⟨τ, rfl⟩ := sj V
  have r := reg.resolve_left ne τ
  rw [(div_eq_iff w0).1 hs'.symm, mul_comm, ord_mul_pullback m ho w0 s0, hw, ord_pow, ord_root_eq_divisor_proj m ho hn.ne_zero hf hy, lb_K m ho kn ex] at r
  rw [db, ord_smul _ ck, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
  push_cast at r
  linarith
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
