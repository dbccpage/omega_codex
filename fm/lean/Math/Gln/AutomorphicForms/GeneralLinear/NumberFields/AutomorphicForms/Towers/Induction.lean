import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs

open Filter Complex AutomorphicGLn.Statement NumberField FormsAsCovers.Summit.Tempered

noncomputable section
namespace GeneralLinearForms.Link.R
namespace IndP

variable {k : Type} [Field k] [NumberField k]

theorem placeNorm_rat_eq_prime (p : Place ℚ) : ResidueFieldSize p = (Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) := GaussianFoundations.Theta.pnorm_rat p

theorem prime_placeNorm_rat (p : Place ℚ) : (ResidueFieldSize p).Prime := placeNorm_rat_eq_prime p ▸ (Rat.HeightOneSpectrum.primesEquiv p).2

theorem under_eq {w : Place k} {p : Place ℚ} (h : ResidueFieldSize w = ResidueFieldSize p) : w.under (𝓞 ℚ) = p := by
  have h1 : ((ResidueFieldSize p : ℕ) : 𝓞 k) ∈ w.asIdeal := h ▸ Ideal.absNorm_mem w.asIdeal
  have h2 : ((ResidueFieldSize p : ℕ) : 𝓞 ℚ) ∈ (w.under (𝓞 ℚ)).asIdeal := by
    change algebraMap (𝓞 ℚ) (𝓞 k) _ ∈ w.asIdeal
    rwa [map_natCast]
  obtain ⟨f, f0, f1, e⟩ := Maass.Legs.exists_pnorm_eq_pow (p := ⟨ResidueFieldSize p, prime_placeNorm_rat p⟩) h2
  rw [Module.finrank_self] at f1
  obtain rfl : f = 1 := by omega
  have e' : ResidueFieldSize (w.under (𝓞 ℚ)) = ResidueFieldSize p := e.trans (pow_one _)
  rw [placeNorm_rat_eq_prime, placeNorm_rat_eq_prime] at e'
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext e')

variable (k) in
theorem finite_places_of_norm_eq (n : ℕ) : {w : Place k | ResidueFieldSize w = n}.Finite :=
  (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 k) n).preimage (f := fun w : Place k => w.asIdeal)
    fun _ _ _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h

variable (k) in
def T (p : Place ℚ) : Finset (Place k) := (finite_places_of_norm_eq k (ResidueFieldSize p)).toFinset

theorem mem_T {w : Place k} {p : Place ℚ} : w ∈ T k p ↔ ResidueFieldSize w = ResidueFieldSize p := (finite_places_of_norm_eq k (ResidueFieldSize p)).mem_toFinset

theorem card_T (p : Place ℚ) : ((T k p).card : ℂ) = 1 + quadChar k (ResidueFieldSize p) := by
  rw [quadChar, Nat.subtype_card (T k p) fun _ => mem_T]; ring

theorem down {P : Place k → Prop} (h : ∀ᶠ w in cofinite, P w) : ∀ᶠ p : Place ℚ in cofinite, ∀ w ∈ T k p, P w := by
  refine ((eventually_cofinite.1 h).image fun w => w.under (𝓞 ℚ)).subset fun p hp => ?_
  by_contra hn
  exact hp fun w hw => by_contra fun hP => hn ⟨w, hP, under_eq (mem_T.1 hw)⟩

theorem sum_add {K : Type} [Field K] [NumberField K] {a b : Place K → Multiset ℂ} (ha : Sum a) (hb : Sum b) : Sum fun v => a v + b v := by
  obtain ⟨l, hl, e⟩ := ha
  obtain ⟨m, hm, e'⟩ := hb
  refine ⟨l + m, fun c hc => (Multiset.mem_add.1 hc).elim (hl c) (hm c), ?_⟩
  filter_upwards [e, e'] with v h h'
  rw [Multiset.add_bind, h, h']

theorem one [IsImaginaryQuadratic k] (hI : KnownAtInfinity) {c : Place k → Multiset ℂ} (hc : Eig c) :
    ∃ δ : Place ℚ → Multiset ℂ, Sum δ ∧ ∀ᶠ p : Place ℚ in cofinite, (δ p).sum = ∑ w ∈ T k p, (c w).sum := by
  obtain ⟨A, hA⟩ := hI
  obtain ⟨n, hn, f, e⟩ := hc
  obtain ⟨l, hl, -⟩ := hA.induction ℚ k IsImaginaryQuadratic.degree ⟨n, hn, f⟩
  refine ⟨fun p => l.bind fun g => FormsAsCovers.Statement.params g.form p,
    ⟨l.map fun g => FormsAsCovers.Statement.params g.form, fun c hc => ?_, .of_forall fun p => by rw [Multiset.bind_map]⟩, ?_⟩
  · obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hc
    exact ⟨g.n, g.pos, g.form, .of_forall fun _ => rfl⟩
  filter_upwards [hl, down e] with p h h'
  rw [Multiset.sum_bind]
  refine h.trans ?_
  rw [Finset.sum_congr rfl fun w hw => congrArg Multiset.sum (h' w hw), ← finsum_mem_finset_eq_sum]
  refine finsum_congr fun w => ?_
  exact finsum_congr_Prop (propext ⟨fun h => mem_T.2 h.2, fun h => ⟨under_eq (mem_T.1 h), mem_T.1 h⟩⟩) fun _ => rfl

theorem many [IsImaginaryQuadratic k] (hI : KnownAtInfinity) (l : Multiset (Place k → Multiset ℂ)) (hl : ∀ c ∈ l, Eig c) :
    ∃ δ : Place ℚ → Multiset ℂ, Sum δ ∧ ∀ᶠ p : Place ℚ in cofinite, (δ p).sum = ∑ w ∈ T k p, (l.bind (· w)).sum := by
  induction l using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0, ⟨0, by simp, by simp⟩, by simp⟩
  | cons c l ih =>
    obtain ⟨a, ha, e⟩ := one hI (hl c (Multiset.mem_cons_self c l))
    obtain ⟨b, hb, e'⟩ := ih fun d hd => hl d (Multiset.mem_cons_of_mem hd)
    refine ⟨_, sum_add ha hb, ?_⟩
    filter_upwards [e, e'] with p h h'
    simp only [Multiset.cons_bind, Multiset.sum_add, Finset.sum_add_distrib, h, h']

theorem res_eq (γ : ℕ → Multiset ℂ) {w : Place k} {p : Place ℚ} (h : w ∈ T k p) : res k γ w = γ (ResidueFieldSize p) := by
  have e := mem_T.1 h
  have d : LanglandsGroupTheory.primeDegree w = 1 := by
    change ArithmeticFunction.cardFactors (ResidueFieldSize w) = 1
    rw [e, ArithmeticFunction.cardFactors_apply_prime (prime_placeNorm_rat p)]
  simp [res, d, below, e, (prime_placeNorm_rat p).minFac_eq]

end IndP

theorem s_ind : St_ind := by
  intro hI k _ _ _ γ ⟨l, hl, e⟩
  obtain ⟨δ, hδ, e'⟩ := IndP.many hI l hl
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [e', IndP.down e] with p h h'
  rw [h, Finset.sum_congr rfl fun w hw => congrArg Multiset.sum ((h' w hw).symm.trans (IndP.res_eq γ hw)),
    Finset.sum_const, nsmul_eq_mul, IndP.card_T]

end GeneralLinearForms.Link.R
