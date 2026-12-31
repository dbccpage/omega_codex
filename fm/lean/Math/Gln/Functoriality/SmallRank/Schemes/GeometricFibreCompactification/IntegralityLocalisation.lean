import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
section
open Polynomial Finset EtaleDuality EtaleDuality.IntegralClosureOfIdeal
noncomputable section
namespace UniformisedCompactification.IntegralSectionsRestriction
variable {R S : Type} [CommRing R] [CommRing S]

theorem int_map (f : R →+* S) {I : Ideal R} {M : ℕ} {a : R} (h : IsIntegralOverIdealPow I M a) : IsIntegralOverIdealPow (I.map f) M (f a) := by
  obtain ⟨n, c, hc, e⟩ := exists_eqn h
  refine of_eqn n (fun i => f (c i)) (fun i hi => ?_) ?_
  · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem f (hc i hi)
  · have := congrArg f e
    simpa [map_add, map_sum, map_mul, map_pow] using this

theorem int_mul {I : Ideal R} {M : ℕ} {a : R} (b : R) (h : IsIntegralOverIdealPow I M a) : IsIntegralOverIdealPow I M (b * a) := by
  have h0 : IsIntegralOverIdealPow I 0 b := of_mem (by simp)
  simpa using mul_int h0 h

theorem rad_loc [Algebra R S] (e : R) [IsLocalization.Away e S] (J : Ideal R)
    (h : J.map (algebraMap R S) = ⊤) : e ∈ J.radical := by
  have h1 : (1 : S) ∈ J.map (algebraMap R S) := h ▸ Submodule.mem_top
  obtain ⟨⟨x, m⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers e) S).1 h1
  obtain ⟨n, hn⟩ := m.2
  have h2 : algebraMap R S (m : R) = algebraMap R S (x : R) := by simpa using hx
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers e) S).1 h2
  obtain ⟨K, hK⟩ := c.2
  refine ⟨K + n, ?_⟩
  have hn' : e ^ n = (m : R) := hn
  have hK' : e ^ K = (c : R) := hK
  have : e ^ (K + n) = (c : R) * x := by rw [pow_add, hK', hn', hc]
  rw [this]
  exact J.mul_mem_left _ x.2

theorem scale (t x : R) (n : ℕ) (c : ℕ → R) :
    (t * x) ^ n + ∑ i ∈ range n, (t ^ (n - i) * c i) * (t * x) ^ i =
      t ^ n * (x ^ n + ∑ i ∈ range n, c i * x ^ i) := by
  rw [mul_add, mul_pow, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : t ^ n = t ^ (n - i) * t ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (mem_range.1 hi).le]
  rw [h, mul_pow]
  ring

theorem int_desc [Algebra R S] (β : R) [IsLocalization.Away β S] (J : Ideal R) (M : ℕ) (a : R)
    (h : IsIntegralOverIdealPow (J.map (algebraMap R S)) M (algebraMap R S a)) : ∃ N : ℕ, IsIntegralOverIdealPow J M (β ^ N * a) := by
  obtain ⟨n, c, hc, e⟩ := exists_eqn h
  have h1 : ∀ i, ∃ (N : ℕ) (w : R), i < n → w ∈ J ^ ((n - i) * M) ∧
      c i * algebraMap R S (β ^ N) = algebraMap R S w := by
    intro i
    by_cases hi : i < n
    · have := hc i hi
      rw [← Ideal.map_pow] at this
      obtain ⟨⟨w, m⟩, hw⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers β) S).1 this
      obtain ⟨N, hN⟩ := m.2
      refine ⟨N, w, fun _ => ⟨w.2, ?_⟩⟩
      have hN' : β ^ N = (m : R) := hN
      rw [hN']
      exact hw
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose N w hw using h1
  obtain ⟨L, hL⟩ : ∃ L, ∀ i, i < n → N i ≤ L :=
    ⟨∑ i ∈ range n, N i, fun i hi => Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_range.2 hi)⟩
  let v : ℕ → R := fun i => β ^ (L - N i) * w i
  have hv : ∀ i, i < n → v i ∈ J ^ ((n - i) * M) ∧ c i * algebraMap R S (β ^ L) = algebraMap R S (v i) := by
    intro i hi
    refine ⟨Ideal.mul_mem_left _ _ (hw i hi).1, ?_⟩
    have : β ^ L = β ^ (L - N i) * β ^ N i := by rw [← pow_add, Nat.sub_add_cancel (hL i hi)]
    simp only [v, this, map_mul]
    rw [mul_left_comm, (hw i hi).2]
  let t : R := β ^ L
  let v' : ℕ → R := fun i => t ^ (n - i - 1) * v i
  let E : R := (t * a) ^ n + ∑ i ∈ range n, v' i * (t * a) ^ i
  have hE : algebraMap R S E = 0 := by
    have h3 := scale (algebraMap R S t) (algebraMap R S a) n c
    rw [e, mul_zero] at h3
    rw [← h3]
    simp only [E, map_add, map_sum, map_mul, map_pow]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    have h4 : algebraMap R S t ^ (n - i) = algebraMap R S t ^ (n - i - 1) * algebraMap R S t := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    simp only [v', map_mul, map_pow]
    rw [← (hv i hi').2, h4]
    ring
  obtain ⟨⟨m, K, rfl⟩, hK⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers β) S _).1 hE
  simp only at hK
  have hfin : β ^ (K + L) * a = β ^ K * (t * a) := by simp only [t]; rw [pow_add, mul_assoc]
  refine ⟨K + L, ?_⟩
  rw [hfin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : β ^ K = 0 := by simpa [E] using hK
    rw [this, zero_mul]
    exact of_mem (Ideal.zero_mem _)
  · refine of_eqn n (fun i => (β ^ K) ^ (n - i) * v' i) (fun i hi => ?_) ?_
    · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hv i hi).1)
    · rw [scale]
      have : (β ^ K) ^ n = (β ^ K) ^ (n - 1) * β ^ K := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [this, mul_assoc]
      change _ * (β ^ K * E) = 0
      rw [hK, mul_zero]

theorem int_up {J : Ideal R} {M : ℕ} {a β : R} {N N' : ℕ} (hN : N ≤ N') (h : IsIntegralOverIdealPow J M (β ^ N * a)) :
    IsIntegralOverIdealPow J M (β ^ N' * a) := by
  have : β ^ N' * a = β ^ (N' - N) * (β ^ N * a) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hN]
  rw [this]
  exact int_mul _ h

theorem int_fin {T : Type} (G : Finset T) (f : T → R) {J : Ideal R} {M : ℕ} {β : R}
    (h : ∀ g ∈ G, ∃ N : ℕ, IsIntegralOverIdealPow J M (β ^ N * f g)) : ∃ N : ℕ, ∀ g ∈ G, IsIntegralOverIdealPow J M (β ^ N * f g) := by
  choose! N hN using h
  exact ⟨∑ g ∈ G, N g, fun g hg =>
    int_up (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hg) (hN g hg)⟩

theorem int_span (G : Set R) (f : R →+* S) {J : Ideal S} {M : ℕ} (β : S)
    (h : ∀ g ∈ G, IsIntegralOverIdealPow J M (β * f g)) : ∀ x ∈ Ideal.span G, IsIntegralOverIdealPow J M (β * f x) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simpa using of_mem (I := J) (M := M) (Ideal.zero_mem _)
  | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_int hx hy
  | smul r x _ hx =>
    rw [smul_eq_mul, map_mul, mul_left_comm]
    exact int_mul _ hx
end UniformisedCompactification.IntegralSectionsRestriction
end
end
section
open Polynomial Finset
noncomputable section
namespace UniformisedCompactification.Cvx
open EtaleDuality EtaleDuality.IntegralClosureOfIdeal
variable {R : Type} [CommRing R]

theorem lift_eqn (I q : Ideal R) (M : ℕ) (a : R)
    (h : IsIntegralOverIdealPow (I.map (Ideal.Quotient.mk q)) M (Ideal.Quotient.mk q a)) :
    ∃ (P : (reesAlgebra I)[X]) (N : ℕ) (F : R), P.Monic ∧
      eval₂ (algebraMap (reesAlgebra I) R[X]) (monomial M a) P = monomial N F ∧ F ∈ q := by
  classical
  obtain ⟨n, c, hc, e⟩ := exists_eqn h
  have hl : ∀ i, ∃ d : R, i < n → d ∈ I ^ ((n - i) * M) ∧ Ideal.Quotient.mk q d = c i := by
    intro i
    by_cases hi : i < n
    · have h1 := hc i hi
      rw [← Ideal.map_pow] at h1
      obtain ⟨d, hd, hd'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
      exact ⟨d, fun _ => ⟨hd, hd'⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose d hd using hl
  let dd : ℕ → reesAlgebra I := fun i => if hi : i < n then
    ⟨monomial ((n - i) * M) (d i), reesAlgebra.monomial_mem.2 (hd i hi).1⟩ else 0
  refine ⟨X ^ n + ∑ i ∈ range n, C (dd i) * X ^ i, M * n, a ^ n + ∑ i ∈ range n, d i * a ^ i,
    monic_aux n dd, ?_, ?_⟩
  · have key : ∀ i ∈ range n, (algebraMap (reesAlgebra I) R[X]) (dd i) * monomial M a ^ i
        = monomial (M * n) (d i * a ^ i) := by
      intro i hi
      have hi' := mem_range.1 hi
      have e : (n - i) * M + M * i = M * n := by
        rw [mul_comm M i, ← add_mul, Nat.sub_add_cancel hi'.le, mul_comm]
      simp only [dd, dif_pos hi']
      rw [monomial_pow]
      change monomial _ _ * _ = _
      rw [monomial_mul_monomial, e]
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C]
    rw [sum_congr rfl key, monomial_pow, ← map_sum, ← map_add]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, map_sum, ← e]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [map_mul, map_pow, (hd i (mem_range.1 hi)).2]

theorem prod_eqn (I : Ideal R) (M : ℕ) (a : R) (S : Finset (Ideal R))
    (h : ∀ q ∈ S, IsIntegralOverIdealPow (I.map (Ideal.Quotient.mk q)) M (Ideal.Quotient.mk q a)) :
    ∃ (P : (reesAlgebra I)[X]) (N : ℕ) (F : R), P.Monic ∧
      eval₂ (algebraMap (reesAlgebra I) R[X]) (monomial M a) P = monomial N F ∧ ∀ q ∈ S, F ∈ q := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 0, 1, monic_one, by simp, by simp⟩
  | insert q S _ ih =>
    obtain ⟨P, N, F, hP, e, hF⟩ := ih fun q' hq' => h q' (mem_insert_of_mem hq')
    obtain ⟨P', N', F', hP', e', hF'⟩ := lift_eqn I q M a (h q (mem_insert_self _ _))
    refine ⟨P * P', N + N', F * F', hP.mul hP', ?_, fun q' hq' => ?_⟩
    · rw [eval₂_mul, e, e', monomial_mul_monomial]
    · rcases mem_insert.1 hq' with rfl | hq'
      · exact Ideal.mul_mem_left _ _ hF'
      · exact Ideal.mul_mem_right _ _ (hF q' hq')

theorem red_int [IsNoetherianRing R] [IsReduced R] (I : Ideal R) (M : ℕ) (a : R)
    (h : ∀ q ∈ minimalPrimes R, IsIntegralOverIdealPow (I.map (Ideal.Quotient.mk q)) M (Ideal.Quotient.mk q a)) :
    IsIntegralOverIdealPow I M a := by
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  obtain ⟨P, N, F, hP, e, hF⟩ := prod_eqn I M a hfin.toFinset fun q hq => h q (hfin.mem_toFinset.1 hq)
  have h0 : F ∈ (⊥ : Ideal R).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.2 fun {q} hq => hF q (hfin.mem_toFinset.2 hq)
  obtain ⟨n, hn⟩ := h0
  have hF0 : F = 0 := IsNilpotent.eq_zero ⟨n, by simpa using hn⟩
  exact ⟨P, hP, by rw [e, hF0, map_zero]⟩

theorem int_of_closure {A B L : Type} [CommRing A] [CommRing B] [Field L] [Algebra A B]
    (ρ : B →+* L) (hρ : Function.Injective ρ) (b : B)
    (h : ρ b ∈ integralClosure (Subring.closure ((ρ.comp (algebraMap A B)).range : Set L)) L) :
    IsIntegral A b := by
  set f := ρ.comp (algebraMap A B) with hf
  rw [Subring.closure_eq] at h
  obtain ⟨p, hp, h0⟩ := h
  have hs : Function.Surjective f.rangeRestrict := f.rangeRestrict_surjective
  obtain ⟨q, hq⟩ := Polynomial.map_surjective _ hs p
  obtain ⟨q', hq', -, hm⟩ := lifts_and_natDegree_eq_and_monic
    (f := f.rangeRestrict) (p := p) ((mem_lifts p).2 ⟨q, hq⟩) hp
  refine ⟨q', hm, hρ ?_⟩
  rw [map_zero, hom_eval₂, ← h0, ← hq', eval₂_map]
  rfl

theorem val_int (D K : Type) [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (G : Finset D) (M : ℕ) (a : D) (hG : ∃ g ∈ G, g ≠ 0)
    (hi : ∀ g ∈ G, g ≠ 0 → IsIntegral
      (Algebra.adjoin D ((fun x => algebraMap D K x / algebraMap D K g) '' (G : Set D)))
      (algebraMap D K a / algebraMap D K g ^ M)) : IsIntegralOverIdealPow (Ideal.span (G : Set D)) M a := by
  set I := Ideal.span (G : Set D) with hI
  let L := FractionRing D[X]
  let ρ : D[X] →+* L := algebraMap D[X] L
  have hρ : Function.Injective ρ := IsFractionRing.injective _ _
  let ι : K →+* L := IsFractionRing.lift (g := ρ.comp C) (hρ.comp C_injective)
  have hι : ∀ d, ι (algebraMap D K d) = ρ (C d) := fun d => IsFractionRing.lift_algebraMap _ _
  refine int_of_closure ρ hρ _ ?_
  have hall : ρ (monomial M a) ∈ (⨅ V : {V : ValuationSubring L //
      ((ρ.comp (algebraMap (reesAlgebra I) D[X])).range : Set L) ⊆ V.toSubring}, V.1.toSubring) := by
    refine (Subring.mem_iInf).2 ?_
    rintro ⟨V, hV⟩
    have hC : ∀ d, ρ (C d) ∈ V := fun d =>
      hV ⟨⟨C d, (reesAlgebra I).algebraMap_mem d⟩, rfl⟩
    have hT : ∀ g ∈ G, ρ (monomial 1 g) ∈ V := fun g hg =>
      hV ⟨⟨monomial 1 g, reesAlgebra.monomial_mem.2 (by
        rw [pow_one]; exact Ideal.subset_span hg)⟩, rfl⟩
    obtain ⟨g₀, hg₀, hne⟩ := hG
    obtain ⟨g, hg, hmax⟩ := G.exists_max_image (fun x => V.valuation (ρ (C x))) ⟨g₀, hg₀⟩
    have hinj : ∀ x : D, x ≠ 0 → ρ (C x) ≠ 0 := fun x hx h0 =>
      hx (C_injective (hρ (by rw [h0, map_zero, map_zero])))
    have hgne : g ≠ 0 := by
      rintro rfl
      have h1 := hmax g₀ hg₀
      simp only [map_zero] at h1
      exact hinj g₀ hne ((map_eq_zero _).1 (le_zero_iff.1 h1))
    have hv : 0 < V.valuation (ρ (C g)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hinj g hgne))
    have hdiv : ∀ x ∈ G, ι (algebraMap D K x / algebraMap D K g) ∈ V := by
      intro x hx
      rw [map_div₀, hι, hι, ← V.valuation_le_one_iff, map_div₀, div_le_one₀ hv]
      exact hmax x hx
    have hadj : ∀ y ∈ Algebra.adjoin D ((fun x => algebraMap D K x / algebraMap D K g) '' (G : Set D)),
        ι y ∈ V := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨x, hx, rfl⟩ := hx
        exact hdiv x hx
      | algebraMap d => rw [hι]; exact hC d
      | add x y _ _ hx hy => rw [map_add]; exact V.add_mem _ _ hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact V.mul_mem _ _ hx hy
    let φ : (Algebra.adjoin D ((fun x => algebraMap D K x / algebraMap D K g) '' (G : Set D))) →+* V :=
      (ι.comp (algebraMap _ K)).codRestrict V fun y => hadj y.1 y.2
    have hint : IsIntegral V (ι (algebraMap D K a / algebraMap D K g ^ M)) :=
      IsIntegral.map_of_comp_eq φ ι (by ext; rfl) (hi g hg hgne)
    have hmem : ι (algebraMap D K a / algebraMap D K g ^ M) ∈ V := by
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
      rw [← hy]
      exact y.2
    have heq : ρ (monomial M a) = ι (algebraMap D K a / algebraMap D K g ^ M) * ρ (monomial 1 g) ^ M := by
      rw [map_div₀, map_pow, hι, hι, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (hinj g hgne)),
        ← map_pow ρ, ← map_pow ρ, ← map_mul, ← map_mul]
      congr 1
      rw [monomial_pow, ← C_pow, monomial_mul_C, C_mul_monomial, one_mul]
    change ρ (monomial M a) ∈ V
    rw [heq]
    exact V.mul_mem _ _ hmem (V.pow_mem (hT g hg) M)
  rw [iInf_valuationSubring_superset] at hall
  exact hall

end UniformisedCompactification.Cvx
end
end
