import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.Valuations
namespace ArtinSoluble.G.CyclotomicDerivative
open Matrix Charts
variable {σ ι ι' R R' O κ : Type} [CommRing R] [CommRing R'] [CommRing O] [Field κ] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {a : Finset ι → R} {t : ι → R} {q : ι}

theorem slope_empty (h : IsUnit (ev a t)) : slope a t ∅ = 1 := by
  rw [← ev_at_zero (slope a t), ev_slope, add_zero, Ring.inverse_mul_cancel _ h]

theorem slope_slope (h : IsUnit (ev a t)) (s : ι → R) : slope (slope a t) s = slope a (t + s) := ev_injective fun x => by
  simp only [ev_slope, Ring.mul_inverse_rev, add_assoc, mul_assoc, Ring.inverse_mul_cancel_left _ _ h.ringInverse]

theorem slope_part {f : ι' → ι} (hf : Function.Injective f) (a : Finset ι → R) (ht : ∀ i ∉ Set.range f, t i = 0) :
    slope (part f a) (t ∘ f) = part f (slope a t) := ev_injective fun x => by
  obtain ⟨y, rfl, hy⟩ : ∃ y : ι → R, y ∘ f = x ∧ ∀ i ∉ Set.range f, y i = 0 :=
    ⟨Function.extend f x 0, Function.extend_comp hf _ _, Function.extend_apply' _ _⟩
  rw [ev_slope, ev_part hf _ hy, ev_slope, ev_part hf _ ht, ← ev_part hf a (t := t + y) fun i hi => by simp [ht i hi, hy i hi]]; rfl

theorem ev_small {ε : R} (h : ε * ε = 0) (a : Finset ι → R) (u : ι → R) : ev a (fun i => ε * u i) = a ∅ + ε * ∑ i, u i * a {i} := by
  have : ∀ J : Finset ι, ∏ i ∈ J, ε * u i = (if J = ∅ then 1 else 0) + ∑ i, if J = {i} then ε * u i else 0 := fun J => by
    obtain rfl | n := J.eq_empty_or_nonempty
    · simp
    obtain ⟨i, rfl⟩ | n' := n.exists_eq_singleton_or_nontrivial
    · simp
    simp [n.ne_empty, n'.ne_singleton, Finset.prod_mul_distrib, pow_eq_zero_of_le (Finset.one_lt_card_iff_nontrivial.2 n') ((sq ε).trans h)]
  simp only [ev, this, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]; simp [mul_comm, mul_assoc]

theorem taylor {ε : R} (h : ε * ε = 0) (hu : IsUnit (ev a t)) {u : ι → R} (hq : u q = 0) :
    slope a (t + fun i => ε * u i) {q} = slope a t {q} + ε * ∑ y, u y * br (slope a t) y q := by
  rw [← slope_slope hu]
  have h1 := slope_empty hu
  generalize slope a t = b at h1
  have e : ∀ s, shift b s {q} = ev (fun J => if q ∉ J then b (insert q J) else 0) s := fun s => by
    simp only [ev, ite_mul, zero_mul, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have e' : ∑ y, u y * (if q ∉ ({y} : Finset ι) then b {q, y} else 0) = ∑ y, u y * br b y q + (∑ y, u y * b {y}) * b {q} := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain rfl | n := eq_or_ne q y
    · simp [hq]
    rw [if_pos (by simpa), br, Finset.pair_comm]; ring
  rw [slope, e, ev_small h, ev_small h, h1, e', Ring.inverse_mul_eq_iff_eq_mul _ _ _
    (IsNilpotent.isUnit_one_add ⟨2, by rw [mul_pow, sq, h, zero_mul]⟩), if_pos (by simp), insert_empty_eq]
  linear_combination -(∑ y, u y * b {y}) * (∑ y, u y * br b y q) * h

variable (T : ι → MvPowerSeries σ ℤ) (m : σ →₀ ℕ)

variable (R) in
noncomputable abbrev cast : ι → MvPowerSeries σ R := fun i => (T i).map (Int.castRingHom R)
noncomputable def ser (a : Finset ι → R) : Finset ι → MvPowerSeries σ R := slope (fun J => .C (a J)) (cast R T)
noncomputable def Φ (q : ι) (a : Finset ι → R) : R := (ser T a {q}).coeff m
noncomputable def Ψ (q : ι) (u : ι → ℤ) (a : Finset ι → R) : R := ∑ y, u y * (br (ser T a) y q).coeff m

variable {T m} {u : ι → ℤ}

theorem ser_zero (h : a ∅ = 1) : ser (σ := σ) 0 a = fun J => .C (a J) := by
  rw [ser, show cast R (0 : ι → MvPowerSeries σ ℤ) = 0 from funext fun _ => map_zero _, slope_zero (by simp [h])]

theorem Φ_zero (h : a ∅ = 1) : Φ (σ := σ) 0 0 q a = a {q} := by simp [Φ, ser_zero h]
theorem Ψ_zero (h : a ∅ = 1) : Ψ (σ := σ) 0 0 q u a = ∑ y, u y * br a y q := by simp [Ψ, ser_zero h, br]

theorem Φ_part {f : ι' → ι} (hf : Function.Injective f) (h : ∀ i ∉ Set.range f, T i = 0) (q) (a : Finset ι → R) :
    Φ (T ∘ f) m q (part f a) = Φ T m (f q) a := by
  have := congrFun (slope_part hf (fun J => MvPowerSeries.C (σ := σ) (a J)) (t := cast R T) fun i hi => by simp [cast, h i hi]) {q}
  rw [part, Finset.image_singleton] at this
  rw [Φ, Φ, ser, ser, ← this]; rfl

section
variable (hT : ∀ i, (T i).constantCoeff = 0)
include hT

theorem isUnit_ev (h : a ∅ = 1) : IsUnit (ev (fun J => .C (a J)) (cast R T)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_ev]
  simp [cast, hT, ← Pi.zero_def, ev_at_zero, h]

theorem map_Φ (j : R →+* R') (h : a ∅ = 1) : j (Φ T m q a) = Φ T m q fun J => j (a J) := by
  rw [Φ, ← MvPowerSeries.coeff_map, ser, map_slope _ (isUnit_ev hT h), Φ, ser]
  congr 2 <;> ext <;> simp [cast]

theorem exists_poly (m : σ →₀ ℕ) (q : ι) : ∃ P : MvPolynomial (Finset ι) ℤ, ∀ (R : Type) [CommRing R] (a : Finset ι → R), a ∅ = 1 →
    MvPolynomial.aeval a P = Φ T m q a :=
  ⟨Φ T m q fun J => if J = ∅ then 1 else .X J, fun R _ a h => by
    rw [← AlgHom.coe_toRingHom, map_Φ hT _ (by simp)]
    congr 1; ext J; split <;> simp [*]⟩

theorem Φ_add {z : σ} (hz : ∀ i, T i ∈ Subring.closure (MvPowerSeries.X '' {z}ᶜ)) (hm : m z = 0) (hq : u q = 0) (h : a ∅ = 1) :
    Φ (fun i => T i + .X z * (u i : MvPowerSeries σ ℤ)) (.single z 1 + m) q a = Ψ T m q u a := by
  classical
  have h1 : (.X z) ^ 2 ∣ ser (fun i => T i + .X z * (u i : MvPowerSeries σ ℤ)) a {q} - (ser T a {q} + .X z * ∑ y, .C (u y : R) * br (ser T a) y q) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    have e := Ideal.Quotient.mk_singleton_self ((.X z : MvPowerSeries σ R) ^ 2)
    generalize Ideal.Quotient.mk (Ideal.span {(.X z : MvPowerSeries σ R) ^ 2}) = j at e ⊢
    have := taylor (ε := j (.X z)) (by rw [← sq, ← map_pow, e]) (map_ev j _ (cast R T) ▸ (isUnit_ev hT h).map j) (u := fun i => u i) (q := q) (by simp [hq])
    simp only [map_add, map_mul, map_sum, br, map_sub, ser, map_slope j (isUnit_ev hT h), map_intCast] at this ⊢
    rw [← this, map_slope j (isUnit_ev (by simp [hT]) h)]
    congr 1; ext; simp [cast]
  let k := MvPowerSeries.rescale fun s => if s = z then (0 : R) else 1
  have km : ∀ n r, k (.monomial n r) = .monomial n ((n.prod fun s e => (if s = z then (0 : R) else 1) ^ e) * r) := fun n r => by
    ext n'; simp only [k, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_monomial]; split <;> simp [*]
  have h2 : k (ser T a {q}) = ser T a {q} := by
    rw [ser, map_slope k (isUnit_ev hT h)]
    congr 1 <;> funext i
    · simpa using km 0 (a i)
    refine RingHom.eqOn_set_closure (f := k.comp (MvPowerSeries.map _)) (g := MvPowerSeries.map _) ?_ (hz i)
    rintro _ ⟨s, hs : s ≠ z, rfl⟩
    simp [MvPowerSeries.X, km, hs]
  have := MvPowerSeries.X_pow_dvd_iff.1 h1 (.single z 1 + m) (by simp [hm])
  rw [map_sub, sub_eq_zero] at this
  rw [Φ, this, map_add, ← h2, MvPowerSeries.coeff_rescale, Finsupp.prod, Finset.prod_eq_zero (i := z) (by simp) (by simp),
    MvPowerSeries.X, MvPowerSeries.coeff_add_monomial_mul]
  simp only [zero_mul, zero_add, one_mul, map_sum, MvPowerSeries.coeff_C_mul, Ψ]

theorem Φ_slope {ε : R} (e : ε * ε = 0) (hq : u q = 0) (h : a ∅ = 1) :
    IsUnit (ev a fun i => ε * u i) ∧ Φ T m q (slope a fun i => ε * u i) = Φ T m q a + ε * Ψ T m q u a := by
  have un : IsUnit (ev a fun i => ε * u i) := by
    rw [ev_small e, h]; exact IsNilpotent.isUnit_one_add ⟨2, by rw [mul_pow, sq, e, zero_mul]⟩
  have un' := un.map (MvPowerSeries.C (σ := σ))
  simp only [Φ, Ψ, ser, map_slope _ un, map_ev, map_mul] at un' ⊢
  rw [slope_slope un', add_comm, taylor (by rw [← map_mul, e, map_zero]) (isUnit_ev hT h) (by simp [hq])]
  exact ⟨un, by simp only [map_add, map_sum, MvPowerSeries.coeff_C_mul]⟩

open Polynomial in
theorem Ψ_congr [Infinite κ] (red : O →+* κ) (surj : Function.Surjective red) (unit : ∀ x, red x ≠ 0 → IsUnit x) (j : O →+* R)
    (hq : u q = 0) (a : Bool → Finset ι → O) (h1 : ∀ b, a b ∅ = 1)
    (H : ∀ x : O, (∀ b, IsUnit (ev (a b) fun i => x * u i)) →
      j (Φ T m q (slope (a true) fun i => x * u i)) = j (Φ T m q (slope (a false) fun i => x * u i))) :
    j (Ψ T m q u (a true)) = j (Ψ T m q u (a false)) := by
  obtain ⟨d, hd⟩ : ∃ d : O[X], ∀ (S : Type) [CommRing S] (φ : O[X] →+* S),
      IsUnit (φ d) ↔ ∀ b, IsUnit (ev (fun J => φ (C (a b J))) fun i => φ X * u i) :=
    ⟨∏ b, ev (fun J => C (a b J)) fun i => X * (u i : O[X]), fun S _ φ => by simp only [map_prod, IsUnit.prod_univ_iff, map_ev, map_mul, map_intCast]⟩
  let E {S : Type} [CommRing S] (φ : O[X] →+* S) (b) := Φ T m q (slope (fun J => φ (C (a b J))) fun i => φ X * u i)
  have nat {S S' : Type} [CommRing S] [CommRing S'] (φ : O[X] →+* S) (g : S →+* S') (h : IsUnit (φ d)) (b) : g (E φ b) = E (g.comp φ) b := by
    simp only [E, map_Φ hT g (slope_empty ((hd _ φ).1 h b)), map_slope g ((hd _ φ).1 h b), map_mul, map_intCast, RingHom.comp_apply]
  obtain ⟨N, hN⟩ : ∃ N : O[X], ∀ (S : Type) [CommRing S] (φ : O[X] →+* S), IsUnit (φ d) → (E φ true = E φ false ↔ φ N = 0) := by
    obtain ⟨n, N, e⟩ := IsLocalization.Away.surj d (E (algebraMap _ (Localization.Away d)) true - E (algebraMap _ _) false)
    refine ⟨N, fun S _ φ h => ?_⟩
    have := congrArg (IsLocalization.Away.lift d h) e
    simp only [map_mul, map_sub, map_pow, nat (S := Localization.Away d) _ _ (IsLocalization.Away.algebraMap_isUnit d),
      IsLocalization.Away.lift_comp, IsLocalization.Away.lift_eq] at this
    rw [← this, (h.pow n).mul_left_eq_zero, sub_eq_zero]
  have N0 : N.map j = 0 := by
    by_contra n
    have := Nontrivial.of_polynomial_ne n
    have d0 : d.map red ≠ 0 := fun e => ((hd κ (eval₂RingHom red 0)).2 fun b => by simp [← Pi.zero_def, ev_at_zero, h1]).ne_zero
      (by rw [coe_eval₂RingHom, ← eval_map, e, eval_zero])
    obtain ⟨s, hs, c⟩ := (finite_setOf_isRoot d0).infinite_compl.exists_subset_card_eq ((N.map j).natDegree + 1)
    choose x hx using surj
    refine (monic_prod_X_sub_C (fun y => j (x y)) s).not_dvd_of_natDegree_lt n (by simp [c]) (Finset.prod_dvd_of_coprime
      (fun y _ y' _ e => isCoprime_X_sub_C_of_isUnit_sub ?_) fun y hy => dvd_iff_isRoot.2 ?_)
    · rw [← map_sub]; exact (unit _ (by simpa [hx, sub_eq_zero])).map j
    have un : IsUnit (evalRingHom (x y) d) := unit _ (by rw [coe_evalRingHom, ← eval_map_apply, hx]; exact hs hy)
    refine (eval_map_apply _ _).trans ((hN R (j.comp (evalRingHom (x y))) (un.map j)).1 ?_)
    rw [← nat _ _ un, ← nat _ _ un]
    simpa [E] using H (x y) fun b => by simpa using (hd _ _).1 un b
  let i := algebraMap R (DualNumber R)
  have key (b) := Φ_slope (m := m) hT (DualNumber.eps_mul_eps (R := R)) hq (a := fun J => (i.comp j) (a b J)) (by simp [h1])
  have := (hN _ (eval₂RingHom (i.comp j) DualNumber.eps) ((hd _ _).2 fun b => by simpa using (key b).1)).2 (by simp [← eval₂_map, N0])
  have mΨ (g : O →+* DualNumber R) (b) : Ψ T m q u (fun J => g (a b J)) = g (Ψ T m q u (a b)) := by
    have : ∀ i, MvPowerSeries.map g (cast O T i) = cast _ T i := fun i => MvPowerSeries.ext fun _ => by simp [cast]
    simp only [Ψ, map_sum, map_mul, map_intCast, ← MvPowerSeries.coeff_map]
    simp only [br, map_sub, map_mul, ser, map_slope _ (isUnit_ev hT (h1 b)), MvPowerSeries.map_C, this]
  simp only [E, coe_eval₂RingHom, eval₂_C, eval₂_X, (key _).2, mΨ, ← map_Φ hT _ (h1 _)] at this
  simpa [i, TrivSqZeroExt.algebraMap_eq_inl] using congrArg TrivSqZeroExt.snd this

end

theorem exists_path {c : ι → ι} (hc : Function.Involutive c) (hq : c q = q) (Z : Finset ι) (hZ : ∀ i ∈ Z, c i ∉ Z)
    (ht : ∀ i, t (c i) = -t i) : ∃ G₀ G₁ : Matrix ι ι ℤ, (∀ i j, G₀ (c j) (c i) = -G₀ i j) ∧ (∀ i j, G₁ (c j) (c i) = G₁ i j) ∧
      ∀ (ε : R) (G : Matrix ι ι R), ε * ε = 0 → (∀ i j, G i j = G₀ i j + ε * G₁ i j) → IsUnit (ev (pminor G) t) →
        slope (pminor G) t {q} = ε * (2 * ∏ i ∈ Z, t i) := by
  have qZ : q ∉ Z := fun h => hZ q h (hq.symm ▸ h)
  obtain ⟨x, pr, k, xq, x0, xZ, -, xk⟩ : ∃ (x : ι → R) (pr : ι → ι) (k : ι), x q = 1 ∧ (∀ i ∉ insert q Z, x i = 0) ∧
      (∀ i ∈ Z, pr i ∈ insert q Z ∧ x i = t i * x (pr i)) ∧ k ∈ insert q Z ∧ x k = ∏ i ∈ Z, t i := by
    clear hZ ht hq hc
    induction Z using Finset.induction_on with
    | empty => exact ⟨Pi.single q 1, id, q, by simp +contextual⟩
    | insert z Z hz ih =>
      obtain ⟨x, pr, k, xq, x0, xZ, hk, xk⟩ := ih (by grind)
      refine ⟨fun i => if i = z then t z * x k else x i, fun i => if i = z then k else pr i, z, by grind, by grind, fun i hi => ?_,
        by simp, by simp [hz, xk]⟩
      have := xZ i
      clear xZ x0 ih xk; grind
  let N (i j) : ℤ := if j = pr i then if i ∈ Z then 1 else 0 else 0
  let E (i j) : ℤ := if j = k then if i = q then 1 else 0 else 0
  refine ⟨fun i j => N (c j) (c i) - N i j, fun i j => E i j + E (c j) (c i), by simp [hc _], by simp [hc _, add_comm], fun ε G e hG un => ?_⟩
  let A : Matrix ι ι R := of fun i j => (N (c j) (c i) : R) - N i j
  let B : Matrix ι ι R := of fun i j => (E i j : R) + E (c j) (c i)
  replace hG : G = A + ε • B := by ext; simp [hG, A, B]
  have Ax : ∀ i, (A *ᵥ x) i = -if i ∈ Z then x (pr i) else 0 := fun i => by
    have : ∀ j, N (c j) (c i) * x j = 0 := fun j => by
      by_cases h : c j ∈ Z
      · rw [x0 j (by rw [Finset.mem_insert]; rintro (rfl | a); exacts [qZ (hq ▸ h), hZ j a h]), mul_zero]
      · simp [N, h]
    simp only [mulVec, dotProduct, A, of_apply, sub_mul, this]; simp [N]
  have r : ∀ i, x i + t i * (A *ᵥ x) i = if i = q then 1 else 0 := fun i => by
    rw [Ax]; have := xZ i; have := x0 i; clear Ax xZ x0 ht hZ; grind
  have yA : ∀ i, ((x ∘ c) ᵥ* A) i = -(A *ᵥ x) (c i) := fun i => by
    simp only [mulVec, vecMul, dotProduct, ← Finset.sum_neg_distrib]
    exact Fintype.sum_bijective c hc.bijective _ _ fun j => by simp [A, hc _]; ring
  have right : x + (diagonal t * A) *ᵥ x = Pi.single q 1 := by
    ext i; simpa [← mulVec_mulVec, mulVec_diagonal, Pi.single_apply] using r i
  have left : (x ∘ c) ᵥ* (1 + A * diagonal t) = Pi.single q 1 := by
    ext i; simpa [vecMul_add, ← vecMul_vecMul, vecMul_diagonal, yA, Pi.single_apply, hc.eq_iff, hq, ht, mul_comm] using r (c i)
  have val : (x ∘ c) ⬝ᵥ B *ᵥ x = 2 * x k := by
    simp [mulVec, dotProduct, B, E, hc.eq_iff, add_mul, mul_add, Finset.sum_add_distrib, hq, hc _, xq, two_mul]
  have zero : (x ∘ c) ⬝ᵥ A *ᵥ Pi.single q 1 = 0 := by rw [dotProduct_mulVec]; simp [yA, Ax, hq, qZ]
  clear_value A B
  rw [slope_pminor un, principalMinor_singleton]
  rw [ev_pminor] at un
  have h1 : (1 + diagonal t * G) *ᵥ (ε • x) = ε • Pi.single q 1 := by
    simp [← right, hG, mul_add, add_mulVec, mulVec_smul, smul_mulVec, smul_smul, e]
  have h2 : (1 + A * diagonal t) * G = A * (1 + diagonal t * G) + ε • B := by
    rw [eq_sub_of_add_eq' hG.symm]; noncomm_ring
  calc _ = (x ∘ c) ⬝ᵥ ((1 + A * diagonal t) * matrixResolventSlope G t) *ᵥ Pi.single q 1 := by rw [← mulVec_mulVec, dotProduct_mulVec, left]; simp
    _ = _ := by
      rw [matrixResolventSlope, ← mul_assoc, h2, add_mul, mul_nonsing_inv_cancel_right _ _ un, add_mulVec, dotProduct_add, zero, smul_mul_assoc, smul_mulVec,
        ← mulVec_smul, ← h1, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ un, mulVec_smul, dotProduct_smul, val, xk]
      simp

open MvPolynomial in
theorem exists_deriv (P : MvPolynomial σ ℤ) : ∃ P' : MvPolynomial (σ ⊕ σ) ℤ, ∀ (R : Type) [CommRing R] (x y : σ → R) (ε : R),
    ∃ z, aeval (fun s => x s + ε * y s) P = aeval x P + ε * (aeval (Sum.elim x y) P' + ε * z) := by
  induction P using MvPolynomial.induction_on with
  | C n => exact ⟨0, fun _ _ _ _ _ => ⟨0, by simp⟩⟩
  | add P Q a b =>
    obtain ⟨⟨P', a⟩, Q', b⟩ := And.intro a b
    refine ⟨P' + Q', fun R _ x y ε => ?_⟩
    obtain ⟨⟨z, a⟩, z', b⟩ := And.intro (a R x y ε) (b R x y ε)
    exact ⟨z + z', by simp only [map_add, a, b]; ring⟩
  | mul_X P s a =>
    obtain ⟨P', a⟩ := a
    refine ⟨P' * X (.inl s) + rename .inl P * X (.inr s), fun R _ x y ε => ?_⟩
    obtain ⟨z, a⟩ := a R x y ε
    exact ⟨z * (x s + ε * y s) + aeval (Sum.elim x y) P' * y s, by simp [a, aeval_rename]; ring⟩

theorem base (hT : ∀ i, (T i).constantCoeff = 0) {c : ι → ι} (hc : Function.Involutive c) (hq : c q = q) (Z : Finset ι)
    (hZ : ∀ i ∈ Z, c i ∉ Z) (ht : ∀ i, T (c i) = -T i) (hm : (∏ i ∈ Z, T i).coeff m = 1) (red : O →+* κ) (h2 : (2 : κ) ≠ 0)
    (unit : ∀ x, red x ≠ 0 → IsUnit x) {ϖ : O} (hϖ : red ϖ = 0) {A A' a : Finset ι → O} (h1 : A ∅ = 1) (h1' : A' ∅ = 1)
    (hA : ∀ J, A' J = A J + ϖ * a J)
    (s : ∀ G : Matrix ι ι (DualNumber κ), (∀ i j, (G (c j) (c i)).fst = -(G i j).fst ∧ (G (c j) (c i)).snd = (G i j).snd) →
      Spec (Sum.elim (fun J => red (A J)) fun J => red (a J)) (Sum.elim (fun J => (pminor G J).fst) fun J => (pminor G J).snd)) :
    Φ T m q A' - Φ T m q A ∣ ϖ := by
  obtain ⟨G₀, G₁, g0, g1, val⟩ := exists_path (t := cast (DualNumber κ) T) hc hq Z hZ (by simp [cast, ht])
  let G : Matrix ι ι (DualNumber κ) := of fun i j => G₀ i j + DualNumber.eps (R := κ) * G₁ i j
  have mp : pminor (G.map (MvPowerSeries.C (σ := σ))) = fun J => .C (pminor G J) := funext (principalMinor_map₂ _ G)
  replace val : Φ T m q (pminor G) = DualNumber.eps * (1 + 1) := by
    rw [Φ, ser, ← mp, val (.C DualNumber.eps) _ (by rw [← map_mul]; simp) (by simp [G]) (mp ▸ isUnit_ev hT (pminor_empty G)),
      MvPowerSeries.coeff_C_mul, two_mul, map_add, ← map_prod, MvPowerSeries.coeff_map, hm, map_one]
  obtain ⟨P, hP⟩ := exists_poly hT m q
  obtain ⟨P', hP'⟩ := exists_deriv P
  obtain ⟨z, e⟩ := hP' O A a ϖ
  rw [← hP _ _ h1, ← hP _ _ h1', funext hA, e, add_sub_cancel_left]
  refine (unit _ fun n => h2 ?_).mul_right_dvd.2 dvd_rfl
  rw [map_add, map_mul, hϖ, zero_mul, add_zero, Gauge.map_aeval, ← Function.comp_def, Sum.comp_elim] at n
  replace n := s G (by simp [G, g0, g1]) P' n
  have key : ∀ (S : Type) [CommRing S] (i : κ →+* S) (ε : S) (b : Finset ι → S), ε * ε = 0 → b ∅ = 1 →
      (∀ J, b J = i (pminor G J).fst + ε * i (pminor G J).snd) → ∃ x, Φ T m q b = i x := fun S _ i ε b ee b1 hb => by
    obtain ⟨z, e⟩ := hP' S (i ∘ fun J => (pminor G J).fst) (i ∘ fun J => (pminor G J).snd) ε
    rw [← Sum.comp_elim] at e
    simp only [Function.comp_def, ← hb, ← Gauge.map_aeval, n, hP _ _ b1] at e
    rw [map_zero, zero_add, ← mul_assoc, ee, zero_mul, add_zero] at e
    exact ⟨_, e⟩
  obtain ⟨x, e⟩ := key _ (TrivSqZeroExt.inlHom κ κ) _ _ DualNumber.eps_mul_eps (pminor_empty G) fun J => by ext <;> simp
  rw [← one_add_one_eq_two]
  simpa using congrArg TrivSqZeroExt.snd (val.symm.trans e)

end ArtinSoluble.G.CyclotomicDerivative
