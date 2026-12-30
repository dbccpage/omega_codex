import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.NormalFaces.RelativelyPerfect
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YNice
open IsLocalRing ArtinSoluble nonZeroDivisors

theorem exists_dual {A M : Type} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.IsTorsionFree A M] (P : Ideal A) [P.IsPrime] [IsPrincipalIdealRing (Localization.AtPrime P)] :
    ∃ s ∉ P, ∃ (r : ℕ) (β : Fin r → M) (h : Fin r → M →ₗ[A] A), ∀ m, s • m = ∑ j, h j m • β j := by
  classical
  let S := P.primeCompl
  let L := Localization.AtPrime P
  let M' := LocalizedModule S M
  let ι : M →ₗ[A] M' := LocalizedModule.mkLinearMap S M
  have hinj : Function.Injective ι := fun x y hxy => by
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists S ι).1 hxy
    have : (c : A) ≠ 0 := fun h0 => c.2 (h0 ▸ P.zero_mem)
    exact smul_right_injective M this hc
  have : Module.Finite L M' := Module.Finite.of_isLocalizedModule S ι
  have : Module.IsTorsionFree L M' := IsLocalizedModule.isTorsionFree (A := L) ι S
  have : Module.Free L M' := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis L M'
  choose bs hbs using fun j => IsLocalizedModule.surj S ι (b j)
  let g : Fin (Module.finrank L M') → M →ₗ[A] L := fun j =>
    (IsLocalization.mk' L (1 : A) (bs j).2) • ((b.coord j).restrictScalars A).comp ι
  obtain ⟨gen, hgen⟩ := Module.Finite.fg_top (R := A) (M := M)
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples S
    (gen ×ˢ (Finset.univ : Finset (Fin (Module.finrank L M')))) fun q => g q.2 q.1
  have hint : ∀ j m, ∃ a : A, algebraMap A L a = (t : A) • g j m := by
    intro j m
    have hm : m ∈ Submodule.span A (gen : Set M) := hgen ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem x hx => exact ht (x, j) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨c, hc⟩ := hy
      exact ⟨a + c, by rw [map_add, map_add, smul_add, ha, hc]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c * a, by rw [map_mul, ha, map_smul, smul_comm, Algebra.smul_def c]⟩
  choose h hh using hint
  have linj : Function.Injective (algebraMap A L) := IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
  refine ⟨t, t.2, _, fun j => (bs j).1, fun j =>
    { toFun := h j
      map_add' := fun x y => linj (by simp [hh, smul_add])
      map_smul' := fun c x => linj (by rw [hh, map_smul, smul_comm, ← hh, Algebra.smul_def]; simp) }, fun m => hinj ?_⟩
  rw [map_smul, map_sum]
  conv_lhs => rw [← b.sum_repr (ι m), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ι (bs j).1 = algebraMap A L ((bs j).2 : A) • b j := by
    rw [← hbs j, algebraMap_smul]; rfl
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul]
  rw [e, ← algebraMap_smul L (h j m), smul_smul, hh]
  simp only [g, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply, Module.Basis.coord_apply]
  rw [← smul_assoc]
  congr 1
  rw [smul_eq_mul, Algebra.smul_def, Algebra.smul_def]
  have e1 := IsLocalization.mk'_spec L (1 : A) (bs j).2
  rw [map_one] at e1
  linear_combination -(algebraMap A L (t : A) * b.repr (ι m) j) * e1

variable (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CharP A p] [IsDomain A]

theorem isTorsionFree_Fr : Module.IsTorsionFree A (Fr p A) where
  isSMulRegular x hx a b h := by
    obtain ⟨a, rfl⟩ := (toFr p).surjective a
    obtain ⟨b, rfl⟩ := (toFr p).surjective b
    simp only [smul_toFr, EmbeddingLike.apply_eq_iff_eq] at h
    exact congrArg _ (mul_left_cancel₀ (pow_ne_zero _ hx.ne_zero) h)

theorem principal_of_height_le_one [IsNoetherianRing A] [IsIntegrallyClosed A] (P : Ideal A) [P.IsPrime] (hP : P.height ≤ 1) :
    IsPrincipalIdealRing (Localization.AtPrime P) := by
  rcases eq_or_lt_of_le hP with h1 | h0
  · have := CA.isDiscreteValuationRing_of_height_one P h1
    infer_instance
  · have hb : P = ⊥ := Ideal.height_eq_zero_iff_eq_bot.1 (ENat.lt_one_iff_eq_zero.1 h0)
    have : IsField (Localization.AtPrime P) := by
      rw [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_eq_bot_iff_le_ker]
      exact hb.le.trans bot_le
    let := this.toField
    infer_instance

theorem split [IsNoetherianRing A] [IsIntegrallyClosed A] (hA : (frobenius A p).Finite) (P : Ideal A) [P.IsPrime]
    (hP : P.height ≤ 1) : ∃ s ∉ P, ∃ (r : ℕ) (β : Fin r → A) (h : Fin r → Fr p A →ₗ[A] A),
      ∀ m, s ^ p * m = ∑ j, h j (toFr p m) ^ p * β j := by
  have := finite_Fr p hA
  have := isTorsionFree_Fr p (A := A)
  have := principal_of_height_le_one P hP
  obtain ⟨s, hs, r, β, h, e⟩ := exists_dual (M := Fr p A) P
  refine ⟨s, hs, r, fun j => (toFr p).symm (β j), h, fun m => ?_⟩
  have := congrArg (toFr p).symm (e (toFr p m))
  rw [smul_toFr, AddEquiv.symm_apply_apply, map_sum] at this
  exact this

variable [IsNoetherianRing A] [IsIntegrallyClosed A] [CommRing B] [CharP B p] [IsNoetherianRing B] [Algebra A B]
  [Module.Flat A B]

omit [IsNoetherianRing A] [IsNoetherianRing B] [IsIntegrallyClosed A] [CharP A p] [CharP B p] [Fact p.Prime] in
theorem mul_algebraMap_eq_zero {a : A} (ha : a ≠ 0) {y : B} (h : algebraMap A B a * y = 0) : y = 0 := by
  simpa using FlatColon.prime (C := B) (I := (⊥ : Ideal A)) Ideal.isPrime_bot (a := a) (by simpa using ha) (y := y) (by simpa using h)

variable (hi : Function.Injective (relPhi p (A := A) (B := B))) (hs : Function.Surjective (relPhi p (A := A) (B := B)))
  (hA : (frobenius A p).Finite)

include hi hA in
omit [IsNoetherianRing B] in
theorem isReduced : IsReduced B := by
  have key : ∀ b : B, b ^ p = 0 → b = 0 := fun b hb => by
    have : (⊥ : Ideal A).height ≤ 1 := by simp [Ideal.height_bot]
    obtain ⟨s, hs0, r, β, h, e⟩ := split p hA ⊥ this
    obtain ⟨j, hj⟩ : ∃ j, h j (toFr p 1) ≠ 0 := by
      by_contra! hc
      have := e 1
      simp [hc, zero_pow (Fact.out : p.Prime).ne_zero] at this
      exact hs0 (by simpa [(Fact.out : p.Prime).ne_zero] using this)
    have := relation_of_injective p hi (h j) ![b] ![1] (by simp [hb])
    simp at this
    exact mul_algebraMap_eq_zero hj (by rwa [mul_comm] at this)
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  have hk : ∀ (k : ℕ) (y : B), y ^ p ^ k = 0 → y = 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun y hy => ih y (key _ (by rwa [← pow_mul, ← pow_succ]))
  exact hk n x (pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hn)

omit [IsNoetherianRing B] [CharP A p] [CharP B p] [Fact p.Prime] in
theorem height_le_one {a y : B} (reg : a ∈ B⁰) {Q : Ideal B} [Q.IsPrime] (e : ∀ q, q ∈ Q ↔ a ∣ q * y) :
    (Q.comap (algebraMap A B)).height ≤ 1 := by
  set P := Q.comap (algebraMap A B)
  rcases eq_or_ne P ⊥ with h | h
  · simp [h, Ideal.height_bot]
  obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨P', ass, le⟩ : ∃ P' ∈ associatedPrimes A (A ⧸ Ideal.span {u}), P ≤ P' := by
    refine (P.subset_union_prime_finite (associatedPrimes.finite ..) (f := id) 0 0 fun _ h _ _ => h.1).1 fun v hv =>
      (biUnion_associatedPrimes_eq_zero_divisors A (A ⧸ Ideal.span {u})).ge (by_contra fun n => ?_)
    obtain ⟨y₁, h₁⟩ := (e _).1 hu
    obtain ⟨y₂, h₂⟩ := (e _).1 hv
    have := FlatColon.mem (C := B) (I := .span {u}) (J := .span {u}) (a := v) (y := y₁) fun x m => by_contra fun k =>
      n ⟨Ideal.Quotient.mk _ x, mt Ideal.Quotient.eq_zero_iff_mem.1 k, Ideal.Quotient.eq_zero_iff_mem.2 m⟩
    simp only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this
    obtain ⟨z, rfl⟩ := this ⟨y₂, sub_eq_zero.1 (reg.2 _ (by linear_combination algebraMap A B u * h₂ - algebraMap A B v * h₁))⟩
    have := mul_algebraMap_eq_zero (B := B) u0 (y := 1 * y - a * z) (by linear_combination h₁)
    exact (inferInstance : Q.IsPrime).one_notMem ((e 1).2 ⟨z, sub_eq_zero.1 this⟩)
  exact (Ideal.height_mono le).trans (CA.height_of_isAssociatedPrime u0 ass).le

include hi hs hA in
theorem dvd_of_dvd_pow {a b c : B} (reg : a ∈ B⁰) (regc : c ∈ B⁰) (hd : ∀ n, a ^ n ∣ c * b ^ n) : a ∣ b := by
  classical
  by_contra nd
  obtain ⟨Q, ass, le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B _ (mt (Ideal.Quotient.eq_zero_iff_dvd a b).1 nd)
  have hQ : Q.IsPrime := ass.isPrime
  obtain ⟨_, y, ey⟩ := isAssociatedPrime_iff.1 ass
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have E (q y : B) : q ∈ (⊥ : Submodule B (B ⧸ Ideal.span {a})).colon {Ideal.Quotient.mk _ y} ↔ a ∣ q * y :=
    Submodule.mem_colon_singleton.trans (Ideal.Quotient.eq_zero_iff_dvd a (q * y))
  have hP := height_le_one (A := A) reg (Q := Q) (y := y) fun q => by rw [ey, E]
  obtain ⟨s, hsP, r, β, h, he⟩ := split p hA _ hP
  let C := Localization.AtPrime Q
  have hsC : IsUnit (algebraMap B C (algebraMap A B s)) := IsLocalization.map_units C (⟨_, hsP⟩ : Q.primeCompl)
  have main : ∀ (k : ℕ) (c : B), a ^ p ^ k ∣ c * b ^ p ^ k → algebraMap B C c ∈ maximalIdeal C ^ p ^ k := by
    intro k
    induction k with
    | zero =>
      intro c hc
      rw [pow_zero, pow_one, pow_one] at hc
      rw [pow_zero, pow_one]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff C Q c).2 (le ((E c b).2 hc))
    | succ k ih =>
      intro c ⟨d, hd⟩
      rw [pow_succ, pow_mul, pow_mul] at hd
      set a' := a ^ p ^ k
      set b' := b ^ p ^ k
      obtain ⟨rc, w, γ, hc⟩ := exists_expansion p hs c
      obtain ⟨rd, v, δ, hdd⟩ := exists_expansion p hs (-d)
      let H : Fin r → B := fun j => ∑ i, w i * algebraMap A B (h j (toFr p (γ i)))
      have hH : ∀ j, a' ∣ H j * b' := fun j => by
        have h0 := relation_of_injective p hi (h j) (Fin.append (fun i => b' * w i) (fun i => a' * v i)) (Fin.append γ δ) (by
          simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_pow, mul_assoc, ← Finset.mul_sum, ← hc, ← hdd]
          linear_combination hd)
        simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_assoc, ← Finset.mul_sum] at h0
        exact ⟨-∑ i, v i * algebraMap A B (h j (toFr p (δ i))), by linear_combination h0⟩
      have hsc : algebraMap A B s ^ p * c = ∑ j, H j ^ p * algebraMap A B (β j) := by
        simp only [hc, H, sum_pow_char, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, ← map_pow, ← map_mul, he (γ i), map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, mul_pow, mul_assoc]
      have := congrArg (algebraMap B C) hsc
      rw [map_mul, map_pow, map_sum] at this
      rw [← (hsC.pow p).unit.inv_mul_cancel_left (algebraMap B C c)]
      refine Ideal.mul_mem_left _ _ ?_
      rw [IsUnit.unit_spec, this]
      refine sum_mem fun j _ => ?_
      rw [map_mul, map_pow, pow_succ, pow_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (ih _ (hH j)) p)
  have h0 : algebraMap B C c = 0 := by
    have h1 : algebraMap B C c ∈ ⨅ n, maximalIdeal C ^ n := Submodule.mem_iInf _ |>.2 fun n =>
      Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (main n c (hd _))
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal C).ne_top, Ideal.mem_bot] at h1
  obtain ⟨⟨m, hm⟩, hmc⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl C c).1 h0
  exact hm (by rw [show m = 0 from regc.2 _ hmc]; exact Q.zero_mem)

include hi hs hA in
theorem normal_of_relPerfect [IsLocalRing B] : IsDomain B ∧ IsIntegrallyClosed B := by
  have := isReduced p hi hA
  have : NoZeroDivisors B := ⟨fun {u v} z => by
    by_contra hne
    obtain ⟨hu, hv⟩ := not_or.1 hne
    obtain ⟨a, m, reg⟩ : ∃ a ∈ Ideal.span {u} ⊔ LinearMap.ker (LinearMap.toSpanSingleton B B u), a ∈ B⁰ := by
      by_contra! n
      obtain ⟨z, m, ne⟩ := SetLike.exists_of_lt (Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors (Set.disjoint_left.2 n))
      have h : ∀ a ∈ Ideal.span {u} ⊔ LinearMap.ker (LinearMap.toSpanSingleton B B u), z * a = 0 :=
        fun a ha => congrArg Subtype.val (Module.mem_annihilator.1 m ⟨a, ha⟩)
      exact ne (IsReduced.eq_zero z ⟨2, (sq z).trans (h z (Ideal.mem_sup_right
        (h u (Ideal.mem_sup_left (Ideal.mem_span_singleton_self u)))))⟩)
    obtain ⟨c, x, (hx : x * u = 0), rfl⟩ := Ideal.mem_span_singleton_sup.1 m
    obtain ⟨e, he⟩ : c * u + x ∣ x := dvd_of_dvd_pow p hi hs hA reg reg fun n => by
      have hxx : ∀ n, (c * u + x) ^ n * x = x ^ n * x := fun n => by
        induction n with
        | zero => simp
        | succ n ih => linear_combination (c * u + x) * ih + c * x ^ n * hx
      cases n with
      | zero => simp
      | succ n => exact ⟨x, by linear_combination -(hxx (n + 1)) + c * x ^ n * hx⟩
    exact (isUnit_or_isUnit_one_sub_self e).elim (fun i => hu (i.mul_right_eq_zero.1 (reg.2 _ (by linear_combination hx - u * he))))
      fun i => hv (i.mul_right_eq_zero.1 (reg.2 _ (by linear_combination v * he + c * z)))⟩
  have := NoZeroDivisors.to_isDomain B
  refine ⟨this, (isIntegrallyClosed_iff (FractionRing B)).2 fun {z} i => ?_⟩
  obtain ⟨b, a, reg, rfl⟩ := IsFractionRing.div_surjective (A := B) z
  have a0 := nonZeroDivisors.ne_zero reg
  obtain ⟨c, c0, d⟩ := (CA.isIntegral_div_iff a0 b).1 i
  obtain ⟨e, rfl⟩ := dvd_of_dvd_pow p hi hs hA reg (mem_nonZeroDivisors_of_ne_zero c0) d
  exact ⟨e, by simp [a0]⟩

end ArtinAllFieldsProofs.YNice
