import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.Counting.Part02
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.Counting.CardinalityInequality

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.H
open NumberField ProPGrothendieck.MeasureValuedCocycles Finset
open scoped Pointwise
variable {l : ℕ} [hl : Fact l.Prime] {K : Type} [Field K] [NumberField K]
open Classical in
def xo (l : ℕ) (T : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : T → ZMod l := (om (fun v => Multiplicative.ofAdd fun q : T => if v = q then (1 : ZMod l) else 0) I).toAdd
def xf (T : Finset (Ideal (𝓞 K))) (d : Ideal (𝓞 K) → Multiplicative (ZMod l)) : (T → ZMod l) →+ ZMod l := .mk' (fun v => ∑ q, v q * (d q).toAdd) fun _ _ => by simp [add_mul, sum_add_distrib]
omit [NumberField K] in
theorem apply_eq_of_xf_eq {T : Finset (Ideal (𝓞 K))} {d d' : Ideal (𝓞 K) → Multiplicative (ZMod l)} (h : xf T d = xf T d') : ∀ q ∈ T, d q = d' q := fun q o => by
  classical
  simpa [xf, Pi.single_apply] using DFunLike.congr_fun h (Pi.single ⟨q, o⟩ 1)
theorem xf_xo_eq_om {T : Finset (Ideal (𝓞 K))} {d : Ideal (𝓞 K) → Multiplicative (ZMod l)} {I : Ideal (𝓞 K)} (h : ∀ v, v.IsMaximal → I ≤ v → v ∈ T ∨ d v = 1) : xf T d (xo l T I) = (om d I).toAdd := by
  classical
  refine congrArg Multiplicative.toAdd ((idealExtension_map (xf T d).toMultiplicative _ I).symm.trans (om_congr_of_isMaximal fun v m o => ?_))
  show Multiplicative.ofAdd (∑ q : T, (if v = q then 1 else 0) * (d q).toAdd) = d v
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_coe_sort T fun q => if v = q then (d q).toAdd else 0, sum_ite_eq]
  split_ifs with n
  · rfl
  · exact ((h v m o).resolve_left n).symm
theorem xo_span_prod_pow {ι : Type} [Fintype ι] (T : Finset (Ideal (𝓞 K))) {x : ι → 𝓞 K} (h : ∀ i, x i ≠ 0) (a : ι → ℕ) : xo l T (Ideal.span {∏ i, x i ^ a i}) = ∑ i, a i • xo l T (Ideal.span {x i}) := by
  simp only [xo, om_span_prod_pow _ _ h, toAdd_prod, toAdd_pow]
variable {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {ζ : 𝓞 K} (z : IsPrimitiveRoot ζ l)
include z
theorem exists_character_stabilizer_le_ker (x : 𝓞 K) (x0 : x ≠ 0) : ∃ (r : 𝓞 Ω) (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod l)), r ^ l = algebraMap _ _ x ∧ (∀ g, g • r = algebraMap _ _ ζ ^ (ψ g).toAdd.val * r) ∧
    (∀ T : Finset (Ideal (𝓞 K)), (∀ v, v.IsMaximal → x ∈ v → v ∈ T ∨ (l : 𝓞 K) ∈ v) → xo l T (Ideal.span {x}) = 0 → ψ ∈ X0 l K Ω) ∧
    ∀ y : 𝓞 K, (l : 𝓞 K) ^ 3 ∣ x * y ^ l - 1 → ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (l : 𝓞 Ω) ∈ w → MulAction.stabilizer _ w ≤ ψ.ker := by
  classical
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have := gal_comm K Ω
  have i := FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 Ω)
  have z' := z.map_of_injective i
  have rt : ∀ e : 𝓞 K, ∃ r : 𝓞 Ω, r ^ l = algebraMap _ _ e := fun e => by
    obtain ⟨r, h⟩ := IsAlgClosed.exists_pow_nat_eq ((algebraMap (𝓞 K) (𝓞 Ω) e : 𝓞 Ω) : Ω) hl.out.pos
    exact ⟨⟨r, .of_pow hl.out.pos (h ▸ RingOfIntegers.isIntegral_coe _)⟩, RingOfIntegers.ext ((map_pow (algebraMap (𝓞 Ω) Ω) _ l).trans h)⟩
  have eq : ∀ a b : 𝓞 Ω, a ^ l = b ^ l → ∃ j < l, a = algebraMap _ _ ζ ^ j * b := fun a b h => by
    have := congrArg (Polynomial.eval a) (X_pow_sub_C_eq_prod z' hl.out.pos h.symm)
    simpa [Polynomial.eval_prod, prod_eq_zero_iff, sub_eq_zero] using this.symm
  obtain ⟨r, e⟩ := rt x
  have r0 : r ≠ 0 := fun h => x0 (i (by rw [← e, h, zero_pow hl.out.ne_zero, map_zero]))
  choose j j1 j2 using fun g : Ω ≃ₐ[K] Ω => eq (g • r) r (by rw [← smul_pow', e, smul_algebraMap])
  let ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod l) := .mk' (fun g => .ofAdd (j g)) fun g h => by
    rw [← ofAdd_add, ← Nat.cast_add]
    refine congrArg _ ((ZMod.natCast_eq_natCast_iff _ _ _).2 (z'.eq_orderOf ▸ (z'.isOfFinOrder hl.out.ne_zero).pow_eq_pow_iff_modEq.1 (mul_right_cancel₀ r0 ?_)))
    rw [← j2, mul_smul, j2 h, smul_mul', smul_pow', smul_algebraMap, j2 g]; ring
  have k : ∀ g, l ∣ j g → g ∈ ψ.ker := fun g h => congrArg Multiplicative.ofAdd ((ZMod.natCast_eq_zero_iff _ _).2 h)
  refine ⟨r, ψ, e, fun g => (j2 g).trans (by rw [show (ψ g).toAdd.val = j g from ZMod.val_cast_of_lt (j1 g)]), fun T t o => ⟨Subgroup.isOpen_mono (fun g h => k g (z'.dvd_of_pow_eq_one _
    (mul_right_cancel₀ r0 ((j2 g).symm.trans ((Subtype.ext h : g • r = r).trans (one_mul r).symm))))) (stabilizer_isOpen_of_isIntegral (K := K) (r : Ω)), ((holdsFE K Ω).2 _ l ψ).2 fun w m n g h => ?_⟩, fun y o w m n g h => ?_⟩
  · have mx := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 K) w
    obtain ⟨v, hv⟩ : ∃ v, v = w.comap (algebraMap (𝓞 K) (𝓞 Ω)) := ⟨_, rfl⟩
    rw [← hv] at mx
    have s0 : Ideal.span {x} ≠ ⊥ := by simpa using x0
    obtain ⟨c, B, b, f⟩ : ∃ c B, v ⊔ B = ⊤ ∧ Ideal.span {x} = v ^ c * B := ⟨_, Ideal.eq_prime_pow_mul_coprime s0 v⟩
    have nb : ¬ B ≤ v := fun s => mx.ne_top (sup_eq_left.2 s ▸ b)
    obtain ⟨c, rfl⟩ : l ∣ c := by
      obtain _ | c := c
      · exact dvd_zero l
      have vt := (t v mx ((Ideal.span_singleton_le_iff_mem _).1 (f.le.trans (Ideal.mul_le_left.trans (Ideal.pow_le_self c.succ_ne_zero))))).resolve_right (by rwa [hv, Ideal.mem_comap, map_natCast])
      have := xf_xo_eq_om (T := T) (I := Ideal.span {x}) (d := fun q => .ofAdd (if q = v then (1 : ZMod l) else 0)) fun q _ _ => (em (q = v)).imp (fun e : q = v => e ▸ vt) fun n => by simp [n]
      rw [o, map_zero, f, idealExtension_mul₂ _ (pow_ne_zero _ (ringOfIntegers_ne_bot_of_isMaximal mx)) (fun e : B = ⊥ => nb (e ▸ bot_le)), idealExtension_pow, om_of_isMaximal _ mx, show om (fun q => Multiplicative.ofAdd (if q = v then (1 : ZMod l) else 0)) B = 1 from idealExtension_mem_subgroup _ ⊥ fun q _ s => congrArg Multiplicative.ofAdd (if_neg fun e : q = v => nb (e ▸ s))] at this
      exact (ZMod.natCast_eq_zero_iff _ _).1 (by simpa using this.symm)
    have v0 := pow_ne_zero c (ringOfIntegers_ne_bot_of_isMaximal mx)
    obtain ⟨β, s⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left (I := v ^ c) (J := v)) (mul_ne_zero v0 (ringOfIntegers_ne_bot_of_isMaximal mx))
    obtain ⟨a, s'⟩ := Ideal.dvd_iff_le.2 (le_sup_right.trans s.le)
    obtain ⟨γ, g1, g2⟩ := SetLike.not_le_iff_exists.1 fun u : a ≤ v => mx.ne_top (mul_left_cancel₀ v0 (by rw [Ideal.mul_top]; exact (sup_eq_left.2 (s'.le.trans (Ideal.mul_mono_right u))).symm.trans s))
    obtain ⟨a', s''⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 g1)
    have F : Ideal.span {β ^ l} * (B * a' ^ l) = Ideal.span {x * γ ^ l} := by
      rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, s', s'', f]; ring
    obtain ⟨ε, u⟩ := Ideal.span_singleton_le_span_singleton.1 (F.ge.trans Ideal.mul_le_left)
    have b0 : β ^ l ≠ 0 := left_ne_zero_of_mul (u ▸ mul_ne_zero x0 (pow_ne_zero _ fun e : γ = 0 => g2 (e ▸ v.zero_mem)))
    rw [u, ← Ideal.span_singleton_mul_span_singleton] at F
    have F := mul_left_cancel₀ (by simpa using b0) F
    obtain ⟨ρ, p⟩ := rt ε
    obtain ⟨t, -, q⟩ := eq (algebraMap _ _ β * ρ) (algebraMap _ _ γ * r) (by rw [mul_pow, mul_pow, p, e, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← u, mul_comm])
    have gr : g • ρ = algebraMap _ _ ζ ^ j g * ρ := mul_left_cancel₀ ((map_ne_zero_iff _ i).2 (ne_zero_pow hl.out.ne_zero b0)) (by
      rw [mul_left_comm, q, ← smul_algebraMap g β, ← smul_mul', q, smul_mul', smul_mul', smul_pow', smul_algebraMap, smul_algebraMap, j2 g]; ring)
    refine k g (z'.dvd_of_pow_eq_one _ (rootOfUnity_eq_of_sub_mem_prime m.isPrime hl.out.ne_zero n (by rw [← pow_mul, mul_comm, pow_mul, z'.pow_eq_one, one_pow]) (one_pow l) ((m.isPrime.mem_or_mem (by
      rw [sub_mul, one_mul, ← gr]; exact h ρ)).resolve_right fun o => ?_)))
    have : ε ∈ v := by rw [hv, Ideal.mem_comap, ← p]; exact w.pow_mem_of_mem o _ hl.out.pos
    exact (mx.isPrime.mul_le.1 (F.le.trans ((Ideal.span_singleton_le_iff_mem _).2 this))).elim nb fun o => g2 ((Ideal.span_singleton_le_iff_mem _).1 (s''.le.trans (Ideal.mul_le_right.trans (mx.isPrime.le_of_pow_le o))))
  · have : IsIntegrallyClosedIn (𝓞 Ω) Ω := .of_isIntegralClosure ℤ
    have := IsIntegrallyClosed.of_isIntegrallyClosedIn (𝓞 Ω) Ω
    obtain ⟨t, t1, t2⟩ := exists_eq_one_add_mul_of_cube_dvd_pow_sub_one z' (u := r * algebraMap _ _ y) (by simpa [mul_pow, e] using map_dvd (algebraMap (𝓞 K) (𝓞 Ω)) o)
    obtain ⟨a, -, s⟩ := t2 w m.isPrime n
    have s' := Ideal.smul_mem_pointwise_smul g _ w s
    simp only [show g • w = w from h, smul_sub, smul_sum, smul_pow', smul_algebraMap] at s'
    have := congrArg (g • ·) t1
    simp only [smul_mul', smul_add, smul_sub, smul_one, smul_algebraMap, j2 g] at this
    have p0 := sub_ne_zero.2 (z'.ne_one hl.out.one_lt)
    obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one (algebraMap (𝓞 K) (𝓞 Ω) ζ) (j g)
    refine k g (dvd_of_geom_sum_mem_prime z' m.isPrime n (Set.mem_of_eq_of_mem (mul_left_cancel₀ p0 ?_) (w.sub_mem (w.sub_mem s' s) (w.mul_mem_right (c * t) (root_of_unity_sub_one_mem_prime z' m.isPrime n)))))
    rw [mul_geom_sum]
    linear_combination this - algebraMap _ _ ζ ^ j g * t1 - (algebraMap _ _ ζ - 1) * t * hc
theorem exists_character_family_stabilizer_le_ker {ι : Type} [Fintype ι] {x : ι → 𝓞 K} (x0 : ∀ i, x i ≠ 0) (h : ∀ (a : ι → ℕ) (y : K), (∏ i, x i ^ a i : 𝓞 K) = y ^ l → ∀ i, l ∣ a i) :
    ∃ g : (ι → ZMod l) → (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod l), Function.Injective g ∧ ∀ a y, y = ∏ i, x i ^ (a i).val →
      (∀ T : Finset (Ideal (𝓞 K)), (∀ v, v.IsMaximal → y ∈ v → v ∈ T ∨ (l : 𝓞 K) ∈ v) → xo l T (Ideal.span {y}) = 0 → g a ∈ X0 l K Ω) ∧
      ∀ y' : 𝓞 K, (l : 𝓞 K) ^ 3 ∣ y * y' ^ l - 1 → ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (l : 𝓞 Ω) ∈ w → MulAction.stabilizer _ w ≤ (g a).ker := by
  choose r g r1 r2 r3 using fun a : ι → ZMod l => exists_character_stabilizer_le_ker (Ω := Ω) z (∏ i, x i ^ (a i).val) (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (x0 i))
  refine ⟨g, fun a b e => funext fun i => ?_, fun a y e => e ▸ r3 a⟩
  obtain ⟨y, f⟩ := (gal_inv K Ω).1 (r a * r b ^ (l - 1)) fun s => by
    rw [smul_mul', smul_pow', r2, r2, e, mul_pow, mul_mul_mul_comm, mul_pow_sub_one hl.out.ne_zero, ← pow_mul, mul_comm _ l, pow_mul, ← map_pow, z.pow_eq_one, map_one, one_pow, one_mul]
  have : ∏ i, x i ^ ((a i).val + (b i).val * (l - 1)) = y ^ l := FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 Ω) (by
    rw [map_pow, f, mul_pow, ← pow_mul, mul_comm (l - 1), pow_mul, r1, r1, ← map_pow, ← map_mul, ← prod_pow, ← prod_mul_distrib]; simp only [pow_add, pow_mul])
  have := (ZMod.natCast_eq_zero_iff _ _).2 (h _ y (by rw [this]; simp) i)
  simpa [Nat.cast_pred hl.out.pos, add_neg_eq_zero] using this
omit z
theorem enat_le_of_pow_mul_le_pow_mul {n : ℕ} {a b : ℕ∞} (h : (l : ℕ∞) ^ n * a ≤ l ^ n * b) : a ≤ b :=
  (ENat.mul_le_mul_left_iff (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)) (by rw [← Nat.cast_pow]; exact ENat.natCast_ne_top _)).1 h
theorem ordersAtPrimes_holds : ManyKummerCharacters := by
  classical
  intro l hl K _ _ _ ⟨ζ, z⟩ Ω _ _ _
  obtain ⟨T, t1, t2⟩ := exists_primes_determining_ideal_character (l := l) (K := K)
  have mS := fun a => (finite_maximal_ideals_containing_prime l K).mem_toFinset (a := a)
  obtain ⟨x, x1, x2⟩ := exists_hasPrimeFactorsIn_independent_mod_powers z ((finite_maximal_ideals_containing_prime l K).toFinset ∪ T) fun q o => (mem_union.1 o).elim (fun o => ((mS _).1 o).1) fun o => (t1 q o).1
  obtain ⟨g, g1, g2⟩ := exists_character_family_stabilizer_le_ker (Ω := Ω) z.toInteger_isPrimitiveRoot (fun i => (x1 i).1) x2
  have or : ∀ {y}, HasPrimeFactorsIn ((finite_maximal_ideals_containing_prime l K).toFinset ∪ T) y → ∀ v, v.IsMaximal → y ∈ v → v ∈ T ∨ (l : 𝓞 K) ∈ v := fun t v m o => ((mem_union.1 (t.2 v m o)).imp_left fun o => ((mS _).1 o).2).symm
  have := pow_card_mul_encard_le (fun i => xo l T (Ideal.span {x i})) (A := X0 l K Ω) (B := {d | TrivialOffCoprimeMaximal l d ∧ C1 l d}) (xf T) (fun d a d' b e => t2 d d' a.1 b.1 (apply_eq_of_xf_eq e) fun ν c => (idealCharacter_c0 a.2 ν c).trans (idealCharacter_c0 b.2 ν c).symm)
    (fun d a i => by
      have n : ∀ v : Ideal (𝓞 K), v.IsMaximal → (l : 𝓞 K) ∈ v → d v = 1 := fun v m o => a.1 v fun c => (idealCoprime_iff_notMem_of_isMaximal m).1 c.2 o
      rw [xf_xo_eq_om fun v m o => (or (x1 i) v m ((Ideal.span_singleton_le_iff_mem _).1 o)).imp_right (n v m)]
      obtain ⟨I, J, k, e, c, j, o⟩ : ∃ (I J : Ideal (𝓞 K)) (k : ℕ), Ideal.span {x i} = I * J ∧ IsNonzeroCoprimeIdeal l I ∧ (l : 𝓞 K) ^ k ∈ J ∧ om d (Ideal.span {x i}) = om d I := by
        have s0 : Ideal.span {x i} ≠ ⊥ := by simpa using (x1 i).1
        generalize Ideal.span {x i} = A at s0
        induction A using UniqueFactorizationMonoid.induction_on_prime with
        | h₁ => exact (s0 rfl).elim
        | h₂ A u => exact ⟨⊤, ⊤, 0, by simp [Ideal.isUnit_iff.1 u], idealCoprime_top l, trivial, by rw [Ideal.isUnit_iff.1 u]⟩
        | h₃ A q a0 p ih =>
          obtain ⟨I, J, k, rfl, c, j, o⟩ := ih a0
          have m := (Ideal.isPrime_of_prime p).isMaximal p.ne_zero
          rw [idealExtension_mul₂ d p.ne_zero a0, o]
          by_cases s : (l : 𝓞 K) ∈ q
          · exact ⟨I, q * J, k + 1, mul_left_comm _ _ _, c, pow_succ' (l : 𝓞 K) k ▸ Ideal.mul_mem_mul s j, by rw [om_of_isMaximal d m, n q m s, one_mul]⟩
          · exact ⟨q * I, J, k, (mul_assoc _ _ _).symm, idealCoprime_mul_iff.2 ⟨(idealCoprime_iff_notMem_of_isMaximal m).2 s, c⟩, j, (idealExtension_mul₂ d p.ne_zero c.1).symm⟩
      rw [o, a.2 _ I J k e c j]; rfl) g g1 fun a o => (g2 a _ rfl).1 T (or (Ti_prod_pow x1 _)) ((xo_span_prod_pow T (fun i => (x1 i).1) _).trans o)
  rw [Fintype.card_fin, card_union_of_disjoint (disjoint_left.2 fun q a b => (idealCoprime_iff_notMem_of_isMaximal (t1 q b).1).1 (t1 q b).2 ((mS _).1 a).2), Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.cast_pow,
    ← Set.ncard_eq_toFinset_card _ (finite_maximal_ideals_containing_prime l K), ← add_assoc, add_comm, pow_add, mul_assoc, add_comm] at this
  exact enat_le_of_pow_mul_le_pow_mul this
end ProPGrothendieck.NumberFieldCase₂.H
