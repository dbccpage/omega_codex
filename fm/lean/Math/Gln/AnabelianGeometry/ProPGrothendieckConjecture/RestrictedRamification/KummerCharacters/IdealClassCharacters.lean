import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.Counting.Part03

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField ProPGrothendieck.MeasureValuedCocycles Finset
open ProPGrothendieck.NumberFieldCase₂.H (xo xf xf_xo_eq_om exists_eq_one_add_mul_of_cube_dvd_pow_sub_one dvd_of_geom_sum_mem_prime root_of_unity_sub_one_mem_prime)
open scoped Pointwise nonZeroDivisors
section
variable (l μ : ℕ) {K A : Type} [Field K] [NumberField K] [CommGroup A] (d : Ideal (𝓞 K) → A)
def e1N : Prop := ∀ I, ¬ (I.IsMaximal ∧ IsNonzeroCoprimeIdeal μ I) → d I = 1
def e1C : Prop := ∀ ν : 𝓞 K, IsNonzeroCoprimeIdeal μ (Ideal.span {ν}) → om d (Ideal.span {ν}) = 1
variable (K) (Ω : Type) [Field Ω] [Algebra K Ω]
def e1X : Set ((Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod l)) := {ψ | IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)) ∧ ∃ d, Fd μ ψ d}
def charactersWithStabilizerCondition : Set ((Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod l)) := {ψ | ψ ∈ e1X l μ K Ω ∧ ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (μ : 𝓞 Ω) ∈ w → MulAction.stabilizer (Ω ≃ₐ[K] Ω) w ≤ ψ.ker}
def e1s : ℕ := {v : Ideal (𝓞 K) | v.IsMaximal ∧ (μ : 𝓞 K) ∈ v}.ncard + InfinitePlace.nrComplexPlaces K
end
variable {l μ : ℕ} [hl : Fact l.Prime] {K : Type} [Field K] [NumberField K] (h0 : μ ≠ 0) (h1 : l ∣ μ)
include h0 in
theorem finite_maximal_ideals_containing (K : Type) [Field K] [NumberField K] : {v : Ideal (𝓞 K) | v.IsMaximal ∧ (μ : 𝓞 K) ∈ v}.Finite :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(μ : 𝓞 K)})).finite_toSet.subset fun v o => (mem_normalizedFactors_iff_isMaximal_and_le (by simpa using h0)).2 ⟨o.1, (Ideal.span_singleton_le_iff_mem _).2 o.2⟩
include h0 h1
theorem e1_cop (b : Ideal (𝓞 K)) (h : b ≠ ⊥) : ∃ a β, IsNonzeroCoprimeIdeal μ a ∧ a * b = Ideal.span {β} := by
  have l0 : Ideal.span {(μ : 𝓞 K)} ≠ ⊥ := by simpa using h0
  obtain ⟨β, e⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left (I := b) (J := Ideal.span {(μ : 𝓞 K)})) (mul_ne_zero h l0)
  obtain ⟨a, f⟩ := Ideal.dvd_iff_le.2 (le_sup_right.trans e.le)
  have t : a ⊔ Ideal.span {(μ : 𝓞 K)} = ⊤ := mul_left_cancel₀ h (by rw [Ideal.mul_sup, ← f, sup_comm, e, Ideal.mul_top])
  refine ⟨a, β, ⟨fun z => ?_, t⟩, (mul_comm _ _).trans f.symm⟩
  obtain ⟨v, m, o⟩ := gal_place K l
  rw [z, bot_sup_eq] at t
  exact m.ne_top (top_le_iff.1 (t ▸ (Ideal.span_singleton_le_iff_mem _).2 (v.mem_of_dvd (Nat.cast_dvd_cast h1) o)))
theorem e1_fin : {d : Ideal (𝓞 K) → Multiplicative (ZMod l) | e1N μ d ∧ e1C μ d}.Finite := by
  classical
  have : ∀ c : ClassGroup (𝓞 K), ∃ a : (Ideal (𝓞 K))⁰, IsNonzeroCoprimeIdeal μ a.1 ∧ ClassGroup.mk0 a * c = 1 := fun c => by
    obtain ⟨b, rfl⟩ := ClassGroup.mk0_surjective c
    obtain ⟨a, β, x, e⟩ := e1_cop h0 h1 b.1 (nonZeroDivisors.coe_ne_zero b)
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero x.1⟩, x, (map_mul _ _ _).symm.trans ((ClassGroup.mk0_eq_one_iff _).2 ⟨β, e⟩)⟩
  choose a a1 a2 using this
  refine Set.Finite.of_injOn (f := fun d c => om d (a c).1) (Set.mapsTo_univ _ _) (fun d x d' y e => funext fun q => ?_) Set.finite_univ
  by_cases o : q.IsMaximal ∧ IsNonzeroCoprimeIdeal μ q
  · let q' : (Ideal (𝓞 K))⁰ := ⟨q, mem_nonZeroDivisors_of_ne_zero o.2.1⟩
    obtain ⟨β, f⟩ := (ClassGroup.mk0_eq_one_iff _).1 ((map_mul _ _ _).trans (a2 (ClassGroup.mk0 q')))
    have f : (a (ClassGroup.mk0 q')).1 * q = Ideal.span {β} := f
    have k : ∀ d : Ideal (𝓞 K) → Multiplicative (ZMod l), e1C μ d → om d (a (ClassGroup.mk0 q')).1 * d q = 1 := fun d x => by
      rw [← om_of_isMaximal d o.1, ← idealExtension_mul₂ d (a1 _).1 o.2.1, f]; exact x β (f ▸ idealCoprime_mul_iff.2 ⟨a1 _, o.2⟩)
    exact mul_left_cancel ((k d x.2).trans ((k d' y.2).symm.trans (congrArg (· * d' q) (congrFun e _).symm)))
  · rw [x.1 q o, y.1 q o]
theorem e1_gen : ∃ T : Finset (Ideal (𝓞 K)), (∀ q ∈ T, q.IsMaximal ∧ IsNonzeroCoprimeIdeal μ q) ∧ ∀ (d d' : Ideal (𝓞 K) → Multiplicative (ZMod l)), e1N μ d → e1N μ d' → (∀ q ∈ T, d q = d' q) →
    (∀ ν, IsNonzeroCoprimeIdeal μ (Ideal.span {ν}) → om d (Ideal.span {ν}) = om d' (Ideal.span {ν})) → d = d' := by
  classical
  have : ∀ d : Ideal (𝓞 K) → Multiplicative (ZMod l), e1N μ d ∧ d ≠ 1 → ∃ q, (q.IsMaximal ∧ IsNonzeroCoprimeIdeal μ q) ∧ d q ≠ 1 := fun d a => by_contra fun n => a.2 (funext fun q => by_contra fun e => e (a.1 q fun b => n ⟨q, b, e⟩))
  choose! q q1 q2 using this
  refine ⟨((e1_fin (K := K) h0 h1).toFinset.erase 1).image q, fun _ o => ?_, fun d d' a b c e => mul_inv_eq_one.1 (by_contra fun n => ?_)⟩
  · obtain ⟨d, a, rfl⟩ := mem_image.1 o
    exact q1 d ⟨((Set.Finite.mem_toFinset _).1 (mem_erase.1 a).2).1, (mem_erase.1 a).1⟩
  have k : e1N μ (d * d'⁻¹) := fun I o => mul_inv_eq_one.2 ((a I o).trans (b I o).symm)
  exact q2 _ ⟨k, n⟩ (mul_inv_eq_one.2 (c _ (mem_image_of_mem q (mem_erase.2 ⟨n, (Set.Finite.mem_toFinset _).2 ⟨k, fun ν o =>
    (om_mul_fun d _ _).trans (mul_inv_eq_one.2 (e ν o) ▸ congrArg _ (idealExtension_map invMonoidHom d' _))⟩⟩))))
omit h0
variable {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {ζ : 𝓞 K} (z : IsPrimitiveRoot ζ l)
include z
theorem e1_ex (x : 𝓞 K) (x0 : x ≠ 0) : ∃ (r : 𝓞 Ω) (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod l)), r ^ l = algebraMap _ _ x ∧ (∀ g, g • r = algebraMap _ _ ζ ^ (ψ g).toAdd.val * r) ∧
    (∀ T : Finset (Ideal (𝓞 K)), (∀ v, v.IsMaximal → x ∈ v → v ∈ T ∨ (μ : 𝓞 K) ∈ v) → xo l T (Ideal.span {x}) = 0 → ψ ∈ e1X l μ K Ω) ∧
    ∀ y : 𝓞 K, (μ : 𝓞 K) ^ 3 ∣ x * y ^ l - 1 → ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (μ : 𝓞 Ω) ∈ w → MulAction.stabilizer _ w ≤ ψ.ker := by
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
    (mul_right_cancel₀ r0 ((j2 g).symm.trans ((Subtype.ext h : g • r = r).trans (one_mul r).symm))))) (stabilizer_isOpen_of_isIntegral (K := K) (r : Ω)), ((holdsFE K Ω).2 _ μ ψ).2 fun w m n g h => ?_⟩, fun y o w m n g h => ?_⟩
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
    refine k g (z'.dvd_of_pow_eq_one _ (rootOfUnity_eq_of_sub_mem_prime m.isPrime hl.out.ne_zero (fun o => n (w.mem_of_dvd (Nat.cast_dvd_cast h1) o)) (by rw [← pow_mul, mul_comm, pow_mul, z'.pow_eq_one, one_pow]) (one_pow l) ((m.isPrime.mem_or_mem (by
      rw [sub_mul, one_mul, ← gr]; exact h ρ)).resolve_right fun o => ?_)))
    have : ε ∈ v := by rw [hv, Ideal.mem_comap, ← p]; exact w.pow_mem_of_mem o _ hl.out.pos
    exact (mx.isPrime.mul_le.1 (F.le.trans ((Ideal.span_singleton_le_iff_mem _).2 this))).elim nb fun o => g2 ((Ideal.span_singleton_le_iff_mem _).1 (s''.le.trans (Ideal.mul_le_right.trans (mx.isPrime.le_of_pow_le o))))
  · rcases em' ((l : 𝓞 Ω) ∈ w) with n' | n
    · have u1 : (r * algebraMap _ _ y) ^ l - 1 ∈ w := w.mem_of_dvd (by simpa [mul_pow, e] using map_dvd (algebraMap (𝓞 K) (𝓞 Ω)) o) (w.pow_mem_of_mem n 3 three_pos)
      have u2 := congrArg (Polynomial.eval (r * algebraMap _ _ y)) (X_pow_sub_C_eq_prod z' hl.out.pos (one_pow l))
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, mul_one] at u2
      obtain ⟨a, -, s⟩ := (Ideal.IsPrime.prod_mem_iff (hp := m.isPrime)).1 (u2 ▸ u1)
      have s' := Ideal.smul_mem_pointwise_smul g _ w s
      simp only [show g • w = w from h, smul_sub, smul_mul', smul_pow', smul_algebraMap, j2 g] at s'
      refine k g (z'.dvd_of_pow_eq_one _ (rootOfUnity_eq_of_sub_mem_prime m.isPrime hl.out.ne_zero n' (by rw [← pow_mul, mul_comm, pow_mul, z'.pow_eq_one, one_pow]) (one_pow l) ((m.isPrime.mem_or_mem (y := r * algebraMap _ _ y)
        (Set.mem_of_eq_of_mem (by ring) (w.sub_mem s' s))).resolve_right fun o => m.ne_top ((Ideal.eq_top_iff_one _).2 ?_))))
      simpa using w.sub_mem (w.pow_mem_of_mem o _ hl.out.pos) u1
    replace o := (pow_dvd_pow_of_dvd (Nat.cast_dvd_cast h1) 3).trans o
    have : IsIntegrallyClosedIn (𝓞 Ω) Ω := .of_isIntegralClosure ℤ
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
theorem e1_fam {ι : Type} [Fintype ι] {x : ι → 𝓞 K} (x0 : ∀ i, x i ≠ 0) (h : ∀ (a : ι → ℕ) (y : K), (∏ i, x i ^ a i : 𝓞 K) = y ^ l → ∀ i, l ∣ a i) :
    ∃ g : (ι → ZMod l) → (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod l), Function.Injective g ∧ ∀ a y, y = ∏ i, x i ^ (a i).val →
      (∀ T : Finset (Ideal (𝓞 K)), (∀ v, v.IsMaximal → y ∈ v → v ∈ T ∨ (μ : 𝓞 K) ∈ v) → xo l T (Ideal.span {y}) = 0 → g a ∈ e1X l μ K Ω) ∧
      ∀ y' : 𝓞 K, (μ : 𝓞 K) ^ 3 ∣ y * y' ^ l - 1 → ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (μ : 𝓞 Ω) ∈ w → MulAction.stabilizer _ w ≤ (g a).ker := by
  choose r g r1 r2 r3 using fun a : ι → ZMod l => e1_ex (Ω := Ω) h1 z (∏ i, x i ^ (a i).val) (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (x0 i))
  refine ⟨g, fun a b e => funext fun i => ?_, fun a y e => e ▸ r3 a⟩
  obtain ⟨y, f⟩ := (gal_inv K Ω).1 (r a * r b ^ (l - 1)) fun s => by
    rw [smul_mul', smul_pow', r2, r2, e, mul_pow, mul_mul_mul_comm, mul_pow_sub_one hl.out.ne_zero, ← pow_mul, mul_comm _ l, pow_mul, ← map_pow, z.pow_eq_one, map_one, one_pow, one_mul]
  have : ∏ i, x i ^ ((a i).val + (b i).val * (l - 1)) = y ^ l := FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 Ω) (by
    rw [map_pow, f, mul_pow, ← pow_mul, mul_comm (l - 1), pow_mul, r1, r1, ← map_pow, ← map_mul, ← prod_pow, ← prod_mul_distrib]; simp only [pow_add, pow_mul])
  have := (ZMod.natCast_eq_zero_iff _ _).2 (h _ y (by rw [this]; simp) i)
  simpa [Nat.cast_pred hl.out.pos, add_neg_eq_zero] using this
end ProPGrothendieck.RestrictedRamification
