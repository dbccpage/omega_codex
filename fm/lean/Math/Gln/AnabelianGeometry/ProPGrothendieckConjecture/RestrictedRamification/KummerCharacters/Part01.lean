import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.RootsOfUnity
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise nonZeroDivisors
variable {m n : ℕ} {F N : Type} [Field F] [NumberField F] [Field N] [Algebra F N] {e : Multiplicative (ZMod n) →* Nˣ} {d d' : Ideal (𝓞 F) → Multiplicative (ZMod n)}
variable (m e d) in
def clR (σ : N → N) : Prop := ∀ ν I y, IsPrimeToPart m ν I → y ^ n = algebraMap F N ν → σ y = e (om d I) * y
variable (n) in
def clL (γ : N → N) (v : Ideal (𝓞 F)) : Prop := ∃ r, ∀ ν : 𝓞 F, ν - 1 ∈ v ^ r → ∀ y, y ^ n = algebraMap F N ν → γ y = y
theorem cl_d [IsAlgClosed N] (m0 : m ≠ 0) (n0 : n ≠ 0) (he : clE e) (σ : N ≃ₐ[F] N) (nm : ∀ w : Ideal (𝓞 N), w.IsMaximal → (n : 𝓞 N) ∈ w → (m : 𝓞 N) ∈ w)
    (H : ∀ (ν : F) y, y ≠ 0 → y ^ n = algebraMap F N ν → (∀ w : Ideal (𝓞 N), w.IsMaximal → (m : 𝓞 N) ∉ w → ∀ τ ∈ w.inertia (N ≃ₐ[F] N), τ y = y) → σ y = y) :
    ∃ d : Ideal (𝓞 F) → _, clR m e d σ := by
  classical
  let d0 : Ideal (𝓞 F) → Multiplicative (Ideal (𝓞 F) → ZMod n) := fun q => ofAdd fun v => if q = v ∧ (m : 𝓞 F) ∉ v then 1 else 0
  have b0 : ∀ b : Multiplicative (Ideal (𝓞 F) → ZMod n), b ^ n = 1 := fun b => congrArg ofAdd (funext fun v => (by simp : n • b.toAdd v = 0))
  have s0 : ∀ {ν : 𝓞 F} {y : N}, y ≠ 0 → y ^ n = algebraMap F N ν → Ideal.span {ν} ≠ ⊥ := fun a b o => pow_ne_zero n a (by rw [b, Ideal.span_singleton_eq_bot.1 o]; simp)
  let S : Submonoid (Multiplicative (Ideal (𝓞 F) → ZMod n) × Nˣ) := ⟨⟨{x | ∃ (ν : 𝓞 F) (y : N), y ≠ 0 ∧ y ^ n = algebraMap F N ν ∧ x.1 = om d0 (Ideal.span {ν}) ∧ σ y = x.2 * y},
    fun ⟨ν, y, a, b, c, f⟩ ⟨ν', y', a', b', c', f'⟩ => ⟨ν * ν', y * y', mul_ne_zero a a', by simp [mul_pow, b, b'],
      by rw [← Ideal.span_singleton_mul_span_singleton, idealExtension_mul₂ _ (s0 a b) (s0 a' b'), ← c, ← c']; rfl, by rw [map_mul, f, f', mul_mul_mul_comm]; rfl⟩⟩,
    ⟨1, 1, one_ne_zero, by simp, by simp [idealExtension_top₂], by simp⟩⟩
  let T : Subgroup _ := ⟨S, fun {x} h => by
    refine (inv_eq_of_mul_eq_one_right ((mul_pow_sub_one n0 x).trans (Prod.ext (b0 _) (Units.ext ?_)))) ▸ (S.pow_mem h (n - 1) : _ ∈ S.carrier)
    obtain ⟨ν, y, a, b, -, f⟩ := h
    have := congrArg (· ^ n) f
    simp only [← map_pow, mul_pow, b, σ.commutes] at this
    exact (mul_eq_right₀ (b ▸ pow_ne_zero n a)).1 this.symm⟩
  let : DivisibleBy (Additive Nˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {k} o x => by
    obtain ⟨z, h⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : N) o.bot_lt
    exact ⟨.ofMul (.mk0 z (ne_zero_pow o (h ▸ x.toMul.ne_zero))), congrArg Additive.ofMul (Units.ext h)⟩
  let := AddGroup.divisibleByIntOfDivisibleByNat (Additive Nˣ)
  have inj : Function.Injective ((MonoidHom.fst _ _).comp T.subtype) := by
    refine (injective_iff_map_eq_one _).2 fun x o => ?_
    obtain ⟨ν, y, a, b, c, f⟩ := x.2
    refine Subtype.ext (Prod.ext o (Units.ext ((mul_eq_right₀ a).1 (f.symm.trans (H ν y a b fun w mw k τ t => ?_)))))
    have mx := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 F) w
    obtain ⟨v, hv⟩ : ∃ v, v = w.comap (algebraMap (𝓞 F) (𝓞 N)) := ⟨_, rfl⟩
    rw [← hv] at mx
    obtain ⟨i, B, u, g⟩ : ∃ c B, v ⊔ B = ⊤ ∧ Ideal.span {ν} = v ^ c * B := ⟨_, Ideal.eq_prime_pow_mul_coprime (s0 a b) v⟩
    have nb : ¬ B ≤ v := fun s => mx.ne_top (sup_eq_left.2 s ▸ u)
    have mv : (m : 𝓞 F) ∉ v := by rwa [hv, Ideal.mem_comap, map_natCast]
    let ev := (Pi.evalAddMonoidHom (fun _ => ZMod n) v).toMultiplicative
    have hB : ev (om d0 B) = 1 := idealExtension_mem_subgroup d0 ev.ker fun q _ s => congrArg ofAdd (if_neg fun e : q = v ∧ (m : 𝓞 F) ∉ v => nb (e.1 ▸ s))
    have := congrArg ev (c.symm.trans o)
    rw [g, idealExtension_mul₂ _ (pow_ne_zero _ (ringOfIntegers_ne_bot_of_isMaximal mx)) (fun e : B = ⊥ => nb (e ▸ bot_le)), idealExtension_pow, om_of_isMaximal _ mx, map_mul, hB] at this
    obtain ⟨i, rfl⟩ := (ZMod.natCast_eq_zero_iff i n).1 (by simpa [ev, d0, mv] using congrArg toAdd this)
    exact cl_unr n0 mw (mt (nm w mw) k) hv mx nb g t b
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Nˣ)).extension_property_addMonoidHom ((MonoidHom.fst _ _).comp T.subtype).toAdditive inj ((MonoidHom.snd _ _).comp T.subtype).toAdditive
  let χ := MonoidHom.toAdditive.symm h
  choose d hd using fun q => he.2 (χ (d0 q)) (by rw [← Units.val_pow_eq_pow_val, ← map_pow, b0, map_one, Units.val_one])
  refine ⟨d, fun ν I y pt b => ?_⟩
  obtain rfl | a := eq_or_ne y 0
  · simp
  obtain ⟨c, J, k, f, j⟩ := pt
  have : χ (om d0 (Ideal.span {ν})) = .mk0 (σ y / y) (div_ne_zero ((map_ne_zero σ).2 a) a) :=
    DFunLike.congr_fun hh (Additive.ofMul ⟨(_, .mk0 _ (div_ne_zero ((map_ne_zero σ).2 a) a)), ν, y, a, b, rfl, (div_mul_cancel₀ _ a).symm⟩)
  rw [f, idealExtension_mul₂ _ c.1 (fun z : J = ⊥ => pow_ne_zero k (Nat.cast_ne_zero.2 m0) (z.le j)), (idealExtension_mem_subgroup d0 ⊥ fun q mq s => congrArg ofAdd (funext fun v =>
    if_neg fun o : q = v ∧ (m : 𝓞 F) ∉ v => o.2 (o.1 ▸ mq.isPrime.mem_of_pow_mem k (s j))) : om d0 J = 1), mul_one, ← idealExtension_map] at this
  rw [← idealExtension_map, funext fun q => Units.ext (hd q), this]
  exact (div_mul_cancel₀ _ a).symm
omit [NumberField F] in
theorem cl_y [IsAlgClosed N] (n0 : n ≠ 0) {ν : 𝓞 F} (h : ν ≠ 0) : ∃ y : N, y ≠ 0 ∧ y ^ n = algebraMap F N ν :=
  (IsAlgClosed.exists_pow_nat_eq _ n0.bot_lt).imp fun _ o => ⟨ne_zero_pow n0 (by simpa [o] using h), o⟩
theorem cl_fin [IsAlgClosure F N] (m0 : m ≠ 0) (n0 : n ≠ 0) (he : clE e) (σ : N → N) {v : Ideal (𝓞 F)} (pv : IsPlaceOver₃ m v) : {ψ ∈ ContinuousCharactersModN n (N ≃ₐ[F] N) | ∃ d, Fd m ψ d ∧ clR m e d σ}.Finite := by
  have := IsAlgClosure.isAlgClosed F (K := N)
  have : NeZero n := ⟨n0⟩
  have : ∀ c : ClassGroup (𝓞 F), ∃ a : (Ideal (𝓞 F))⁰, IsNonzeroCoprimeIdeal m a.1 ∧ ClassGroup.mk0 a * c = 1 := fun c => by
    obtain ⟨b, rfl⟩ := ClassGroup.mk0_surjective c
    have h := nonZeroDivisors.coe_ne_zero b
    obtain ⟨β, e⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left (I := b.1) (J := Ideal.span {(m : 𝓞 F)})) (mul_ne_zero h (by simpa using m0))
    obtain ⟨a, f⟩ := Ideal.dvd_iff_le.2 (le_sup_right.trans e.le)
    have t : a ⊔ Ideal.span {(m : 𝓞 F)} = ⊤ := mul_left_cancel₀ h (by rw [Ideal.mul_sup, ← f, sup_comm, e, Ideal.mul_top])
    have z : a ≠ ⊥ := fun z => pv.1.ne_top (top_le_iff.1 (t.ge.trans (sup_le (z ▸ bot_le) ((Ideal.span_singleton_le_iff_mem _).2 pv.2))))
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero z⟩, ⟨z, t⟩, (map_mul _ _ _).symm.trans ((ClassGroup.mk0_eq_one_iff _).2 ⟨β, (mul_comm _ _).trans f.symm⟩)⟩
  choose a a1 a2 using this
  choose! D D1 D2 using fun ψ (h : ψ ∈ {ψ ∈ ContinuousCharactersModN n (N ≃ₐ[F] N) | ∃ d, Fd m ψ d ∧ clR m e d σ}) => h.2
  refine Set.Finite.of_injOn (f := fun ψ c => om (D ψ) (a c).1) (Set.mapsTo_univ _ _) (fun ψ x ψ' y h => MonoidHom.ext fun g => (frobenius_generation_holds F N (ψ.eqLocus ψ') m m0
    (Subgroup.isOpen_mono (H₁ := ψ.ker ⊓ ψ'.ker) (fun _ o => o.1.trans (Eq.symm o.2)) ((show IsOpen (ψ.ker : Set (N ≃ₐ[F] N)) from x.1).inter y.1)) fun g w mw o t => (D1 ψ x g w mw o t).symm.trans (Eq.trans ?_ (D1 ψ' y g w mw o t))).ge (Subgroup.mem_top g)) Set.finite_univ
  have mx := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 F) w
  have cq := (idealCoprime_iff_notMem_of_isMaximal (m := m) mx).2 (by rwa [Ideal.mem_comap, map_natCast])
  let q : (Ideal (𝓞 F))⁰ := ⟨_, mem_nonZeroDivisors_of_ne_zero cq.1⟩
  obtain ⟨β, f⟩ := (ClassGroup.mk0_eq_one_iff _).1 ((map_mul _ _ _).trans (a2 (ClassGroup.mk0 q)))
  have pt : IsPrimeToPart m β _ := ⟨idealCoprime_mul_iff.2 ⟨a1 (ClassGroup.mk0 q), cq⟩, ⊤, 0, ((Ideal.mul_top _).trans f).symm, trivial⟩
  obtain ⟨z, z0, hz⟩ := cl_y (N := N) n0 (cl_ne m0 pt)
  have := he.1 (Units.ext (mul_right_cancel₀ z0 ((D2 ψ x _ _ z pt hz).symm.trans (D2 ψ' y _ _ z pt hz))))
  rwa [idealExtension_mul₂ _ (a1 _).1 cq.1, idealExtension_mul₂ _ (a1 _).1 cq.1, om_of_isMaximal _ mx, om_of_isMaximal _ mx, show om (D ψ) _ = _ from congrFun h _, mul_right_inj] at this
variable [IsAlgClosed N] (m0 : m ≠ 0) (n0 : n ≠ 0) {γ γ' : N ≃ₐ[F] N} {v v' : Ideal (𝓞 F)} {T} (pv : IsPlaceOver₃ m v) (pv' : IsPlaceOver₃ m v') (h : clL n γ v) (h' : clL n γ' v') (k : clR m e d ⇑(γ'⁻¹ * γ))
include n0 pv pv' h h' k m0
theorem cl_lt (he : clE e) (a : v ∉ T) (b : v' ∉ T ∨ γ' = 1) : ComponentsTrivialAt m d T := by
  obtain ⟨r, h⟩ := h
  obtain ⟨r', h'⟩ := h'
  refine ⟨r + r', fun ν I pt o => ?_⟩
  obtain ⟨y, y0, hy⟩ := cl_y (N := N) n0 (cl_ne m0 pt)
  refine he.1 (Units.ext (mul_right_cancel₀ y0 ((k ν I y pt hy).symm.trans ?_)))
  rw [map_one, Units.val_one, one_mul, AlgEquiv.mul_apply, h ν (Ideal.pow_le_pow_right le_self_add (o v a pv)) y hy]
  exact γ'.symm_apply_eq.2 (b.elim (fun b => h' ν (Ideal.pow_le_pow_right le_add_self (o v' b pv')) y hy) fun b => by rw [b]; rfl).symm
theorem cl_nz (a : v' ≠ v) (b : v ∈ T) (l : ComponentsTrivialAt m d T) (y : N) (ν : F) (hy : y ^ n = algebraMap F N ν) : γ y = y := by
  obtain ⟨r, h⟩ := h
  obtain ⟨r', h'⟩ := h'
  obtain ⟨s, l⟩ := l
  have := pv.1
  obtain rfl | y0 := eq_or_ne y 0
  · exact map_zero γ
  obtain ⟨x, t, t0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) ν
  have t1 : algebraMap F N t ≠ 0 := by simpa using nonZeroDivisors.ne_zero t0
  obtain ⟨ν, hν⟩ : ∃ ν : 𝓞 F, (y * algebraMap F N t) ^ n = algebraMap F N ν := ⟨x * t ^ (n - 1), by
    rw [mul_pow, hy, ← mul_pow_sub_one n0, ← mul_assoc, map_div₀, div_mul_cancel₀ _ t1]; simp⟩
  suffices γ (y * algebraMap F N t) = y * algebraMap F N t by rwa [map_mul, γ.commutes, mul_left_inj' t1] at this
  have z0 := mul_ne_zero y0 t1
  generalize y * algebraMap F N t = z at *
  obtain ⟨i, J, j1, j2⟩ : ∃ c B, v ⊔ B = ⊤ ∧ Ideal.span {ν} = v ^ c * B := ⟨_, Ideal.eq_prime_pow_mul_coprime (fun o => pow_ne_zero n z0 (by rw [hν, Ideal.span_singleton_eq_bot.1 o]; simp)) v⟩
  obtain ⟨c, B, b1, b2⟩ : ∃ c B, v ⊔ B = ⊤ ∧ Ideal.span {(m : 𝓞 F)} = v ^ c * B := ⟨_, Ideal.eq_prime_pow_mul_coprime (by simpa using m0) v⟩
  obtain ⟨α, a1, β, a2, a3⟩ := Submodule.mem_sup.1 ((Ideal.pow_sup_pow_eq_top (m := i + (r + 1)) (n := r' + s + 1) b1).ge (Submodule.mem_top (x := 1 - ν)))
  obtain ⟨u, u1, δ, u2, u3⟩ := Submodule.mem_sup.1 ((Ideal.pow_sup_eq_top (n := r + 1) j1).ge (Submodule.mem_top (x := 1)))
  obtain ⟨ε, e1, e2⟩ := Ideal.mem_span_singleton_mul.1 (show α * δ ∈ Ideal.span {ν} * v ^ (r + 1) by rw [j2, mul_right_comm, ← pow_add]; exact Ideal.mul_mem_mul a1 u2)
  have nr : ∀ w, IsPlaceOver₃ m w → w ≠ v → ν + α - 1 ∈ w ^ (r' + s + 1) := fun w pw o => by
    rw [show ν + α - 1 = -β by linear_combination a3]
    exact neg_mem (Ideal.pow_right_mono ((pw.1.isPrime.mul_le.1 (b2.ge.trans ((Ideal.span_singleton_le_iff_mem _).2 pw.2))).resolve_left fun q =>
      o (pv.1.eq_of_le pw.1.ne_top (have := pw.1.isPrime; Ideal.IsPrime.le_of_pow_le q)).symm) _ a2)
  have ne : ∀ {w : Ideal (𝓞 F)} {x j}, IsPlaceOver₃ m w → x - 1 ∈ w ^ (j + 1) → x ≠ 0 := fun pw o q => pw.1.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [q] using Ideal.pow_le_self (Nat.succ_ne_zero _) o))
  have d1 : δ - 1 ∈ v ^ (r + 1) := by rw [show δ - 1 = -u by linear_combination u3]; exact neg_mem u1
  have d2 : δ + ε - 1 ∈ v ^ (r + 1) := by rw [add_sub_right_comm]; exact add_mem d1 e1
  obtain ⟨I, pt⟩ := cl_pt (m := m) (ne pv' (nr v' pv' a))
  obtain ⟨f, f0, hf⟩ := cl_y (N := N) n0 (ne pv d1)
  obtain ⟨g, g0, hg⟩ := cl_y (N := N) n0 (ne pv d2)
  have q : (z * g / f) ^ n = algebraMap F N (ν + α : 𝓞 F) := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ f0), mul_pow, hν, hg, hf]
    simpa [mul_add, add_mul] using congrArg (fun x : 𝓞 F => algebraMap F N x) e2
  have := k _ I _ pt q
  rw [l _ I pt fun w o pw => Ideal.pow_le_pow_right (by omega) (nr w pw fun q => o (q ▸ b)), map_one, Units.val_one, one_mul] at this
  have : γ _ = _ := (γ'.symm_apply_eq.1 this).trans (h' _ (Ideal.pow_le_pow_right (by omega) (nr v' pv' a)) _ q)
  rwa [map_div₀, map_mul, h _ (Ideal.pow_le_pow_right r.le_succ d1) f hf, h _ (Ideal.pow_le_pow_right r.le_succ d2) g hg, div_left_inj' f0, mul_left_inj' g0] at this
end ProPGrothendieck.RestrictedRamification
