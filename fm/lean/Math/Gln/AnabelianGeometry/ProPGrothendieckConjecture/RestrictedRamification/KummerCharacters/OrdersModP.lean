import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.Counting.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part06
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles UniqueFactorizationMonoid
open scoped Pointwise nonZeroDivisors
theorem l1_cov {α ι B : Type} [Group B] {s : Set α} (κ : α → B) (t : α → ι) {F : Set B} (f : F.Finite) (g : (t '' s).Finite) (h : ∀ a ∈ s, ∀ b ∈ s, t a = t b → κ a / κ b ∈ F) : (κ '' s).Finite := by
  refine (g.biUnion (t := fun i => κ '' (s ∩ t ⁻¹' {i})) ?_).subset ?_
  · rintro _ ⟨b, m, rfl⟩
    refine (f.image (· * κ b)).subset ?_
    rintro _ ⟨a, n, rfl⟩
    exact ⟨_, h a n.1 b m n.2, div_mul_cancel _ _⟩
  · rintro _ ⟨a, m, rfl⟩
    exact Set.mem_biUnion ⟨a, m, rfl⟩ ⟨a, ⟨m, rfl⟩, rfl⟩
variable (p : ℕ) [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
open Classical in
def l1_ev (q : Ideal (𝓞 K)) : Multiplicative (Ideal (𝓞 K) → ZMod p) := ofAdd (Pi.single q 1)
variable {p}
theorem exists_eq_pow_of_orders_mod_eq_one {B : Ideal (𝓞 K)} (b : B ≠ ⊥) (h : om (l1_ev p) B = 1) : ∃ A, B = A ^ p := by
  classical
  have c : ∀ (s : Multiset (Ideal (𝓞 K))) q, (s.map (l1_ev p)).prod.toAdd q = s.count q := fun s q => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s i => rw [Multiset.map_cons, Multiset.prod_cons, toAdd_mul, Pi.add_apply, i, Multiset.count_cons]; simp [l1_ev, Pi.single_apply, add_comm]
  obtain ⟨u, e⟩ := (normalizedFactors B).exists_smul_of_dvd_count (k := p) fun q _ => (ZMod.natCast_eq_zero_iff _ _).1 ((c _ q).symm.trans (congrFun (congrArg toAdd h) q))
  exact ⟨u.prod, by rw [← Multiset.prod_nsmul, ← e, Ideal.prod_normalizedFactors_eq_self b]⟩
theorem l1_fin {B : Type} [CommGroup B] (b : ∀ x : B, x ^ p = 1) (κ : 𝓞 K → B) (k : ∀ x y, x ≠ 0 → y ≠ 0 → κ (x * y) = κ x * κ y) {H : Set _} (h : H.Finite) :
    (κ '' {a | a ≠ 0 ∧ om (l1_ev p) (Ideal.span {a}) ∈ H}).Finite := by
  have k1 : κ 1 = 1 := by simpa using k 1 1 one_ne_zero one_ne_zero
  have kp : ∀ x n, x ≠ 0 → κ (x ^ n) = κ x ^ n := fun x n o => by
    induction n with
    | zero => simpa using k1
    | succ n i => rw [pow_succ, k _ _ (pow_ne_zero _ o) o, i, pow_succ]
  let u : (𝓞 K)ˣ →* B := .mk' (fun x => κ x) fun x y => k _ _ x.ne_zero y.ne_zero
  have : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  have : Finite u.range := CommGroup.finite_of_fg_isMulTorsion _ fun x => isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.out.pos, Subtype.ext (b _)⟩
  have f := l1_cov (s := {a : 𝓞 K × (Ideal (𝓞 K))⁰ | a.1 ≠ 0 ∧ Ideal.span {a.1} = a.2 ^ p}) (κ ·.1) (ClassGroup.mk0 ·.2) (Set.toFinite (u.range : Set B)) (Set.toFinite _) fun a m c n e => by
    obtain ⟨x, y, x0, y0, e⟩ := ClassGroup.mk0_eq_mk0_iff.1 e
    obtain ⟨t, o⟩ := (Ideal.span_singleton_eq_span_singleton (x := y ^ p * c.1) (y := x ^ p * a.1)).1 (by
      rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, m.2, n.2, ← mul_pow, ← mul_pow, e])
    have := congrArg κ o
    rw [k _ _ (mul_ne_zero (pow_ne_zero _ y0) n.1) t.ne_zero, k _ _ (pow_ne_zero _ y0) n.1, k _ _ (pow_ne_zero _ x0) m.1, kp _ _ x0, kp _ _ y0, b, b, one_mul, one_mul] at this
    exact ⟨t, eq_div_iff_mul_eq''.2 this⟩
  refine l1_cov κ (fun a => om (l1_ev p) (Ideal.span {a})) f (h.subset fun _ ⟨_, m, e⟩ => e ▸ m.2) fun a m c n e => ?_
  have z := mul_ne_zero m.1 (pow_ne_zero (p - 1) n.1)
  obtain ⟨A, o⟩ := exists_eq_pow_of_orders_mod_eq_one (p := p) (B := Ideal.span {a * c ^ (p - 1)}) (by simpa using z) (by
    rw [← Ideal.span_singleton_mul_span_singleton, idealExtension_mul₂ _ (by simpa using m.1) (by simp [n.1]), ← Ideal.span_singleton_pow, idealExtension_pow, show om _ _ = _ from e, mul_pow_sub_one hp.out.ne_zero]
    ext q; simp)
  refine ⟨(_, ⟨A, mem_nonZeroDivisors_of_ne_zero fun i => z ?_⟩), ⟨z, o⟩, ?_⟩
  · rwa [i, zero_pow hp.out.ne_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at o
  · show κ _ = _
    rw [k _ _ m.1 (pow_ne_zero _ n.1), kp _ _ n.1, eq_div_iff_mul_eq', mul_assoc, pow_sub_one_mul hp.out.ne_zero, b, mul_one]
variable {m : ℕ}
theorem l1_pt {ν : 𝓞 K} (o : ν ≠ 0) : ∃ I, IsPrimeToPart m ν I := by
  have s0 : Ideal.span {ν} ≠ ⊥ := by simpa using o
  unfold IsPrimeToPart
  generalize Ideal.span {ν} = A at s0
  induction A using induction_on_prime with
  | h₁ => exact (s0 rfl).elim
  | h₂ A u => exact ⟨⊤, idealCoprime_top m, ⊤, 0, by simp [Ideal.isUnit_iff.1 u], trivial⟩
  | h₃ A q a0 r ih =>
    obtain ⟨I, c, J, k, rfl, j⟩ := ih a0
    by_cases s : (m : 𝓞 K) ∈ q
    · exact ⟨I, c, q * J, k + 1, mul_left_comm _ _ _, pow_succ' (m : 𝓞 K) k ▸ Ideal.mul_mem_mul s j⟩
    · exact ⟨q * I, idealCoprime_mul_iff.2 ⟨(idealCoprime_iff_notMem_of_isMaximal ((Ideal.isPrime_of_prime r).isMaximal r.ne_zero)).2 s, c⟩, J, k, (mul_assoc _ _ _).symm, j⟩
theorem l1_ap (m0 : m ≠ 0) {v : Ideal (𝓞 K)} (vm : v.IsMaximal) {a : 𝓞 K} (a0 : a ≠ 0) (r : ℕ) : ∃ ν x y, (∀ u ∉ ({v} : Set _), IsPlaceOver₃ m u → ν - 1 ∈ u ^ r) ∧ x - 1 ∈ v ^ r ∧ y - 1 ∈ v ^ r ∧ ν * x = a * y := by
  classical
  obtain ⟨k, B, b, f⟩ : ∃ c B, v ⊔ B = ⊤ ∧ Ideal.span {a} = v ^ c * B := ⟨_, Ideal.eq_prime_pow_mul_coprime (by simpa using a0) v⟩
  obtain ⟨l, C, c, g⟩ : ∃ c B, v ⊔ B = ⊤ ∧ Ideal.span {(m : 𝓞 K)} = v ^ c * B := ⟨_, Ideal.eq_prime_pow_mul_coprime (by simpa using m0) v⟩
  obtain ⟨s, s1, t, t1, e⟩ := Ideal.isCoprime_iff_exists.1 ((Ideal.isCoprime_iff_sup_eq.2 c).pow (m := k + r) (n := r))
  obtain ⟨s', s2, x, x1, e'⟩ := Ideal.isCoprime_iff_exists.1 ((Ideal.isCoprime_iff_sup_eq.2 b).pow_left (m := r))
  obtain ⟨z, z1, o⟩ := Ideal.mem_span_singleton_mul.1 (show s * x ∈ Ideal.span {a} * v ^ r by rw [f, mul_right_comm, ← pow_add]; exact Ideal.mul_mem_mul s1 x1)
  have n : x - 1 ∈ v ^ r := by rw [← e', sub_add_cancel_right]; exact neg_mem s2
  refine ⟨s + a * t, x, x + (1 - a) * z, fun u n w => ?_, n, by rw [add_sub_right_comm]; exact add_mem n (Ideal.mul_mem_left _ _ z1), by linear_combination a * x * e - (1 - a) * o⟩
  rw [show s + a * t - 1 = (a - 1) * t by linear_combination e]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_right_mono ((w.1.isPrime.mul_le.1 (g.ge.trans ((Ideal.span_singleton_le_iff_mem _).2 w.2))).resolve_left fun i =>
    n (vm.eq_of_le w.1.ne_top (w.1.isPrime.le_of_pow_le i)).symm) r t1)
omit [NumberField K] in
theorem l1_only {v u I J : Ideal (𝓞 K)} {ν : 𝓞 K} {n r : ℕ} (e : Ideal.span {ν} = I * J) (j : (m : 𝓞 K) ^ n ∈ J) (h : ∀ u ∉ ({v} : Set _), IsPlaceOver₃ m u → ν - 1 ∈ u ^ (r + 1)) (um : u.IsMaximal) (l : J ≤ u) : u = v := by
  by_contra o
  have := u.sub_mem ((Ideal.span_singleton_le_iff_mem _).1 (e.le.trans (Ideal.mul_le_right.trans l))) (Ideal.pow_le_self r.succ_ne_zero (h u o ⟨um, um.isPrime.mem_of_pow_mem n (l j)⟩))
  exact um.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using this))
theorem l1_up {A : Type} [CommGroup A] {d : Ideal (𝓞 K) → A} {v : Ideal (𝓞 K)} {m' : ℕ} (m0 : m' ≠ 0) (dv : m ∣ m') (o : (m : 𝓞 K) ∈ v) (h : ComponentsTrivialAt m d {v}) : ComponentsTrivialAt m' d {v} := by
  obtain ⟨r, h⟩ := h
  have dv : (m : 𝓞 K) ∣ m' := Nat.cast_dvd_cast dv
  refine ⟨r + 1, fun ν I ⟨c, J, n, e, j⟩ k => h ν I ⟨idealCoprime_iff.2 ⟨c.1, fun q a b i => (idealCoprime_iff.1 c).2 q a b (q.mem_of_dvd dv i)⟩, J, ?_⟩ fun u a b => Ideal.pow_le_pow_right r.le_succ (k u a ⟨b.1, u.mem_of_dvd dv b.2⟩)⟩
  obtain ⟨i, t⟩ : (m : 𝓞 K) ∈ J.radical := by
    rw [Ideal.radical_eq_sInf]
    exact Ideal.mem_sInf.2 fun {u} a => l1_only e j k (a.2.isMaximal fun z => pow_ne_zero n (Nat.cast_ne_zero.2 m0) (z.le (a.1 j))) a.1 ▸ o
  exact ⟨i, e, t⟩
theorem exists_kummer_characters_surjective (N : Type) [Field N] [Algebra K N] [IsAlgClosure K N] {ζ : K} (z : IsPrimitiveRoot ζ p) : ∃ κ : 𝓞 K → (N ≃ₐ[K] N) →* Multiplicative (ZMod p), (∀ a, κ a ∈ ContinuousCharactersModN p _) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 → κ (x * y) = κ x * κ y) ∧ (∀ (a : 𝓞 K) (y : N) g, y ^ p = algebraMap K N a → g y = y → κ a g = 1) ∧ ∀ ψ ∈ ContinuousCharactersModN p _, ∃ a ≠ 0, κ a = ψ := by
  classical
  have := IsAlgClosure.isAlgClosed K (K := N)
  have z' := z.map_of_injective (algebraMap K N).injective
  let e : Multiplicative (ZMod p) →* N := (AddChar.zmodChar p z'.pow_eq_one).toMonoidHom
  have ei : Function.Injective e := (injective_iff_map_eq_one e).2 fun t o => ((AddChar.zmodChar_primitive_of_primitive_root p z').zmod_char_eq_one_iff p _).1 o
  have ef : ∀ (g : N ≃ₐ[K] N) t, g (e t) = e t := fun g t => (map_pow g _ _).trans (congrArg (· ^ _) (g.commutes ζ))
  have eq : ∀ a b : N, b ≠ 0 → a ^ p = b ^ p → ∃ t, a = e t * b := fun a b o h => by
    obtain ⟨i, -, k⟩ := z'.eq_pow_of_pow_eq_one (ξ := a / b) (by rw [div_pow, h, div_self (pow_ne_zero _ o)])
    exact ⟨ofAdd i, (div_eq_iff o).1 (k.symm.trans (AddChar.zmodChar_apply' z'.pow_eq_one i).symm)⟩
  choose r hr using fun a : 𝓞 K => IsAlgClosed.exists_pow_nat_eq (algebraMap K N a) hp.out.pos
  have n0 : ∀ {a : 𝓞 K} {y : N}, a ≠ 0 → y ^ p = algebraMap K N a → y ≠ 0 := fun a h => ne_zero_pow hp.out.ne_zero (h ▸ by simpa using a)
  have : ∀ a : 𝓞 K, ∃ ψ : (N ≃ₐ[K] N) →* Multiplicative (ZMod p), (a = 0 → ψ = 1) ∧ ∀ y g, y ^ p = algebraMap K N a → g y = e (ψ g) * y := fun a => by
    by_cases o : a = 0
    · exact ⟨1, fun _ => rfl, fun y g h => by rw [show y = 0 from pow_eq_zero_iff hp.out.ne_zero |>.1 (by simpa [o] using h)]; simp⟩
    have r0 := n0 o (hr a)
    choose j k using fun g : N ≃ₐ[K] N => eq (g (r a)) _ r0 (by rw [← map_pow, hr, g.commutes])
    refine ⟨.mk' j fun g h => ei (mul_right_cancel₀ r0 ?_), fun h => (o h).elim, fun y g h => ?_⟩
    · rw [← k, AlgEquiv.mul_apply, k h, map_mul, ef, k g, map_mul]; ring
    · obtain ⟨t, rfl⟩ := eq y _ r0 (h.trans (hr a).symm)
      rw [map_mul, ef, k g, mul_left_comm]; rfl
  choose κ k0 k using this
  have u : ∀ {a : 𝓞 K} {y : N} {g : N ≃ₐ[K] N} {t}, a ≠ 0 → y ^ p = algebraMap K N a → g y = e t * y → κ a g = t := fun a h i => ei (mul_right_cancel₀ (n0 a h) ((k _ _ _ h).symm.trans i))
  have o : ∀ (a : 𝓞 K) (y : N) g, y ^ p = algebraMap K N a → g y = y → κ a g = 1 := fun a y g h i => if c : a = 0 then by rw [k0 a c]; rfl else u c h (by simpa using i)
  refine ⟨κ, fun a => Subgroup.isOpen_mono (fun g h => o a _ g (hr a) h) (stabilizer_isOpen_of_isIntegral (K := K) (r a)), fun x y a b => MonoidHom.ext fun g =>
    u (y := r x * r y) (mul_ne_zero a b) (by simp [mul_pow, hr]) (by rw [map_mul, k x _ g (hr x), k y _ g (hr y), MonoidHom.mul_apply, map_mul]; ring), o, fun ψ c => ?_⟩
  obtain ⟨b, b0, h⟩ := kummer_intermediate_field K N ⊥ (fun g => e.toHomUnits (ψ g)) (IsLocallyConstant.comp (f := ψ) ((IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    Filter.mem_of_superset ((IsOpen.preimage (continuous_const_mul g⁻¹) c).mem_nhds (by simp)) fun x i => (inv_mul_eq_one.1 (by simpa using i)).symm) _) fun g _ h _ => by simp [ef]
  replace h : ∀ g : N ≃ₐ[K] N, g b = e (ψ g) * b := fun g => h g (by simp)
  obtain ⟨a, i⟩ := IntermediateField.mem_bot.1 (show b ^ p ∈ (⊥ : IntermediateField K N) by
    rw [← InfiniteGalois.fixedField_bot]
    intro g
    show g.1 _ = _
    rw [map_pow, h, mul_pow, ← map_pow, show ψ g ^ p = 1 by simpa using pow_card_eq_one' (x := ψ g), map_one, one_mul])
  obtain ⟨x, y, y0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have y1 : algebraMap K N y ≠ 0 := by simpa using nonZeroDivisors.ne_zero y0
  have w : (b * algebraMap K N y) ^ p = algebraMap K N (x * y ^ (p - 1) : 𝓞 K) := by
    rw [mul_pow, ← i, ← mul_pow_sub_one hp.out.ne_zero, map_div₀, ← mul_assoc, div_mul_cancel₀ _ y1]; simp
  have x0 : x * y ^ (p - 1) ≠ 0 := fun c => pow_ne_zero p (mul_ne_zero b0 y1) (by rw [w, c]; simp)
  exact ⟨_, x0, MonoidHom.ext fun g => u x0 w (by rw [map_mul, h, g.commutes, mul_assoc])⟩
theorem l1_lin {E V : Type} [AddCommGroup E] [Module (ZMod p) E] [AddCommGroup V] [Module (ZMod p) V] (Γ : AddSubmonoid (E × V)) (h : ∀ x ∈ Γ, x.1 = 0 → x.2 = 0) : ∃ l : E →ₗ[ZMod p] V, ∀ x ∈ Γ, l x.1 = x.2 := by
  let S : Submodule (ZMod p) (E × V) := ⟨Γ, fun c x m => by rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]; exact Γ.nsmul_mem m _⟩
  obtain ⟨g, e⟩ := ((LinearMap.fst _ E V).comp S.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x o => Subtype.ext (Prod.ext o (h _ x.2 o)))
  exact ⟨((LinearMap.snd _ E V).comp S.subtype).comp g, fun x m => congrArg (·.1.2) (LinearMap.congr_fun e ⟨x, m⟩)⟩
variable (p) in
def continuousCharacterSubgroup (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Subgroup (G →* Multiplicative (ZMod p)) where
  carrier := ContinuousCharactersModN p G
  mul_mem' {a b} x y := Subgroup.isOpen_mono (H₁ := a.ker ⊓ b.ker) (fun _ o => (congrArg₂ (· * ·) o.1 o.2).trans (mul_one _)) (IsOpen.inter x y)
  one_mem' := by simp [ContinuousCharactersModN]
  inv_mem' {a} x := Subgroup.isOpen_mono (H₁ := a.ker) (fun _ o => inv_eq_one.2 o) x
theorem l1_exp {G : Type} [Group G] (x : G →* Multiplicative (ZMod p)) : x ^ p = 1 := MonoidHom.ext fun g => by simpa using pow_card_eq_one' (x := x g)
theorem l1_mod (Q : Type) [CommGroup Q] [Finite Q] (h : ∀ x : Q, x ^ p = 1) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (_ : Finite V), Nonempty (Q ≃* Multiplicative V) :=
  ⟨Additive Q, inferInstance, AddCommGroup.zmodModule h, inferInstance, ⟨.refl Q⟩⟩
theorem l1_of (lk : LocalPowersAndCharacters) (rm : ReciprocityAllExponents) (e1 : E1) : L1 := by
  classical
  intro p m hp K N _ _ _ _ _ h2 pm m0 z
  unfold Lc
  rw [pow_one]
  intro ψ c d w fd pw lt
  obtain ⟨κ, k1, k2, k3, k4⟩ := exists_kummer_characters_surjective N z.choose_spec
  have cm : ∀ {q : Ideal (𝓞 N)}, q.IsMaximal → (q.comap (algebraMap (𝓞 K) (𝓞 N))).IsMaximal := fun _ => CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
  have cn : ∀ (q : Ideal (𝓞 N)) (n : ℕ), (n : 𝓞 K) ∈ q.comap (algebraMap (𝓞 K) (𝓞 N)) ↔ (n : 𝓞 N) ∈ q := fun q n => by rw [Ideal.mem_comap, map_natCast]
  obtain ⟨v, hv⟩ : ∃ v, v = w.comap (algebraMap (𝓞 K) (𝓞 N)) := ⟨_, rfl⟩
  rw [← hv] at lt
  have vm : v.IsMaximal := hv ▸ cm pw.1
  have mv : (m : 𝓞 K) ∈ v := hv ▸ (cn _ _).2 pw.2
  obtain ⟨l1, l2, l3⟩ := lk p m K N h2 pm m0 z w pw v hv
  obtain ⟨r0, l1⟩ := l1 1
  have S := l1_fin l1_exp κ k2 (H := Subgroup.zpowers (l1_ev p v)) (by first | exact ((finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.out.pos, by ext q; simp⟩))) | apply ((finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.out.pos, by ext q; simp⟩))) | (unfold MvPolynomial.coeff at *; exact ((finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.out.pos, by ext q; simp⟩)))))
  have : ∀ s : (N ≃ₐ[K] N) →* Multiplicative (ZMod p), ∃ (n r : ℕ), n ≠ 0 ∧ ∀ ν, (∀ u : Ideal (𝓞 K), u ≠ v → IsPlaceOver₃ n u → ν - 1 ∈ u ^ r) → κ ν = s → s = 1 := fun s => by
    by_cases o : s ∈ ContinuousCharactersModN p _ ∧ s ≠ 1
    swap
    · exact ⟨1, 0, one_ne_zero, fun ν _ e => by_contra fun n => o ⟨e ▸ k1 ν, n⟩⟩
    obtain ⟨g, q, a, b, f, n⟩ : ∃ g q, q.IsMaximal ∧ (m : 𝓞 N) ∉ q ∧ IsFrobeniusElementAt g q ∧ s g ≠ 1 := by_contra fun n => o.2 (MonoidHom.ext fun g =>
      (frobenius_generation_holds K N s.ker m m0 o.1 fun g q a b f => by_contra fun i => n ⟨g, q, a, b, f, i⟩).ge (Subgroup.mem_top g))
    have n0 := mt Ideal.absNorm_eq_zero_iff.1 (ringOfIntegers_ne_bot_of_isMaximal (cm a))
    obtain ⟨r, h⟩ := (lk p _ K N h2 (pm.mul_right _) (mul_ne_zero m0 n0) z q ⟨a, by rw [Nat.cast_mul]; exact q.mul_mem_left _ ((cn _ _).1 (Ideal.absNorm_mem _))⟩ _ rfl).1 1
    refine ⟨_, r, n0, fun ν i e => (n ?_).elim⟩
    obtain ⟨y, y1, y2⟩ := h ν (i _ (fun t => b ((cn _ _).1 (t ▸ mv))) ⟨cm a, Ideal.absNorm_mem _⟩)
    exact e ▸ k3 ν y g (by simpa using y1) (y2 g (NumberFieldCase₂.H.smul_eq_self_of_frobenius a f))
  choose n r n0 hn using this
  obtain ⟨M, hM⟩ : ∃ M, M = m * ∏ s ∈ S.toFinset, n s := ⟨_, rfl⟩
  have M0 : M ≠ 0 := hM ▸ mul_ne_zero m0 (Finset.prod_ne_zero_iff.2 fun s _ => n0 s)
  have mM : m ∣ M := ⟨_, hM⟩
  have nz : ∀ {ν : 𝓞 K} {I}, IsPrimeToPart M ν I → ν ≠ 0 := fun ⟨a, J, k, e, j⟩ o => mul_ne_zero a.1 (fun t : J = ⊥ => pow_ne_zero k (Nat.cast_ne_zero.2 M0) (t.le j)) (e.symm.trans (by simp [o]))
  let Q := continuousCharacterSubgroup p (stabilizer (N ≃ₐ[K] N) w)
  have : Finite Q := Set.finite_of_encard_eq_coe (l2.trans (by norm_cast))
  obtain ⟨V, _, _, _, ⟨ε⟩⟩ := l1_mod Q fun x => Subtype.ext (l1_exp _)
  let ρ : ∀ φ ∈ ContinuousCharactersModN p (N ≃ₐ[K] N), V := fun φ (o : IsOpen (φ.ker : Set (N ≃ₐ[K] N))) => (ε ⟨φ.comp (Subgroup.subtype _), o.preimage continuous_subtype_val⟩).toAdd
  have ρm : ∀ x y, x ≠ 0 → y ≠ 0 → ρ _ (k1 (x * y)) = ρ _ (k1 x) + ρ _ (k1 y) := fun x y a b => by
    rw [← toAdd_mul, ← map_mul]
    exact congrArg (fun q => (ε q).toAdd) (Subtype.ext (congrArg (MonoidHom.comp · _) (k2 x y a b)))
  have ρ0 : ∀ x, x - 1 ∈ v ^ r0 → ρ _ (k1 x) = 0 := fun x a => let ⟨y, b, c⟩ := l1 x a; ε.map_eq_one_iff.2 (Subtype.ext (MonoidHom.ext fun g => k3 x y g (by simpa using b) (c g g.2)))
  let R := S.toFinset.sup r + 1
  obtain ⟨l, hl⟩ := l1_lin (p := p) ⟨⟨{x | ∃ ν I, IsPrimeToPart M ν I ∧ (∀ u ∉ ({v} : Set _), IsPlaceOver₃ M u → ν - 1 ∈ u ^ R) ∧ x = ((om (l1_ev p) I).toAdd, ρ _ (k1 ν))}, by
    rintro _ _ ⟨ν, I, a, b, rfl⟩ ⟨ν', I', a', b', rfl⟩
    refine ⟨ν * ν', I * I', ⟨idealCoprime_mul_iff.2 ⟨a.1, a'.1⟩, ?_⟩, fun u s t => ?_, by rw [idealExtension_mul₂ _ a.1.1 a'.1.1, ρm _ _ (nz a) (nz a')]; rfl⟩
    · obtain ⟨-, J, k, e, j⟩ := a
      obtain ⟨-, J', k', e', j'⟩ := a'
      exact ⟨J * J', k + k', by rw [← Ideal.span_singleton_mul_span_singleton, e, e', mul_mul_mul_comm], pow_add (M : 𝓞 K) k k' ▸ Ideal.mul_mem_mul j j'⟩
    · rw [show ν * ν' - 1 = ν * (ν' - 1) + (ν - 1) by ring]
      exact add_mem (Ideal.mul_mem_left _ _ (b' u s t)) (b u s t)⟩, 1, ⊤, ⟨idealCoprime_top M, ⊤, 0, by simp, trivial⟩, by simp, by rw [idealExtension_top₂, ρ0 1 (by simp)]; rfl⟩ (by
    rintro _ ⟨ν, I, a, b, rfl⟩ (o : om (l1_ev p) I = 1)
    have s : κ ν ∈ S.toFinset := S.mem_toFinset.2 ⟨ν, ⟨nz a, by
      obtain ⟨a, J, k, e, j⟩ := a
      rw [e, idealExtension_mul₂ _ a.1 (fun t : J = ⊥ => pow_ne_zero k (Nat.cast_ne_zero.2 M0) (t.le j)), o, one_mul]
      exact idealExtension_mem_subgroup _ _ fun q x y => l1_only e j b x y ▸ Subgroup.mem_zpowers _⟩, rfl⟩
    exact ε.map_eq_one_iff.2 <| Subtype.ext (congrArg (MonoidHom.comp · _) (hn _ ν (fun u x y => Ideal.pow_le_pow_right ((Finset.le_sup s).trans (Nat.le_succ _))
      (b u x ⟨y.1, u.mem_of_dvd (Nat.cast_dvd_cast (hM ▸ (Finset.dvd_prod_of_mem n s).mul_left m)) y.2⟩)) rfl)))
  let D : Module.Dual (ZMod p) V → Ideal (𝓞 K) → Multiplicative (ZMod p) := fun χ q => ofAdd (χ (l (l1_ev p q).toAdd))
  have cD : ∀ χ ν I, IsPrimeToPart M ν I → (∀ u ∉ ({v} : Set _), IsPlaceOver₃ M u → ν - 1 ∈ u ^ R) → om (D χ) I = ofAdd (χ (ρ _ (k1 ν))) := fun χ ν I a b =>
    (idealExtension_map (χ.comp l).toAddMonoidHom.toMultiplicative (l1_ev p) I).trans (congrArg (fun x => ofAdd (χ x)) (hl _ ⟨ν, I, a, b, rfl⟩))
  have ex : CharacterExistenceModPow p M 1 K N := e1 p M K N h2 (pm.trans mM) M0 z
  have rc := rm p M K N h2 (pm.trans mM) M0 z 1
  unfold CharacterExistenceModPow at ex
  unfold ReciprocityModPrimePower at rc
  rw [pow_one] at ex rc
  choose Ψ p1 p2 using fun χ => ex (D χ) ⟨R + r0, fun ν I a b => by
    rw [cD χ ν I a fun u _ t => Ideal.pow_le_pow_right le_self_add (b u id t), ρ0 ν (Ideal.pow_le_pow_right le_add_self (b v id ⟨vm, v.mem_of_dvd (Nat.cast_dvd_cast mM) mv⟩)), map_zero]; rfl⟩
  have z0 : ∀ χ, ComponentsTrivialAt M (D χ) {v} → χ = 0 := fun χ ⟨t, h⟩ => LinearMap.ext fun x => by
    obtain ⟨φ, a, b⟩ := l3 _ (ε.symm (ofAdd x)).2
    obtain ⟨a', a0, rfl⟩ := k4 φ a
    obtain ⟨ν, s, s', o1, o2, o3, e⟩ := l1_ap M0 vm a0 (r0 + (R + t))
    have u : ∀ s, s - 1 ∈ v ^ (r0 + (R + t)) → s ≠ 0 := fun s i j => vm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [j] using Ideal.pow_le_self (by omega) i))
    have ν0 := left_ne_zero_of_mul (e ▸ mul_ne_zero a0 (u _ o3))
    obtain ⟨I, i⟩ := l1_pt (m := M) ν0
    have f := (ρm _ _ ν0 (u _ o2)).symm.trans ((congrArg (fun x => ρ _ (k1 x)) e).trans (ρm _ _ a0 (u _ o3)))
    rw [ρ0 s (Ideal.pow_le_pow_right le_self_add o2), ρ0 s' (Ideal.pow_le_pow_right le_self_add o3), add_zero, add_zero] at f
    rw [show x = ρ _ (k1 a') from ε.symm_apply_eq.1 (Subtype.ext (MonoidHom.ext b)), ← f]
    exact (cD χ ν I i fun u a b => Ideal.pow_le_pow_right (by omega) (o1 u a b)).symm.trans (h ν I i fun u a b => Ideal.pow_le_pow_right (by omega) (o1 u a b))
  have key : ∀ φ a φ' a' e e', Fd M φ e → Fd M φ' e' → ρ φ a = ρ φ' a' → ComponentsTrivialAt M (e / e') {v} := fun φ a φ' a' e e' f f' o => by
    obtain ⟨t, h⟩ := rc (φ / φ') ((continuousCharacterSubgroup p _).div_mem a a') (e / e') fun g q x y i => congrArg₂ (· / ·) (f g q x y i) (f' g q x y i)
    refine ⟨t, fun ν I x y => h ν I x fun u i => y u fun j => i fun w' b j' g i' => ?_⟩
    have := pw.1
    obtain ⟨s, rfl⟩ := gal_trans K N w w' (hv.symm.trans (j.symm.trans j'.symm))
    have := DFunLike.congr_fun (congrArg Subtype.val (ε.injective o)) ⟨s⁻¹ * g * s, by rw [mem_stabilizer_iff, mul_smul, mul_smul, i', inv_smul_smul]⟩
    exact div_eq_one.2 (by simpa using this)
  have : Finite (Module.Dual (ZMod p) V) := .of_injective _ DFunLike.coe_injective
  have sj := (Finite.injective_iff_surjective_of_equiv (f := fun χ => ρ _ (p1 χ)) (Module.finBasis (ZMod p) V).toDualEquiv.symm.toEquiv).1 fun χ χ' o =>
    sub_eq_zero.1 (z0 _ (key _ (p1 χ) _ (p1 χ') _ _ (p2 χ) (p2 χ') o))
  have fin : ∀ φ a e, Fd M φ e → ComponentsTrivialAt M e {v} → ρ φ a = ρ _ (p1 0) := fun φ a e f ⟨t, h⟩ => by
    obtain ⟨χ, o⟩ := sj (ρ φ a)
    obtain ⟨t', h'⟩ := key _ (p1 χ) _ a _ _ (p2 χ) f o
    obtain rfl := z0 χ ⟨t + t', fun ν I x y => by
      rw [← div_mul_cancel (D χ) e]
      exact (om_mul_fun _ _ I).trans (by rw [h ν I x fun u a b => Ideal.pow_le_pow_right le_self_add (y u a b), h' ν I x fun u a b => Ideal.pow_le_pow_right le_add_self (y u a b), mul_one])⟩
    exact o.symm
  intro g i
  exact DFunLike.congr_fun (congrArg Subtype.val (ε.injective <| (fin ψ c d (fun g q a b => fd g q a fun t => b (q.mem_of_dvd (Nat.cast_dvd_cast mM) t)) (l1_up M0 mM mv lt)).trans
    (fin 1 (continuousCharacterSubgroup p _).one_mem (fun _ => 1) (fun _ _ _ _ _ => rfl) ⟨0, fun _ I _ _ => idealExtension_const_one I⟩).symm)) ⟨g, i⟩
end ProPGrothendieck.RestrictedRamification
