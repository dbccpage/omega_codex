import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Flatness.KrullAkizukiHironaka
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity
open Function Polynomial
variable {T k A B : Type} [CommRing T] [Field k] [Ring A] [Algebra T A] [Ring B] [Algebra T B] {J : Ideal T} {w : T} {x₀ : T →+* k}

variable (T) in
theorem exists_quot (P : A → Prop) (zero : P 0) (add : ∀ a b, P a → P b → P (a + b)) (mul : ∀ a b, P a → P (b * a) ∧ P (a * b)) :
    ∃ (Q : Type) (_ : Ring Q) (_ : Algebra T Q) (q : A →ₐ[T] Q), Surjective q ∧ ∀ a, q a = 0 ↔ P a := by
  let I : Ideal A := ⟨⟨⟨{a | P a}, add _ _⟩, zero⟩, fun b a h => (mul a b h).1⟩
  have : I.IsTwoSided := ⟨fun b h => (mul _ b h).2⟩
  exact ⟨A ⧸ I, inferInstance, inferInstance, Ideal.Quotient.mkₐ T I, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

variable (A) in
theorem exists_mod (t : T) : ∃ (Q : Type) (_ : Ring Q) (_ : Algebra T Q) (q : A →ₐ[T] Q), Surjective q ∧ ∀ a, q a = 0 ↔ ∃ b : A, a = t • b :=
  exists_quot T _ ⟨0, by simp⟩ (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp⟩) (by rintro _ b ⟨a, rfl⟩; exact ⟨⟨b * a, by simp⟩, a * b, by simp⟩)

theorem exists_idem (ρ : B →ₐ[T] A) (θ : B →ₐ[T] T) {f} (one : θ f = 1) (nil : IsNilpotent (ρ (f * (1 - f)))) :
    ∃ y, θ (y * f) = 1 ∧ IsIdempotentElem (ρ (y * f)) := by
  obtain ⟨n, z⟩ := nil
  obtain ⟨a, b, e⟩ := (show IsCoprime (X : T[X]) (1 - X) from ⟨1, 1, by ring⟩).pow (m := n + 1) (n := n + 1)
  refine ⟨aeval f (a * X ^ n), by simpa [one] using congrArg (fun P => θ (aeval f P)) e, ?_⟩
  have : a * X ^ n * X * (a * X ^ n * X) = a * X ^ n * X - a * b * X * (1 - X) * (X * (1 - X)) ^ n := by
    rw [mul_pow]; linear_combination a * X ^ n * X * e
  have := congrArg (fun P => ρ (aeval f P)) this
  simp only [map_mul, map_sub, map_pow, map_one, aeval_X] at this z ⊢
  rwa [z, mul_zero, sub_zero] at this

theorem factor {R M N P : Type} [CommRing R] [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N] [AddCommGroup P] [Module R P] {x : T →+* R}
    (q : M →ₗ[T] N) (su : Surjective q) (f : M →ₛₗ[x] P) (z : ∀ a, q a = 0 → f a = 0) : ∃ V : N →ₛₗ[x] P, ∀ a, V (q a) = f a :=
  ⟨((LinearMap.ker q).liftQ f z).comp (q.quotKerEquivOfSurjective su).symm.toLinearMap,
    fun a => congrArg ((LinearMap.ker q).liftQ f z) ((q.quotKerEquivOfSurjective su).symm_apply_apply (Submodule.Quotient.mk a))⟩

theorem At.zero (h : At J x₀) {r} : x₀ r = 0 ↔ r ∈ J := not_iff_not.1 (isUnit_iff_ne_zero.symm.trans h.unit)

theorem eig_left {n y : A} {c : T} (h : n * y = c • y) (i : ℕ) : n ^ i * y = c ^ i • y := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, mul_assoc, h, mul_smul_comm, ih, smul_smul, pow_succ']

theorem eig_right {n y : A} {c : T} (h : y * n = c • y) (i : ℕ) : y * n ^ i = c ^ i • y := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, h, smul_smul, pow_succ]

theorem exists_level [IsNoetherianRing T] [Module.Finite T A] [pr : J.IsPrime] (no : Normal J) (ρ : B →ₐ[T] A) (θ : B →ₐ[T] T) (h₀ : At J x₀)
    (V₀ : A →ₛₗ[x₀] k) (e₀ : ∀ f, V₀ (ρ f) = x₀ (θ f)) (hS : ∃ f, θ f = 1 ∧ ∀ y z, θ z ∈ J → ∃ (n : ℕ) (b : A), ρ (y * f * z) ^ n = w • b)
    (hU : ∀ k : ℕ, ∃ u, θ u ∉ J ∧ ∀ a, V₀ a = 0 → ∃ c ∉ J, c • (ρ u * a * ρ u) ∈ (Ideal.span {w} ⊔ J ^ k) • (⊤ : Submodule T A)) (n : ℕ) :
    ∃ m > n, ∀ {R : Type} [CommRing R] {x : T →+* R}, Jets J w m x → ∀ V : A →ₛₗ[x] R, (∀ f, θ f = 1 → IsUnit (V (ρ f))) →
      ∃ e u, θ e = 1 ∧ u * V (ρ e * ρ e) = 1 ∧
        ∀ k ≤ 1, ∀ a, x w ^ k ∣ u * V (ρ e * a * ρ e) → ∃ t, x w ^ (k + n) ∣ u * V (ρ e * a * ρ e) - x w ^ k * x t := by
  obtain ⟨Q, _, _, q, su, kq⟩ := exists_mod A w
  have := Module.Finite.of_surjective q.toLinearMap su
  obtain ⟨ℓ, sh⟩ := exists_short T Q
  obtain ⟨m, lm⟩ := exists_gt (ℓ * (1 + n) + n)
  refine ⟨m + 1, by omega, fun {R _ x} h V un => ?_⟩
  obtain ⟨Q', _, _, q', -, kq'⟩ := exists_mod A (w ^ (m + 1))
  obtain ⟨e, oe, ie, nil⟩ : ∃ e, θ e = 1 ∧ q' (ρ e) * q' (ρ e) = q' (ρ e) ∧ ∀ z, θ z ∈ J → IsNilpotent (q (ρ e) * q (ρ z)) := by
    obtain ⟨f, o, hS⟩ := hS
    obtain ⟨i, b, eb⟩ := hS 1 (1 - f) (by simp [o])
    rw [one_mul] at eb
    obtain ⟨y, oy, iy⟩ := exists_idem (q'.comp ρ) θ o ⟨i * (m + 1), by rw [AlgHom.comp_apply, ← map_pow, pow_mul, eb, _root_.smul_pow, kq']; exact ⟨_, rfl⟩⟩
    exact ⟨_, oy, iy, fun z mz => (hS y z mz).imp fun i e => by rwa [← map_mul, ← map_mul, ← map_pow, kq]⟩
  have down {a b} (e : q' a = q' b) : q a = q b ∧ V a = V b := by
    obtain ⟨c, e⟩ := (kq' (a - b)).1 (by simp [e])
    constructor <;> rw [← sub_eq_zero, ← map_sub, e]
    exacts [(kq _).2 ⟨_, by rw [pow_succ', mul_smul]⟩, by simp [h.zero]]
  have iq : q (ρ e) * q (ρ e) = q (ρ e) := by rw [← map_mul] at ie ⊢; exact (down ie).1
  have rad : J ≤ (Ideal.torsionOf T Q (q (ρ e))).radical := fun r mr => by
    obtain ⟨i, z⟩ := nil (r • 1) (by simpa)
    exact ⟨i, by rw [Ideal.mem_torsionOf_iff, ← eig_left (n := q (ρ e) * q (ρ (r • 1))) (by simp [iq]), z, zero_mul]⟩
  have key (y) (l : q (ρ e) * q y = q y) (r : q y * q (ρ e) = q y) (z : V₀ y = 0) : ∃ c ∉ J, c • q y = 0 := by
    obtain ⟨k, lk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian _)
    obtain ⟨u, nu, hu⟩ := hU k
    obtain ⟨c, nc, mc⟩ := hu y z
    have le : Ideal.span {w} ⊔ J ^ k ≤ Ideal.torsionOf T Q (q (ρ e)) :=
      sup_le (by rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_torsionOf_iff, ← map_smul, kq]; exact ⟨_, rfl⟩) lk
    have z : q (ρ e) * q (c • (ρ u * y * ρ u)) = 0 := Submodule.smul_induction_on (p := fun a => q (ρ e) * q a = 0) mc
      (fun r mr a _ => by rw [map_smul, mul_smul_comm, ← smul_mul_assoc, (Ideal.mem_torsionOf_iff _ _).1 (le mr), zero_mul]) fun a b i j => by simp [mul_add, i, j]
    obtain ⟨i, zi⟩ := nil (θ u • 1 - u) (by simp)
    have a := eig_left (n := q (ρ e) * q (ρ (θ u • 1 - u))) (y := c • (q y * q (ρ u))) (c := θ u) (by
      simp only [map_smul, map_mul, map_sub, map_one, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, ← mul_assoc, l] at z ⊢
      linear_combination (norm := module) -z) i
    rw [zi, zero_mul] at a
    have b := eig_right (n := q (ρ e) * q (ρ (θ u • 1 - u))) (y := θ u ^ i • c • q y) (c := θ u) (by
      simp only [map_smul, map_sub, map_one, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, ← mul_assoc, r]
      linear_combination (norm := module) a) i
    rw [zi, mul_zero] at b
    have := mt (pr.mem_of_pow_mem i) nu
    exact ⟨_, pr.mul_notMem this (pr.mul_notMem this nc), by rw [mul_smul, mul_smul, ← b]⟩
  have iq₂ (a) : a * q (ρ e) * q (ρ e) = a * q (ρ e) := by rw [mul_assoc, iq]
  have ie₂ (a) : a * q' (ρ e) * q' (ρ e) = a * q' (ρ e) := by rw [mul_assoc, ie]
  have cyc (a) : ∃ c ∉ J, ∃ (α : T) (b : A), c • (ρ e * a * ρ e) = α • ρ e + w • b := by
    obtain ⟨α, c, nc, ec⟩ := h₀.surj (V₀ (ρ e * a * ρ e))
    obtain ⟨d, nd, z⟩ := key (c • (ρ e * a * ρ e) - α • ρ e) (by simp [mul_sub, ← mul_assoc, iq]) (by simp [sub_mul, iq, iq₂]) (by simp [ec, e₀, oe])
    obtain ⟨b, eb⟩ := (kq _).1 ((map_smul q _ _).trans z)
    exact ⟨d * c, pr.mul_notMem nd nc, d * α, b, by rw [← eb]; module⟩
  obtain ⟨u, hu⟩ := (un (e * e) (by simp [oe])).exists_left_inv
  rw [map_mul] at hu
  obtain ⟨χ, eχ⟩ : ∃ χ : A →ₛₗ[x] R, ∀ a, χ a = u * V (ρ e * a * ρ e) := ⟨u • V.comp (LinearMap.mulLeftRight T (ρ e, ρ e)), fun _ => rfl⟩
  have cg (a b) (k : q' (ρ e * a * ρ e) = q' (ρ e * b * ρ e)) : χ a = χ b := by rw [eχ, eχ, (down k).2]
  have χ₁ : χ (ρ e) = 1 := by rw [cg _ 1 (by simp [ie]), eχ, mul_one, hu]
  have χ₂ (a) : χ (ρ e * a * ρ e) = χ a := cg _ _ (by simp [← mul_assoc, ie, ie₂])
  refine ⟨e, u, oe, hu, fun k lk a dv => ?_⟩
  rw [← eχ] at dv ⊢
  refine h.scalar no sh χ (q.toLinearMap ∘ₗ LinearMap.mulLeftRight T (ρ e, ρ e)) ⟨_, χ₁⟩ (fun a b => ⟨a * (ρ e * b), ?_⟩) (fun a z => ?_)
    (fun a dv P p (an : ∀ r : T, r • q (ρ e * a * ρ e) = 0 → _) => ?_) dv n (by nlinarith)
  · suffices ∀ i a, x w ^ i ∣ χ (a * (ρ e * b)) - χ a * χ b by simpa [h.zero, sub_eq_zero] using this (m + 1) a
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro a
      obtain ⟨c, nc, α, a', ea⟩ := cyc a
      obtain ⟨y, ey⟩ := ih a'
      have e₁ := congrArg χ ea
      have e₂ := congrArg (fun a => χ (a * (ρ e * b))) ea
      simp only [add_mul, smul_mul_assoc, map_add, map_smulₛₗ, smul_eq_mul, χ₁, χ₂] at e₁ e₂
      rw [cg _ (a * (ρ e * b)) (by simp [← mul_assoc, ie, ie₂]), cg (ρ e * _) b (by simp [← mul_assoc, ie])] at e₂
      exact (h.unit.2 nc).dvd_mul_left.1 ⟨y, by linear_combination e₂ - χ b * e₁ + x w * ey⟩
  · obtain ⟨b, eb⟩ := (kq (ρ e * a * ρ e)).1 z
    exact ⟨b, by rw [← χ₂, eb]; exact χ.map_smulₛₗ _ _⟩
  · refine lt_of_le_not_ge (rad.trans (p.radical_le_iff.2 fun r mr => an r ?_)) fun le => ?_
    · rw [mul_assoc, map_mul, ← smul_mul_assoc, (Ideal.mem_torsionOf_iff _ _).1 mr, zero_mul]
    obtain ⟨c, nc, α, a', ea⟩ := cyc a
    have e₁ := congrArg χ ea
    simp only [map_add, map_smulₛₗ, smul_eq_mul, χ₁, χ₂] at e₁
    obtain ⟨y, ey⟩ := dv
    have : α ∈ J := h.mem.1 ⟨x c * y - χ a', by linear_combination x c * ey - e₁⟩
    obtain ⟨d, nd, z⟩ := key (α • ρ e) (by simp [iq]) (by simp [iq]) (by simp [h₀.zero.2 this])
    exact pr.mul_notMem nd nc (le (an _ (by rw [mul_smul, ← map_smul q c, ea, map_add, (kq (w • a')).2 ⟨_, rfl⟩, add_zero, z])))

variable {R R' : Type} [CommRing R] [CommRing R'] {x : T →+* R} [pr : J.IsPrime]

theorem At.lift (h : At J x) (y : T →+* R') (z : ∀ r, x r = 0 → y r = 0) (u : ∀ r ∉ J, IsUnit (y r)) : ∃ ψ : R →+* R', ψ.comp x = y := by
  let f : Localization.AtPrime J →+* R := IsLocalization.lift (M := J.primeCompl) (g := x) fun r => h.unit.2 r.2
  let g : Localization.AtPrime J →+* R' := IsLocalization.lift (M := J.primeCompl) (g := y) fun r => u _ r.2
  have su : Surjective f := fun a => let ⟨r, c, n, e⟩ := h.surj a; ⟨IsLocalization.mk' _ r (⟨c, n⟩ : J.primeCompl), (IsLocalization.lift_mk'_spec ..).2 e.symm⟩
  refine ⟨f.liftOfSurjective su ⟨g, fun a => ?_⟩, RingHom.ext fun r => ?_⟩
  · obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq J.primeCompl a
    simpa only [RingHom.mem_ker, f, g, IsLocalization.lift_mk'_spec, mul_zero] using z a
  · rw [RingHom.comp_apply, show x r = f (algebraMap _ _ r) by simp [f], RingHom.liftOfRightInverse_comp_apply]; simp [g]

theorem exists_at {I : Ideal T} [IsNoetherianRing (T ⧸ I)] (le : I ≤ J) : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (x : T →+* R),
    At J x ∧ ∀ r, x r = 0 ↔ ∃ u ∉ J, u * r ∈ I := by
  let P := J.map (Ideal.Quotient.mk I)
  have su := Ideal.Quotient.mk_surjective (I := I)
  have : P.IsPrime := Ideal.map_isPrime_of_surjective su (by simpa)
  have mem {r} : Ideal.Quotient.mk I r ∈ P.primeCompl ↔ r ∉ J := (Ideal.mem_quotient_iff_mem le).not
  refine ⟨Localization.AtPrime P, inferInstance, inferInstance, inferInstance, (algebraMap (T ⧸ I) _).comp (Ideal.Quotient.mk I),
    ⟨(IsLocalization.AtPrime.isUnit_to_map_iff _ P _).trans mem, fun y => ?_⟩, fun r => ?_⟩
  · obtain ⟨⟨⟨a⟩, ⟨b⟩, m⟩, e⟩ := IsLocalization.surj P.primeCompl y
    exact ⟨a, b, mem.1 m, (mul_comm _ _).trans e⟩
  · rw [RingHom.comp_apply, IsLocalization.map_eq_zero_iff P.primeCompl]
    simp only [Subtype.exists, su.exists, mem, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, exists_prop]

omit pr in
theorem At.artinian [IsLocalRing R] [IsNoetherianRing R] (h : At J x) (nil : ∀ r ∈ J, IsNilpotent (x r)) : IsArtinianRing R := by
  rw [isArtinianRing_iff_isNilpotent_maximalIdeal, Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)]
  intro y m
  obtain ⟨r, c, n, e⟩ := h.surj y
  rw [← Ideal.unit_mul_mem_iff_mem _ (h.unit.2 n), e] at m ⊢
  exact nil r (by_contra fun n => m (h.unit.2 n))

end ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity
