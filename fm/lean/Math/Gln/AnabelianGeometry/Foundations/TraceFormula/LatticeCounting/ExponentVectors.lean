import Mathlib
noncomputable section
open Classical Polynomial IsDedekindDomain
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {E : Type} [Field E] {R : Subring E} {s s' : ℕ}

structure SemilocalExponentVectors (R : Subring E) (w : Eˣ → (Fin s → ℤ) × (Fin s' → ℤ)) (e : Eˣ) : Prop where
  pid : IsPrincipalIdealRing R
  mul : ∀ a b, w (a * b) = w a + w b
  sur : Function.Surjective w
  mem : ∀ y : Eˣ, y.1 ∈ R ↔ 0 ≤ w y
  e1 : 1 ≤ (w e).1
  e2 : (w e).2 = 0

theorem exists_semilocalExponentVectors (R : Subring E) [IsPrincipalIdealRing R] [IsFractionRing R E] [Finite (MaximalSpectrum R)] (e : Eˣ) (he : e.1 ∈ R) :
    ∃ (s s' : ℕ) (w : Eˣ → (Fin s → ℤ) × (Fin s' → ℤ)), SemilocalExponentVectors R w e := by
  have : Finite (HeightOneSpectrum R) := Finite.of_injective (fun v => (⟨v.asIdeal, v.isMaximal⟩ : MaximalSpectrum R))
    fun a b h => HeightOneSpectrum.ext (congrArg MaximalSpectrum.asIdeal h)
  have := Fintype.ofFinite (HeightOneSpectrum R)
  let u : Eˣ → HeightOneSpectrum R → ℤ := fun y v => -WithZero.log (v.valuation E y.1)
  have h0 : ∀ (y : Eˣ) (v : HeightOneSpectrum R), v.valuation E y.1 ≠ 0 := fun y v => by simp
  have h1 : ∀ a b, u (a * b) = u a + u b := fun a b => funext fun v => by
    simp only [u, Units.val_mul, map_mul, WithZero.log_mul (h0 _ _) (h0 _ _), Pi.add_apply]; ring
  have h2 : ∀ y : Eˣ, y.1 ∈ R ↔ ∀ v, 0 ≤ u y v := fun y => by
    simp only [u, neg_nonneg, WithZero.log_le_iff_le_exp (h0 _ _), WithZero.exp_zero]
    refine ⟨fun h v => v.valuation_le_one (⟨_, h⟩ : R), fun h => ?_⟩
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E y.1 h
    exact hr ▸ r.2
  let u' : Additive Eˣ →+ HeightOneSpectrum R → ℤ := AddMonoidHom.mk' (fun y => u y.toMul) h1
  have h3 : Function.Surjective u := by
    refine fun a => (?_ : a ∈ u'.range)
    rw [← Finset.univ_sum_single a]
    refine sum_mem fun v _ => ?_
    rw [← mul_one (a v), ← smul_eq_mul, Pi.single_smul]
    refine zsmul_mem ?_ _
    obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
    have hp0 : p ≠ 0 := fun e => v.ne_bot (by simpa [e] using hp)
    refine ⟨.ofMul (Units.mk0 p.1 (by simpa using hp0)), funext fun v' => ?_⟩
    show -WithZero.log (v'.valuation E (algebraMap R E p)) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    by_cases h : v' = v
    · subst h; rw [v'.intValuation_singleton hp0 hp]; simp
    · rw [(HeightOneSpectrum.intValuation_eq_one_iff).2 fun h' => h (HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le v'.isPrime.ne_top (hp ▸ (Ideal.span_singleton_le_iff_mem _).2 h')).symm)]
      simp [h]
  let a := Fintype.equivFin {v // 0 < u e v}
  let b := Fintype.equivFin {v // ¬ 0 < u e v}
  refine ⟨_, _, fun y => (fun i => u y (a.symm i), fun i => u y (b.symm i)), inferInstance, fun x y => by simp only [h1]; rfl,
    fun z => ?_, fun y => (h2 y).trans ⟨fun h => ⟨fun i => h _, fun i => h _⟩, fun h v => ?_⟩, fun i => (a.symm i).2,
    funext fun i => le_antisymm (not_lt.1 (b.symm i).2) ((h2 e).1 he _)⟩
  · obtain ⟨y, hy⟩ := h3 fun v => if h : 0 < u e v then z.1 (a ⟨v, h⟩) else z.2 (b ⟨v, h⟩)
    refine ⟨y, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · simp only [hy, dif_pos (a.symm i).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [hy, dif_neg (b.symm i).2, Subtype.coe_eta, Equiv.apply_symm_apply]
  · by_cases hv : 0 < u e v
    · simpa using h.1 (a ⟨v, hv⟩)
    · simpa using h.2 (b ⟨v, hv⟩)

variable {w : Eˣ → (Fin s → ℤ) × (Fin s' → ℤ)} {e : Eˣ} (D : SemilocalExponentVectors R w e)

def SemilocalExponentVectors.q : Eˣ →* Multiplicative ((Fin s → ℤ) × (Fin s' → ℤ)) := MonoidHom.mk' (fun y => .ofAdd (w y)) D.mul

include D
theorem SemilocalExponentVectors.one : w 1 = 0 := map_one D.q
theorem SemilocalExponentVectors.inv (a) : w a⁻¹ = -w a := map_inv D.q a
theorem SemilocalExponentVectors.pow (a) (n : ℕ) : w (a ^ n) = n • w a := map_pow D.q a n
theorem SemilocalExponentVectors.em : e.1 ∈ R := (D.mem e).2 ⟨zero_le_one.trans D.e1, D.e2.ge⟩

theorem SemilocalExponentVectors.dvd {a b : R} (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) : a ∣ b ↔ w (.mk0 _ ha) ≤ w (.mk0 _ hb) := by
  rw [← sub_nonneg, sub_eq_neg_add, ← D.inv, ← D.mul, ← D.mem]
  refine ⟨?_, fun h => ⟨⟨_, h⟩, Subtype.ext (by simp [ha])⟩⟩
  rintro ⟨c, rfl⟩
  simp [ha]

theorem SemilocalExponentVectors.dvd' {a b : Eˣ} (ha : a.1 ∈ R) (hb : b.1 ∈ R) : (⟨a, ha⟩ : R) ∣ ⟨b, hb⟩ ↔ w a ≤ w b := by
  rw [D.dvd a.ne_zero b.ne_zero]; simp

theorem SemilocalExponentVectors.cop {a b : Eˣ} (ha : a.1 ∈ R) (hb : b.1 ∈ R) : IsCoprime (⟨a, ha⟩ : R) ⟨b, hb⟩ ↔ w a ⊓ w b = 0 := by
  have := D.pid
  have h0 := le_inf ((D.mem _).1 ha) ((D.mem _).1 hb)
  rw [← isRelPrime_iff_isCoprime]
  refine ⟨fun h => ?_, fun h d h1 h2 => ?_⟩
  · obtain ⟨d, hd⟩ := D.sur (w a ⊓ w b)
    have hd' := (D.mem d).2 (hd ▸ h0)
    have := (h ((D.dvd' hd' ha).2 (hd ▸ inf_le_left)) ((D.dvd' hd' hb).2 (hd ▸ inf_le_right))).dvd (a := 1)
    exact le_antisymm (hd ▸ D.one ▸ (D.dvd' (b := 1) hd' (one_mem _)).1 this) h0
  · have hd : d.1 ≠ 0 := fun e => ne_zero_of_dvd_ne_zero (fun e => a.ne_zero (congrArg Subtype.val e)) h1 (Subtype.ext e)
    refine isUnit_of_dvd_one ((D.dvd' (a := .mk0 _ hd) (b := 1) d.2 (one_mem _)).2 ?_)
    rw [D.one, ← h]
    exact le_inf ((D.dvd' (a := .mk0 _ hd) d.2 ha).1 h1) ((D.dvd' (a := .mk0 _ hd) d.2 hb).1 h2)

theorem SemilocalExponentVectors.cop' {a b : Eˣ} (ha : a.1 ∈ R) (hb : b.1 ∈ R) (h1 : (w a).1 = 0) (h2 : (w b).2 = 0) : IsCoprime (⟨a, ha⟩ : R) ⟨b, hb⟩ :=
  (D.cop ha hb).2 (Prod.ext (by rw [Prod.fst_inf, h1]; exact inf_eq_left.2 ((D.mem _).1 hb).1)
    (by rw [Prod.snd_inf, h2]; exact inf_eq_right.2 ((D.mem _).1 ha).2))

omit D in
theorem eq_zero_of_inf_eq_zero_of_one_le {I : Type} {a b : I → ℤ} (h : a ⊓ b = 0) (hb : 1 ≤ b) : a = 0 := funext fun i => by
  have h1 : min (a i) (b i) = 0 := congrFun h i
  have h2 : 1 ≤ b i := hb i
  show a i = 0
  omega

omit D in
theorem exists_forall_le_nsmul_of_one_le {I : Type} [Finite I] (a : I → ℤ) : ∃ N : ℕ, ∀ M ≥ N, ∀ b : I → ℤ, 1 ≤ b → a ≤ M • b := by
  obtain ⟨N, hN⟩ := (Set.finite_range fun i => (a i).toNat).bddAbove
  refine ⟨N, fun M hM b hb i => ?_⟩
  have h1 : (a i).toNat ≤ N := hN ⟨i, rfl⟩
  have h2 : 1 ≤ b i := hb i
  have : a i ≤ M := by omega
  show a i ≤ M • b i
  rw [nsmul_eq_mul]; nlinarith

theorem SemilocalExponentVectors.pi (hs : 1 ≤ s) {h : Eˣ} (h1 : (w h).1 = 0) (h2 : 1 ≤ (w h).2) (a : Fin s → ℤ) (ha : 0 ≤ a) :
    ∃ π : Eˣ, w π = (a, 0) ∧ ∃ b ∈ R, π.1 = 1 + h * b := by
  obtain ⟨p, hp⟩ := D.sur (a, 0)
  have hp' : p.1 ∈ R := (D.mem p).2 (hp ▸ ⟨ha, le_rfl⟩)
  have hh : h.1 ∈ R := (D.mem h).2 ⟨h1.ge, zero_le_one.trans h2⟩
  obtain ⟨m, n, h3⟩ := D.cop' hh hp' h1 (by rw [hp])
  obtain ⟨m', n', h4⟩ := D.cop' hh D.em h1 D.e2
  let u : R := m' * ⟨h, hh⟩ + n * n' * ⟨e, D.em⟩
  have c1 : IsCoprime u ⟨e, D.em⟩ := ⟨1, n' - n * n', by simp only [u]; linear_combination h4⟩
  have c2 : (⟨p, hp'⟩ * u : R) = 1 + ⟨h, hh⟩ * (⟨p, hp'⟩ * m' - m' - m + m * m' * ⟨h, hh⟩) := by
    simp only [u]; linear_combination (1 - m' * ⟨h, hh⟩) * h3 + n * ⟨p, hp'⟩ * h4
  have hu : u.1 ≠ 0 := fun e0 => by
    rw [show u = 0 from Subtype.ext e0, isCoprime_zero_left] at c1
    have := ((D.dvd' (b := 1) D.em (one_mem _)).1 c1.dvd).1
    rw [D.one] at this
    exact absurd ((D.e1.trans this) ⟨0, hs⟩) (by simp)
  have c3 : IsCoprime u ⟨h, hh⟩ := ⟨⟨p, hp'⟩, -_, by rw [c2, neg_mul, mul_comm, add_neg_cancel_right]⟩
  refine ⟨p * .mk0 _ hu, ?_, _, Subtype.property _, congrArg Subtype.val c2⟩
  have : w (.mk0 _ hu) = 0 := Prod.ext (eq_zero_of_inf_eq_zero_of_one_le (congrArg Prod.fst ((D.cop (a := .mk0 _ hu) u.2 D.em).1 c1)) D.e1)
    (eq_zero_of_inf_eq_zero_of_one_le (congrArg Prod.snd ((D.cop (a := .mk0 _ hu) u.2 hh).1 c3)) h2)
  rw [D.mul, hp, this, add_zero]

theorem SemilocalExponentVectors.val {M : Type} [AddCommGroup M] [Module E M] (L A : AddSubgroup M) (hL : ∀ y : E, y ∈ R ↔ ∀ v ∈ L, y • v ∈ L)
    (r₁ r₂ : Eˣ) (h1 : ∀ v ∈ A, r₁.1 • v ∈ L) (h2 : ∀ v ∈ L, r₂.1 • v ∈ A) :
    ∃ z, ∀ y : Eˣ, (∀ v ∈ A, y.1 • v ∈ L) ↔ 0 ≤ w y + z := by
  have := D.pid
  let J : Ideal R :=
    { carrier := {a | ∀ v ∈ A, (a.1 * r₂⁻¹.1) • v ∈ L}
      add_mem' := fun ha hb v hv => by rw [Subring.coe_add, add_mul, add_smul]; exact add_mem (ha v hv) (hb v hv)
      zero_mem' := fun v _ => by simp
      smul_mem' := fun c a ha v hv => by
        rw [smul_eq_mul, Subring.coe_mul, mul_assoc, mul_smul]; exact (hL _).1 c.2 _ (ha v hv) }
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal J).principal
  have key : ∀ y : Eˣ, (∀ v ∈ A, y.1 • v ∈ L) ↔ ∃ h : (y * r₂).1 ∈ R, g ∣ ⟨_, h⟩ := fun y => by
    have : ∀ h : (y * r₂).1 ∈ R, g ∣ ⟨_, h⟩ ↔ ∀ v ∈ A, y.1 • v ∈ L := fun h => by
      rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hg]
      show (∀ v ∈ A, (y * r₂ * r₂⁻¹).1 • v ∈ L) ↔ _
      rw [mul_inv_cancel_right]
    exact ⟨fun h => ⟨(hL _).2 fun v hv => by rw [Units.val_mul, mul_smul]; exact h _ (h2 v hv), (this _).2 h⟩, fun ⟨_, h⟩ => (this _).1 h⟩
  have hg0 : g.1 ≠ 0 := fun e0 => by
    obtain ⟨h, h'⟩ := (key _).1 h1
    exact ne_zero_of_dvd_ne_zero (fun e => (r₁ * r₂).ne_zero (congrArg Subtype.val e)) h' (Subtype.ext e0)
  refine ⟨w r₂ - w (.mk0 _ hg0), fun y => (key y).trans ?_⟩
  rw [← add_sub_assoc, ← D.mul, sub_nonneg]
  exact ⟨fun ⟨h, h'⟩ => (D.dvd' (a := .mk0 _ hg0) g.2 h).1 h',
    fun h => ⟨(D.mem _).2 (((D.mem (.mk0 _ hg0)).1 g.2).trans h), (D.dvd' (a := .mk0 _ hg0) g.2 _).2 h⟩⟩

theorem SemilocalExponentVectors.le {z z' : (Fin s → ℤ) × (Fin s' → ℤ)} (h : ∀ y, 0 ≤ w y + z → 0 ≤ w y + z') : z ≤ z' := by
  obtain ⟨y, hy⟩ := D.sur (-z)
  simpa [hy] using h y

theorem SemilocalExponentVectors.bd {y r : Eˣ} (h : ∀ n : ℕ, (r * y ^ n).1 ∈ R) : y.1 ∈ R := by
  have : ∀ a b : ℤ, (∀ n : ℕ, 0 ≤ a + n * b) → 0 ≤ b := fun a b h => by
    have h1 := h (a.toNat + 1)
    have h2 := Int.self_le_toNat a
    push_cast at h1
    nlinarith [Int.natCast_nonneg a.toNat]
  simp only [D.mem, D.mul, D.pow] at h ⊢
  exact ⟨fun i => this ((w r).1 i) _ fun n => by simpa using (h n).1 i, fun i => this ((w r).2 i) _ fun n => by simpa using (h n).2 i⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
