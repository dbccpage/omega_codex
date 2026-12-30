import Mathlib
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Witt

variable {p : ℕ}

theorem dense_pow {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (h : ∀ b, ∃ a c, b = f a + p • c) (k : ℕ) (b : B) :
    ∃ a c, b = f a + p ^ k • c := by
  induction k with
  | zero => exact ⟨0, b, by simp⟩
  | succ k ih =>
    obtain ⟨a, c, rfl⟩ := ih
    obtain ⟨a', c, rfl⟩ := h c
    exact ⟨a + p ^ k • a', c, by rw [map_add, map_nsmul]; module⟩

variable [hp : Fact p.Prime]

theorem root_monoidAlgebra {R M : Type} [CommRing R] [CommMonoid M] (hR : Function.Surjective (Int.cast : ℤ → R))
    (hM : Function.Surjective fun m : M => m ^ p) (x : MonoidAlgebra R M) : ∃ y z, x = y ^ p + p * z := by
  induction x using MonoidAlgebra.induction_on with
  | of m => obtain ⟨m, rfl⟩ := hM m; exact ⟨.of _ _ m, 0, by simp⟩
  | add x y a b =>
    obtain ⟨x, a, rfl⟩ := a
    obtain ⟨y, b, rfl⟩ := b
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out x y
    exact ⟨x + y, a + b - x * y * r, by rw [hr]; ring⟩
  | smul r x a =>
    obtain ⟨x, a, rfl⟩ := a
    obtain ⟨n, rfl⟩ := hR r
    obtain ⟨t, ht⟩ : (p : ℤ) ∣ n - n ^ p := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simp)
    have := congrArg (Int.cast : ℤ → MonoidAlgebra R M) ht
    push_cast at this
    exact ⟨n * x, n * a + t * x ^ p, by rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul]; linear_combination x ^ p * this⟩

variable (p) (κ : Type) [Field κ] [CharP κ p] [PerfectRing κ p]

theorem perfect_units : Function.Bijective fun g : κˣ => g ^ p := by
  convert (Units.mapEquiv (frobeniusEquiv κ p).toMulEquiv).bijective using 1
  ext g; rfl

def teichHom : MonoidAlgebra ℤ κˣ →+* WittVector p κ :=
  (MonoidAlgebra.lift ℤ (WittVector p κ) κˣ ((WittVector.teichmuller p).comp (Units.coeHom κ))).toRingHom

variable {p κ}

omit [CharP κ p] [PerfectRing κ p] in
@[simp] theorem teichHom_single (g : κˣ) : teichHom p κ (.single g 1) = WittVector.teichmuller p (g : κ) := by simp [teichHom]

open WittVector (constantCoeff)

theorem const_eq_zero (w : WittVector p κ) : constantCoeff w = 0 ↔ (p : WittVector p κ) ∣ w := by
  rw [← RingHom.mem_ker, WittVector.ker_constantCoeff, Ideal.mem_span_singleton]

theorem teichHom_dense (k : ℕ) (w : WittVector p κ) : ∃ l c, w = teichHom p κ l + (p : WittVector p κ) ^ k * c := by
  suffices h : _ by simpa using dense_pow (p := p) (teichHom p κ).toAddMonoidHom h k w
  intro w
  obtain ⟨l, hl⟩ : ∃ l, constantCoeff (w - teichHom p κ l) = 0 := by
    by_cases h : constantCoeff w = 0
    · exact ⟨0, by rwa [map_zero, sub_zero]⟩
    · exact ⟨.single (.mk0 _ h) 1, by rw [map_sub, teichHom_single]; exact sub_self _⟩
  obtain ⟨c, hc⟩ := (const_eq_zero _).1 hl
  exact ⟨l, c, by simp [← hc]⟩

theorem witt_ext {x y : WittVector p κ} (h : ∀ a : ℕ, (p : WittVector p κ) ^ a ∣ x - y) : x = y :=
  (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : WittVector p κ)})).2 fun a => by
    simpa [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h a

theorem teichHom_adjust (a : ℕ) {l} (h : constantCoeff (teichHom p κ l) = 0) :
    ∃ u v, l = u + p * v ∧ (p : WittVector p κ) ^ (a + 1) ∣ teichHom p κ u := by
  obtain ⟨w, hw⟩ := (const_eq_zero _).1 h
  obtain ⟨v, c, rfl⟩ := teichHom_dense a w
  exact ⟨l - p * v, v, by ring, c, by rw [map_sub, hw, map_mul, map_natCast]; ring⟩

theorem exists_toWitt_module {M : Type} [AddCommGroup M] [Module (MonoidAlgebra ℤ κˣ) M] (tf : ∀ x : M, p • x = 0 → x = 0) (e : M →+ κ)
    (m : M) (em : e m = 1) (ker : ∀ x, e x = 0 → ∃ y, x = p • y) (act : ∀ l x, e (l • x) = constantCoeff (teichHom p κ l) * e x) :
    ∃ w : M →ₛₗ[teichHom p κ] WittVector p κ, w m = 1 ∧ ∀ (a : ℕ) x, (p : WittVector p κ) ^ a ∣ w x → ∃ y, x = p ^ a • y := by
  have z {a : ℕ} {w : WittVector p κ} (h : (p : WittVector p κ) ^ (a + 1) ∣ w) : constantCoeff w = 0 :=
    (const_eq_zero _).2 ((dvd_pow_self _ a.succ_ne_zero).trans h)
  have fwd (a : ℕ) : ∀ l, (p : WittVector p κ) ^ a ∣ teichHom p κ l → ∀ x : M, ∃ y, l • x = p ^ a • y := by
    induction a with
    | zero => simp
    | succ a ih =>
      intro l hl x
      obtain ⟨u, t, v, rfl, hu⟩ : ∃ u t v, l = u * (u * t) + p * v ∧ (p : WittVector p κ) ^ (a + 1) ∣ teichHom p κ u := by
        obtain ⟨y, v, rfl⟩ := root_monoidAlgebra (R := ℤ) (fun n => ⟨n, rfl⟩) (perfect_units p κ).2 l
        have := z hl
        simp only [map_add, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero] at this
        obtain ⟨u, s, e, hu⟩ := teichHom_adjust a (eq_zero_of_pow_eq_zero this)
        obtain ⟨t, ht⟩ := pow_dvd_pow y hp.out.two_le
        exact ⟨u, t, v + t * s * (2 * u + p * s), by rw [ht, e]; ring, hu⟩
      rw [map_add, map_mul, dvd_add_right (hu.mul_right _), map_mul, map_natCast, pow_succ',
        mul_dvd_mul_iff_left (WittVector.p_nonzero p κ)] at hl
      obtain ⟨y₁, h₁⟩ := ih v hl x
      obtain ⟨y₂, h₂⟩ := ker (u • t • x) (by rw [act, z hu, zero_mul])
      obtain ⟨y₃, h₃⟩ := ih u ((pow_dvd_pow _ a.le_succ).trans hu) y₂
      exact ⟨y₃ + y₁, by rw [add_smul, mul_smul, mul_smul, h₂, smul_comm, h₃, mul_smul, h₁, Nat.cast_smul_eq_nsmul]; module⟩
  have bwd (a : ℕ) : ∀ l (y : M), l • m = p ^ a • y → (p : WittVector p κ) ^ a ∣ teichHom p κ l := by
    induction a with
    | zero => simp
    | succ a ih =>
      intro l y h
      obtain ⟨u, v, rfl, hu⟩ := teichHom_adjust (p := p) a (l := l) (by
        rw [← mul_one (constantCoeff _), ← em, ← act, h]; simp)
      obtain ⟨y', h'⟩ := fwd _ u hu m
      rw [add_smul, h', mul_smul, Nat.cast_smul_eq_nsmul] at h
      rw [map_add, dvd_add_right hu, map_mul, map_natCast, pow_succ']
      refine mul_dvd_mul_left _ (ih v (y - y') (sub_eq_zero.1 (tf _ ?_)))
      generalize v • m = n at h
      linear_combination (norm := module) h
  have dense : ∀ (a : ℕ) (x : M), ∃ (l : MonoidAlgebra ℤ κˣ) (c : M), x = l • m + p ^ a • c :=
    dense_pow (LinearMap.toSpanSingleton (MonoidAlgebra ℤ κˣ) M m).toAddMonoidHom fun x => by
      obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective p (e x)
      obtain ⟨l, c, rfl⟩ := teichHom_dense 1 w
      obtain ⟨y, hy⟩ := ker (x - l • m) (by rw [map_sub, act, em, ← hw, map_add, z (dvd_mul_right _ c)]; ring)
      exact ⟨l, y, by simp [← hy]⟩
  have cmp {a : ℕ} {l l' : MonoidAlgebra ℤ κˣ} {c c' : M} (h : l • m + p ^ a • c = l' • m + p ^ a • c') :
      (p : WittVector p κ) ^ a ∣ teichHom p κ l - teichHom p κ l' := by
    rw [← map_sub]
    exact bwd a _ (c' - c) (by rw [sub_smul, smul_sub]; grind)
  have lim (x : M) : ∃ w, ∀ (a : ℕ) l c, x = l • m + p ^ a • c → (p : WittVector p κ) ^ a ∣ w - teichHom p κ l := by
    choose l c h using (dense · x)
    have := IsPrecomplete.prec' (I := Ideal.span {(p : WittVector p κ)}) fun a => teichHom p κ (l a)
    simp only [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton] at this
    obtain ⟨w, hw⟩ := this fun {a b} le => by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le le
      have := (h a).symm.trans (h (a + t))
      rw [pow_add, mul_smul] at this
      exact cmp this
    exact ⟨w, fun a l' c' h' => by simpa using dvd_sub (cmp ((h a).symm.trans h')) (hw a)⟩
  choose w hw using lim
  refine ⟨⟨⟨w, fun x y => witt_ext fun a => ?_⟩, fun u x => witt_ext fun a => ?_⟩,
    witt_ext fun a => by simpa using hw m a 1 0 (by simp), fun a x (hx : _ ∣ w x) => ?_⟩
  all_goals obtain ⟨l, c, h⟩ := dense a x
  · obtain ⟨l', c', h'⟩ := dense a y
    convert dvd_sub (hw (x + y) a (l + l') (c + c') (by rw [h, h', add_smul, smul_add]; abel))
      (dvd_add (hw x a l c h) (hw y a l' c' h')) using 1
    rw [map_add]; ring
  · convert dvd_sub (hw (u • x) a (u * l) (u • c) (by rw [h, smul_add, mul_smul, smul_comm u (p ^ a)]))
      ((hw x a l c h).mul_left (teichHom p κ u)) using 1
    simp only [map_mul, smul_eq_mul]; ring
  · obtain ⟨y, hy⟩ := fwd a l ((dvd_sub_right hx).1 (hw x a l c h)) m
    exact ⟨y + c, by rw [h, hy, smul_add]⟩

theorem exists_toWitt {N : Type} [AddCommGroup N] (ρ : κˣ →* AddMonoid.End N) (B : AddSubgroup N) (st : ∀ g, ∀ x ∈ B, ρ g x ∈ B)
    (tf : ∀ x, p • x ∈ B → x ∈ B) (e : N →+ κ) (surj : Function.Surjective e) (ker : ∀ x, e x = 0 ↔ ∃ y, x - p • y ∈ B)
    (act : ∀ g x, e (ρ g x) = g * e x) :
    ∃ w : N →+ WittVector p κ, (∀ x ∈ B, w x = 0) ∧ (∀ g x, w (ρ g x) = WittVector.teichmuller p (g : κ) * w x) ∧
      (∀ (a : ℕ) t, ∃ x, (p : WittVector p κ) ^ a ∣ t - w x) ∧ ∀ (a : ℕ) x, (p : WittVector p κ) ^ a ∣ w x → ∃ y, x - p ^ a • y ∈ B := by
  obtain ⟨_, sm⟩ : ∃ _ : Module (MonoidAlgebra ℤ κˣ) N, ∀ g (x : N), MonoidAlgebra.single g (1 : ℤ) • x = ρ g x :=
    ⟨.compHom N (MonoidAlgebra.lift ℤ (AddMonoid.End N) κˣ ρ).toRingHom, fun g x =>
      congrArg (· x) (MonoidAlgebra.lift_of (R := ℤ) ρ g)⟩
  let B' : Submodule (MonoidAlgebra ℤ κˣ) N := ⟨B.toAddSubmonoid, fun l x (h : x ∈ B) => by
    show l • x ∈ B
    induction l using MonoidAlgebra.induction_on with
    | of g => simpa [sm] using st g x h
    | add _ _ a b => rw [add_smul]; exact add_mem a b
    | smul r _ a => rw [smul_assoc]; exact zsmul_mem a r⟩
  have act' (l x) : e (l • x) = constantCoeff (teichHom p κ l) * e x := by
    induction l using MonoidAlgebra.induction_on with
    | of g => simp [sm, act]
    | add _ _ a b => simp only [add_smul, map_add, a, b, add_mul]
    | smul r _ a => simp only [smul_assoc, map_zsmul, a, smul_mul_assoc]
  obtain ⟨m, em⟩ := surj 1
  obtain ⟨w, wm, hw⟩ := exists_toWitt_module (p := p) (κ := κ) (M := N ⧸ B')
    (B'.mkQ_surjective.forall.2 fun x h => (Submodule.Quotient.mk_eq_zero B').2 (tf x ((Submodule.Quotient.mk_eq_zero B').1 h)))
    (QuotientAddGroup.lift B'.toAddSubgroup e fun x (h : x ∈ B) => (ker x).2 ⟨0, by simpa⟩) (B'.mkQ m) em
    (B'.mkQ_surjective.forall.2 fun x h => ((ker x).1 h).elim fun y h => ⟨B'.mkQ y, (Submodule.Quotient.eq B').2 h⟩)
    fun l => B'.mkQ_surjective.forall.2 (act' l)
  refine ⟨(w.comp B'.mkQ).toAddMonoidHom, fun x h => ?_, fun g x => by simp [← sm], fun a t => ?_, fun a x h => ?_⟩
  · exact (congrArg w ((Submodule.Quotient.mk_eq_zero B').2 h)).trans w.map_zero
  · obtain ⟨l, c, rfl⟩ := teichHom_dense a t
    exact ⟨l • m, by simp [show w (Submodule.Quotient.mk m) = 1 from wm]⟩
  · exact (B'.mkQ_surjective.exists.1 (hw a _ h)).imp fun y h => (Submodule.Quotient.eq B').1 h

end ArtinAllFields.GammaSpaceModel.Witt
