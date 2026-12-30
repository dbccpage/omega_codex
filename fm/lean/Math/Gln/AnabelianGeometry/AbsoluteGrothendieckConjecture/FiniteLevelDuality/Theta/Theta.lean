import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Statement

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem th_cyc_equiv (K : Type) [Group K] [IsCyclic K] (n : ℕ) (h : Nat.card K = n) :
    Nonempty (K ≃* Multiplicative (ZMod n)) := by
  subst h
  exact ⟨(zmodCyclicMulEquiv inferInstance).symm⟩

theorem th_sep {G : Type} [CommGroup G] [Finite G] (n : ℕ) [NeZero n]
    (hG : ∀ x : G, x ^ n = 1) {a : G} (ha : a ≠ 1) :
    ∃ t : G →* Multiplicative (ZMod n), t a ≠ 1 := by
  have : NeZero ((Monoid.exponent G : ℕ) : ℂ) :=
    ⟨by exact_mod_cast (Monoid.exponent_ne_zero_of_finite (G := G))⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ ha
  have hmem : ∀ x, φ x ∈ rootsOfUnity n ℂ := fun x => by
    rw [mem_rootsOfUnity, ← map_pow, hG, map_one]
  obtain ⟨e⟩ := th_cyc_equiv (rootsOfUnity n ℂ) n (Complex.card_rootsOfUnity n)
  refine ⟨e.toMonoidHom.comp (φ.codRestrict _ hmem), fun h => hφ ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff] at h
  exact congrArg Subtype.val h

section
variable {H : Type} [Group H] [TopologicalSpace H]

def zmodPowCharacterKernel (j : ℕ) : Subgroup H where
  carrier := {g | ∀ t : H →* Multiplicative (ZMod (p ^ j)), IsLocallyConstant t → t g = 1}
  mul_mem' := fun {a b} ha hb t ht => by
    rw [map_mul, ha t ht, hb t ht, one_mul]
  one_mem' := fun t _ => map_one t
  inv_mem' := fun {a} ha t ht => by
    rw [map_inv, ha t ht, inv_one]

theorem mem_zmodPowCharacterKernel (j : ℕ) (g : H) : g ∈ zmodPowCharacterKernel p (H := H) j ↔
    ∀ t : H →* Multiplicative (ZMod (p ^ j)), IsLocallyConstant t → t g = 1 := Iff.rfl

instance instNormalZModPowCharacterKernel (j : ℕ) : (zmodPowCharacterKernel p (H := H) j).Normal :=
  ⟨fun n hn g => (mem_zmodPowCharacterKernel p j _).2 fun t ht => by
    rw [map_mul, map_mul, (mem_zmodPowCharacterKernel p j n).1 hn t ht, mul_one, map_inv, mul_inv_cancel]⟩

theorem th_kill [CompactSpace H] {M : Type} [CommMonoid M] (j : ℕ) (φ : H →* M)
    (hφ : IsLocallyConstant φ) (hexp : ∀ h, φ h ^ p ^ j = 1) {h : H} (hh : h ∈ zmodPowCharacterKernel p j) :
    φ h = 1 := by
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hev := (IsLocallyConstant.iff_eventually_eq _).1 hφ
  let ψ : H →* Mˣ := φ.toHomUnits
  have hψ : IsLocallyConstant ψ := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (hev x).mono fun y hy => Units.ext (by simpa [ψ] using hy)
  have hρ : IsLocallyConstant ψ.rangeRestrict := (IsLocallyConstant.iff_eventually_eq _).2
    fun x => (hev x).mono fun y hy => Subtype.ext (Units.ext (by simpa [ψ] using hy))
  have : Finite ψ.range := by
    have hf := hψ.range_finite
    rw [← MonoidHom.coe_range] at hf
    exact hf.to_subtype
  by_contra hne
  have hne' : ψ.rangeRestrict h ≠ 1 := fun e => hne (by
    have := congrArg (fun u : ψ.range => ((u : Mˣ) : M)) e
    simpa [ψ] using this)
  obtain ⟨t, ht⟩ := th_sep (G := ψ.range) (p ^ j) (fun x => by
    obtain ⟨v, hv⟩ := x
    obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 hv
    apply Subtype.ext
    apply Units.ext
    simpa [ψ] using hexp y) hne'
  exact ht (hh (t.comp ψ.rangeRestrict) (by rw [MonoidHom.coe_comp]; exact hρ.comp t))

theorem th_kill_poly [CompactSpace H] (j n : ℕ) (f : H → (ZMod p)[X])
    (hf : IsLocallyConstant f) (h1 : f 1 = 1) (hmul : ∀ a b, X ^ n ∣ f (a * b) - f a * f b)
    (hexp : ∀ h, X ^ n ∣ f h ^ p ^ j - 1) {h : H} (hh : h ∈ zmodPowCharacterKernel p j) : X ^ n ∣ f h - 1 := by
  let I : Ideal (ZMod p)[X] := Ideal.span {X ^ n}
  let φ : H →* (ZMod p)[X] ⧸ I :=
    { toFun := fun y => Ideal.Quotient.mk _ (f y)
      map_one' := by simp only [h1, map_one]
      map_mul' := fun a b => by
        show Ideal.Quotient.mk I (f (a * b)) = Ideal.Quotient.mk I (f a) * Ideal.Quotient.mk I (f b)
        rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact hmul a b }
  have hlc : IsLocallyConstant φ := by
    show IsLocallyConstant (fun y => Ideal.Quotient.mk I (f y))
    exact hf.comp _
  have key := th_kill p j φ hlc (fun y => by
    show Ideal.Quotient.mk I (f y) ^ p ^ j = 1
    rw [← map_pow, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    exact hexp y) hh
  change Ideal.Quotient.mk I (f h) = 1 at key
  rwa [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at key

theorem th_pow_congr (n : ℕ) (f : H → (ZMod p)[X]) (h1 : f 1 = 1)
    (hmul : ∀ a b, X ^ n ∣ f (a * b) - f a * f b) : ∀ (m : ℕ) (g : H),
    X ^ n ∣ f (g ^ m) - f g ^ m
  | 0, g => by simp [h1]
  | m + 1, g => by
    rw [pow_succ, pow_succ]
    have e : f (g ^ m * g) - f g ^ m * f g =
        (f (g ^ m * g) - f (g ^ m) * f g) + (f (g ^ m) - f g ^ m) * f g := by ring
    rw [e]
    exact dvd_add (hmul _ _) (dvd_mul_of_dvd_left (th_pow_congr n f h1 hmul m g) _)

theorem th_pow_char (n j : ℕ) (hn : n ≤ p ^ j) (y : (ZMod p)[X]) (hy : X ∣ y - 1) :
    X ^ n ∣ y ^ p ^ j - 1 := by
  obtain ⟨z, hz⟩ := hy
  have e : y = 1 + X * z := by linear_combination hz
  rw [e, add_pow_char_pow, one_pow, add_sub_cancel_left, mul_pow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow X hn) _

variable (U : Subgroup H) [U.Normal]

def th_L (f : H → (ZMod p)[X]) (x : QuotientGroupAlgebra p U) : (ZMod p)[X] :=
  x.coeff.sum fun q r => C r * f (Quotient.out q)

theorem th_L_zero (f : H → (ZMod p)[X]) : th_L p U f 0 = 0 := by
  simp [th_L]

theorem th_L_add (f : H → (ZMod p)[X]) (x y : QuotientGroupAlgebra p U) :
    th_L p U f (x + y) = th_L p U f x + th_L p U f y := by
  unfold th_L
  rw [MonoidAlgebra.coeff_add,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [C_add, add_mul])]

theorem th_L_single (f : H → (ZMod p)[X]) (q : H ⧸ U) (r : ZMod p) :
    th_L p U f (MonoidAlgebra.single q r) = C r * f (Quotient.out q) := by
  unfold th_L
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

theorem th_L_congr (n : ℕ) (f f' : H → (ZMod p)[X]) (hf : ∀ y, X ^ n ∣ f y - f' y)
    (x : QuotientGroupAlgebra p U) : X ^ n ∣ th_L p U f x - th_L p U f' x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [th_L_zero]
  | add x y hx hy =>
    rw [th_L_add, th_L_add, add_sub_add_comm]
    exact dvd_add hx hy
  | single q r =>
    rw [th_L_single, th_L_single, ← mul_sub]
    exact dvd_mul_of_dvd_right (hf _) _

theorem th_L_one (x : QuotientGroupAlgebra p U) : th_L p U (fun _ => (1 : (ZMod p)[X])) x = C (aug p U x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [th_L_zero]
  | add x y hx hy => rw [th_L_add, hx, hy, map_add, C_add]
  | single q r =>
    rw [th_L_single, mul_one]
    simp [aug, MonoidAlgebra.lift_single]

theorem th_out (n : ℕ) (f : H → (ZMod p)[X]) (hmul : ∀ a b, X ^ n ∣ f (a * b) - f a * f b)
    (hU : ∀ u ∈ U, X ^ n ∣ f u - 1) (g : H) (q : H ⧸ U) :
    X ^ n ∣ f (Quotient.out ((g : H ⧸ U) * q)) - f g * f (Quotient.out q) := by
  have hq : (g : H ⧸ U) * q = ((g * Quotient.out q : H) : H ⧸ U) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (g * Quotient.out q)
  rw [hq, hu]
  have e : f (g * Quotient.out q * u) - f g * f (Quotient.out q) =
      (f (g * Quotient.out q * u) - f (g * Quotient.out q) * f u) +
        f (g * Quotient.out q) * (f u - 1) +
          (f (g * Quotient.out q) - f g * f (Quotient.out q)) := by ring
  rw [e]
  exact dvd_add (dvd_add (hmul _ _) (dvd_mul_of_dvd_right (hU u u.2) _)) (hmul _ _)

theorem th_L_bar (n : ℕ) (f : H → (ZMod p)[X]) (hmul : ∀ a b, X ^ n ∣ f (a * b) - f a * f b)
    (hU : ∀ u ∈ U, X ^ n ∣ f u - 1) (g : H) (x : QuotientGroupAlgebra p U) :
    X ^ n ∣ th_L p U f (bar p U g * x) - f g * th_L p U f x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [th_L_zero]
  | add x y hx hy =>
    rw [mul_add, th_L_add, th_L_add, mul_add, add_sub_add_comm]
    exact dvd_add hx hy
  | single q r =>
    rw [bar, MonoidAlgebra.single_mul_single, one_mul, th_L_single, th_L_single]
    have e : C r * f (Quotient.out ((g : H ⧸ U) * q)) - f g * (C r * f (Quotient.out q)) =
        C r * (f (Quotient.out ((g : H ⧸ U) * q)) - f g * f (Quotient.out q)) := by ring
    rw [e]
    exact dvd_mul_of_dvd_right (th_out p U n f hmul hU g q) _

def th_seq (c : H → QuotientGroupAlgebra p U) : ℕ → H → (ZMod p)[X]
  | 0 => fun _ => 1
  | a + 1 => fun h => 1 + X * th_L p U (th_seq c a) (c h)

variable (c : H → QuotientGroupAlgebra p U)

theorem th_seq_zero : th_seq p U c 0 = fun _ => 1 := rfl

theorem th_seq_succ (a : ℕ) (h : H) :
    th_seq p U c (a + 1) h = 1 + X * th_L p U (th_seq p U c a) (c h) := rfl

theorem th_seq_Q : ∀ (a : ℕ) (h : H),
    X ^ (a + 1) ∣ th_seq p U c (a + 1) h - th_seq p U c a h
  | 0, h => by
    rw [th_seq_succ, th_seq_zero, add_sub_cancel_left, zero_add, pow_one]
    exact dvd_mul_right _ _
  | a + 1, h => by
    rw [th_seq_succ, th_seq_succ p U c a, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left X (th_L_congr p U (a + 1) _ _ (fun y => th_seq_Q a y) _)

theorem th_seq_X : ∀ (a : ℕ) (h : H), X ∣ th_seq p U c a h - 1
  | 0, h => by simp [th_seq_zero]
  | a + 1, h => by
    rw [th_seq_succ, add_sub_cancel_left]
    exact dvd_mul_right _ _

theorem th_seq_one (hc : ∀ g h, c (g * h) = c g + bar p U g * c h) (a : ℕ) :
    th_seq p U c a 1 = 1 := by
  have hbar : bar p U (1 : H) = 1 := by
    rw [bar, QuotientGroup.mk_one, ← MonoidAlgebra.one_def]
  have hc1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one, hbar, one_mul] at this
    simpa using this
  cases a with
  | zero => rfl
  | succ a => rw [th_seq_succ, hc1, th_L_zero, mul_zero, add_zero]

theorem th_seq_lc (hcl : IsLocallyConstant c) : ∀ a, IsLocallyConstant (th_seq p U c a)
  | 0 => IsLocallyConstant.const (1 : (ZMod p)[X])
  | a + 1 => hcl.comp (fun x => 1 + X * th_L p U (th_seq p U c a) x)

theorem th_seq_near (h : H) (a : ℕ) (ha : 1 ≤ a) :
    X ^ 2 ∣ th_seq p U c a h - th_seq p U c 1 h := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have e : th_seq p U c (a + 1) h - th_seq p U c 1 h =
        (th_seq p U c (a + 1) h - th_seq p U c a h) + (th_seq p U c a h - th_seq p U c 1 h) := by
      ring
    rw [e]
    exact dvd_add ((pow_dvd_pow X (by omega)).trans (th_seq_Q p U c a h)) ih

theorem th_mult [CompactSpace H] (hcl : IsLocallyConstant c)
    (hc : ∀ g h, c (g * h) = c g + bar p U g * c h) (j : ℕ) (hU : ∀ u ∈ U, u ∈ zmodPowCharacterKernel p j) :
    ∀ a, a + 1 ≤ p ^ j → ∀ g h,
      X ^ (a + 1) ∣ th_seq p U c a (g * h) - th_seq p U c a g * th_seq p U c a h := by
  intro a
  induction a with
  | zero => intro _ g h; simp [th_seq_zero]
  | succ a ih =>
    intro ha g h
    have hP := ih (by omega)
    have hK : ∀ u ∈ U, X ^ (a + 1) ∣ th_seq p U c a u - 1 := fun u hu =>
      th_kill_poly p j (a + 1) _ (th_seq_lc p U c hcl a) (th_seq_one p U c hc a) hP
        (fun y => th_pow_char p (a + 1) j (by omega) _ (th_seq_X p U c a y)) (hU u hu)
    have hW := th_L_bar p U (a + 1) _ hP hK g (c h)
    have hQ := th_seq_Q p U c a g
    rw [th_seq_succ] at hQ
    rw [th_seq_succ, th_seq_succ, th_seq_succ, hc, th_L_add]
    have e : ∀ Lg Lb Lh t : (ZMod p)[X], (1 + X * (Lg + Lb)) - (1 + X * Lg) * (1 + X * Lh) =
        X * (Lb - t * Lh) - X * ((1 + X * Lg - t) * Lh) := by intros; ring
    rw [e _ _ _ (th_seq p U c a g), pow_succ']
    exact dvd_sub (mul_dvd_mul_left X hW) (mul_dvd_mul_left X (dvd_mul_of_dvd_left hQ _))

end

theorem th_end (k : ℕ) (x : ZMod p) (y : (ZMod p)[X]) (hy : X ^ 2 ∣ y - (1 + X * C x))
    (h : X ^ (p ^ k + 1) ∣ y ^ p ^ k - 1) : x = 0 := by
  obtain ⟨z, hz⟩ := hy
  have e : y = 1 + X * (C x + X * z) := by linear_combination hz
  have hpk : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  rw [e, add_pow_char_pow, one_pow, add_sub_cancel_left, mul_pow, add_pow_char_pow,
    pow_succ X (p ^ k)] at h
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero (p ^ k) (X_ne_zero (R := ZMod p)))).1 h
  have h3 : X ∣ (X * z) ^ p ^ k := dvd_pow (dvd_mul_right X z) hpk
  have h4 := (dvd_add_left h3).1 h2
  rw [← C_pow, X_dvd_iff, coeff_C_zero] at h4
  exact (pow_eq_zero_iff hpk).1 h4

theorem th_Theta : CrossedLiftCharacterVanishing p := by
  intro H _ _ _ _ _ _ χ hopen hcross g k hg
  have hp : p.Prime := Fact.out
  have hN : p ^ k + 1 ≤ p ^ (k + 1) := by
    have h2 := hp.two_le
    have h1 := Nat.one_le_pow k p hp.pos
    rw [pow_succ]
    nlinarith
  obtain ⟨c, ⟨hcl, hc⟩, hχ⟩ := hcross (zmodPowCharacterKernel p (k + 1)) (hopen (k + 1))
  have hP := th_mult p _ c hcl hc (k + 1) (fun u hu => hu) (p ^ k) hN
  have hone := th_seq_one p _ c hc (p ^ k)
  have hK := th_kill_poly p (k + 1) (p ^ k + 1) _ (th_seq_lc p _ c hcl (p ^ k)) hone hP
    (fun y => th_pow_char p _ _ hN _ (th_seq_X p _ c _ y)) (h := g ^ p ^ k)
    (fun t ht => hg (k + 1) t ht)
  have hpow := th_pow_congr p (p ^ k + 1) _ hone hP (p ^ k) g
  have hmod : X ^ (p ^ k + 1) ∣ th_seq p _ c (p ^ k) g ^ p ^ k - 1 := by
    have := dvd_sub hK hpow
    rwa [sub_sub_sub_cancel_left] at this
  refine th_end p k (χ g) _ ?_ hmod
  have h1 : th_seq p _ c 1 g = 1 + X * C (χ g) := by
    rw [th_seq_succ, th_seq_zero, th_L_one, hχ]
  rw [← h1]
  exact th_seq_near p _ c g (p ^ k) (Nat.one_le_pow k p hp.pos)

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
