import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar

theorem card_le_pow_of_prime_exponent_of_independent_le {Q : Type} [CommGroup Q] (l : ℕ) [hl : Fact l.Prime] (ex : ∀ q : Q, q ^ l = 1) (A : Set Q) (G : ℕ)
    (H : ∀ r (g : Fin r → Q), (∀ i, g i ∈ A) → (∀ a : Fin r → ℕ, ∏ i, g i ^ a i = 1 → ∀ i, l ∣ a i) → r ≤ G)
    {J : Type} [Fintype J] (f : J → Q) (hf : ∀ j, f j ∈ A) (inj : Function.Injective f) : Fintype.card J ≤ l ^ G := by
  classical
  let P : ℕ → Prop := fun r => ∃ g : Fin r → Q, (∀ i, g i ∈ A) ∧ ∀ a : Fin r → ℕ, ∏ i, g i ^ a i = 1 → ∀ i, l ∣ a i
  have P0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ i => i.elim0⟩
  have hr : P (Nat.findGreatest P G) := Nat.findGreatest_spec (Nat.zero_le G) P0
  have mx : ∀ r, P r → r ≤ Nat.findGreatest P G := fun r h => Nat.le_findGreatest (h.elim fun g k => H r g k.1 k.2) h
  generalize Nat.findGreatest P G = r at hr mx
  have rG : r ≤ G := hr.elim fun g k => H r g k.1 k.2
  obtain ⟨g, gA, gi⟩ := hr
  have iv : ∀ y : Q, y⁻¹ = y ^ (l - 1) := fun y => inv_eq_of_mul_eq_one_left (by
    rw [← pow_succ, Nat.sub_add_cancel hl.1.one_le, ex])
  have rep : ∀ x ∈ A, ∃ e : Fin r → Fin l, x = ∏ i, g i ^ (e i : ℕ) := by
    intro x xA
    have n1 : ¬ ∀ a : Fin (r + 1) → ℕ, ∏ i, (Fin.cons x g : Fin (r + 1) → Q) i ^ a i = 1 → ∀ i, l ∣ a i := fun h =>
      absurd (mx (r + 1) ⟨Fin.cons x g, Fin.cases xA gA, h⟩) (by omega)
    push Not at n1
    obtain ⟨a, ha, i0, hi0⟩ := n1
    rw [Fin.prod_univ_succ] at ha
    simp only [Fin.cons_zero, Fin.cons_succ] at ha
    have n2 : ¬ l ∣ a 0 := by
      rintro ⟨t, ht⟩
      rw [ht, pow_mul, ex, one_pow, one_mul] at ha
      have h3 := gi _ ha
      revert hi0
      refine Fin.cases ?_ (fun i => ?_) i0
      · exact fun h => h ⟨t, ht⟩
      · exact fun h => h (h3 i)
    obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((Nat.Prime.coprime_iff_not_dvd hl.1).2 n2).symm hl.1.one_lt
    have e1 : x = x ^ (a 0 * c) := by rw [pow_eq_pow_mod _ (ex x), hc, pow_one]
    have e2 : x ^ a 0 = (∏ i, g i ^ a i.succ)⁻¹ := eq_inv_of_mul_eq_one_left ha
    refine ⟨fun i => ⟨((l - 1) * (a i.succ * c)) % l, Nat.mod_lt _ hl.1.pos⟩, ?_⟩
    rw [e1, pow_mul, e2, iv, ← pow_mul, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_eq_pow_mod _ (ex (g i))]
    congr 1
    ring
  choose e he using rep
  have i2 : Function.Injective fun j => e (f j) (hf j) := fun i j h => inj (by
    rw [he (f i) (hf i), he (f j) (hf j)]
    simp only at h
    rw [h])
  calc Fintype.card J ≤ Fintype.card (Fin r → Fin l) := Fintype.card_le_of_injective _ i2
    _ = l ^ r := by simp
    _ ≤ l ^ G := Nat.pow_le_pow_right hl.1.pos rG

theorem card_classes_mod_powers_le_pow {U : Type} [CommGroup U] (D : ℕ → Set U) (G : ℕ)
    (d1 : ∀ l m, D (l * m) ⊆ D l) (d2 : ∀ l m x y u, l ≠ 0 → x ∈ D (l * m) → y ∈ D (l * m) → x = y * u ^ l → u ∈ D m)
    (H : ∀ (l : ℕ) [Fact l.Prime] r (g : Fin r → U), (∀ i, g i ∈ D l) → (∀ a : Fin r → ℕ, (∃ w, ∏ i, g i ^ a i = w ^ l) → ∀ i, l ∣ a i) → r ≤ G)
    (n : ℕ) (n0 : n ≠ 0) : ∀ {J : Type} [Fintype J] (f : J → U), (∀ j, f j ∈ D n) → (∀ i j, (∃ u, f i = f j * u ^ n) → i = j) →
      Fintype.card J ≤ n ^ G := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro J _ f hf hi
    rcases eq_or_ne n 1 with rfl | n1
    · rw [one_pow]
      exact Fintype.card_le_one_iff.2 fun i j => hi i j ⟨(f j)⁻¹ * f i, by simp⟩
    have hl : Fact n.minFac.Prime := ⟨Nat.minFac_prime n1⟩
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    generalize n.minFac = l at hl hm
    subst hm
    have m0 : m ≠ 0 := fun h => n0 (by rw [h, mul_zero])
    have ml : m < l * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero m0) hl.1.one_lt
    let N : Subgroup U := (powMonoidHom l : U →* U).range
    let π : U →* U ⧸ N := QuotientGroup.mk' N
    have πe : ∀ x y, π x = π y ↔ ∃ u, x = y * u ^ l := fun x y => by
      rw [eq_comm]
      refine (QuotientGroup.eq (s := N)).trans ⟨?_, ?_⟩
      · rintro ⟨u, hu⟩
        exact ⟨u, by rw [show u ^ l = y⁻¹ * x from hu, mul_inv_cancel_left]⟩
      · rintro ⟨u, rfl⟩
        exact ⟨u, by simp⟩
    have π1 : ∀ x, π x = 1 ↔ ∃ w, x = w ^ l := fun x => by
      rw [← map_one π, πe]
      simp
    have ex : ∀ q : U ⧸ N, q ^ l = 1 := fun q => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
      rw [← map_pow, π1]
      exact ⟨x, rfl⟩
    let S : Finset (U ⧸ N) := Finset.univ.image (π ∘ f)
    have c1 : S.card ≤ l ^ G := by
      have h := card_le_pow_of_prime_exponent_of_independent_le l ex (π '' D l) G (fun r g hg ind => by
          choose g' g1 g2 using hg
          refine H l r g' g1 fun a ha => ind a ?_
          simp only [← g2, ← map_pow, ← map_prod]
          exact (π1 _).2 ha) (fun q : S => q.1) (fun q => by
          obtain ⟨j, -, e⟩ := Finset.mem_image.1 q.2
          exact ⟨f j, d1 l m (hf j), e⟩) Subtype.val_injective
      rwa [Fintype.card_coe] at h
    have c2 : ∀ q ∈ S, (Finset.univ.filter fun j => (π ∘ f) j = q).card ≤ m ^ G := by
      intro q hq
      obtain ⟨j0, -, rfl⟩ := Finset.mem_image.1 hq
      have hh : ∀ j : {j // (π ∘ f) j = (π ∘ f) j0}, ∃ u, f j.1 = f j0 * u ^ l := fun j => (πe _ _).1 j.2
      choose h hh' using hh
      have := ih m ml m0 h (fun j => d2 l m _ _ _ hl.1.ne_zero (hf j.1) (hf j0) (hh' j)) (fun i j ⟨u, hu⟩ =>
        Subtype.ext (hi _ _ ⟨u, by rw [hh' i, hh' j, hu, mul_pow, ← pow_mul, mul_assoc, mul_comm m l]⟩))
      rwa [Fintype.card_subtype] at this
    calc Fintype.card J = (Finset.univ : Finset J).card := rfl
      _ ≤ m ^ G * S.card := Finset.card_le_mul_card_image _ _ c2
      _ ≤ m ^ G * l ^ G := Nat.mul_le_mul_left _ c1
      _ = (l * m) ^ G := by rw [mul_pow, mul_comm]

theorem card_le_pow_of_dvd_ord_mod_powers {k : Type} [Field k] [IsAlgClosed k] (Y : Fn k) (G : ℕ)
    (se : ∀ (l : ℕ) [Fact l.Prime] r (f : Fin r → Y.F), AbsoluteGrothendieck.ClassGroupPTorsion.Ind l f → (∀ i, DivisorDivisibleBy k l (f i)) → r ≤ G) (n : ℕ) (n0 : n ≠ 0)
    {J : Type} [Fintype J] (f : J → Y.F) (f0 : ∀ j, f j ≠ 0) (hd : ∀ j, DivisorDivisibleBy k n (f j))
    (hi : ∀ i j, (∃ u, f i = f j * u ^ n) → i = j) : Fintype.card J ≤ n ^ G := by
  refine card_classes_mod_powers_le_pow (U := Y.Fˣ) (fun n => {u | DivisorDivisibleBy k n (u : Y.F)}) G ?_ ?_ ?_ n n0 (fun j => Units.mk0 (f j) (f0 j)) hd ?_
  · intro l m u hu V
    exact (Int.natCast_dvd_natCast.2 (Nat.dvd_mul_right l m)).trans (hu V)
  · intro l m x y u l0 hx hy e V
    have e1 : (x : Y.F) = y * (u : Y.F) ^ l := by simpa using congrArg Units.val e
    have e2 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V (x : Y.F) = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V (y : Y.F) + l * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V (u : Y.F) := by
      rw [e1, AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_mul V y.ne_zero (pow_ne_zero _ u.ne_zero), AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_pow]
    have h1 : ((l * m : ℕ) : ℤ) ∣ l * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V (u : Y.F) := by
      rw [← add_sub_cancel_left (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V (y : Y.F)) (l * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V (u : Y.F)), ← e2]
      exact dvd_sub (hx V) (hy V)
    rw [Nat.cast_mul] at h1
    exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 l0)).1 h1
  · intro l _ r g hg ind
    refine se l r (fun i => (g i : Y.F)) ⟨fun i => (g i).ne_zero, fun a ⟨w, hw⟩ => ind a ?_⟩ hg
    have e : ((∏ i, g i ^ a i : Y.Fˣ) : Y.F) = w ^ l := by rw [← hw]; simp
    have w0 : w ≠ 0 := fun h => (∏ i, g i ^ a i : Y.Fˣ).ne_zero (by rw [e, h, zero_pow (Fact.out : l.Prime).ne_zero])
    exact ⟨Units.mk0 w w0, Units.ext (by rw [e]; simp)⟩
  · rintro i j ⟨u, hu⟩
    exact hi i j ⟨u, by simpa using congrArg Units.val hu⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
