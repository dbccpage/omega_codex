import Mathlib
section
open Polynomial
noncomputable section
namespace AbelianSurfaceModularity.RationalProjectiveTraces
lemma tot_dvd {B n : ℕ} (hn : 0 < n) (h : n.totient ≤ B) : n ∣ (2 * B).factorial := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  rcases k with _ | j
  · simp
  have h1 : (p ^ (j + 1)).totient ≤ B :=
    (Nat.le_of_dvd (Nat.totient_pos.2 hn) (Nat.totient_dvd_of_dvd hd)).trans h
  rw [Nat.totient_prime_pow_succ hp] at h1
  refine Nat.dvd_factorial (pow_pos hp.pos _) ?_
  have h2 : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
  calc p ^ (j + 1) = p ^ j * p := pow_succ _ _
    _ ≤ p ^ j * (2 * (p - 1)) := Nat.mul_le_mul_left _ h2
    _ = 2 * (p ^ j * (p - 1)) := by ring
    _ ≤ 2 * B := Nat.mul_le_mul_left _ h1
lemma bound {L : Type} [Field L] [CharZero L] {f : ℚ[X]} (hf : f ≠ 0) (hd : f.natDegree ≤ 4) {x y : L} (hx : aeval x f = 0)
    (hy : aeval y f = 0) {n : ℕ} (hn : 0 < n) (h : (x / y) ^ n = 1) : (x / y) ^ (32).factorial = 1 := by
  have ix : IsIntegral ℚ x := (isAlgebraic_iff_isIntegral).1 ⟨f, hf, hx⟩
  have iy : IsIntegral ℚ y := (isAlgebraic_iff_isIntegral).1 ⟨f, hf, hy⟩
  have o0 : 0 < orderOf (x / y) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩)
  have pr := IsPrimitiveRoot.orderOf (x / y)
  have e1 : Module.finrank ℚ (IntermediateField.adjoin ℚ {x}) ≤ 4 := by
    rw [IntermediateField.adjoin.finrank ix]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ x hx) hf).trans hd
  have e2 : Module.finrank ℚ (IntermediateField.adjoin ℚ {y}) ≤ 4 := by
    rw [IntermediateField.adjoin.finrank iy]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ y hy) hf).trans hd
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) := IntermediateField.adjoin.finiteDimensional ix
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) := IntermediateField.adjoin.finiteDimensional iy
  set E := IntermediateField.adjoin ℚ {x} ⊔ IntermediateField.adjoin ℚ {y} with hE
  have e3 : Module.finrank ℚ E ≤ 16 := (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul e1 e2)
  have mx : x ∈ E := (le_sup_left : _ ≤ E) (IntermediateField.mem_adjoin_simple_self ℚ x)
  have my : y ∈ E := (le_sup_right : _ ≤ E) (IntermediateField.mem_adjoin_simple_self ℚ y)
  have mz : x / y ∈ E := E.div_mem mx my
  have e4 := minpoly.natDegree_le (A := ℚ) (⟨x / y, mz⟩ : E)
  have e5 : minpoly ℚ (x / y) = minpoly ℚ (⟨x / y, mz⟩ : E) := minpoly.algebraMap_eq (algebraMap E L).injective ⟨x / y, mz⟩
  rw [← e5, ← Polynomial.cyclotomic_eq_minpoly_rat pr o0, Polynomial.natDegree_cyclotomic] at e4
  have := tot_dvd o0 (e4.trans e3)
  exact orderOf_dvd_iff_pow_eq_one.1 this
lemma ev_hom {R S : Type} [CommRing R] [CommRing S] (f : ℤ[X]) (φ : R →+* S) (z : R) :
    φ (f.eval₂ (Int.castRingHom R) z) = f.eval₂ (Int.castRingHom S) (φ z) := by
  rw [hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _
def EqUpToRootOfUnity {A : Type} [Field A] (u v : A) : Prop := ∃ n : ℕ, 0 < n ∧ u ^ n = v ^ n
section
variable {A : Type} [Field A]
lemma EqUpToRootOfUnity.rfl' (u : A) : EqUpToRootOfUnity u u := ⟨1, one_pos, rfl⟩
lemma EqUpToRootOfUnity.symm {u v : A} (h : EqUpToRootOfUnity u v) : EqUpToRootOfUnity v u := by obtain ⟨n, a, b⟩ := h; exact ⟨n, a, b.symm⟩
lemma EqUpToRootOfUnity.trans {u v w : A} (h : EqUpToRootOfUnity u v) (h' : EqUpToRootOfUnity v w) : EqUpToRootOfUnity u w := by
  obtain ⟨n, a, b⟩ := h
  obtain ⟨m, c, d⟩ := h'
  exact ⟨n * m, Nat.mul_pos a c, by rw [pow_mul, b, ← pow_mul, mul_comm, pow_mul, d, ← pow_mul, mul_comm]⟩
lemma EqUpToRootOfUnity.dv {u v q : A} (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) : EqUpToRootOfUnity (q / u) (q / v) ↔ EqUpToRootOfUnity u v := by
  constructor <;> rintro ⟨n, a, b⟩ <;> refine ⟨n, a, ?_⟩
  · rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ hu) (pow_ne_zero _ hv)] at b
    exact mul_left_cancel₀ (pow_ne_zero n hq) b.symm
  · rw [div_pow, div_pow, b]
lemma EqUpToRootOfUnity.sq {x x' q : A} (h0 : x ≠ 0) (h1 : x' ≠ 0) (h : EqUpToRootOfUnity (q / x) x) (h' : EqUpToRootOfUnity (q / x') x') : EqUpToRootOfUnity x x' := by
  obtain ⟨n, a, b⟩ := h
  obtain ⟨m, c, d⟩ := h'
  rw [div_pow, div_eq_iff (pow_ne_zero _ h0)] at b
  rw [div_pow, div_eq_iff (pow_ne_zero _ h1)] at d
  refine ⟨2 * (n * m), by positivity, ?_⟩
  have e1 : x ^ (2 * (n * m)) = (q ^ n) ^ m := by rw [b]; ring
  have e2 : x' ^ (2 * (n * m)) = (q ^ m) ^ n := by rw [d]; ring
  rw [e1, e2, ← pow_mul, ← pow_mul, mul_comm]
lemma EqUpToRootOfUnity.map {B : Type} [Field B] (τ : A →+* B) {u v : A} (h : EqUpToRootOfUnity u v) : EqUpToRootOfUnity (τ u) (τ v) := by
  obtain ⟨n, a, b⟩ := h
  exact ⟨n, a, by rw [← map_pow, ← map_pow, b]⟩
lemma core [Algebra ℚ A] [IsGalois ℚ A] (f : ℤ[X]) {x y x' y' q : A} (x0 : x ≠ 0) (y0 : y ≠ 0) (x0' : x' ≠ 0) (y0' : y' ≠ 0) (q0 : q ≠ 0)
    (hR : ∀ z, f.eval₂ (Int.castRingHom A) z = 0 ↔ z = x ∨ z = y ∨ z = x' ∨ z = y')
    (hq : ∀ z, f.eval₂ (Int.castRingHom A) z = 0 → f.eval₂ (Int.castRingHom A) (q / z) = 0)
    (h1 : EqUpToRootOfUnity x y) (h2 : EqUpToRootOfUnity x' y') (h3 : ¬ EqUpToRootOfUnity x x') (hxy : x ≠ y) : ∃ t : ℚ, (x + y) ^ 2 = (t : A) * (x * y) := by
  have rx : f.eval₂ (Int.castRingHom A) x = 0 := (hR x).2 (by simp)
  have ry : f.eval₂ (Int.castRingHom A) y = 0 := (hR y).2 (by simp)
  have rx' : f.eval₂ (Int.castRingHom A) x' = 0 := (hR x').2 (by simp)
  have hel : ∀ z, f.eval₂ (Int.castRingHom A) z = 0 → ((z = x ∨ z = y) ∧ EqUpToRootOfUnity z x) ∨ ((z = x' ∨ z = y') ∧ EqUpToRootOfUnity z x') := by
    intro z hz
    rcases (hR z).1 hz with rfl | rfl | rfl | rfl
    · exact .inl ⟨.inl rfl, EqUpToRootOfUnity.rfl' _⟩
    · exact .inl ⟨.inr rfl, h1.symm⟩
    · exact .inr ⟨.inl rfl, EqUpToRootOfUnity.rfl' _⟩
    · exact .inr ⟨.inr rfl, h2.symm⟩
  have a1 : ¬ EqUpToRootOfUnity (q / x) x := by
    intro c
    rcases hel _ (hq _ rx') with ⟨-, e⟩ | ⟨-, e⟩
    · exact h3 ((EqUpToRootOfUnity.dv q0 x0 x0').1 (c.trans e.symm))
    · exact h3 (EqUpToRootOfUnity.sq x0 x0' c e)
  have a2 : EqUpToRootOfUnity (q / x) x' := by
    rcases hel _ (hq _ rx) with ⟨-, e⟩ | ⟨-, e⟩
    · exact absurd e a1
    · exact e
  have b1 : q / x = x' ∨ q / x = y' := by
    rcases hel _ (hq _ rx) with ⟨-, e⟩ | ⟨e, -⟩
    · exact absurd e a1
    · exact e
  have b2 : q / y = x' ∨ q / y = y' := by
    rcases hel _ (hq _ ry) with ⟨-, e⟩ | ⟨e, -⟩
    · exact absurd (((EqUpToRootOfUnity.dv q0 y0 x0).2 h1.symm).symm.trans e) a1
    · exact e
  have hne : q / x ≠ q / y := fun e => hxy (by field_simp at e; exact e.symm)
  have hT : (x' + y') ^ 2 * (x * y) = (x + y) ^ 2 * (x' * y') := by
    have : (x' = q / x ∧ y' = q / y) ∨ (y' = q / x ∧ x' = q / y) := by
      rcases b1 with e | e <;> rcases b2 with e' | e'
      · exact absurd (e.trans e'.symm) hne
      · exact .inl ⟨e.symm, e'.symm⟩
      · exact .inr ⟨e.symm, e'.symm⟩
      · exact absurd (e.trans e'.symm) hne
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp <;> ring
  have hF' : (x' + y') ^ 2 / (x' * y') = (x + y) ^ 2 / (x * y) :=
    (div_eq_div_iff (mul_ne_zero x0' y0') (mul_ne_zero x0 y0)).2 hT
  have hF : (y + x) ^ 2 / (y * x) = (x + y) ^ 2 / (x * y) := by rw [add_comm, mul_comm]
  have hF'' : (y' + x') ^ 2 / (y' * x') = (x + y) ^ 2 / (x * y) := by rw [add_comm, mul_comm, hF']
  have fix : ∀ τ : A ≃ₐ[ℚ] A, τ ((x + y) ^ 2 / (x * y)) = (x + y) ^ 2 / (x * y) := by
    intro τ
    have t1 : f.eval₂ (Int.castRingHom A) (τ x) = 0 := (ev_hom f τ.toRingEquiv.toRingHom x).symm.trans (by rw [rx, map_zero])
    have t2 : f.eval₂ (Int.castRingHom A) (τ y) = 0 := (ev_hom f τ.toRingEquiv.toRingHom y).symm.trans (by rw [ry, map_zero])
    have t3 : τ x ≠ τ y := fun e => hxy (τ.injective e)
    have t4 : EqUpToRootOfUnity (τ x) (τ y) := h1.map τ.toRingEquiv.toRingHom
    have e : τ ((x + y) ^ 2 / (x * y)) = (τ x + τ y) ^ 2 / (τ x * τ y) := by simp [map_div₀]
    rw [e]
    rcases hel _ t1 with ⟨e1, r1⟩ | ⟨e1, r1⟩ <;> rcases hel _ t2 with ⟨e2, r2⟩ | ⟨e2, r2⟩
    · rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2] at t3 ⊢
      exacts [absurd rfl t3, hF, absurd rfl t3]
    · exact absurd ((r1.symm.trans t4).trans r2) h3
    · exact absurd ((r2.symm.trans t4.symm).trans r1) h3
    · rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2] at t3 ⊢
      exacts [absurd rfl t3, hF', hF'', absurd rfl t3]
  obtain ⟨t, ht⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed _).2 fix)
  refine ⟨t, ?_⟩
  rw [eq_ratCast] at ht
  rw [ht]
  field_simp
end
lemma rat_T {L : Type} [Field L] [IsAlgClosed L] [CharZero L] (ι : L ≃+* ℂ) (f : ℤ[X]) {x y x' y' : L}
    (hf : f.map (Int.castRingHom L) = (X - C x) * (X - C y) * (X - C x') * (X - C y')) {q : ℕ} (q0 : 0 < q)
    (hn : ∀ z, (z = x ∨ z = y ∨ z = x' ∨ z = y') → ‖ι z‖ ^ 2 = q) (h1 : EqUpToRootOfUnity x y) (h2 : EqUpToRootOfUnity x' y') (h3 : ¬ EqUpToRootOfUnity x x') :
    ∃ t : ℚ, (x + y) ^ 2 = (t : L) * (x * y) := by
  have nz : ∀ z, (z = x ∨ z = y ∨ z = x' ∨ z = y') → z ≠ 0 := fun z hz e => by
    have h := hn z hz
    rw [e, map_zero, norm_zero] at h
    have h' : (q : ℝ) = 0 := by rw [← h]; norm_num
    exact q0.ne' (by exact_mod_cast h')
  have x0 := nz x (by simp)
  have y0 := nz y (by simp)
  have x0' := nz x' (by simp)
  have y0' := nz y' (by simp)
  by_cases hxy : x = y
  · refine ⟨4, ?_⟩
    rw [hxy]
    push_cast
    ring
  have ev : ∀ z : L, f.eval₂ (Int.castRingHom L) z = 0 ↔ z = x ∨ z = y ∨ z = x' ∨ z = y' := fun z => by
    rw [eval₂_eq_eval_map, hf]
    simp [sub_eq_zero, or_assoc]
  have hfq : f.map (Int.castRingHom ℚ) ≠ 0 := fun e => by
    have : f.map (Int.castRingHom L) = 0 := by
      have e2 := congrArg (Polynomial.map (algebraMap ℚ L)) e
      rw [Polynomial.map_map, Polynomial.map_zero] at e2
      rw [← e2]
      congr 1
      exact Subsingleton.elim _ _
    rw [hf] at this
    have := congrArg (fun p => p.leadingCoeff) this
    simp at this
  have alg : ∀ z : L, f.eval₂ (Int.castRingHom L) z = 0 → z ∈ algebraicClosure ℚ L := fun z hz => by
    refine mem_algebraicClosure_iff.2 ⟨f.map (Int.castRingHom ℚ), hfq, ?_⟩
    rw [aeval_def, eval₂_map, ← hz]
    congr 1
    exact Subsingleton.elim _ _
  letI iA : Algebra ℚ (algebraicClosure ℚ L) := IntermediateField.algebra' (algebraicClosure ℚ L)
  have hI : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ L) := inferInstance
  have hC : IsAlgClosure ℚ (algebraicClosure ℚ L) := inferInstance
  have hG : IsGalois ℚ (algebraicClosure ℚ L) :=
    { to_isSeparable := Algebra.IsSeparable.of_integral _ _, to_normal := IsAlgClosure.normal ℚ _ }
  let v : algebraicClosure ℚ L →+* L := algebraMap _ L
  have hq0 : (q : L) ≠ 0 := by exact_mod_cast q0.ne'
  have st : ∀ z : L, f.eval₂ (Int.castRingHom L) z = 0 → f.eval₂ (Int.castRingHom L) ((q : L) / z) = 0 := fun z hz => by
    have hz' := (ev z).1 hz
    have n1 := hn z hz'
    have n0 : ι z ≠ 0 := by simpa using nz z hz'
    have e1 : ι ((q : L) / z) = star (ι z) := by
      have e0 : ι z * star (ι z) = (q : ℂ) := by
        rw [show star (ι z) = (starRingEnd ℂ) (ι z) from rfl, Complex.mul_conj']
        exact_mod_cast n1
      rw [map_div₀, map_natCast, ← e0]
      field_simp
    have e2 := ev_hom f ι.toRingHom z
    have e3 := ev_hom f (starRingEnd ℂ) (ι z)
    have e4 := ev_hom f ι.toRingHom ((q : L) / z)
    rw [hz, map_zero] at e2
    change _ = f.eval₂ _ (ι z) at e2
    rw [← e2, map_zero] at e3
    change _ = f.eval₂ _ (ι _) at e4
    rw [e1] at e4
    have e5 : star (ι z) = starRingEnd ℂ (ι z) := rfl
    rw [e5, ← e3] at e4
    exact (map_eq_zero ι.toRingHom).1 e4
  have hRU : ∀ a b : algebraicClosure ℚ L, EqUpToRootOfUnity (v a) (v b) → EqUpToRootOfUnity a b := fun a b ⟨n, h, e⟩ =>
    ⟨n, h, v.injective (by rw [map_pow, map_pow, e])⟩
  have mx := alg x ((ev x).2 (by simp))
  have my := alg y ((ev y).2 (by simp))
  have mx' := alg x' ((ev x').2 (by simp))
  have my' := alg y' ((ev y').2 (by simp))
  obtain ⟨t, ht⟩ := core (A := algebraicClosure ℚ L) f (x := ⟨x, mx⟩) (y := ⟨y, my⟩) (x' := ⟨x', mx'⟩) (y' := ⟨y', my'⟩)
    (q := (q : algebraicClosure ℚ L)) (fun e => x0 (congrArg Subtype.val e)) (fun e => y0 (congrArg Subtype.val e))
    (fun e => x0' (congrArg Subtype.val e)) (fun e => y0' (congrArg Subtype.val e)) (Nat.cast_ne_zero.2 q0.ne')
    (fun z => by
      rw [← map_eq_zero v, ev_hom]
      simp only [Subtype.ext_iff]
      exact ev _)
    (fun z hz => by
      rw [← map_eq_zero v, ev_hom, map_div₀, map_natCast]
      rw [← map_eq_zero v, ev_hom] at hz
      exact st _ hz)
    (hRU _ _ h1) (hRU _ _ h2) (fun c => h3 (c.map v)) (fun e => hxy (congrArg Subtype.val e))
  refine ⟨t, ?_⟩
  have h := congrArg v ht
  simp only [map_pow, map_add, map_mul, map_ratCast] at h
  exact h
end AbelianSurfaceModularity.RationalProjectiveTraces
end
end
section
open Matrix Polynomial
open scoped MatrixGroups
noncomputable section
namespace AbelianSurfaceModularity.RationalProjectiveTraces
variable {K : Type} [Field K]
def ScalarSubgroupGL2 (K : Type) [Field K] : Subgroup (GL (Fin 2) K) where
  carrier := {g | ∃ c : K, g.val = c • 1}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, by simp [hc, hd, smul_smul, mul_comm]⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      have := a.isUnit
      simp [hc] at this
    refine ⟨c⁻¹, ?_⟩
    have h1 : a.val * (a⁻¹).val = 1 := by simp
    rw [hc, smul_mul_assoc, one_mul] at h1
    calc (a⁻¹).val = c⁻¹ • (c • (a⁻¹).val) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c⁻¹ • 1 := by rw [h1]
instance : (ScalarSubgroupGL2 K).Normal := ⟨by
  rintro a ⟨c, hc⟩ g
  refine ⟨c, ?_⟩
  have : (g * a * g⁻¹).val = g.val * a.val * (g⁻¹).val := by simp
  rw [this, hc, mul_smul_comm, mul_one, smul_mul_assoc]
  simp⟩
lemma sc_comm {a b : GL (Fin 2) K} (ha : a ∈ ScalarSubgroupGL2 K) : a * b = b * a := by
  obtain ⟨c, hc⟩ := ha
  ext1
  simp [hc]
lemma sc_conj {P : GL (Fin 2) K} {D : Matrix (Fin 2) (Fin 2) K} {g : GL (Fin 2) K} {c : K} (hg : g.val = P.val * D * (P⁻¹).val)
    (hD : D = c • 1) : g ∈ ScalarSubgroupGL2 K := by
  refine ⟨c, ?_⟩
  rw [hg, hD, mul_smul_comm, mul_one, smul_mul_assoc]
  simp
lemma double {M : Matrix (Fin 2) (Fin 2) K} {a : K} (h2 : M * M = (2 * a) • M - (a ^ 2) • 1) (k : ℕ) :
    M ^ (k + 1) = ((k + 1 : K) * a ^ k) • M - ((k : K) * a ^ (k + 1)) • 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, h2, one_mul]
    push_cast
    module
lemma exists_vec (M : Matrix (Fin 2) (Fin 2) K) (a : K) (h : (M - a • 1).det = 0) : ∃ v : Fin 2 → K, v ≠ 0 ∧ M *ᵥ v = a • v := by
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at h0
  simpa [smul_mulVec] using h0
lemma det_sub (M : Matrix (Fin 2) (Fin 2) K) (a : K) : (M - a • 1).det = a ^ 2 - M.trace * a + M.det := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [Matrix.sub_apply, Matrix.smul_apply]
  ring
lemma diagonalisable_of_pow_scalar [IsAlgClosed K] [CharZero K] (h : GL (Fin 2) K) {d : ℕ} (hd : 0 < d) (hs : h ^ d ∈ ScalarSubgroupGL2 K) (hn : h ∉ ScalarSubgroupGL2 K) :
    ∃ (P : GL (Fin 2) K) (a b : K), a ≠ b ∧ a ≠ 0 ∧ b ≠ 0 ∧ h.val = P.val * diagonal ![a, b] * (P⁻¹).val := by
  set M := h.val with hM
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (X ^ 2 - C M.trace * X + C M.det : K[X]) (by
    have : (X ^ 2 - C M.trace * X + C M.det : K[X]).degree = 2 := by compute_degree!
    rw [this]; decide)
  simp only [IsRoot.def, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at ha
  set b := M.trace - a with hb
  have hdet : M.det = a * b := by rw [hb]; linear_combination ha
  have htr : M.trace = a + b := by rw [hb]; ring
  have hdet0 : M.det ≠ 0 := by
    have := h.isUnit
    exact (Matrix.isUnit_iff_isUnit_det _).mp this |>.ne_zero
  have ha0 : a ≠ 0 := fun e => hdet0 (by rw [hdet, e, zero_mul])
  have hb0 : b ≠ 0 := fun e => hdet0 (by rw [hdet, e, mul_zero])
  have hch : M * M = (a + b) • M - (a * b) • 1 := by
    rw [← htr, ← hdet]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  by_cases hab : a = b
  · exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    obtain ⟨c, hc⟩ := hs
    have h2 : M * M = (2 * a) • M - (a ^ 2) • 1 := by rw [hch, ← hab]; congr 2 <;> ring
    have e := double h2 k
    have hk : ((k + 1 : K) * a ^ k) ≠ 0 := mul_ne_zero (by exact_mod_cast k.succ_ne_zero) (pow_ne_zero _ ha0)
    rw [Units.val_pow_eq_pow_val, ← hM, Nat.succ_eq_add_one, e] at hc
    refine hn ⟨((k + 1 : K) * a ^ k)⁻¹ * (c + (k : K) * a ^ (k + 1)), ?_⟩
    rw [← hM, mul_smul, add_smul, ← hc, sub_add_cancel, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have d1 : (M - a • 1).det = 0 := by rw [det_sub]; exact ha
  have d2 : (M - b • 1).det = 0 := by rw [det_sub, hb]; linear_combination ha
  obtain ⟨v, hv, ev⟩ := exists_vec M a d1
  obtain ⟨w, hw, ew⟩ := exists_vec M b d2
  have e1 := congrFun ev 0
  have e2 := congrFun ev 1
  have e3 := congrFun ew 0
  have e4 := congrFun ew 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4
  have hdP : (!![v 0, w 0; v 1, w 1] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    intro e
    have hs : a - b ≠ 0 := sub_ne_zero.2 hab
    have c : ∀ {x : K}, (a - b) * x = 0 → x = 0 := fun h => (mul_eq_zero.1 h).resolve_left hs
    have k00 : w 0 * v 0 = 0 := c (by linear_combination (-w 0) * e1 + v 0 * e3 - M 0 1 * e)
    have k01 : w 0 * v 1 = 0 := c (by linear_combination (-w 0) * e2 + v 0 * e4 + (b - M 1 1) * e)
    have k10 : w 1 * v 0 = 0 := c (by linear_combination (-w 0) * e2 + v 0 * e4 + (a - M 1 1) * e)
    have k11 : w 1 * v 1 = 0 := c (by linear_combination (-w 1) * e2 + v 1 * e4 + M 1 0 * e)
    have k : ∀ i j, w i * v j = 0 :=
      Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨k00, k01⟩, Fin.forall_fin_two.2 ⟨k10, k11⟩⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    exact (mul_ne_zero hi hj) (k i j)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdP, a, b, hab, ha0, hb0, ?_⟩
  set P := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdP with hP
  have hPv : P.val = !![v 0, w 0; v 1, w 1] := rfl
  have hmp : M * P.val = P.val * diagonal ![a, b] := by
    rw [hPv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;>
      first | linear_combination e1 | linear_combination e2 | linear_combination e3 | linear_combination e4
  rw [← hmp, mul_assoc]
  simp
lemma conj_pow' {g P : GL (Fin 2) K} {D : Matrix (Fin 2) (Fin 2) K} (hg : g.val = P.val * D * (P⁻¹).val) (k : ℕ) :
    (g ^ k).val = P.val * D ^ k * (P⁻¹).val := by
  rw [Units.val_pow_eq_pow_val, hg]
  exact Units.conj_pow P D k
lemma diag_pow (a b : K) (k : ℕ) : (diagonal ![a, b]) ^ k = diagonal ![a ^ k, b ^ k] := by
  rw [Matrix.diagonal_pow]
  congr 1
  ext i
  fin_cases i <;> simp
lemma diag_sc {g P : GL (Fin 2) K} {a b : K} (hg : g.val = P.val * diagonal ![a, b] * (P⁻¹).val) : g ∈ ScalarSubgroupGL2 K ↔ a = b := by
  constructor
  · rintro ⟨c, hc⟩
    have e : diagonal ![a, b] = c • 1 := by
      have : (P⁻¹).val * g.val * P.val = diagonal ![a, b] := by
        rw [hg]; simp [mul_assoc]
      rw [← this, hc]; simp
    have e0 := congrFun (congrFun e 0) 0
    have e1 := congrFun (congrFun e 1) 1
    simp at e0 e1
    rw [e0, e1]
  · rintro rfl
    refine sc_conj hg (c := a) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
lemma tot_le {ζ : K} [CharZero K] {t : ℚ} {d : ℕ} (h : ζ ^ 2 + (2 - (t : K)) * ζ + 1 = 0) (hp : IsPrimitiveRoot ζ d) (hd : 0 < d) :
    d.totient ≤ 2 := by
  have e := Polynomial.cyclotomic_eq_minpoly_rat hp hd
  have hm : (X ^ 2 + C (2 - t) * X + 1 : ℚ[X]).Monic := by monicity!
  have hz : aeval ζ (X ^ 2 + C (2 - t) * X + 1 : ℚ[X]) = 0 := by simpa using h
  have := minpoly.min ℚ ζ hm hz
  have h2 : (X ^ 2 + C (2 - t) * X + 1 : ℚ[X]).degree = 2 := by compute_degree!
  rw [h2, ← e, Polynomial.degree_cyclotomic] at this
  exact_mod_cast this
lemma no_order [IsAlgClosed K] [CharZero K] (h : GL (Fin 2) K) (t : ℚ) (ht : h.val.trace ^ 2 = t * h.val.det) {p n : ℕ} [Fact p.Prime]
    (hs : h ^ (p ^ (n + 1)) ∈ ScalarSubgroupGL2 K) (he : h ^ (p ^ n) ∉ ScalarSubgroupGL2 K) : (p ^ (n + 1)).totient ≤ 2 := by
  have hn : h ∉ ScalarSubgroupGL2 K := fun c => he ((ScalarSubgroupGL2 K).pow_mem c _)
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨P, a, b, hab, ha, hb, hg⟩ := diagonalisable_of_pow_scalar h (by positivity) hs hn
  have s1 := (diag_sc (g := h ^ (p ^ (n + 1))) (P := P) (by rw [conj_pow' hg, diag_pow])).1 hs
  have s2 := (diag_sc (g := h ^ (p ^ n)) (P := P) (by rw [conj_pow' hg, diag_pow])).not.1 he
  have z1 : (a / b) ^ (p ^ (n + 1)) = 1 := by rw [div_pow, s1, div_self (pow_ne_zero _ hb)]
  have z2 : ¬ (a / b) ^ (p ^ n) = 1 := fun e => s2 (by rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb)] at e; exact e)
  have o := orderOf_eq_prime_pow z2 z1
  have pr : IsPrimitiveRoot (a / b) (p ^ (n + 1)) := o ▸ IsPrimitiveRoot.orderOf _
  have tr : h.val.trace = a + b := by rw [hg]; simpa using Matrix.trace_units_conj P (diagonal ![a, b])
  have dt : h.val.det = a * b := by rw [hg]; simpa using Matrix.det_units_conj P (diagonal ![a, b])
  rw [tr, dt] at ht
  refine tot_le (t := t) ?_ pr (by positivity)
  field_simp
  linear_combination ht
end AbelianSurfaceModularity.RationalProjectiveTraces
end
end
section
open Matrix
noncomputable section
namespace AbelianSurfaceModularity.RationalProjectiveTraces
variable {K : Type} [Field K]
lemma perm_solv (α : Type) [Finite α] (h : Nat.card α ≤ 3) (h2 : Nat.card α ≠ 2) (h0 : 0 < Nat.card α) : Group.IsSolvable (Equiv.Perm α) := by
  classical
  have := Fintype.ofFinite α
  rcases (by omega : Nat.card α = 1 ∨ Nat.card α = 3) with e | e
  · have : Subsingleton α := (Nat.card_eq_one_iff_unique.1 e).1
    exact Group.isSolvable_of_comm fun a b => Subsingleton.elim _ _
  · have hc : Nat.card (alternatingGroup α) = 3 := by
      have : Nontrivial α := by
        apply Finite.one_lt_card_iff_nontrivial.1; omega
      have t := two_mul_card_alternatingGroup (α := α)
      have e' : Fintype.card α = 3 := by rwa [← Nat.card_eq_fintype_card]
      rw [Fintype.card_perm, e'] at t
      have t2 : 2 * Fintype.card (alternatingGroup α) = 6 := t
      rw [Nat.card_eq_fintype_card]
      omega
    have : Fact (Nat.card (alternatingGroup α)).Prime := ⟨by rw [hc]; norm_num⟩
    have : IsCyclic (alternatingGroup α) := isCyclic_of_prime_card rfl
    have : Group.IsSolvable (alternatingGroup α) := Group.isSolvable_of_comm fun a b => (IsCyclic.isMulCommutative (α := alternatingGroup α)).is_comm.comm a b
    exact Group.isSolvable_of_ker_le_range (alternatingGroup α).subtype (Equiv.Perm.sign (α := α)) (by
      intro x hx
      exact ⟨⟨x, hx⟩, rfl⟩)
lemma solv_G (Γ : Type) [Group Γ] [Finite Γ] (h1 : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ x : Γ, x ^ p = 1 → x = 1)
    (h2 : ∀ x : Γ, x ^ 9 = 1 → x ^ 3 = 1)
    (h3 : ∀ a b : Γ, a * b = b * a → a ≠ 1 → a ^ 3 = 1 → b ^ 3 = 1 → b ∈ Subgroup.zpowers a) : Group.IsSolvable Γ := by
  have hpr : ∀ q : ℕ, q.Prime → q ∣ Nat.card Γ → q = 2 ∨ q = 3 := by
    intro q hq hd
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q hd
    by_contra c
    have : 5 ≤ q := by
      by_contra c'
      have : q < 5 := by omega
      interval_cases q <;> simp_all (decide := true)
    have e := h1 q hq this x (by rw [← hx]; exact pow_orderOf_eq_one x)
    rw [e, orderOf_one] at hx
    exact hq.one_lt.ne hx
  have h9 : ¬ 9 ∣ Nat.card Γ := by
    intro hd
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime (G := Γ) 3 (n := 2) (by simpa using hd)
    have hcomm : ∀ a b : S, a * b = b * a := fun a b => (IsPGroup.isMulCommutative_of_card_eq_prime_sq hS).is_comm.comm a b
    have hx : ∀ x ∈ S, x ^ 3 = 1 := by
      intro x hx
      apply h2
      have := pow_card_eq_one' (x := (⟨x, hx⟩ : S))
      rw [hS] at this
      simpa using congrArg Subtype.val this
    have hnt : ∃ a ∈ S, a ≠ 1 := by
      by_contra c
      push Not at c
      have : S = ⊥ := (Subgroup.eq_bot_iff_forall _).2 c
      rw [this] at hS
      simp at hS
    obtain ⟨a, ha, a1⟩ := hnt
    have hle : S ≤ Subgroup.zpowers a := fun b hb =>
      h3 a b (congrArg Subtype.val (hcomm ⟨a, ha⟩ ⟨b, hb⟩)) a1 (hx a ha) (hx b hb)
    have c1 := Subgroup.card_le_of_le hle
    rw [Nat.card_zpowers, hS] at c1
    have := orderOf_le_of_pow_eq_one (by norm_num) (hx a ha)
    omega
  obtain ⟨P⟩ : Nonempty (Sylow 2 Γ) := inferInstance
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set m := P.1.index with hm
  have hm0 : m ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hdvd : m ∣ Nat.card Γ := Subgroup.index_dvd_card _
  have hodd : ¬ 2 ∣ m := P.not_dvd_index
  have hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q = 3 := fun q hq hd => (hpr q hq (hd.trans hdvd)).resolve_left (by
    rintro rfl; exact hodd hd)
  obtain ⟨e, he⟩ : ∃ e, m = 3 ^ e := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hm0 (fun {d} a b => hm3 d a b)⟩
  have hmle : m ≤ 3 := by
    have : e < 2 := by
      by_contra c
      exact h9 ((pow_dvd_pow 3 (by omega : 2 ≤ e)).trans (he ▸ hdvd))
    interval_cases e <;> omega
  have hcard : Nat.card (Γ ⧸ P.1) = m := rfl
  have : Group.IsSolvable (Equiv.Perm (Γ ⧸ P.1)) := perm_solv _ (by omega) (by
    rw [hcard]; rintro e2; exact hodd (by omega)) (by rw [hcard]; omega)
  have hker : (MulAction.toPermHom Γ (Γ ⧸ P.1)).ker ≤ P.1 := by
    rw [← Subgroup.normalCore_eq_ker]
    exact Subgroup.normalCore_le _
  have : Group.IsSolvable (MulAction.toPermHom Γ (Γ ⧸ P.1)).ker := by
    have : IsPGroup 2 (MulAction.toPermHom Γ (Γ ⧸ P.1)).ker := P.2.to_le hker
    have := this.isNilpotent
    infer_instance
  exact Group.isSolvable_of_ker_le_range (MulAction.toPermHom Γ (Γ ⧸ P.1)).ker.subtype (MulAction.toPermHom Γ (Γ ⧸ P.1)) (by
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩)
lemma comm_d {A B : GL (Fin 2) K} {a b : K} (hA : A.val = diagonal ![a, b]) (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (h3 : a ^ 3 = b ^ 3) (hB : B ^ 3 ∈ ScalarSubgroupGL2 K) (hc : A * B * A⁻¹ * B⁻¹ ∈ ScalarSubgroupGL2 K) : ∃ i : ℕ, B * A ^ i ∈ ScalarSubgroupGL2 K := by
  obtain ⟨w, hw⟩ := hc
  have e : (A * B).val = w • (B * A).val := by
    have : A * B = (A * B * A⁻¹ * B⁻¹) * (B * A) := by group
    rw [this, Units.val_mul, hw, smul_mul_assoc, one_mul]
  rw [Units.val_mul, Units.val_mul, hA] at e
  set M := B.val with hM
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  have e10 := congrFun (congrFun e 1) 0
  have e11 := congrFun (congrFun e 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] at e00 e01 e10 e11
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp B.isUnit).ne_zero
  have hs : a - b ≠ 0 := sub_ne_zero.2 hab
  have hq : M 0 1 = 0 ∧ M 1 0 = 0 := by
    by_cases hp : M 0 0 = 0 ∧ M 1 1 = 0
    · exfalso
      rw [hp.1, zero_mul, zero_sub, neg_ne_zero] at hdet
      have q0 := left_ne_zero_of_mul hdet
      have r0 := right_ne_zero_of_mul hdet
      have a1 : a = w * b := mul_left_cancel₀ q0 (by linear_combination e01)
      have b1 : b = w * a := mul_left_cancel₀ r0 (by linear_combination e10)
      have w2 : w ^ 2 = 1 := mul_left_cancel₀ ha (by linear_combination (-1 : K) * a1 - w * b1)
      have w3 : w ^ 3 = 1 := mul_left_cancel₀ (pow_ne_zero 3 hb) (by have h := h3; rw [a1] at h; linear_combination h)
      exact hab (by rw [a1, show w = 1 by linear_combination w3 - w * w2, one_mul])
    · have w1 : w = 1 := by
        by_cases h0 : M 0 0 = 0
        · have h1 : M 1 1 ≠ 0 := fun c => hp ⟨h0, c⟩
          exact mul_right_cancel₀ (mul_ne_zero h1 hb) (by linear_combination (-1 : K) * e11)
        · exact mul_right_cancel₀ (mul_ne_zero h0 ha) (by linear_combination (-1 : K) * e00)
      rw [w1] at e01 e10
      exact ⟨(mul_eq_zero.1 (by linear_combination e01 : (a - b) * M 0 1 = 0)).resolve_left hs,
        (mul_eq_zero.1 (by linear_combination (-1 : K) * e10 : (a - b) * M 1 0 = 0)).resolve_left hs⟩
  rw [hq.1, zero_mul, sub_zero] at hdet
  have p0 := left_ne_zero_of_mul hdet
  have s0 := right_ne_zero_of_mul hdet
  have hBd : B.val = diagonal ![M 0 0, M 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← hM, hq.1, hq.2]
  have s3 := (diag_sc (g := B ^ 3) (P := 1) (by rw [conj_pow' (P := 1) (D := diagonal ![M 0 0, M 1 1]) (by simp [hBd]), diag_pow])).1 hB
  have z1 : (a / b) ^ 3 = 1 := by rw [div_pow, h3, div_self (pow_ne_zero _ hb)]
  have z2 : a / b ≠ 1 := fun e => hab ((div_eq_one_iff_eq hb).1 e)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have pr : IsPrimitiveRoot (a / b) 3 := orderOf_eq_prime z1 z2 ▸ IsPrimitiveRoot.orderOf _
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := M 1 1 / M 0 0) (by rw [div_pow, s3, div_self (pow_ne_zero _ s0)])
  refine ⟨i, (diag_sc (P := 1) (a := M 0 0 * a ^ i) (b := M 1 1 * b ^ i) ?_).2 ?_⟩
  · have : (A ^ i).val = diagonal ![a ^ i, b ^ i] := by rw [Units.val_pow_eq_pow_val, hA, diag_pow]
    rw [Units.val_mul, this, hBd, Matrix.diagonal_mul_diagonal]
    simp only [inv_one, Units.val_one, one_mul, mul_one]
    congr 1
    ext j
    fin_cases j <;> simp
  · rw [div_pow, div_eq_div_iff (pow_ne_zero _ hb) p0] at hi
    linear_combination hi
theorem sol_aux [IsAlgClosed K] [CharZero K] (H : Subgroup (GL (Fin 2) K)) (hf : Finite H)
    (ht : ∀ h ∈ H, ∃ t : ℚ, h.val.trace ^ 2 = t * h.val.det) : Group.IsSolvable H := by
  set Z : Subgroup H := (ScalarSubgroupGL2 K).subgroupOf H with hZ
  have hk : ∀ h : H, ((QuotientGroup.mk h : H ⧸ Z) = 1 ↔ h.val ∈ ScalarSubgroupGL2 K) := fun h => by
    rw [QuotientGroup.eq_one_iff, hZ, Subgroup.mem_subgroupOf]
  have hkp : ∀ (h : H) (n : ℕ), ((QuotientGroup.mk h : H ⧸ Z) ^ n = 1 ↔ h.val ^ n ∈ ScalarSubgroupGL2 K) := fun h n => by
    rw [← QuotientGroup.mk_pow, hk]; simp
  have : Group.IsSolvable (H ⧸ Z) := by
    refine solv_G _ ?_ ?_ ?_
    · intro p hp h5 x hx
      induction x using QuotientGroup.induction_on with | H h => ?_
      by_contra c
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨t, e⟩ := ht h.1 h.2
      have := no_order (p := p) (n := 0) h.1 t e (by simpa using (hkp h p).1 hx) (by simpa using mt (hk h).2 c)
      rw [zero_add, pow_one, Nat.totient_prime hp] at this
      omega
    · intro x hx
      induction x using QuotientGroup.induction_on with | H h => ?_
      by_contra c
      have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      obtain ⟨t, e⟩ := ht h.1 h.2
      have := no_order (p := 3) (n := 1) h.1 t e (by simpa using (hkp h 9).1 hx) (by simpa using mt (hkp h 3).2 c)
      revert this
      decide
    · intro x y hxy x1 x3 y3
      induction x using QuotientGroup.induction_on with | H A => ?_
      induction y using QuotientGroup.induction_on with | H B => ?_
      have hA := mt (hk A).2 x1
      obtain ⟨P, a, b, hab, ha, hb, hg⟩ := diagonalisable_of_pow_scalar A.1 (d := 3) (by norm_num) ((hkp A 3).1 x3) hA
      have s1 := (diag_sc (g := A.1 ^ 3) (P := P) (by rw [conj_pow' hg, diag_pow])).1 ((hkp A 3).1 x3)
      have hcm : (A * B * A⁻¹ * B⁻¹ : H).val ∈ ScalarSubgroupGL2 K := (hk _).1 (by
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [hxy]; group)
      let τ := MulAut.conj P⁻¹
      have hτ : ∀ x, x ∈ ScalarSubgroupGL2 K → τ x ∈ ScalarSubgroupGL2 K := fun x hx => (inferInstance : (ScalarSubgroupGL2 K).Normal).conj_mem x hx _
      have hτ' : ∀ x, τ x ∈ ScalarSubgroupGL2 K → x ∈ ScalarSubgroupGL2 K := fun x hx => by
        have := (inferInstance : (ScalarSubgroupGL2 K).Normal).conj_mem _ hx P
        simpa [τ, mul_assoc] using this
      obtain ⟨i, hi⟩ := comm_d (A := τ A.1) (B := τ B.1) (a := a) (b := b) (by simp [τ, hg, mul_assoc]) hab ha hb s1
        (by rw [← map_pow]; exact hτ _ ((hkp B 3).1 y3))
        (by
          have := hτ _ hcm
          simpa [map_mul, map_inv] using this)
      rw [← map_pow, ← map_mul] at hi
      have e : (QuotientGroup.mk B : H ⧸ Z) * (QuotientGroup.mk A) ^ i = 1 := by
        rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, hk]
        simpa using hτ' _ hi
      rw [eq_inv_of_mul_eq_one_left e]
      exact inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
  have hZs : Group.IsSolvable Z := Group.isSolvable_of_comm fun a b => by
    have ha : a.1.1 ∈ ScalarSubgroupGL2 K := a.2
    exact Subtype.ext (Subtype.ext (sc_comm ha))
  exact Group.isSolvable_of_ker_le_range Z.subtype (QuotientGroup.mk' Z) (by
    intro x hx
    exact ⟨⟨x, (QuotientGroup.ker_mk' Z) ▸ hx⟩, rfl⟩)
end AbelianSurfaceModularity.RationalProjectiveTraces
end
end
