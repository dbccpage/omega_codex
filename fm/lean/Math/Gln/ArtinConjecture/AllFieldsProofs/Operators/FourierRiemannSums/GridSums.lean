import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums

def JInt (j m : ℕ) (x : ℚ) : Prop := ∃ (a : ℤ) (b : ℕ), ¬ j ∣ b ∧ x * b = (j : ℚ) ^ m * a

theorem JInt.ne_zero_den {j m : ℕ} {x : ℚ} (h : JInt j m x) : ∃ (a : ℤ) (b : ℕ), b ≠ 0 ∧ ¬ j ∣ b ∧ x * b = (j : ℚ) ^ m * a := by
  obtain ⟨a, b, hb, e⟩ := h
  exact ⟨a, b, by rintro rfl; exact hb (dvd_zero j), hb, e⟩

theorem jInt_zero (j m : ℕ) (hj : j.Prime) : JInt j m 0 := ⟨0, 1, hj.not_dvd_one, by simp⟩

theorem jInt_pow_mul_int (j m : ℕ) (hj : j.Prime) (t : ℤ) : JInt j m ((j : ℚ) ^ m * t) := ⟨t, 1, hj.not_dvd_one, by simp⟩

theorem JInt.add {j m : ℕ} (hj : j.Prime) {x y : ℚ} (hx : JInt j m x) (hy : JInt j m y) : JInt j m (x + y) := by
  obtain ⟨a, b, hb, e⟩ := hx
  obtain ⟨a', b', hb', e'⟩ := hy
  refine ⟨a * b' + a' * b, b * b', fun h => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul hj).1 h with h | h
    · exact hb h
    · exact hb' h
  · push_cast
    linear_combination (b' : ℚ) * e + (b : ℚ) * e'

theorem JInt.neg {j m : ℕ} {x : ℚ} (hx : JInt j m x) : JInt j m (-x) := by
  obtain ⟨a, b, hb, e⟩ := hx
  exact ⟨-a, b, hb, by push_cast; linear_combination -e⟩

theorem JInt.sub {j m : ℕ} (hj : j.Prime) {x y : ℚ} (hx : JInt j m x) (hy : JInt j m y) : JInt j m (x - y) := by
  simpa [sub_eq_add_neg] using hx.add hj hy.neg

theorem JInt.mono {j m m' : ℕ} (hm : m' ≤ m) {x : ℚ} (hx : JInt j m x) : JInt j m' x := by
  obtain ⟨a, b, hb, e⟩ := hx
  refine ⟨(j : ℤ) ^ (m - m') * a, b, hb, ?_⟩
  rw [e]; push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]

theorem JInt.mul_int {j m : ℕ} {x : ℚ} (hx : JInt j m x) (t : ℤ) : JInt j m (x * t) := by
  obtain ⟨a, b, hb, e⟩ := hx
  exact ⟨a * t, b, hb, by push_cast; linear_combination (t : ℚ) * e⟩

theorem JInt.mul {j m m' : ℕ} (hj : j.Prime) {x y : ℚ} (hx : JInt j m x) (hy : JInt j m' y) : JInt j (m + m') (x * y) := by
  obtain ⟨a, b, hb, e⟩ := hx
  obtain ⟨a', b', hb', e'⟩ := hy
  refine ⟨a * a', b * b', fun h => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul hj).1 h with h | h
    · exact hb h
    · exact hb' h
  · push_cast
    rw [pow_add]
    linear_combination (y * b') * e + ((j : ℚ) ^ m * a) * e'

theorem not_jInt_div {j : ℕ} (hj : j.Prime) {c k : ℕ} (hc : ¬ j ∣ c) (hk : 1 ≤ k) : ¬ JInt j 0 ((c : ℚ) / (j : ℚ) ^ k) := by
  rintro ⟨a, b, hb, e⟩
  have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne_zero
  have e' : (c : ℚ) * b = (j : ℚ) ^ k * a := by
    field_simp at e
    linear_combination e
  have e'' : ((c * b : ℕ) : ℤ) = (j : ℤ) ^ k * a := by exact_mod_cast e'
  have hd : (j : ℤ) ∣ ((c * b : ℕ) : ℤ) := by
    rw [e'']
    exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
  have hd' : j ∣ c * b := Int.natCast_dvd_natCast.1 hd
  rcases (Nat.Prime.dvd_mul hj).1 hd' with h | h
  · exact hc h
  · exact hb h

variable {D : Type} [Fintype D] [DecidableEq D] {𝕜 : Type} [Field 𝕜]

def gridPt (j m : ℕ) (c : D → ℕ) : D → ℚ := fun d => ((c d : ℕ) : ℚ) / (j : ℚ) ^ m

def gridSum (j : ℕ) (f : (D → ℚ) → 𝕜) (m : ℕ) : 𝕜 :=
  ∑ c : D → Fin (j ^ (2 * m)), (j : 𝕜) ^ (-((m : ℤ) * Fintype.card D)) * f (gridPt j m fun d => (c d : ℕ))

def refineMap (j m : ℕ) (hj : 0 < j) (x : (D → Fin (j ^ (2 * m))) × (D → Fin j)) : D → Fin (j ^ (2 * (m + 1))) :=
  fun d => ⟨j * ((x.1 d : ℕ) + j ^ (2 * m) * (x.2 d : ℕ)), by
    have h1 := (x.1 d).isLt
    have h2 := (x.2 d).isLt
    have h3 : (x.1 d : ℕ) + j ^ (2 * m) * (x.2 d : ℕ) < j ^ (2 * m) * j := by
      calc (x.1 d : ℕ) + j ^ (2 * m) * (x.2 d : ℕ) < j ^ (2 * m) + j ^ (2 * m) * (x.2 d : ℕ) := by omega
        _ = j ^ (2 * m) * ((x.2 d : ℕ) + 1) := by ring
        _ ≤ j ^ (2 * m) * j := Nat.mul_le_mul_left _ h2
    calc j * ((x.1 d : ℕ) + j ^ (2 * m) * (x.2 d : ℕ)) < j * (j ^ (2 * m) * j) := Nat.mul_lt_mul_of_pos_left h3 hj
      _ = j ^ (2 * (m + 1)) := by ring⟩

theorem refine_injective (j m : ℕ) (hj : 0 < j) : Function.Injective (refineMap (D := D) j m hj) := by
  rintro ⟨c, t⟩ ⟨c', t'⟩ e
  have e' : ∀ d, (c d : ℕ) + j ^ (2 * m) * (t d : ℕ) = (c' d : ℕ) + j ^ (2 * m) * (t' d : ℕ) := fun d => by
    have := congrArg (fun x => ((x d : Fin _) : ℕ)) e
    simp only [refineMap] at this
    exact Nat.eq_of_mul_eq_mul_left hj this
  have hA : 0 < j ^ (2 * m) := pow_pos hj _
  have ec : ∀ d, (c d : ℕ) = (c' d : ℕ) := fun d => by
    have := congrArg (· % j ^ (2 * m)) (e' d)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (c d).isLt, Nat.mod_eq_of_lt (c' d).isLt] at this
    exact this
  have et : ∀ d, (t d : ℕ) = (t' d : ℕ) := fun d => by
    have := e' d
    rw [ec d] at this
    exact Nat.eq_of_mul_eq_mul_left hA (by omega)
  simp only [Prod.mk.injEq]
  exact ⟨funext fun d => Fin.ext (ec d), funext fun d => Fin.ext (et d)⟩

theorem gridSum_succ (j : ℕ) (hj : j.Prime) (hj𝕜 : (j : 𝕜) ≠ 0) (f : (D → ℚ) → 𝕜) (m₀ : ℕ)
    (hsupp : ∀ q, f q ≠ 0 → ∀ d, JInt j 0 ((j : ℚ) ^ m₀ * q d))
    (hconst : ∀ m, m₀ ≤ m → ∀ q q', (∀ d, JInt j m (q d - q' d)) → f q = f q')
    (m : ℕ) (hm : m₀ ≤ m) : gridSum j f (m + 1) = gridSum j f m := by
  have hj0 : 0 < j := hj.pos
  have hjQ : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne_zero
  unfold gridSum
  symm
  have step1 : ∑ c : D → Fin (j ^ (2 * m)), (j : 𝕜) ^ (-((m : ℤ) * Fintype.card D)) * f (gridPt j m fun d => (c d : ℕ)) =
      ∑ x : (D → Fin (j ^ (2 * m))) × (D → Fin j),
        (j : 𝕜) ^ (-(((m + 1 : ℕ) : ℤ) * Fintype.card D)) * f (gridPt j m fun d => (x.1 d : ℕ)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ hj𝕜]
    congr 1
    push_cast; ring
  rw [step1]
  refine Fintype.sum_of_injective (refineMap j m hj0) (refine_injective j m hj0) _ _ ?_ ?_
  · intro c' hc'
    by_contra hne
    rcases mul_ne_zero_iff.1 hne with ⟨-, hf⟩
    have hs := hsupp _ hf
    have hdvd : ∀ d, j ∣ (c' d : ℕ) := fun d => by
      by_contra hnd
      refine not_jInt_div hj hnd (k := m + 1 - m₀) (by omega) ?_
      have := hs d
      convert this using 1
      simp only [gridPt]
      have hp : (j : ℚ) ^ (m + 1) = (j : ℚ) ^ m₀ * (j : ℚ) ^ (m + 1 - m₀) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hp]
      field_simp
    refine hc' ⟨(fun d => ⟨((c' d : ℕ) / j) % j ^ (2 * m), Nat.mod_lt _ (pow_pos hj0 _)⟩,
      fun d => ⟨((c' d : ℕ) / j) / j ^ (2 * m), ?_⟩), ?_⟩
    · have := (c' d).isLt
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
      calc (c' d : ℕ) < j ^ (2 * (m + 1)) := this
        _ = j * (j * j ^ (2 * m)) := by ring
    · funext d
      apply Fin.ext
      simp only [refineMap]
      rw [Nat.mod_add_div, Nat.mul_div_cancel' (hdvd d)]
  · rintro ⟨c, t⟩
    congr 1
    apply hconst m hm
    intro d
    simp only [gridPt, refineMap]
    have : ((((j * ((c d : ℕ) + j ^ (2 * m) * (t d : ℕ)) : ℕ)) : ℚ) / (j : ℚ) ^ (m + 1)) =
        ((c d : ℕ) : ℚ) / (j : ℚ) ^ m + (j : ℚ) ^ m * ((t d : ℕ) : ℤ) := by
      push_cast
      field_simp
      ring
    rw [this]
    simpa using (jInt_pow_mul_int j m hj ((t d : ℕ) : ℤ)).neg

theorem gridSum_eventually (j : ℕ) (hj : j.Prime) (hj𝕜 : (j : 𝕜) ≠ 0) (f : (D → ℚ) → 𝕜) (m₀ : ℕ)
    (hsupp : ∀ q, f q ≠ 0 → ∀ d, JInt j 0 ((j : ℚ) ^ m₀ * q d))
    (hconst : ∀ m, m₀ ≤ m → ∀ q q', (∀ d, JInt j m (q d - q' d)) → f q = f q') :
    ∀ m, m₀ ≤ m → gridSum j f m = gridSum j f m₀ := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [gridSum_succ j hj hj𝕜 f m₀ hsupp hconst m hm, ih]

theorem jInt_mul_den {j : ℕ} (hj : j.Prime) (r : ℚ) {m : ℕ} (hm : padicValNat j r.den ≤ m) {x : ℚ} (hx : JInt j m x) :
    JInt j 0 (x * r) := by
  haveI : Fact j.Prime := ⟨hj⟩
  obtain ⟨a, b, hb, e⟩ := hx
  set k := padicValNat j r.den
  obtain ⟨u, hu⟩ : j ^ k ∣ r.den := pow_padicValNat_dvd
  have hnu : ¬ j ∣ u := fun h => by
    have : j ^ (k + 1) ∣ r.den := by rw [hu, pow_succ]; exact Nat.mul_dvd_mul_left _ h
    exact pow_succ_padicValNat_not_dvd r.den_nz this
  refine ⟨a * r.num * (j : ℤ) ^ (m - k), b * u, fun h => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul hj).1 h with h | h
    · exact hb h
    · exact hnu h
  · have e2 : r * ((j : ℚ) ^ k * u) = r.num := by
      have := Rat.mul_den_eq_num r
      rw [hu] at this; push_cast at this; exact this
    have e1 : x * b = (j : ℚ) ^ (m - k) * (j : ℚ) ^ k * a := by rw [← pow_add, Nat.sub_add_cancel hm]; exact e
    push_cast
    linear_combination (r * u) * e1 + ((j : ℚ) ^ (m - k) * a) * e2

theorem JInt.not_dvd_den {j : ℕ} {x : ℚ} (hx : JInt j 0 x) : ¬ j ∣ x.den := by
  obtain ⟨a, b, b0, hb, e⟩ := hx.ne_zero_den
  intro h
  have hx : x = (a : ℚ) / (b : ℚ) := by
    rw [eq_div_iff (by exact_mod_cast b0)]; simpa using e
  have hd : ((x.den : ℕ) : ℤ) ∣ (b : ℤ) := by
    have e2 : x = Rat.divInt a (b : ℤ) := by rw [Rat.divInt_eq_div, hx]; push_cast; rfl
    rw [e2]; exact Rat.den_dvd a b
  exact hb (h.trans (Int.natCast_dvd_natCast.1 hd))

end ArtinAllFieldsProofs.AdelicMatrixGridSums
