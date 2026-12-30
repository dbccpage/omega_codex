import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.KedlayaFrobenius.BinomialSeries

open Polynomial Finset
noncomputable section
namespace MumfordTateTateForms.LG.Sd.I
open Ke
variable {T T' B : Type} [CommRing T] [CommRing T'] [CommRing B] [BinomialRing B] {π ϖ Q G E : T}
def Reg (π Q : T) : Prop := ∀ k, π ∣ Q * k → π ∣ k
theorem Reg.pow (h : Reg π Q) (n : ℕ) : Reg π (Q ^ n) := by
  induction n with
  | zero => intro k; simp
  | succ n ih => intro k e; rw [pow_succ, mul_assoc] at e; exact h _ (ih _ e)
theorem Reg.loc (h : Reg π Q) {F : T} (H : ∀ (S : Type) [CommRing S] (φ : T →+* S) (z : S), φ Q * z = 1 → φ π = 0 → φ F = 0) : π ∣ F := by
  let r := Ideal.Quotient.mk (Ideal.span {π})
  have k : ∀ x, r x = 0 ↔ π ∣ x := fun x => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have := H (Localization.Away (r Q)) ((algebraMap _ _).comp r) _ (IsLocalization.Away.mul_invSelf (r Q)) (by
    rw [RingHom.comp_apply, (k π).2 dvd_rfl, map_zero])
  obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalization.map_eq_zero_iff (.powers (r Q)) _ _).1 this
  exact h.pow n _ ((k _).1 (by simpa using e))
theorem reg_monic {Q : T[X]} (m : Q.Monic) (π : T) : Reg (C π) Q := fun k e => by
  let r := Ideal.Quotient.mk (Ideal.span {π})
  have q : ∀ x : T[X], C π ∣ x ↔ x.map r = 0 := fun x => by
    rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
    exact forall_congr' fun i => by rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rwa [q, Polynomial.map_mul, (m.map r).mul_right_eq_zero_iff, ← q] at e
theorem Reg.C (h : Reg π Q) : Reg (C π) (C Q) := fun k e => by
  rw [C_dvd_iff_dvd_coeff] at e ⊢
  exact fun i => h _ (by simpa using e i)

def TruncatedInvSqrtNumerator (ψ : B →+* T) (h : B) (m N : ℕ) (Q E : T) : T := ∑ k ∈ range N, ψ (bz h 0 k) * E ^ k * Q ^ ((2 * m + 1) * (N - k))
variable {ψ : B →+* T} {h : B} {m N : ℕ}
theorem map_truncatedInvSqrt (f : T →+* T') : f (TruncatedInvSqrtNumerator ψ h m N Q E) = TruncatedInvSqrtNumerator (f.comp ψ) h m N (f Q) (f E) := by simp [TruncatedInvSqrtNumerator]
theorem truncatedInvSqrt_mul_inv_pow {z : T} (e : Q * z = 1) : TruncatedInvSqrtNumerator ψ h m N Q E * z ^ ((2 * m + 1) * N) = truncatedBinomialSeries ψ h N 0 (E * z ^ (2 * m + 1)) := by
  rw [TruncatedInvSqrtNumerator, truncatedBinomialSeries, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range.1 hk).le
  have : (Q * z) ^ ((2 * m + 1) * j) = 1 := by rw [e, one_pow]
  rw [Nat.add_sub_cancel_left, mul_add, pow_add, mul_pow, ← pow_mul]
  rw [mul_pow] at this
  linear_combination ψ (bz h 0 k) * E ^ k * z ^ ((2 * m + 1) * k) * this
theorem truncatedInvSqrt_sq_mul_eq_one (hh : 2 * h = 1) (hN : ϖ ^ N = 0) {z : T} (e : Q * z = 1) (d : ϖ ∣ G - Q ^ (2 * m + 1)) :
    (TruncatedInvSqrtNumerator ψ h m N Q (G - Q ^ (2 * m + 1)) * z ^ ((2 * m + 1) * N)) ^ 2 * (G * z ^ (2 * m + 1)) = 1 ∧
      ϖ ∣ TruncatedInvSqrtNumerator ψ h m N Q (G - Q ^ (2 * m + 1)) * z ^ ((2 * m + 1) * N) - 1 := by
  rw [truncatedInvSqrt_mul_inv_pow e]
  refine ⟨?_, dvd_truncatedBinomialSeries_sub_one ψ hN 0 (d.mul_right _)⟩
  have := truncatedBinomialSeries_sq_mul ψ hh hN 0 (d.mul_right (z ^ (2 * m + 1)))
  rwa [mul_zero, zero_add, pow_one, show 1 + (G - Q ^ (2 * m + 1)) * z ^ (2 * m + 1) = G * z ^ (2 * m + 1) by
    rw [sub_mul, ← mul_pow, e, one_pow]; ring] at this
theorem pow_dvd_truncatedInvSqrt_sq_mul_sub (hh : 2 * h = 1) (r : Reg (ϖ ^ N) Q) (d : ϖ ∣ G - Q ^ (2 * m + 1)) :
    ϖ ^ N ∣ TruncatedInvSqrtNumerator ψ h m N Q (G - Q ^ (2 * m + 1)) ^ 2 * G - Q ^ (2 * ((2 * m + 1) * N + m) + 1) := r.loc fun S _ φ z e e' => by
  have a := (truncatedInvSqrt_sq_mul_eq_one (ψ := φ.comp ψ) (G := φ G) (m := m) hh (by simpa using e') e (by simpa using map_dvd φ d)).1
  have b : (φ Q * z) ^ (2 * ((2 * m + 1) * N + m) + 1) = 1 := by rw [e, one_pow]
  simp only [map_sub, map_mul, map_pow, map_truncatedInvSqrt]
  generalize TruncatedInvSqrtNumerator (φ.comp ψ) h m N (φ Q) (φ G - φ Q ^ (2 * m + 1)) = V at *
  linear_combination φ Q ^ (2 * ((2 * m + 1) * N + m) + 1) * a - V ^ 2 * φ G * b

theorem hom {R R' : Type} [CommRing R] [CommRing R'] {_ : Algebra R T} {_ : Module R T} {_ : Algebra R' T} {_ : Module R' T} (d : Derivation R T T) (D : Derivation R' T T) {V G' r u' t : T} {n : ℕ} (g : Reg π Q) (a : d π = 0) (a' : D π = 0) (b : d Q = 0) (c : d G = G' * r) (c' : D G = G' * u')
    (e : d u' = D r) (f : d t * u' = D t * r) (H : π ∣ V ^ 2 * G - Q ^ (2 * n + 1)) :
    π ∣ Q * (2 * d (u' * t * V)) - (Q * (2 * D (t * r * V)) - (2 * n + 1 : ℕ) * (t * r * V * D Q)) := by
  obtain ⟨w, H⟩ := H
  have H1 := congrArg d H
  have H2 := congrArg D H
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, a, a', b, c, c', Nat.add_sub_cancel, e] at H1 H2 ⊢
  obtain ⟨k, K⟩ := g.pow (2 * n + 1) (Q * (2 * d V * u' - 2 * D V * r) + (2 * n + 1 : ℕ) * D Q * r * V)
    ⟨Q * V * (u' * d w - r * D w) - w * Q * (2 * d V * u' - 2 * D V * r), by
      push_cast at H1 H2 ⊢
      linear_combination Q * V * u' * H1 - Q * V * r * H2 - Q * (2 * d V * u' - 2 * D V * r) * H⟩
  exact ⟨t * k, by linear_combination t * K + 2 * Q * V * f⟩

section
variable {R : Type} [CommRing R] {_ : Algebra R T} {_ : Module R T} (D : Derivation R T T) {a b c β y μ L : T} (g : Reg (ϖ ^ N) Q) (a' : D (ϖ ^ N) = 0) (e : ϖ ^ N ∣ b * β - 1)
include a' e
theorem inv_loc (φ : T →+* T') (z : φ (ϖ ^ N) = 0) : φ b * φ β = 1 ∧ φ (D β) = -φ (D b) * φ β ^ 2 := by
  obtain ⟨w, e⟩ := e
  have e1 := congrArg φ e
  have e2 := congrArg φ (congrArg D e)
  simp only [map_sub, map_mul, map_add, Derivation.leibniz, smul_eq_mul, a', z, Derivation.map_one_eq_zero, map_one, map_zero] at e1 e2
  exact ⟨by linear_combination e1, by linear_combination φ β * e2 - φ (D β) * e1⟩
include g
theorem end1 (hh : 2 * h = 1) (s1 : ϖ ∣ β - 1) (s2 : ϖ ∣ c - Q ^ m) (hG : G = a * β ^ 2 * (a * β ^ 2 - 1) * (a * β ^ 2 - y)) (d : ϖ ∣ G - Q ^ (2 * m + 1))
    (curveCondition : a * (a - b ^ 2) * (a - y * b ^ 2) = Q * c ^ 2) (der : D a * b - 2 * a * D b = μ * c) :
    ϖ ^ N ∣ D (a * β ^ 2) * TruncatedInvSqrtNumerator ψ h m N Q (G - Q ^ (2 * m + 1)) - μ * Q ^ ((2 * m + 1) * N + m) := g.loc fun S _ φ z q q' => by
  obtain ⟨i1, i2⟩ := inv_loc D a' e φ q'
  rw [map_pow] at q'
  obtain ⟨v1, v2⟩ := truncatedInvSqrt_sq_mul_eq_one (ψ := φ.comp ψ) (G := φ G) (m := m) hh q' q (by simpa using map_dvd φ d)
  have k : ∀ n, φ Q ^ n * z ^ n = 1 := fun n => by rw [← mul_pow, q, one_pow]
  have c1 := congrArg φ curveCondition
  have c2 := congrArg φ der
  have c3 := congrArg φ hG
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, map_truncatedInvSqrt, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, i2,
    map_natCast] at c1 c2 c3 ⊢
  generalize TruncatedInvSqrtNumerator (φ.comp ψ) h m N (φ Q) (φ G - φ Q ^ (2 * m + 1)) = V at *
  have i3 : φ b ^ 2 * φ β ^ 2 = 1 := by rw [← mul_pow, i1, one_pow]
  have c4 : φ G = φ Q * φ c ^ 2 * φ β ^ 6 := by
    rw [← c1, c3]
    linear_combination (φ a * φ β ^ 2 * ((1 + φ y) * φ a * φ β ^ 2 - φ y * (φ b ^ 2 * φ β ^ 2 + 1))) * i3
  have w : V * z ^ ((2 * m + 1) * N) * (φ c * z ^ m * φ β ^ 3) = 1 := by
    refine sq_uniq (φ.comp ψ) hh q' (c := 1) (dvd_mul_sub_one_of_dvd_sub_one v2 (dvd_mul_sub_one_of_dvd_sub_one ?_ (dvd_pow_sub_one_of_dvd_sub_one (by simpa using map_dvd φ s1) 3))) (by simp) ?_ (by simp)
    · rw [← k m, ← sub_mul]; exact Dvd.dvd.mul_right (by simpa using map_dvd φ s2) _
    · rw [c4] at v1
      linear_combination v1 - (V * z ^ ((2 * m + 1) * N) * (φ c * z ^ m * φ β ^ 3)) ^ 2 * q
  have k' := k ((2 * m + 1) * N + m)
  push_cast
  linear_combination φ μ * φ Q ^ ((2 * m + 1) * N + m) * w - φ μ * V * φ c * φ β ^ 3 * k' + V * φ β ^ 3 * c2 - V * φ (D a) * φ β ^ 2 * i1
theorem end2 (snd : μ ^ 2 * a = L * b ^ 2 - 4 * Q * (D (D b) * b - D b ^ 2) - 2 * D Q * D b * b) :
    ϖ ^ N ∣ μ ^ 2 * (a * β ^ 2) - (L - (4 * (D (D b * β) * Q) + 2 * (D b * β * D Q))) := g.loc fun S _ φ z q q' => by
  obtain ⟨i1, i2⟩ := inv_loc D a' e φ q'
  have c := congrArg φ snd
  simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, Derivation.leibniz, smul_eq_mul, i2] at c ⊢
  linear_combination φ β ^ 2 * c + (φ L * (φ b * φ β + 1) - 4 * φ Q * φ (D (D b)) * φ β - 2 * φ (D Q) * φ (D b) * φ β) * i1
end

def BidegreeLE (n : ℕ) (f : T[X][X]) : Prop := f.natDegree ≤ n ∧ ∀ k, (f.coeff k).natDegree ≤ n
variable {n n' : ℕ} {f f' : T[X][X]}
theorem BidegreeLE.mono (a : BidegreeLE n f) (l : n ≤ n') : BidegreeLE n' f := ⟨a.1.trans l, fun k => (a.2 k).trans l⟩
theorem BidegreeLE.add (a : BidegreeLE n f) (b : BidegreeLE n f') : BidegreeLE n (f + f') :=
  ⟨natDegree_add_le_of_degree_le a.1 b.1, fun k => by rw [coeff_add]; exact natDegree_add_le_of_degree_le (a.2 k) (b.2 k)⟩
theorem BidegreeLE.neg (a : BidegreeLE n f) : BidegreeLE n (-f) := ⟨by simpa using a.1, fun k => by simpa using a.2 k⟩
theorem BidegreeLE.sub (a : BidegreeLE n f) (b : BidegreeLE n f') : BidegreeLE n (f - f') := sub_eq_add_neg f f' ▸ a.add b.neg
theorem BidegreeLE.mul (a : BidegreeLE n f) (b : BidegreeLE n' f') : BidegreeLE (n + n') (f * f') := ⟨natDegree_mul_le_of_le a.1 b.1, fun k => by
  rw [coeff_mul]; exact natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_mul_le_of_le (a.2 _) (b.2 _)⟩
theorem bidegree_C {x : T[X]} (a : x.natDegree ≤ n) : BidegreeLE n (C x) := ⟨by simp, fun k => by rw [coeff_C]; split_ifs <;> simp [a]⟩
theorem bidegree_one : BidegreeLE n (1 : T[X][X]) := bidegree_C (x := 1) (by simp)
theorem bidegree_X : BidegreeLE 1 (X : T[X][X]) := ⟨natDegree_X_le, fun k => by rw [coeff_X]; split_ifs <;> simp⟩
theorem BidegreeLE.pow (a : BidegreeLE n f) (k : ℕ) : BidegreeLE (k * n) (f ^ k) := by
  induction k with
  | zero => simpa using bidegree_one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul a
theorem BidegreeLE.sum {I : Type} (s : Finset I) {g : I → T[X][X]} (a : ∀ i ∈ s, BidegreeLE n (g i)) : BidegreeLE n (∑ i ∈ s, g i) :=
  sum_induction _ _ (fun _ _ => BidegreeLE.add) (bidegree_C (x := 0) (by simp) |>.mono le_rfl |> (by simpa using ·)) a
theorem BidegreeLE.ev (a : BidegreeLE n f) : (f.eval 1).natDegree ≤ n := by
  rw [eval_eq_sum_range]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => by simpa using a.2 i
theorem BidegreeLE.Vn {ψ : B →+* T} {Q : T[X][X]} (a : BidegreeLE n f) (b : BidegreeLE n (Q ^ (2 * m + 1))) : BidegreeLE (N * n) (TruncatedInvSqrtNumerator ((C.comp C).comp ψ) h m N Q f) := BidegreeLE.sum _ fun k hk => by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range.1 hk).le
  rw [Nat.add_sub_cancel_left, pow_mul]
  exact (((bidegree_C (n := 0) (natDegree_C _).le).mul (a.pow k)).mul (b.pow j)).mono (le_of_eq (by ring))

def d₁ (T : Type) [CommRing T] : Derivation ℤ T[X] T[X] := derivative'.restrictScalars ℤ
theorem d₁_eq (x : T[X]) : d₁ T x = derivative x := rfl
def d₂ (T : Type) [CommRing T] : Derivation ℤ T[X][X] T[X][X] := @Differential.mapCoeffs _ _ ⟨d₁ T⟩
theorem d₂_coeff (f : T[X][X]) (k) : (d₂ T f).coeff k = derivative (f.coeff k) := @Differential.coeff_mapCoeffs _ _ ⟨d₁ T⟩ f k
theorem d₂_C (x : T[X]) : d₂ T (C x) = C (derivative x) := @Differential.mapCoeffs_C _ _ ⟨d₁ T⟩ x
theorem d₂_X : d₂ T X = 0 := @Differential.mapCoeffs_X _ _ ⟨d₁ T⟩

end MumfordTateTateForms.LG.Sd.I
