import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.VerticalConstants.Derivations
import Gln.ArtinConjecture.AllFields.RigidSpaces.FFinite
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.CharacteristicPDerivations
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.VerticalConstants ArtinAllFields.EF.Smo ArtinSoluble.CA Function Polynomial

variable {P Q B : Type} [CommRing P] [CommRing Q] [CommRing B] [IsDomain B] {p : ℕ} [Fact p.Prime] [CharP B p]

omit [Fact p.Prime] in
theorem poly_kerP (φ : P[X] →+* B) (F₀ : P[X]) (z₀ : φ F₀ = 0) (top : φ (C (F₀.coeff p)) ≠ 0) (hi : ∀ i > p, F₀.coeff i = 0) :
    ∃ F, φ F = 0 ∧ (φ (derivative F) ≠ 0 ∨ F = F₀) ∧
      ∀ l, Fn φ (RingHom.ker φ) l → (∀ a, φ (C a) = 0 → l (C a) = 0) → l F = 0 → ∀ G, φ G = 0 → l G = 0 := by
  classical
  let Dg (k : ℕ) (G : P[X]) := φ G = 0 ∧ φ (C (G.coeff k)) ≠ 0 ∧ ∀ i > k, G.coeff i = 0
  obtain ⟨F, r, z, s, H⟩ : ∃ F r, φ F = 0 ∧ (φ (derivative F) ≠ 0 ∨ F = F₀) ∧ ∀ k G, Dg k G → r ≤ k ∧ Dg r F := by
    obtain ⟨r, ⟨F, d⟩, min⟩ := Nat.findX (p := fun k => ∃ G, Dg k G) ⟨p, F₀, z₀, top, hi⟩
    by_cases e : φ (derivative F) = 0
    swap; · exact ⟨F, r, d.1, .inl e, fun k G g => ⟨not_lt.1 fun l => min k l ⟨G, g⟩, d⟩⟩
    rcases r with _ | r
    · exact absurd (by rw [← eq_C_of_natDegree_le_zero (natDegree_le_iff_coeff_eq_zero.2 d.2.2), d.1]) d.2.1
    have dv : p ∣ r + 1 := by
      refine (CharP.cast_eq_zero_iff B p _).1 (by_contra fun ne => min r r.lt_succ_self ⟨_, e, ?_, fun i l => ?_⟩)
      · rw [coeff_derivative]
        simpa [map_mul] using mul_ne_zero d.2.1 ne
      · rw [coeff_derivative, d.2.2 _ (by omega), zero_mul]
    have le : r + 1 ≤ p := not_lt.1 fun l => min p l ⟨F₀, z₀, top, hi⟩
    have rp : r + 1 = p := le.antisymm (Nat.le_of_dvd (Nat.succ_pos _) dv)
    exact ⟨F₀, r + 1, z₀, .inr rfl, fun k G g => ⟨not_lt.1 fun l => min k l ⟨G, g⟩, z₀, rp ▸ top, rp ▸ hi⟩⟩
  refine ⟨F, z, s, fun l hl c f G => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, ∀ i ≥ k, G.coeff i = 0 := ⟨G.natDegree + 1, fun _ => coeff_eq_zero_of_natDegree_lt⟩
  induction k generalizing G with
  | zero => rw [show G = 0 from Polynomial.ext fun i => hk i i.zero_le]; exact fun _ => hl.ker.zero_mem.2
  | succ k ih =>
  intro g
  obtain ⟨a, ha, K, m, e⟩ : ∃ a, φ (C a) ≠ 0 ∧ ∃ K ∈ hl.ker, ∀ i ≥ k, a * G.coeff i = K.coeff i := by
    by_cases h : φ (C (G.coeff k)) = 0
    · refine ⟨1, by simp, C (G.coeff k) * X ^ k, Ideal.mul_mem_right _ _ ⟨h, c _ h⟩, fun i l => ?_⟩
      rcases l.eq_or_lt with rfl | l
      · simp
      · simp [hk i l, l.ne']
    obtain ⟨le, d⟩ := H k G ⟨g, h, hk⟩
    refine ⟨_, d.2.1, C (G.coeff k) * (X ^ (k - r) * F), Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ⟨z, f⟩), fun i l => ?_⟩
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
    rcases l.eq_or_lt with rfl | l
    · rw [Nat.sub_sub_self le, mul_comm]
    · rw [hk i l, d.2.2 (i - (k - r)) (by omega), mul_zero, mul_zero]
  have o : φ (C a * G - K) = 0 := by simpa [g] using m.1
  have := ((hl.ker.sub_mem_iff_left m).1 ⟨o, ih _ (fun i l => by simp [e i l]) o⟩).2
  rw [hl.mul _ _ g] at this
  exact (mul_eq_zero.1 this).resolve_left ha

omit [IsDomain B] in
theorem der_pow_p {φ : P →+* B} {d} (h : Der φ d) (x : P) : d (x ^ p) = 0 := by
  have key : ∀ k : ℕ, d (x ^ (k + 1)) = (k + 1 : ℕ) * (φ x ^ k * d x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ x (k + 1), h.mul, ih, map_pow]; push_cast; ring
  obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  rw [show p = k + 1 from e, key, show k + 1 = p from e.symm, CharP.cast_eq_zero, zero_mul]

theorem exists_derivation_extension_polynomial (φ : P[X] →+* B) {δ l} (hδ : Der (φ.comp C) δ) (hl : Fn φ (RingHom.ker φ) l) (c : ∀ a, φ (C a) = 0 → δ a = l (C a))
    {a₀} (z₀ : φ (X ^ p - C a₀) = 0) (l₀ : l (X ^ p - C a₀) = 0) (δ₀ : δ a₀ = 0) :
    ∃ u ≠ 0, ∃ d, Der φ d ∧ (∀ a, d (C a) = u * δ a) ∧ ∀ x, φ x = 0 → d x = u * l x := by
  have pp := (Fact.out : p.Prime)
  obtain ⟨F, -, s, H⟩ := poly_kerP (p := p) φ (X ^ p - C a₀) z₀ (by simp [coeff_C, pp.ne_zero]) fun i hi => by
    simp [coeff_C, coeff_X_pow, hi.ne', show i ≠ 0 by omega]
  obtain ⟨d, hd, dc, -⟩ := der_poly φ hδ 0
  obtain ⟨u, hu, w, e⟩ : ∃ u ≠ 0, ∃ w, u * l F = u * d F + w * φ (derivative F) := by
    rcases s with s | rfl
    · exact ⟨_, s, l F - d F, by ring⟩
    · refine ⟨1, one_ne_zero, 0, ?_⟩
      have : d (X ^ p - C a₀) + d (C a₀) = d (X ^ p) := by rw [← hd.add, sub_add_cancel]
      rw [der_pow_p hd, dc, δ₀, add_zero] at this
      simp [l₀, this]
  have D : Der φ fun x => u * d x + w * φ (derivative x) := hd.lin (der_of derivative' φ) u w
  exact ⟨u, hu, _, D, by simp [dc], fun x h => (sub_eq_zero.1 (H _ ((hl.smul u).sub D) (fun a h => by simp [dc, c a h]) (sub_eq_zero.2 e) x h)).symm⟩

theorem exists_derivation_extension_of_generators (j : P →+* Q) (φ : Q →+* B) {δ l} (hδ : Der (φ.comp j) δ) (hl : Fn φ (RingHom.ker φ) l) (c : ∀ a, φ (j a) = 0 → δ a = l (j a))
    (pw : ∀ r, ∃ a, j a = r ^ p ∧ δ a = 0) {k} (x : Fin k → Q) (h : ∀ r, ∃ (a : P) (c : Fin k → P), φ r = φ (j a + ∑ i, j (c i) * x i)) :
    ∃ u ≠ 0, ∃ d, Der φ d ∧ (∀ a, d (j a) = u * δ a) ∧ ∀ x, φ x = 0 → d x = u * l x := by
  induction k generalizing P l with
  | zero => exact ⟨1, one_ne_zero, by simpa using glue j (by simpa [sub_eq_zero] using h) hδ hl c⟩
  | succ k ih =>
    obtain ⟨a₀, ha₀, δ₀⟩ := pw (x 0)
    obtain ⟨u, hu, d, hd, a, b⟩ := exists_derivation_extension_polynomial (p := p) (φ.comp (eval₂RingHom j (x 0))) (hδ.comp (.id _) (by simp))
      (hl.comp (eval₂RingHom j (x 0)) (fun _ => rfl) fun _ m => m) (by simpa using c) (a₀ := a₀) (by simp [ha₀])
      (by simpa [ha₀] using hl.ker.zero_mem.2) δ₀
    obtain ⟨v, hv, d', hd', a', b'⟩ := ih (eval₂RingHom j (x 0)) hd (hl.smul u) b (fun r => let ⟨a₁, e₁, e₂⟩ := pw r
      ⟨C a₁, by simp [e₁], by simp [a, e₂]⟩) (x ·.succ) (fun r => let ⟨a, c, e⟩ := h r
      ⟨C a + C (c 0) * X, fun i => C (c i.succ), by simp [e, Fin.sum_univ_succ, add_assoc]⟩)
    exact ⟨v * u, mul_ne_zero hv hu, d', hd', fun r => by simpa [a, mul_assoc] using a' (C r), by simpa only [mul_assoc] using b'⟩

theorem exists_der {k : Type} [Field k] [PerfectField k] [CharP k p] {n : ℕ} (φ : PS n k →+* B) {l} (hl : Fn φ (RingHom.ker φ) l) :
    ∃ u ≠ 0, ∃ d, Der φ d ∧ (∀ a, d (MvPowerSeries.C a) = 0) ∧ ∀ x, φ x = 0 → d x = u * l x := by
  have : CharP (PS n k) p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  obtain ⟨m, x, e⟩ := RelPerf.exists_gens p (PS n k)
  obtain ⟨u, hu, d, hd, -, dk⟩ := exists_derivation_extension_of_generators (p := p) (frobenius (PS n k) p) φ (δ := fun _ => 0) (Der.zero) hl (fun a z => by
      rw [frobenius_def, map_pow] at z
      replace z := eq_zero_of_pow_eq_zero z
      obtain ⟨j, ej⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
      have j0 : j ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
      rw [frobenius_def, ej, pow_succ, hl.mul _ a (by simpa using z), map_pow, z, zero_pow j0, zero_mul]) (fun r => ⟨r, rfl, rfl⟩) x fun r => by
    obtain ⟨c, d, hc⟩ := e r
    exact ⟨0, c, by simp [hc, frobenius_def, zero_pow (Fact.out : p.Prime).ne_zero, CharP.cast_eq_zero]⟩
  refine ⟨u, hu, d, hd, fun a => ?_, dk⟩
  obtain ⟨b, rfl⟩ := surjective_frobenius k p a
  rw [frobenius_def, map_pow, der_pow_p hd]

end ArtinAllFieldsProofs.CharacteristicPDerivations
