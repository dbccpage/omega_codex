import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.CommutingMatrices
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UnramifiedApproximation
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFamily
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NondeformingTorsionPoint
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalPointsDefs
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing
open EllipticTateModule (IsValuationRingOf)
noncomputable section
namespace TotallyRealModularity.P.X
section val
variable {O : ValuationSubring Qb}

lemma gsum {u : Qb} (h : N.U O.valuation u) (e : ℕ) :
    O.valuation ((∑ i ∈ Finset.range e, u ^ i) - e) < 1 := by
  have : (∑ i ∈ Finset.range e, u ^ i) - e = ∑ i ∈ Finset.range e, (u ^ i - 1) := by
    simp [Finset.sum_sub_distrib]
  rw [this]
  exact Valuation.map_sum_lt _ one_ne_zero fun i _ => h.pow i

lemma root_val {x : Qb} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) : O.valuation x = 1 := by
  have : O.valuation x ^ n = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff_left hn).1 this

lemma root_inj {l n : ℕ} (hl : l.Prime) (vl : O.valuation l < 1) (hn : n ≠ 0) (hc : ¬ l ∣ n) {x y : Qb}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (h : O.valuation (x - y) < 1) : x = y := by
  have hr := MoretBaillyTheory.AbsoluteGaloisTransfer.rd O
  have y1 := root_val (O := O) hn hy
  have y0 : y ≠ 0 := by
    rintro rfl
    simp [hn] at hy
  have hU : N.U O.valuation (x / y) := N.U.of (by rw [y1]; exact h)
  by_contra hne
  have u1 : x / y ≠ 1 := fun e => hne ((div_eq_one_iff_eq y0).1 e)
  have un : (x / y) ^ n = 1 := by rw [div_pow, hx, hy, div_one]
  have s0 : ∑ i ∈ Finset.range n, (x / y) ^ i = 0 := by
    have := geom_sum_mul (x / y) n
    rw [un, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 u1)
  have := gsum hU n
  rw [s0, zero_sub, Valuation.map_neg, N.valuation_natCast_eq_one_of_not_dvd₄ hr hl vl hc] at this
  exact lt_irrefl _ this

lemma lift_t {n : ℕ} (hn : 0 < n) {t : Qb} (vt : O.valuation t ≤ 1) (h : O.valuation (t ^ n - 1) < 1) :
    ∃ w : Qb, w ^ n = 1 ∧ O.valuation (t - w) < 1 := by
  lift t to O using O.mem_of_valuation_le_one _ vt
  have e : residue O t ^ n = 1 := by
    rw [← map_pow, ← map_one (residue O)]
    exact (S.res_eq O _ _).2 (by simpa using h)
  obtain ⟨w, hw, hw1⟩ := T.lift_root O hn _ e
  exact ⟨w, hw1, (S.res_eq O _ _).1 hw.symm⟩

lemma galois_div_uniformizer_pow_eq_one {l : ℕ} {π : Qb} (hπ : π ^ (l ^ 2 - 1) = l) (l0 : (l : Qb) ≠ 0) (g : G) :
    (g π / π) ^ (l ^ 2 - 1) = 1 := by
  rw [div_pow, ← map_pow, hπ, map_natCast, div_self l0]

lemma galois_mul_div_eq_mul_div {n : ℕ} {π : Qb} (p0 : π ≠ 0) {g h : G} (hg : ∀ z : Qb, z ^ n = 1 → g z = z) (hh : (h π / π) ^ n = 1) :
    (g * h) π / π = (g π / π) * (h π / π) := by
  have e : g (h π) = (h π / π) * g π := by
    have : h π = (h π / π) * π := by field_simp
    conv_lhs => rw [this]
    rw [map_mul, hg _ hh]
  rw [AlgEquiv.mul_apply, e]
  field_simp

lemma sq_sub {l : ℕ} : l ^ 2 - 1 = (l + 1) * (l - 1) := by simpa using Nat.sq_sub_sq l 1

lemma levelTwoCharacter_pow_succ_congr_modCyclotomic {l : ℕ} [Fact l.Prime] (h5 : 5 ≤ l) (vl : O.valuation l < 1) {π : Qb} (hπ : π ^ (l ^ 2 - 1) = l)
    (p0 : π ≠ 0) {g : G} (hv : ∀ z, O.valuation (g z) = O.valuation z)
    (hf : ∀ z : Qb, z ^ (l ^ 2 - 1) = 1 → g z = z) :
    O.valuation ((g π / π) ^ (l + 1) - ((eb l g).val : Qb)) < 1 := by
  have hl : l.Prime := Fact.out
  have l0 : (l : Qb) ≠ 0 := by exact_mod_cast hl.ne_zero
  have := NeZero.of_pos hl.pos
  have hn : 0 < l ^ 2 - 1 := by
    have : l * 2 ≤ l ^ 2 := by nlinarith
    omega
  obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  obtain ⟨c1, c2⟩ := N.cyc (v := O.valuation) hl (by omega) hz vl l0
  have z0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hz.ne_one hl.one_lt)
  have d0 : (ζ - 1) ^ (l - 1) ≠ 0 := pow_ne_zero _ z0
  obtain ⟨t, ht⟩ : ∃ t, t = π ^ (l + 1) / (ζ - 1) := ⟨_, rfl⟩
  have et : t ^ (l - 1) = l / (ζ - 1) ^ (l - 1) := by
    rw [ht, div_pow, ← pow_mul, ← sq_sub, hπ]
  have hU : N.U O.valuation (-t ^ (l - 1)) := by
    have := c2.inv
    rwa [show ((ζ - 1) ^ (l - 1) / -(l : Qb))⁻¹ = -t ^ (l - 1) by rw [et]; field_simp] at this
  have vt : O.valuation t = 1 := by
    have := hU.val
    rw [Valuation.map_neg, map_pow] at this
    exact (pow_eq_one_iff_left (by omega)).1 this
  have hU2 : N.U O.valuation (t ^ (l ^ 2 - 1)) := by
    have := hU.pow (l + 1)
    rwa [Even.neg_pow (by have := hl.eq_two_or_odd'.resolve_left (by omega); exact this.add_one), ← pow_mul,
      mul_comm, ← sq_sub] at this
  obtain ⟨w, hw, hwt⟩ := lift_t hn vt.le hU2
  have hgt : O.valuation (g t - t) < 1 := by
    have e : g t - t = g (t - w) - (t - w) := by rw [map_sub, hf w hw]; ring
    rw [e]
    exact Valuation.map_sub_lt _ (by rw [hv]; exact hwt) hwt
  have hU3 : N.U O.valuation (g t / t) := N.U.of (by rw [vt]; exact hgt)
  have t0 : t ≠ 0 := fun e => by simp [e] at vt
  set e := (eb l g).val with he
  have hS := gsum (O := O) (u := ζ) c1 e
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ i ∈ Finset.range e, ζ ^ i := ⟨_, rfl⟩
  rw [← hs] at hS
  have gz : g ζ - 1 = s * (ζ - 1) := by
    rw [E.cyc_pow g hz.pow_eq_one, hs, geom_sum_mul]
  have vs : O.valuation s ≤ 1 := S.le_of O (N.valuation_natCast_le_one₆ _ e) hS
  have em : (g π / π) ^ (l + 1) = s * (g t / t) := by
    have e1 : π ^ (l + 1) = t * (ζ - 1) := by rw [ht]; field_simp
    rw [div_pow, ← map_pow, e1, map_mul, map_sub, map_one, gz]
    field_simp
  rw [em, show s * (g t / t) - e = s * (g t / t - 1) + (s - e) by ring]
  exact Valuation.map_add_lt _ (N.valuation_mul_lt_one₂ vs hU3) hS

lemma ex_g0 {l : ℕ} (hl : l.Prime) {P : Ideal Zb} (hP : P.IsMaximal) (hO : IsValuationRingOf O P) (hlP : (l : Zb) ∈ P) {π : Qb}
    (p0 : π ≠ 0) (hπ : π ^ (l ^ 2 - 1) = l) (vl : O.valuation l < 1) :
    ∃ g₀ ∈ Ine P, (g₀ π / π) ^ l ≠ g₀ π / π := by
  by_contra hc
  push Not at hc
  have hfix : ∀ g ∈ Ine P, g (π ^ (l - 1)) = π ^ (l - 1) := fun g hg => by
    have x0 : g π / π ≠ 0 := div_ne_zero ((map_ne_zero g).2 p0) p0
    have e1 : (g π / π) ^ (l - 1) = 1 := by
      refine mul_right_cancel₀ x0 ?_
      rw [← pow_succ, Nat.sub_add_cancel hl.one_le, hc g hg, one_mul]
    rw [map_pow]
    rw [div_pow] at e1
    exact (div_eq_one_iff_eq (pow_ne_zero _ p0)).1 e1
  have h2 : l * 2 ≤ l ^ 2 := by nlinarith [hl.two_le]
  have h3 := hl.two_le
  have vp : O.valuation π < 1 := by
    by_contra h
    have : 1 ≤ O.valuation π ^ (l ^ 2 - 1) := one_le_pow₀ (not_lt.1 h)
    rw [← map_pow, hπ] at this
    exact absurd vl (not_lt.2 this)
  have := (unr.2.1 P O hP hO).2.2 l hl hlP _ hfix (by
    rw [map_pow]; exact pow_lt_one₀ (by simp) vp (by omega))
  rw [← hπ, map_pow, map_pow] at this
  exact absurd this (not_le.2 (pow_lt_pow_right_of_lt_one₀ ((O.valuation.pos_iff).2 p0) vp (by omega)))
end val

section lin
variable {l : ℕ} [Fact l.Prime]

lemma fin1 {κ : Type} [Field κ] [CharP κ l] (h2 : l ≠ 2) (c : ZMod l →+* κ) {x : κ} (hx : x ^ (l ^ 2) = x)
    (hne : x ^ l ≠ x) {D : ZMod l} (hD : c D = (x - x ^ l) ^ 2) : ¬ IsSquare D := by
  rintro ⟨s, rfl⟩
  have hl : l.Prime := Fact.out
  have t0 : (2 : κ) ≠ 0 := fun e => h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1
    ((CharP.cast_eq_zero_iff κ l 2).1 (by exact_mod_cast e)))
  have hy : (x - x ^ l) ^ l = -(x - x ^ l) := by
    rw [sub_pow_char, ← pow_mul, ← sq, hx]; ring
  have hs : c s ^ l = c s := by rw [← map_pow, ZMod.pow_card]
  have fin : ∀ y : κ, y ^ l = y → y = x - x ^ l → False := fun y h e => by
    subst e
    rw [hy] at h
    have : (2 : κ) * (x - x ^ l) = 0 := by linear_combination -h
    exact hne (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left t0)).symm
  have f : (x - x ^ l - c s) * (x - x ^ l + c s) = 0 := by
    rw [map_mul] at hD
    linear_combination -hD
  rcases mul_eq_zero.1 f with e | e
  · exact fin _ hs (sub_eq_zero.1 e).symm
  · refine fin (-c s) ?_ (eq_neg_of_add_eq_zero_left e).symm
    rw [(hl.eq_two_or_odd'.resolve_left h2).neg_pow, hs]

lemma comm_of {A M : Matrix (Fin 2) (Fin 2) (ZMod l)} (hD : ¬ IsSquare (A.trace ^ 2 - 4 * A.det))
    (hv : 4 * A.det * M.det - A.trace ^ 2 * M.det - M.trace ^ 2 * A.det + A.trace * M.trace * (A * M).trace -
      (A * M).trace ^ 2 = 0) : A * M = M * A := by
  refine sub_eq_zero.1 (key hD ?_ ?_ ?_)
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  · rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, sub_self]
  · rw [← hv]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]
    ring
end lin

theorem om2 : LevelTwoFundamentalCharacter := by
  intro l _ P H r h5 hP hlP hI hH hr hd ⟨π, hπ, hL⟩
  have hl : l.Prime := Fact.out
  obtain ⟨O, hO⟩ := unr.1 P hP
  have vl : O.valuation l < 1 := by
    have := (hO (l : Zb)).2.1 hlP
    simpa using this
  have l0 : (l : Qb) ≠ 0 := by exact_mod_cast hl.ne_zero
  have h22 : l * 2 ≤ l ^ 2 := by nlinarith
  have n0 : l ^ 2 - 1 ≠ 0 := by omega
  have p0 : π ≠ 0 := by
    rintro rfl
    rw [zero_pow n0] at hπ
    exact l0 hπ.symm
  have nd : ¬ l ∣ l ^ 2 - 1 := fun h => by
    have e : l ^ 2 - 1 + 1 = l ^ 2 := by omega
    exact hl.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 (e ▸ dvd_pow_self l two_ne_zero)))
  have hR := MoretBaillyTheory.AbsoluteGaloisTransfer.rd O
  have := N.chr hR hl vl
  obtain ⟨c, hc⟩ : ∃ c : ZMod l →+* ResidueField O, ∀ a : ZMod l, EllipticTateModule.rs O (a.val : Qb) = c a :=
    ⟨ZMod.castHom (dvd_refl l) _, fun a => by rw [N.residue_natCast₃ hR, ZMod.natCast_val]; rfl⟩
  have hroot : ∀ g : G, (g π / π) ^ (l ^ 2 - 1) = 1 := galois_div_uniformizer_pow_eq_one hπ l0
  have hvw : ∀ g : G, O.valuation (g π / π) = 1 := fun g => root_val n0 (hroot g)
  have hv : ∀ g ∈ H, ∀ z, O.valuation (g z) = O.valuation z := fun g hg =>
    (unr.2.1 P O hP hO).2.1 g (hH hg).1
  have hf : ∀ g ∈ H, ∀ z : Qb, z ^ (l ^ 2 - 1) = 1 → g z = z := fun g hg => mem_Gal_cyc.1 (hH hg).2
  obtain ⟨W, hW⟩ : ∃ W : G → ResidueField O, ∀ g, W g = EllipticTateModule.rs O (g π / π) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ g ∈ H, c (r g).val.trace = W g + W g ^ l := fun g hg => by
    have v1 := (hvw g).le
    rw [← hc, hW, ← N.rpow hR v1, ← hR.add _ _ v1 (N.pow_le1 v1 _),
      N.req hR (N.valuation_natCast_le_one₆ _ _) (O.valuation.map_add_le v1 (N.pow_le1 v1 _))]
    exact hL g hg O hO
  have h2 : ∀ g ∈ H, c (r g).val.det = W g ^ (l + 1) := fun g hg => by
    have v1 := (hvw g).le
    rw [hd g hg, ← hc, hW, ← N.rpow hR v1, eq_comm, N.req hR (N.pow_le1 v1 _) (N.valuation_natCast_le_one₆ _ _)]
    exact levelTwoCharacter_pow_succ_congr_modCyclotomic h5 vl hπ p0 (hv g hg) (hf g hg)
  have h3 : ∀ g ∈ H, ∀ g', W (g * g') = W g * W g' := fun g hg g' => by
    rw [hW, hW, hW, galois_mul_div_eq_mul_div p0 (hf g hg) (hroot g'), hR.mul _ _ (hvw g).le (hvw g').le]
  have h4 : ∀ g, W g ^ (l ^ 2) = W g := fun g => by
    have v1 := (hvw g).le
    rw [hW, ← N.rpow hR v1, show l ^ 2 = l ^ 2 - 1 + 1 by omega, pow_succ, hroot g, one_mul]
  obtain ⟨g₀, hg₀, hne⟩ := ex_g0 hl hP hO hlP p0 hπ vl
  have hgH := hI hg₀
  have hW0 : W g₀ ^ l ≠ W g₀ := fun e => by
    have v1 := (hvw g₀).le
    rw [hW, ← N.rpow hR v1, N.req hR (N.pow_le1 v1 _) v1] at e
    refine hne (root_inj hl vl n0 nd ?_ (hroot g₀) e)
    rw [← pow_mul, mul_comm, pow_mul, hroot g₀, one_pow]
  have hD : ¬ IsSquare ((r g₀).val.trace ^ 2 - 4 * (r g₀).val.det) := by
    refine fin1 (by omega) c (h4 g₀) hW0 ?_
    rw [map_sub, map_pow, map_mul, h1 g₀ hgH, h2 g₀ hgH, map_ofNat]
    ring
  refine ⟨g₀, hg₀, hD, fun g hg => Units.ext ?_⟩
  refine (comm_of hD (c.injective ?_)).symm
  have hT := h1 (g₀ * g) (H.mul_mem hgH hg)
  rw [hr g₀ hgH g hg, Units.val_mul, h3 g₀ hgH g] at hT
  simp only [map_sub, map_add, map_mul, map_pow, map_zero, map_ofNat, hT, h1 g₀ hgH, h1 g hg, h2 g₀ hgH, h2 g hg]
  ring
end TotallyRealModularity.P.X
end
end
section
namespace TotallyRealModularity.P

theorem alg : Alg := X.alg

theorem om2 : LevelTwoFundamentalCharacter := X.om2

end TotallyRealModularity.P
end
