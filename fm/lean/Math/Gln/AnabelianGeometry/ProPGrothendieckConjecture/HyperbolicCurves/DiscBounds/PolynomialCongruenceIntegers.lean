import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.PolynomialPowerCongruence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GaloisKernel.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Polynomial ProPGrothendieck.SenTheoryCharts IsLocalRing

theorem associated_sub_one_pow_prime {R : Type} [CommRing R] [IsDomain R] {p : ℕ} (hp : p.Prime) {ζ : R} (h : IsPrimitiveRoot ζ p) : Associated ((ζ - 1) ^ (p - 1)) (p : R) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [Nat.cast_succ, ← h.prod_one_sub_pow_eq_order, Nat.add_sub_cancel, ← Finset.card_range q, ← Finset.prod_const, Finset.card_range]
  refine Associated.prod _ _ _ fun j hj => ?_
  have := Finset.mem_range.1 hj
  simpa using (h.associated_sub_one_pow_sub_one_of_coprime (j := j + 1) (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm).neg_right

variable {p : ℕ} [Fact p.Prime]
def stV (p : ℕ) [Fact p.Prime] : ValuationSubring (Qb p) := (Valued.v : Valuation (Qb p) NNReal).valuationSubring
theorem st_mem (x : Qb p) : x ∈ stV p ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem st_ker (x : stV p) : residue (stV p) x = 0 ↔ ‖x.1‖ < 1 :=
  (DiscVertices.residue_eq_zero_iff_valuation_lt_one₅ _ x).trans (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one.symm
theorem st_dvd (K : Subfield (Qb p)) {x y : (K.toSubring ⊓ (stV p).toSubring : Subring _)} (y0 : y.1 ≠ 0) : y ∣ x ↔ ‖x.1‖ ≤ ‖y.1‖ := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [Subring.coe_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) c.2.2
  · intro h
    refine ⟨⟨x.1 / y.1, K.div_mem x.2.1 y.2.1, (st_mem _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    · simp [mul_div_cancel₀ _ y0]
theorem st_p : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]; simp
theorem st_e {K : Subfield (Qb p)} {ϖ} (D : IsDiscretelyValuedFullResidue K ϖ) : ∃ e, ‖ϖ‖ ^ ((p - 1) * e) = (p : ℝ)⁻¹ := by
  obtain ⟨wK, w1, w2, w3, -, w5⟩ := D
  have hp : p.Prime := Fact.out
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have w0 : 0 < ‖ϖ‖ := (inv_pos.2 (by linarith)).trans w1
  have : NeZero (p : Qb p) := ⟨by exact_mod_cast hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have n1 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 (by rw [← norm_pow, hζ.pow_eq_one, norm_one])
  let z : (K.toSubring ⊓ (stV p).toSubring : Subring _) := ⟨ζ, w5 _ hζ.pow_eq_one, n1.le⟩
  have hz : IsPrimitiveRoot z p := IsPrimitiveRoot.of_map_of_injective (f := Subring.subtype _) hζ Subtype.val_injective
  have z1 : ζ - 1 ≠ 0 := hζ.sub_one_ne_zero hp.one_lt
  have a := associated_sub_one_pow_prime hp hz
  have e : ‖ζ - 1‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
    rw [← st_p, ← norm_pow]
    have c1 : ((z - 1) ^ (p - 1)).1 = (ζ - 1) ^ (p - 1) := Subring.coe_pow _ _ _
    have c2 := Subring.coe_natCast (K.toSubring ⊓ (stV p).toSubring) p
    have i1 := (st_dvd K (by rw [c2]; exact NeZero.ne _)).1 a.symm.dvd
    have i2 := (st_dvd K (by rw [c1]; exact pow_ne_zero _ z1)).1 a.dvd
    rw [c1, c2] at i1 i2
    exact le_antisymm i1 i2
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.2 z1) (z - 1).2.2 w0 w2
  refine ⟨n, ?_⟩
  rw [mul_comm, pow_mul, ← e]
  congr 1
  refine (h2.eq_or_lt.resolve_right fun l => ?_).symm
  have := w3 ((ζ - 1) / ϖ ^ n) (K.div_mem (z - 1).2.1 (K.pow_mem wK n)) (by rwa [norm_div, norm_pow, div_lt_one (pow_pos w0 n)])
  rw [norm_div, norm_pow, div_le_iff₀ (pow_pos w0 n), ← pow_succ'] at this
  exact h1.not_ge this

theorem st_holds : ST := by
  intro p _ K ϖ g T p2 D hg g0 hT
  obtain ⟨e, he⟩ := st_e D
  obtain ⟨wK, w1, w2, w3, w4, -⟩ := D
  have hp : p.Prime := Fact.out
  have p3 := hp.two_le
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have w0 : 0 < ‖ϖ‖ := (inv_pos.2 (by linarith)).trans w1
  have e0 : e ≠ 0 := by
    rintro rfl
    exact (inv_lt_one_of_one_lt₀ p1).ne (by simpa using he.symm)
  let O : Subring (Qb p) := K.toSubring ⊓ (stV p).toSubring
  let w : O := ⟨ϖ, wK, w2.le⟩
  have wn : w.1 ≠ 0 := norm_pos_iff.1 w0
  let r : O →+* ResidueField (stV p) := (residue (stV p)).comp (Subring.inclusion inf_le_right)
  have rk : ∀ x, r x = 0 ↔ ‖x.1‖ < 1 := fun x => st_ker _
  have hr : ∀ x, r x = 0 ↔ w ∣ x := fun x => by
    rw [rk, st_dvd K wn]; exact ⟨w3 _ x.2.1, fun h => h.trans_lt w2⟩
  have r1 : ∀ x, r x ≠ 0 → ‖x.1‖ = 1 := fun x h => le_antisymm x.2.2 (not_lt.1 (mt (rk x).2 h))
  have := DiscVertices.isAlgClosed_residueField_valuationSubring₂ (stV p)
  obtain ⟨f, hf⟩ : g - 1 ∈ lifts O.subtype := (lifts_iff_coeff_lifts _).2 fun n =>
    ⟨⟨_, by rw [coeff_sub]; exact K.sub_mem (hg n).1 (by rw [coeff_one]; split_ifs; exacts [K.one_mem, K.zero_mem]), (hg n).2.le⟩, rfl⟩
  rw [coe_mapRingHom] at hf
  have gf : g = (1 + f).map O.subtype := by rw [Polynomial.map_add, hf]; simp
  have fd : C w ∣ f := (C_dvd_iff_dvd_coeff _ _).2 fun n => (hr _).1 ((rk _).2 (by have := (hg n).2; rwa [← hf, coeff_map] at this))
  have ev : ∀ z : O, g.eval z.1 = ((1 + f).eval z).1 := fun z => by rw [gf, eval_map]; exact eval₂_hom O.subtype z
  have n1 : ∀ z : O, ‖g.eval z.1‖ = 1 := fun z => by
    rw [ev]; obtain ⟨a, rfl⟩ := fd
    exact r1 _ (by simp [(hr w).2 dvd_rfl])
  choose c cT a aK ha using fun z : O => hT z z.2.1 z.2.2
  have h2 : ∀ z : O, ‖g.eval z.1 - c z * a z ^ p‖ ≤ ‖ϖ‖ ^ (p * e) := fun z => by
    have := ha z
    rw [← le_div_iff₀ (by positivity), one_div, ← inv_pow, ← he, ← pow_mul] at this
    refine this.trans (pow_le_pow_of_le_one w0.le w2.le ?_)
    rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have h3 : ∀ z : O, ‖c z‖ * ‖a z‖ ^ p = 1 := fun z => by
    have l := (h2 z).trans_lt (pow_lt_one₀ w0.le w2 (mul_ne_zero hp.ne_zero e0))
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := g.eval z.1) (y := -(g.eval z.1 - c z * a z ^ p)) (by rw [norm_neg, n1]; exact l.ne')
    rwa [norm_neg, n1, max_eq_left l.le, neg_sub, add_sub_cancel, norm_mul, norm_pow] at this
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = p * e := ⟨p * e - 1, by have := Nat.pos_of_ne_zero (mul_ne_zero hp.ne_zero e0); omega⟩
  obtain ⟨b, q, hq⟩ := auxiliary_conclusion (e := e) (cl := fun z => (⟨c z, cT z⟩ : T)) (g := 1 + f) hp p2 (fun h => wn (congrArg _ h)) hr
    (fun y => by
      obtain ⟨y, rfl⟩ := residue_surjective y
      obtain ⟨b, bK, hb⟩ := w4 y y.2
      have bV : b ∈ stV p := by simpa using (stV p).toSubring.sub_mem y.2 ((st_mem _).2 hb.le)
      refine ⟨⟨b, bK, bV⟩, (sub_eq_zero.1 ?_).symm⟩
      exact (map_sub _ y ⟨b, bV⟩).symm.trans ((st_ker _).2 hb))
    (fun x h => isUnit_of_dvd_one ((st_dvd K (norm_pos_iff.1 (by rw [r1 x h]; exact one_pos))).2 (by rw [r1 x h]; exact norm_one.le)))
    ((st_dvd K (pow_ne_zero _ wn)).2 (st_p.trans (he.symm.trans (norm_pow _ _).symm)).le)
    (fun z z' h => by
      have h : c z = c z' := congrArg Subtype.val h
      have a0 : a z' ≠ 0 := fun o => by simpa [o, hp.ne_zero] using h3 z'
      have u1 : ‖a z / a z'‖ ^ p = 1 := by
        have c0 : ‖c z'‖ ≠ 0 := fun o => by simpa [o] using h3 z'
        have k := (h3 z).trans (h3 z').symm
        rw [h] at k
        rw [norm_div, div_pow, mul_left_cancel₀ c0 k, div_self (pow_ne_zero _ (norm_ne_zero_iff.2 a0))]
      refine ⟨⟨a z / a z', K.div_mem (aK z) (aK z'), (st_mem _).2 ((pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 u1.le)⟩, (st_dvd K (pow_ne_zero _ wn)).2 ?_⟩
      change ‖((1 + f).eval z).1 - ((1 + f).eval z').1 * (a z / a z') ^ p‖ ≤ ‖ϖ ^ (p * e)‖
      rw [← ev, ← ev, norm_pow, show g.eval z.1 - g.eval z'.1 * (a z / a z') ^ p = (g.eval z.1 - c z * a z ^ p) + -(g.eval z'.1 - c z' * a z' ^ p) * (a z / a z') ^ p by
        rw [h, div_pow]; field_simp; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h2 z) (by rw [norm_mul, norm_neg, norm_pow, u1, mul_one]; exact h2 z')))
    (Subtype.ext (by rw [gf, coeff_map] at g0; exact g0)) (by simpa using fd) N hN.le
  refine ⟨(1 + C w * X * b).map O.subtype, by simp, fun z hz => ?_⟩
  have e1 := congrArg (fun s : O[X] => (s.map O.subtype).eval z) hq
  simp only [Polynomial.map_sub, Polynomial.map_mul (p := 1 + f), Polynomial.map_mul (q := q), Polynomial.map_mul (q := X), Polynomial.map_pow, ← gf, Polynomial.map_one, map_C, map_X,
    eval_sub, eval_mul, eval_pow, eval_one, eval_C, eval_X, hN] at e1
  have qV : ‖(q.map O.subtype).eval z‖ ≤ 1 := (st_mem _).1 (by
    rw [eval_eq_sum_range]
    exact (stV p).toSubring.sum_mem fun i _ => (stV p).toSubring.mul_mem (by rw [coeff_map]; exact (q.coeff i).2.2) ((stV p).toSubring.pow_mem ((st_mem _).2 (hz.trans w2.le)) i))
  have l : ‖g.eval z * ((1 + C w * X * b).map O.subtype).eval z ^ p - 1‖ ≤ ‖ϖ‖ ^ (p * e) * ‖ϖ‖ := by
    rw [e1, norm_mul, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) qV).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) l _) (by positivity)).trans_lt ?_
  rw [mul_pow, ← pow_mul, show p * e * (p - 1) = (p - 1) * e * p by ring, pow_mul, he, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
  exact pow_lt_one₀ w0.le w2 (by omega)
end ProPGrothendieck.HyperbolicCurves
