import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.CharacterRootsTransfer

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField Multiplicative
open ProPGrothendieck.CurveTowers.F (IsSmoothWithCoordinate g2c g2_c1 g2_as g2_op)
open ProPGrothendieck.CurveTowers.T.L (section12_lemma19 LocalGaloisTower)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition f1_n1)
open AbsoluteGrothendieck.L0 (Qb)

variable {p : ℕ} [hp : Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q}
  {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p}

theorem sz_one (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (nv : NormalizedValueCondition p v)
    (hi : ∀ d a, v (T.af d a) = v a) {U V : Subgroup Y.Q} (oU : IsOpen (U : Set Y.Q))
    {e : Y.Q →* Multiplicative ℤ_[p]} (ce : Continuous e) {j : ℕ}
    (hU : ∀ d ∈ U, (p : ℤ_[p]) ^ j ∣ (e d).toAdd) {y : T.KK} (y0 : y ≠ 0)
    (hy : ∀ d, T.af d y = ζ (j + 1) ^ (e d).toAdd.appr (j + 1) • y) {B : ℝ}
    (hB : v (p * D y / y) ≤ B) (hV : ∀ d, d ∈ V ↔ d ∈ U ∧ (p : ℤ_[p]) ^ (j + 1) ∣ (e d).toAdd)
    {s s' : T.KK} (sU : IsSmoothWithCoordinate v D (fx (Qb p) T.af U) s) (sV : IsSmoothWithCoordinate v D (fx (Qb p) T.af V) s') :
    (v (p : T.KK) * v (D s')) ^ p ≤ v (D s) * max B (v (p : T.KK) * v (D s)) ^ (p - 1) := by
  have p1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.1.one_le
  by_cases hUV : ∀ d ∈ U, (p : ℤ_[p]) ^ (j + 1) ∣ (e d).toAdd
  · have : V = U := by
      ext d; rw [hV]; exact ⟨fun h => h.1, fun h => ⟨h, hUV d h⟩⟩
    subst this
    obtain ⟨q0, q1⟩ := H.val_prime_pos_and_lt_one nv
    rw [valuation_derivation_eq_of_smooth_parameters nv sU sV]
    have := f1_n1 (p - 1) (v.nonneg (D s)) q0.le q1.le (le_max_right B (v (p : T.KK) * v (D s)))
    rwa [p1] at this
  push Not at hUV
  obtain ⟨d, dU, hd⟩ := hUV
  have ta : ∀ (x : Y.Q) (n : ℕ), (e (x ^ n)).toAdd = n * (e x).toAdd := fun x n => by
    rw [map_pow, toAdd_pow, nsmul_eq_mul]
  have hpw : ∀ x ∈ U, (ζ (j + 1) ^ (e x).toAdd.appr (j + 1)) ^ p = 1 := fun x hx => by
    have h1 := ((g2c (z (j + 1)).1.1).map_pow (e x) p).symm
    have h2 : (g2c (z (j + 1)).1.1) (e x ^ p) = 1 :=
      (g2_c1 (z (j + 1)).1 _).2 (by
        rw [toAdd_pow, nsmul_eq_mul, pow_succ, mul_comm]
        exact mul_dvd_mul (dvd_refl _) (hU x hx))
    exact h1.trans h2
  have hζ : IsPrimitiveRoot (ζ (j + 1) ^ (e d).toAdd.appr (j + 1)) p := by
    refine ⟨hpw d dU, fun l hl => ?_⟩
    by_contra hc
    have h1 : Nat.gcd p l = 1 := (Nat.Prime.coprime_iff_not_dvd hp.1).2 hc
    have h2 := pow_gcd_eq_one.2 ⟨hpw d dU, hl⟩
    rw [h1, pow_one] at h2
    exact hd ((g2_c1 (z (j + 1)).1 _).1 h2)
  obtain ⟨W, oW, hW⟩ := g2_op ce (j + 1)
  have oV : IsOpen (V : Set Y.Q) := by
    have : (V : Set Y.Q) = (U : Set Y.Q) ∩ W := by
      ext x; simp only [SetLike.mem_coe, Set.mem_inter_iff, hV, hW]
    rw [this]; exact oU.inter oW
  have hn : d ∈ Subgroup.normalizer (V : Set Y.Q) := Subgroup.mem_normalizer_iff''.2 fun x => by
    have e1 : e (d⁻¹ * x * d) = e x := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
    rw [hV, hV, e1, U.mul_mem_cancel_right dU,
      U.mul_mem_cancel_left (U.inv_mem dU)]
  have hdp : d ^ p ∈ V := (hV _).2 ⟨U.pow_mem dU p, by
    rw [ta, pow_succ, mul_comm]; exact mul_dvd_mul (dvd_refl _) (hU d dU)⟩
  have hsup : Subgroup.zpowers d ⊔ V = U := by
    refine le_antisymm (sup_le (Subgroup.zpowers_le.2 dU) fun x hx => ((hV x).1 hx).1) fun x hx => ?_
    obtain ⟨u, hu⟩ := hU d dU
    obtain ⟨a, ha⟩ := hU x hx
    have hu1 : IsUnit u := by
      rw [PadicInt.isUnit_iff]
      by_contra h
      have h2 : ‖u‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one u) h
      obtain ⟨u', rfl⟩ := PadicInt.norm_lt_one_iff_dvd u |>.1 h2
      exact hd ⟨u', by rw [hu, pow_succ]; ring⟩
    obtain ⟨b, hb⟩ := hu1.exists_left_inv
    obtain ⟨t, ht⟩ := g2_as (a * b) 1
    have hx' : (d ^ (a * b).appr 1)⁻¹ * x ∈ V := (hV _).2
      ⟨U.mul_mem (U.inv_mem (U.pow_mem dU _)) hx, ⟨t * u, by
        rw [map_mul, map_inv, toAdd_mul, toAdd_inv, ta, hu, ha, pow_succ]
        linear_combination (p : ℤ_[p]) ^ j * u * ht - (p : ℤ_[p]) ^ j * a * hb⟩⟩
    have := Subgroup.mul_mem_sup (Subgroup.pow_mem _ (Subgroup.mem_zpowers d) ((a * b).appr 1)) hx'
    rwa [mul_inv_cancel_left] at this
  have yV : y ∈ fx (Qb p) T.af V := (section12_lemma19 T _ _).2 fun x hx => by
    rw [hy x, (g2_c1 (z (j + 1)).1 _).2 ((hV x).1 hx).2, one_smul]
  have yU : y ^ p ∈ fx (Qb p) T.af (Subgroup.zpowers d ⊔ V) := (section12_lemma19 T _ _).2 fun x hx => by
    rw [hsup] at hx
    rw [map_pow, hy x, smul_pow, hpw x hx, one_smul]
  rw [← hsup] at sU
  exact sz_step nv hi oV hn hdp hζ yV y0 (hy d) yU sU sV hB
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
