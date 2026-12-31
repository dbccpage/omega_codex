import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.RadicialLayerNorms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Finset
open ProPGrothendieck.CurveTowers.A.P (DistinguishedElements)
open ProPGrothendieck.CurveTowers.W (Lw IsTransversal₂ nT NormCongruentModulo HasSameResidue)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : A.P.Su p}
def additiveFunctionToMonoidHom {H : Subgroup Y.Q} {E : Y.Q → ℤ_[p]} (h : A.P.OrdinarySubgroupMapCondition H E) : H →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun d => ofAdd (E d)) fun a b => congrArg ofAdd (h.2 a a.2 b b.2)
theorem continuous_additiveFunctionToMonoidHom {H : Subgroup Y.Q} {E : Y.Q → ℤ_[p]} (h : A.P.OrdinarySubgroupMapCondition H E) : Continuous (additiveFunctionToMonoidHom h) := continuous_ofAdd.comp h.1.domRestrict
theorem e2_d {U : OpenSubgroup Y.Q} {τ : U.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous τ) {I : Subgroup Y.Q} (cl : IsClosed (I : Set Y.Q)) {g : U.toSubgroup} (gI : g.1 ∈ I) (h : (p : ℤ_[p]) ∣ (τ g).toAdd - 1) :
    ∃ d : U.toSubgroup, d.1 ∈ I ∧ τ d = ofAdd 1 := by
  have u : IsUnit (τ g).toAdd := by_contra fun o => (PadicInt.prime_p (p := p)).not_dvd_one (sub_sub_cancel (τ g).toAdd 1 ▸ ((PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 o)).sub h)
  obtain ⟨w, e⟩ := u.exists_left_inv
  exact W.exists_mem_padicHom_eq_of_isClosed c cl 1 fun b => ⟨g ^ w.appr b, pow_mem gI _, by rw [map_pow, toAdd_pow, nsmul_eq_mul]; convert (g2_as w b).mul_right (τ g).toAdd using 1; rw [sub_mul, e]⟩
variable {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
include na in
theorem e2_no {U : Subgroup Y.Q} {χ : U →* Multiplicative ℤ_[p]} {d : U} (h : χ d = ofAdd 1) (k : ℕ) (dI : ∀ i : ℕ, d.1 ^ i ∈ DistinguishedElements T v) (fi : ((B.CharacterLevelSubgroup₂ χ k).subgroupOf U).FiniteIndex) {b : T.KK} (hb : b ∈ fx (Qb p) T.af (B.CharacterLevelSubgroup₂ χ k)) (b1 : v b ≤ 1) :
    ∃ c ∈ fx (Qb p) T.af U, HasSameResidue v c (b ^ p ^ k) := by
  have tv := powers_transversal_layer h k
  obtain ⟨m, q⟩ := W.norm_mem_fixedField_and_congr_pow na (f := fun i : Fin (p ^ k) => d ^ i.1) (fun i => dI i.1) ⟨fun i j o => (tv.2 _ (tv.1 j)).unique ((QuotientGroup.eq (s := (B.CharacterLevelSubgroup₂ χ k).subgroupOf U)).1 o) (by simp),
    QuotientGroup.mk_surjective.forall.2 fun b => (tv.2 b b.2).exists.imp fun i o => QuotientGroup.eq.2 o⟩ hb b1
  exact ⟨_, m, q.2.1, q.2.2⟩
include na cv z
theorem norm_rootOfUnity_sub_one_lt_succ (j : ℕ) : ‖ζ j - 1‖ < ‖ζ (j + 1) - 1‖ := by
  have w1 : ‖ζ (j + 1) - 1‖ < 1 := (show ∀ (k : ℕ) (w : Qb p), ‖w ^ p ^ k - 1‖ < 1 → ‖w - 1‖ < 1 from fun k => k.rec (by simp) fun k q w h => q w (AbsoluteGenusZero.norm_sub_one_lt_one_of_pow_prime₂ (by rwa [← pow_mul, ← pow_succ]))) (j + 1) _ (by simp [(z (j + 1)).1.pow_eq_one])
  have c : HasSameResidue v (algebraMap _ T.KK (ζ (j + 1))) 1 := ⟨v.map_one.le, by rwa [← map_one (algebraMap (Qb p) T.KK), ← map_sub, cv]⟩
  have s := abv_sum_sub_sum_lt_one na (range p) (algebraMap _ T.KK (ζ (j + 1)) ^ ·) (1 ^ ·) fun i _ => (c.pow na i).2
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at s
  have s' : ‖∑ i ∈ range p, ζ (j + 1) ^ i‖ < 1 := by
    rw [← cv, map_sum]; simp only [map_pow]
    simpa using et_alt na s (W.abv_prime_eq_inv_pos_lt_one cv).2.2
  have w0 : 0 < ‖ζ (j + 1) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 ((z (j + 1)).1.ne_one (one_lt_pow₀ hp.1.one_lt j.succ_ne_zero)))
  rw [← (z j).2, ← mul_geom_sum, norm_mul]
  exact mul_lt_of_lt_one_right w0 s'
theorem abs_prime_lt_norm_rootOfUnity_sub_one {k : ℕ} (k2 : 2 ≤ k) : v p < ‖ζ k - 1‖ := by
  have x1 := norm_sub_one_pos_and_lt_one (pow_one p ▸ (z 1).1)
  refine lt_of_le_of_lt ?_ ((strictMono_nat_of_lt_succ (norm_rootOfUnity_sub_one_lt_succ na cv z)) (show 1 < k from k2))
  rw [← map_natCast (algebraMap (Qb p) T.KK), cv, C.norm_prime_eq_norm_primitiveRoot_sub_one_pow (pow_one p ▸ (z 1).1)]
  exact pow_le_of_le_one x1.1.le x1.2.le (Nat.sub_ne_zero_of_lt hp.1.one_lt)
theorem e2_sl {O : OpenSubgroup Y.Q} {s : T.KK} (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af O) s) {F : O.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous F) (j : ℕ) (h : ∀ d, (p : ℤ_[p]) ^ j ∣ (F d).toAdd) {ρ : ℝ} (r : v (p ^ j * D s) < ρ) :
    IsLeadApproximation T v D ζ F 0 ρ := by
  obtain ⟨R, cR, rfl⟩ := g2_div c j h
  have p0 := pow_pos (W.abv_prime_eq_inv_pos_lt_one cv).2.1 j
  have := (W.lead_pow_prime_pow_iff (ξ := 0) (ρ := ρ / v p ^ j) cv z j).2 (W.w_ex na cv z sm cR (.of_forall fun n => (U.exists_km_of_continuous_openSubgroup (T := T) z O R cR n).imp fun y k => ⟨k, by
    rw [sub_zero, lt_div_iff₀' p0, ← v.map_pow]; exact (mul_le_mul_of_nonneg_left (W.logDeriv_kummerRoot_mem_and_abv_le z sm k).2 (v.nonneg _)).trans_lt (by rwa [← v.map_mul])⟩))
  rwa [mul_zero, mul_div_cancel₀ _ p0.ne'] at this
end ProPGrothendieck.CurveTowers.V
