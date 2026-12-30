import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_eq_mul_pow_coprime {p : ℕ} (hp : p.Prime) {a e N r : ℕ} {z : ℤ} (e0 : e ≠ 0) (h : p ^ a ≡ 1 [MOD ordCompl[p] e]) (c : IsCoprime z (ordCompl[p] e : ℕ)) (hN : N = p ^ a * z + r * (p ^ a - 1)) (N0 : N ≠ 0) : ∃ n u, N = n * p ^ u ∧ n.Coprime (p * e) := by
  refine ⟨ordCompl[p] N, N.factorization p, by rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self], ?_⟩
  have q := (Nat.coprime_ordCompl hp N0).symm
  rw [← Nat.ordProj_mul_ordCompl_eq_self e p]
  refine q.mul_right ((q.pow_right _).mul_right (Nat.Coprime.coprime_dvd_left (Nat.ordCompl_dvd N p) (Nat.isCoprime_iff_coprime.1 ?_)))
  obtain ⟨k, hk⟩ := h.symm.dvd
  push_cast at hk
  rw [hN, show (p : ℤ) ^ a * z + r * (p ^ a - 1) = z + (ordCompl[p] e : ℕ) * (k * (z + r)) by push_cast; linear_combination (z + r) * hk]
  exact c.add_mul_left_left _
theorem val_mul_pow_mul_pow_sub_lt_one {F : Type} [Field F] {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) {μ ξ X Y : F} {Q f a b j M : ℕ} (y : w Y = 1) (r : HasSameLeadingTerm₂ w (X ^ Q) Y) (h : HasSameLeadingTerm₂ w (ξ ^ Q) (Y ^ f)) (k : w (μ ^ (Q * a * b) * Y ^ (a * (f + j) * b) - (Y ^ M - 1)) < 1) :
    w ((μ * ξ) ^ (Q * a * b) * X ^ (Q * (j * a * b)) - (X ^ (Q * M) - 1)) < 1 := by
  have u : w (μ ^ (Q * a * b)) ≤ 1 := by simpa [y] using absoluteValue_le_of_sub_le na k.le (absoluteValue_le_of_sub_le na (b := -1) (by simp [y]) (by simp))
  have i : w _ < 1 := ((h.pow na (a * b)).mul na (r.pow na (j * a * b))).trans_eq (by simp [y])
  have l : w _ < 1 := (r.pow na M).trans_eq (by simp [y])
  convert absoluteValue_sub_lt_of_lt₂ na (et_alt na ((map_mul w _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right u (w.nonneg _) i)) k) l using 2
  ring
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p}
theorem exists_mem_padicHom_eq_of_isClosed {U : OpenSubgroup Y.Q} {τ : U.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous τ) {I : Set Y.Q} (cl : IsClosed I) (x) (h : ∀ b, ∃ d : U.toSubgroup, d.1 ∈ I ∧ (p : ℤ_[p]) ^ b ∣ x - (τ d).toAdd) : ∃ d : U.toSubgroup, d.1 ∈ I ∧ τ d = ofAdd x := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  refine ((cl.preimage continuous_subtype_val).isCompact.image (continuous_toAdd.comp c)).isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε o => ?_)
  obtain ⟨b, k⟩ := PadicInt.exists_pow_neg_lt p o
  obtain ⟨d, a, e⟩ := h b
  exact ⟨_, ⟨d, a, rfl⟩, (dist_eq_norm _ _).trans_lt (((PadicInt.norm_le_pow_iff_mem_span_pow _ b).2 (Ideal.mem_span_singleton.2 e)).trans_lt k)⟩
theorem padicHom_surjective_of_not_dvd {U : OpenSubgroup Y.Q} {τ : U.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous τ) {d} (h : ¬ (p : ℤ_[p]) ∣ (τ d).toAdd) : Function.Surjective τ := fun x => by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.notMem_maximalIdeal] at h
  obtain ⟨w, e⟩ := h.exists_left_inv
  exact (exists_mem_padicHom_eq_of_isClosed c isClosed_univ x.toAdd fun b => ⟨d ^ (x.toAdd * w).appr b, trivial, by
    rw [map_pow, toAdd_pow, nsmul_eq_mul]; convert (g2_as (x.toAdd * w) b).mul_right (τ d).toAdd using 1; rw [sub_mul, mul_assoc, e, mul_one]⟩).imp fun _ => And.right
variable {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {L : IntermediateField (Qb p) T.KK} {W : ResidueDisc₂ T.KK} {s ξ ξ' : T.KK} {C : ℕ} {n : ℤ}
  (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (pt : G.IsSpecialFibrePoint₂ p v W.W) (vs : v s = 1) (ds : v (D s) = 1)
include cv pt vs ds
theorem abv_smul_mul_pow_eq_norm {h} (h1 : W.valuation (h - 1) < 1) (κ : Qb p) : v (κ • (h * s ^ n * D s ^ p ^ C)) = ‖κ‖ := by
  have a : W.valuation h = 1 := by simpa using W.valuation.map_one_add_of_lt h1
  have b := pt.1 _ ((W.W.valuation_le_one_iff h⁻¹).1 (by rw [map_inv₀]; exact (inv_eq_one.2 a).le))
  rw [map_inv₀, inv_le_one₀ (v.pos fun o => by simp [o] at a)] at b
  simp [Algebra.smul_def, cv, vs, ds, le_antisymm (pt.1 _ ((W.W.valuation_le_one_iff _).1 a.le)) b]
include na
theorem hasPowerOrderAt_add_of_hasSameLeadingTerm (h : HasPowerOrderAt T v D L W s ξ C n) {c : Qb p} (r : HasSameLeadingTerm₂ v ξ' (c • ξ)) (d : ℕ) : HasPowerOrderAt T v D L W s ξ' (C + d) (n * p ^ d) := by
  obtain ⟨κ, h, m, a, b⟩ := h
  have s0 : s ≠ 0 := v.pos_iff.1 (vs ▸ one_pos)
  have a' : W.valuation (h ^ p ^ d - 1) < 1 := by
    have : W.valuation h ≤ 1 := by simpa using (W.valuation.map_one_add_of_lt a).le
    rw [← mul_geom_sum, map_mul]
    exact mul_lt_one_of_lt_of_le a (W.valuation.map_sum_le fun i _ => by rw [map_pow]; exact pow_le_one' this _)
  refine ⟨(c ^ p ^ C * κ) ^ p ^ d, _, pow_mem m _, a', ?_⟩
  rw [← abv_smul_mul_pow_eq_norm cv pt vs ds (n := n) (C := C) a κ] at b
  rw [← abv_smul_mul_pow_eq_norm cv pt vs ds (n := n * p ^ d) (C := C + d) a']
  have := (((r.pow na _).tr na (b := _) (by rw [Algebra.smul_def, mul_pow]; exact (HasSameLeadingTerm₂.rf (pow_ne_zero _ (left_ne_zero_of_mul (Algebra.smul_def c ξ ▸ r.ne)))).mul na b)).pow na (p ^ d))
  convert (this : HasSameLeadingTerm₂ v _ _) using 1
  rw [HasSameLeadingTerm₂, pow_add, pow_mul, pow_mul, zpow_mul, ← Nat.cast_pow, zpow_natCast, ← mul_pow, ← mul_pow, ← smul_pow, mul_smul, Algebra.smul_def (c ^ _), map_pow]
theorem exists_Ri_Rl_of_Mo (r : ∀ a, (∀ ρ > v a, HoldsNearBoundary T W s (· a < ρ)) ∧ (a ∈ L → W.valuation a < 1 → HoldsNearBoundary T W s (· a < 1))) (h : HasPowerOrderAt T v D L W s ξ C n) :
    ∃ κ : Qb p, ‖κ‖ = v ξ ^ p ^ C ∧ HoldsNearBoundary T W s fun w => HasSameLeadingTerm₂ w (ξ ^ p ^ C) (algebraMap _ _ κ * (s ^ n * D s ^ p ^ C)) := by
  obtain ⟨κ, h, m, a, b⟩ := h
  have e := abv_smul_mul_pow_eq_norm cv pt vs ds (n := n) (C := C) a κ
  have t : v (algebraMap _ _ κ * (s ^ n * D s ^ p ^ C)) = ‖κ‖ := by simp [cv, vs, ds]
  have t0 := v.pos_iff.1 (t ▸ (v.nonneg _).trans_lt b)
  refine ⟨κ, by rw [← map_pow, HasSameLeadingTerm₂.eq na (b.trans_eq e.symm), e], (((r _).2 (sub_mem m (one_mem L)) a).and ((r _).1 1 ((map_div₀ v _ _).trans_lt ((div_lt_one (v.pos t0)).2 (b.trans_eq t.symm))))).mono fun ρ k ϖ w x y => ?_⟩
  have := et_alt y.1 (k.1 ϖ w x y) (k.2 ϖ w x y)
  rw [Algebra.smul_def, mul_assoc h, mul_left_comm _ h, sub_div, mul_div_cancel_right₀ _ t0, sub_add_sub_cancel', div_sub_one t0, map_div₀, div_lt_one (w.pos t0)] at this
  exact this
end ProPGrothendieck.CurveTowers.W
