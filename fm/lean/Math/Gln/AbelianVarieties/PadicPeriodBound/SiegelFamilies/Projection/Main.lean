import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Projection.StandardFamily
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.NullValues

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.I
section
open Polynomial
variable {F : Type} [NormedField F] [IsUltrametricDist F] {q : F[X]} (h : ∀ k, ‖q.coeff k‖ ≤ 1) {t t' : F}
include h
theorem ev_int (ht : ‖t‖ ≤ 1) : ‖q.eval t‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  exact (ClosedUnitBallSubring₁₆ F).sum_mem fun i _ => mul_mem (h i) (pow_mem ht i)
theorem root_int (mo : q.Monic) (e : q.eval t = 0) : ‖t‖ ≤ 1 := by_contra fun n => by
  have n := not_le.1 n
  have p : 0 < ‖t‖ ^ q.natDegree := pow_pos (one_pos.trans n) _
  rw [mo.as_sum, eval_add, eval_finsetSum, eval_pow, eval_X] at e
  have := congrArg norm e
  rw [norm_add_lt, norm_pow, norm_zero] at this
  · exact p.ne' this
  rw [norm_pow]
  refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_).trans_lt (div_lt_self p n)
  rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, le_div_iff₀ (one_pos.trans n), mul_assoc, ← pow_succ]
  exact (mul_le_of_le_one_left (by positivity) (h i)).trans (pow_le_pow_right₀ n.le (Finset.mem_range.1 hi))
theorem root_sep (h1 : ‖t‖ ≤ 1) (h2 : ‖t'‖ ≤ 1) (e : q.eval t = 0) (e' : q.eval t' = 0) (d : 1 ≤ ‖q.derivative.eval t'‖) : t = t' ∨ ‖t - t'‖ = 1 := by
  obtain ⟨q, rfl⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := (ClosedUnitBallSubring₁₆ F).subtype) q).2 fun k => ⟨⟨_, h k⟩, rfl⟩)
  obtain ⟨k, hk⟩ := binomExpansion q ⟨t', h2⟩ (⟨t, h1⟩ - ⟨t', h2⟩)
  have := congrArg (ClosedUnitBallSubring₁₆ F).subtype hk
  rw [add_sub_cancel, map_add, map_add, map_mul, ← eval_map_apply, ← eval_map_apply, ← eval_map_apply, ← derivative_map] at this
  replace : (t - t') * ((q.map (ClosedUnitBallSubring₁₆ F).subtype).derivative.eval t' + k * (t - t')) = 0 := by
    simp only [Subring.subtype_apply, e, e', map_mul, map_pow, map_sub] at this
    linear_combination -this
  refine (mul_eq_zero.1 this).imp sub_eq_zero.1 fun z => le_antisymm ((ClosedUnitBallSubring₁₆ F).sub_mem h1 h2) ?_
  rw [eq_neg_of_add_eq_zero_left z, norm_neg, norm_mul] at d
  exact d.trans (mul_le_of_le_one_left (norm_nonneg _) k.2)
end

theorem collect {H S A : Type} [Fintype H] [Fintype S] (R : Subring (A → ℂ)) (k : H → A → ℂ) (hk : ∀ h, k h ∈ R) (μ : H → S) :
    ∃ c : S → R, ∀ y (G : S → ℂ), ∑ s, (c s).1 y * G s = ∑ h, k h y * G (μ h) := by
  classical
  refine ⟨fun s => ⟨∑ h with μ h = s, k h, sum_mem fun h _ => hk h⟩, fun y G => ?_⟩
  rw [← Finset.sum_fiberwise Finset.univ μ]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun h e => by rw [(Finset.mem_filter.1 e).2]

variable {K : IntermediateField ℚ ℂ} {b n m g : ℕ}
section
open H
variable {Ω : Mat ℂ g} (s : Sieg Ω) {J : Type} [Fintype J] {κ : J → ℂ} {μ : J → Fin 4 → CharacteristicVector₂ (g + g)} {u : Fin 4 → CharacteristicVector₂ (g + g)}
  (R : ∀ x : Fin 4 → Vr g, ∏ k, X0 Ω (u k) (x k) = ∑ h, κ h * ∏ k, X0 Ω (μ h k) (hd x k))
include s R
theorem nuA (z w) : nu Ω (z + w) (u 0) * nu Ω (z - w) (u 1) * (nul Ω (u 2) * nul Ω (u 3)) =
    ∑ h, κ h * (nu Ω z (μ h 0) * nu Ω z (μ h 1) * (nu Ω w (μ h 2) * nu Ω w (μ h 3))) := by
  obtain ⟨x, rfl⟩ := AH.periodMatrix_mulVec_ofReal_surjective s z
  obtain ⟨y, rfl⟩ := AH.periodMatrix_mulVec_ofReal_surjective s w
  have hh : hd ![x + y, x - y, 0, 0] = ![x, x, y, y] := by
    funext k; fin_cases k <;> simp [hd] <;> module
  have R1 := R ![x + y, x - y, 0, 0]
  simp only [hh, Fin.prod_univ_four, cons_val, B.X0_zero] at R1
  simp only [thetaChar_eq_factor_mul s, rc_add, rc_sub, mulVec_add, mulVec_sub] at R1
  apply mul_left_cancel₀ (mul_ne_zero (fac_ne (Ω := Ω) (x + y)) (fac_ne (Ω := Ω) (x - y)))
  refine Eq.trans (by ring) (R1.trans ?_)
  rw [fac_par, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by ring
theorem nuQ (z) : nu Ω z (u 0) * nu Ω z (u 1) * (nu Ω z (u 2) * nu Ω z (u 3)) =
    ∑ h, κ h * (nul Ω (μ h 1) * nul Ω (μ h 2) * nul Ω (μ h 3)) * nu Ω (z + z) (μ h 0) := by
  obtain ⟨x, rfl⟩ := AH.periodMatrix_mulVec_ofReal_surjective s z
  have hh : hd ![x, x, x, x] = ![x + x, 0, 0, 0] := by
    funext k; fin_cases k <;> simp [hd] <;> module
  have R1 := R ![x, x, x, x]
  simp only [hh, Fin.prod_univ_four, cons_val, B.X0_zero] at R1
  simp only [thetaChar_eq_factor_mul s, rc_add, mulVec_add] at R1
  have f := fac_par (Ω := Ω) x x
  rw [sub_self, show fac Ω 0 = 1 by simp [fac, show rc (0 : Vr g) = 0 from funext fun _ => ofReal_zero], mul_one] at f
  apply mul_left_cancel₀ (fac_ne (Ω := Ω) (x + x))
  refine Eq.trans (by rw [f]; ring) (R1.trans ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by ring
end

variable {D : ProjectionData₂ (IntegersAwayFrom₂ K b) (CharacteristicVector₂ (g + g)) n m} {Z : Lin n g}
theorem Hy.rel (h : Hy D Z) (hK : Stk) (hR : RieRow) (R : Subring (Fn n)) (h1 : ∀ i, cf D Z (D.P i) ∈ R) (h2 : ∀ β δ, cf D Z (D.Q β δ) ∈ R)
    (h3 : (fun _ => ee (1 / 8)) ∈ R) (h4 : (fun _ => (2 : ℂ)⁻¹) ∈ R) : Rel (Phi D Z) R := by
  have hF := (hK.facts g).toFacts
  have mu : ∀ κ, C.IsEighthRootOfUnity κ → (fun _ => ((2 : ℂ) ^ g)⁻¹ * κ) ∈ R := by
    rintro _ ⟨k, rfl⟩
    rw [← inv_pow]; exact mul_mem (pow_mem h4 g) (pow_mem h3 k)
  have x : ∀ τ i, xi D Z τ i = (lv D Z τ)⁻¹ * nul (Z τ) i := fun _ _ => rfl
  have th : ∀ (i : CharacteristicVector₂ (g + g)) τ z, (Phi D Z).θ i τ z = (lv D Z τ)⁻¹ * H.nu (Z τ) z i := fun _ _ _ => rfl
  refine ⟨?_, fun i : CharacteristicVector₂ (g + g) => ?_, fun i j : CharacteristicVector₂ (g + g) => ?_⟩
  · obtain ⟨r, hr⟩ := collect R _ (h2 0) (cl 0)
    refine ⟨fun i => ⟨_, h1 i⟩, r, fun τ t => ⟨fun i : CharacteristicVector₂ (g + g) => Eq.trans ?_ (h.normalisedNull_eq_coeffFunction t i), (hr τ _).trans ?_⟩⟩
    · rw [th, x]; simp [H.nu, AH.hth, nul, thetaConstantWithChar]
    · simpa only [h.normalisedNull_eq_coeffFunction t] using h.sum_coeffFunction_mul_eq_one t 0
  · obtain ⟨κ, μ, k, e⟩ := C.rieMu hF hR ![i, i, i, i] ⟨_, add_assoc _ _ _⟩
    obtain ⟨c, hc⟩ := collect R _ (fun a => mul_mem (mu _ (k a)) (mul_mem (mul_mem (h1 (μ a 1)) (h1 (μ a 2))) (h1 (μ a 3)))) (μ · 0)
    refine ⟨c, fun τ t z => Eq.trans ?_ (hc τ _).symm⟩
    have := nuQ t.1.1 (e _ t.1.1) z
    simp only [cons_val] at this
    simp only [th, Pi.mul_apply, ← h.normalisedNull_eq_coeffFunction t, x]
    refine Eq.trans (by ring) ((congrArg ((lv D Z τ)⁻¹ ^ 4 * ·) this).trans ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  · choose κ μ k e using fun s : CharacteristicVector₂ (g + g) × CharacteristicVector₂ (g + g) => C.rieMu hF hR ![i, j, cl i s.1, cl j s.2]
      ⟨i + j + s.1 + s.2, by simp [cl]; abel⟩
    obtain ⟨c, hc⟩ := collect (H := _ × _) R _ (fun a => mul_mem (mu _ (k a.1 a.2)) (mul_mem (h2 i a.1.1) (h2 j a.1.2)))
      fun a => (μ a.1 a.2 0, μ a.1 a.2 1, μ a.1 a.2 2, μ a.1 a.2 3)
    refine ⟨c, fun τ t z w => Eq.trans ?_ (hc τ _).symm⟩
    rw [← mul_one (_ * _), ← mul_one (1 : ℂ)]
    nth_rw 1 [← h.sum_coeffFunction_mul_eq_one t i, ← h.sum_coeffFunction_mul_eq_one t j]
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (Fintype.sum_prod_type _).symm
    have := nuA t.1.1 (e s _ t.1.1) z w
    simp only [cons_val] at this
    simp only [th, Pi.mul_apply, x]
    refine Eq.trans (by ring) ((congrArg ((lv D Z τ)⁻¹ ^ 4 * (cf D Z (D.Q i s.1) τ * cf D Z (D.Q j s.2) τ) * ·) this).trans ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring

theorem exp_two_pi_I_one_div_pow (N : ℕ) (h : N ≠ 0) : ee (1 / N) ^ N = 1 := by
  rw [ee, ← exp_nat_mul, ← exp_two_pi_mul_I]; congr 1
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h
  push_cast; field_simp

variable {p : ℕ} [Fact p.Prime] {io : ℂ ≃+* ℂ_[p]} {w : Fin n → ℂ}
theorem normalize_comp_embedding_thetaNull : D.nz (io.toRingHom.comp (IntegersAwayFrom₂ K b).subtype) (io ∘ nul (Z w)) = io.toRingHom ∘ xi D Z w := by
  funext i; simp [xi, ProjectionData₂.nz]

theorem Hy.shp (h : Hy D Z) (hK : Stk) (hR : RieRow) (hp : p ≠ 2) (N : D.IsNormalisedPoint (io.toRingHom.comp (IntegersAwayFrom₂ K b).subtype) (io ∘ nul (Z w)))
    (h3 : ee (1 / 8) ∈ IntegersAwayFrom₂ K b) (h4 : (2 : ℂ)⁻¹ ∈ IntegersAwayFrom₂ K b) : Shp (Phi D Z) io w := by
  obtain ⟨-, d, i1, i2, i3, i4⟩ := N
  simp only [ProjectionData₂.PolynomialPointCondition, normalize_comp_embedding_thetaNull, ← Polynomial.coeff_map] at d i1 i2 i3 i4
  generalize hY : D.y (io.toRingHom.comp (IntegersAwayFrom₂ K b).subtype) (io.toRingHom ∘ xi D Z w) = Y at d i1 i2 i3 i4
  have y : ∀ τ ∈ Ovr (Phi D Z) w, io.toRingHom.comp (D.y (IntegersAwayFrom₂ K b).subtype (xi D Z τ)) = Y := fun τ t => by
    rw [← hY, ← D.hom_y]; exact congrArg (fun y => io.toRingHom.comp (MvPolynomial.eval₂Hom (IntegersAwayFrom₂ K b).subtype y)) t.2
  have ev : ∀ τ ∈ Ovr (Phi D Z) w, ∀ B, io (D.ev (IntegersAwayFrom₂ K b).subtype (xi D Z τ) B) = (B.map Y).eval (io ((Phi D Z).a τ)) := fun τ t B => by
    rw [Polynomial.eval_map, ← y τ t]; exact Polynomial.hom_eval₂ _ _ io.toRingHom _
  have a0 : ∀ τ ∈ Ovr (Phi D Z) w, (D.A.map Y).eval (io ((Phi D Z).a τ)) = 0 := fun τ t => by
    rw [← ev τ t]; exact (congrArg io (h.eqs t.1.1 none)).trans (map_zero io)
  have a1 := fun τ t => root_int i1 (h.alg.mo.map Y) (a0 τ t)
  have c1 : ∀ B : PP n (IntegersAwayFrom₂ K b), (∀ k, ‖(B.map Y).coeff k‖ ≤ 1) → ∀ τ ∈ Ovr (Phi D Z) w, ‖io (cf D Z B τ)‖ ≤ 1 := fun B hB τ t => by
    rw [cf, map_mul, map_inv₀, ev τ t, show io _ = Y D.d from DFunLike.congr_fun (y τ t) D.d, norm_mul, norm_inv, d, inv_one, mul_one]
    exact ev_int hB (a1 τ t)
  let R : Subring (Fn n) := (Phi D Z).Reg.toSubring ⊓ ⨅ τ ∈ Ovr (Phi D Z) w, (ClosedUnitBallSubring₁₆ ℂ_[p]).comap (io.toRingHom.comp (Pi.evalRingHom _ τ))
  have mR : ∀ f, f ∈ R ↔ f ∈ (Phi D Z).Reg ∧ ∀ τ ∈ Ovr (Phi D Z) w, ‖io (f τ)‖ ≤ 1 := fun f => by
    simp only [R, Subring.mem_inf, Subring.mem_iInf]; rfl
  refine ⟨(h.rel hK hR R (fun i => (mR _).2 ⟨coeffFunction_mem_regular D Z _, c1 _ (i3 i)⟩) (fun β δ => (mR _).2 ⟨coeffFunction_mem_regular D Z _, c1 _ (i4 β δ)⟩)
    ((mR _).2 ⟨(Phi D Z).Reg.algebraMap_mem ⟨_, h3⟩, fun _ _ => ?_⟩) ((mR _).2 ⟨(Phi D Z).Reg.algebraMap_mem ⟨_, h4⟩, fun _ _ => ?_⟩)).mono
    fun f hf => (mR f).1 hf, fun τ t => ⟨a1 τ t, fun τ' t' => ?_⟩⟩
  · refine ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 8 ≠ 0)).1 ?_).le
    rw [← norm_pow, ← map_pow, show ee (1 / 8) ^ 8 = 1 by simpa using exp_two_pi_I_one_div_pow 8 (by norm_num), map_one, norm_one]
  · have : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp)
    rw [← norm_algebraMap' ℂ_[p], map_natCast, Nat.cast_ofNat] at this
    rw [map_inv₀, map_ofNat, norm_inv, this, inv_one]
  · rw [map_sub]
    refine (root_sep i1 (a1 τ t) (a1 τ' t') (a0 τ t) (a0 τ' t') ?_).imp_left fun e => io.injective e
    rw [Polynomial.derivative_map, ← ev τ' t', ← norm_one (α := ℂ_[p]), ← map_one io, ← h.et t'.1, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (c1 _ i2 τ' t')

end MumfordTateTateForms.LG.LevelRing.I

namespace MumfordTateTateForms.LG.LevelRing
open I
theorem projRow_of (hK : Stk) (hR : RieRow) (hB : BertRow) (hI : ImmRow) (hM : ModStmt) (hD : DimX) (hS : SmoRow) : ProjRow := by
  intro g p _ io Ω l hp l1 l2 _ s h
  have q : ∀ N : ℕ, N ≠ 0 → ee (1 / N) ∈ Qb := fun N h => (mem_algebraicClosure_iff' (F := ℚ)).2
    (IsIntegral.of_pow (Nat.pos_of_ne_zero h) (by rw [exp_two_pi_I_one_div_pow N h]; exact isIntegral_one))
  obtain ⟨m, K, b, D, fd, b0, b1, c, a1, a2, a3⟩ := alg hK hB hS hM hD io s h
    {⟨_, q 8 (by norm_num)⟩, ⟨_, q _ (mul_ne_zero (by norm_num : 32 ≠ 0) l1.ne_zero)⟩, 2⁻¹} (Set.toFinite _) (mul_ne_zero two_ne_zero l1.ne_zero)
  obtain ⟨L, R, -, r1, r2⟩ := Z.exists_lin g
  have H : Hy D L := ⟨b0, a1, a3, Function.LeftInverse.injective fun τ => (r1 τ).1, fun M => ⟨by rintro ⟨τ, rfl⟩; exact (r1 τ).2, fun h => ⟨_, r2 M h⟩⟩⟩
  obtain ⟨w, rfl⟩ := (H.rng.2 Ω).2 s.1
  have t : w ∈ (Phi D L).T := by
    refine ⟨⟨s, fun e => a2.l ?_⟩, fun e => ?_⟩
    · simpa [lv] using congrArg io e
    · have := a2.d
      rw [normalize_comp_embedding_thetaNull, ← D.hom_y, RingHom.comp_apply, show D.y (IntegersAwayFrom₂ K b).subtype (xi D L w) D.d = 0 from e] at this
      simp at this
  refine ⟨K, _, Phi D L, L, w, H.std hK hM fd, H.bas hI l2 b1 ?_ ⟨w, t⟩, t, rfl, H.shp hK hR hp a2 ?_ ?_, trivial⟩
  · simpa using LevelRing.K.localisedIntegers_le_toSubring (c _ (.inr (.inl rfl)))
  · simpa using c _ (.inl rfl)
  · exact c _ (.inr (.inr rfl))

end MumfordTateTateForms.LG.LevelRing
