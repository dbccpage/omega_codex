import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part18

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.B Topology Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (D : Derivation k F F) {a b : F}
theorem d0_lm (a0 : a ≠ 0) (b0 : b ≠ 0) : D (a * b) / (a * b) = D a / a + D b / b := by rw [Derivation.leibniz]; simp only [smul_eq_mul]; field_simp; ring
theorem logDeriv_inv_eq_neg (a0 : a ≠ 0) : D a⁻¹ / a⁻¹ = -(D a / a) := by rw [Derivation.leibniz_inv]; simp only [smul_eq_mul]; field_simp
theorem logDeriv_pow_eq_mul₂ (a0 : a ≠ 0) (n : ℕ) : D (a ^ n) / a ^ n = n * (D a / a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, d0_lm D (pow_ne_zero _ a0) a0, ih]; push_cast; ring
theorem logDeriv_zpow_eq_mul (a0 : a ≠ 0) (n : ℤ) : D (a ^ n) / a ^ n = n * (D a / a) := by
  cases n with
  | ofNat n => simpa using logDeriv_pow_eq_mul₂ D a0 n
  | negSucc n => rw [zpow_negSucc, logDeriv_inv_eq_neg D (pow_ne_zero _ a0), logDeriv_pow_eq_mul₂ D a0, Int.cast_negSucc]; push_cast; ring
end
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {ζ : ℕ → Qb p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {V : Fin (r + 1) → ValuationSubring T.KK}
  {v w : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {W : ResidueDisc₂ T.KK} {s x : T.KK} {ρ : ℝ} {t : Y.Q →* Y.Q}
theorem lead_logDeriv_parameter_of_residue (X : d0K T v D W s x t) (hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (c : AreCuspPlaces T S V)
    (m1 : ∀ i k W, IsSpecialFibrePoint₂ p v W → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V i) → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V k) → k = i) (z0 : PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W.W (V 0)) (cI : ∀ i q, cu S i q ∈ DistinguishedElements T v)
    (un : ∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → IsParameterAt (fx (Qb p) T.af U) W.W s) (a0 : A.P.A0) (lu : ProPGrothendieck.CurveTowers.T.K.SmoothLayersFormModPower) {y} (hy : y ∈ W.W) (ey : y = x ∨ y = x⁻¹)
    {U₀ : OpenSubgroup Y.Q} {y₀ b' : T.KK} {β : ℤ} (R2 : y₀ ≠ 0) (R2' : y₀ ^ p ∈ fx (Qb p) T.af U₀)
    (R3 : ∀ q V', IsPlaceTrivialOnConstants (Qb p) V' → (∀ a ∈ chartLocalRing (fx (Qb p) T.af U₀) y W.W, a ∈ V') → (∀ a, T.af q a ∈ V' ↔ a ∈ V 0) → T.af (cu S 0 q) y₀ = ζ 1 • y₀)
    (R4 : b' ∈ chartLocalRing (fx (Qb p) T.af U₀) y W.W) (R5 : W.valuation b' < 1) (ρ1 : ρ < 1) (h : LiesOverCircle T W s ρ w) (cn : d0C T w W) {s'' : T.KK} (sm : IsSmoothWithCoordinate w D (fx (Qb p) T.af ⊤) s'') (f1 : w (D s'') < 5 / 4)
    (f2 : w (D s)⁻¹ < 5 / 4) (f3 : w (β * (p * D y₀ / y₀ * (s / D s)) - 1 - b') < 1) (U' : OpenSubgroup Y.Q) (i' : DistinguishedElements T v ⊆ U') (le : U' ≤ U₀) (e : U'.toSubgroup →* Multiplicative ℤ_[p]) (ce : Continuous e)
    (he : ∀ q (d : U'.toSubgroup), d = cu S 0 q → (p : ℤ_[p]) ∣ (e d).toAdd - β) : IsLeadApproximation T w D ζ e (D s / s) (w (D s / s)) := by
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (hz 1).1
  have vcw : ∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖ := fun c => (h.2.1 c).1
  obtain ⟨H, eL⟩ := X.ch U' i' hy ey
  obtain ⟨H1, eL1⟩ := X.ch ⊤ (Set.subset_univ _) hy ey
  have hs : s ∈ chartLocalRing (fx (Qb p) T.af U') y W.W := chartLocalRing_mono (fixedField_antitone₂ le_top) (eL1.ge (X.hA.le X.dk.sA))
  have hu := un U' i'
  obtain ⟨ds0, dv⟩ := H.dv hs hu
  have s0 : s ≠ 0 := fun o => by simpa [o] using H.un1 hu
  have sm' : IsSmoothWithCoordinate w D (fx (Qb p) T.af U') s'' := ((lu p Y T w D ζ ⊤ s'' h.1 vcw hz sm).2.2.1 U' le_top).2 fun q hq => i' (d0_in X h cn hq.1)
  obtain ⟨⟨y1, k1⟩, L5⟩ := (lu p Y T w D ζ U' s'' h.1 vcw hz sm').2.2.2 e 1 ce
  have ws : w s < 1 := by
    have := (h.2.1 0).2
    rw [map_zero, sub_zero, norm_zero] at this
    rw [this]; exact max_lt ρ1 one_pos
  have wd : 4 / 5 < w (D s) := by
    rw [map_inv₀, inv_lt_comm₀ (w.pos ds0) (by norm_num)] at f2
    linarith
  have r1 : w (D s) < w (D s / s) := by rw [map_div₀]; exact (lt_div_iff₀ (w.pos s0)).2 (mul_lt_of_lt_one_right (w.pos ds0) ws)
  have wp : w (p : T.KK) * w (D s'') < w (D s / s) := by
    have := mul_le_mul (ProPGrothendieck.CurveTowers.T.K.absoluteValue_prime_pos_le_half vcw).2 f1.le (w.nonneg _) (by norm_num)
    linarith
  have ld := L5 _ y1 k1 (by rw [pow_one, map_mul]; exact wp)
  rw [show (p : T.KK) ^ 1 * D y1 / y1 = p * (D y1 / y1) by rw [pow_one, mul_div_assoc]] at ld
  suffices m : w (p * (D y1 / y1) - D s / s) < w (D s / s) from ⟨ld.1, ld.2.mono fun m' a y' k' => by
    have := (d0_ad h.1 (a y' k') m).1
    rwa [sub_add_sub_cancel] at this⟩
  have dn : ∀ {V'}, PlaceLiesInResidueDisc (fx (Qb p) T.af U') x W.W V' → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W.W V' := fun z' => ⟨z'.1, fun a m => z'.2 a (eL.le (chartLocalRing_mono (fixedField_antitone₂ le_top) (eL1.ge m)))⟩
  have hVz : ∀ {V'}, PlaceLiesInResidueDisc (fx (Qb p) T.af U') x W.W V' → ∀ a ∈ chartLocalRing (fx (Qb p) T.af U') y W.W, a ∈ V' := fun z' a m => let ⟨_, o, _⟩ := z'.2 a (eL.le m); mem_of_valuation_sub_algebraMap_lt_one z'.1 o
  have zb : y₀ ^ β ≠ 0 := zpow_ne_zero _ R2
  have Y0 : y1 * (y₀ ^ β)⁻¹ ≠ 0 := mul_ne_zero k1.1 (inv_ne_zero zb)
  have Yp : (y1 * (y₀ ^ β)⁻¹) ^ p ∈ fx (Qb p) T.af U' := by
    rw [mul_pow, inv_pow, show (y₀ ^ β) ^ p = (y₀ ^ p) ^ β by rw [← zpow_natCast (y₀ ^ β), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]]
    exact mul_mem (kummerRoot_pow_mem_fixedField z1 k1) (inv_mem (zpow_mem (fixedField_antitone₂ le R2') β))
  have fxY : ∀ V', PlaceLiesInResidueDisc (fx (Qb p) T.af U') x W.W V' → ∀ d ∈ U'.toSubgroup, Kv (T.af d) V' → T.af d (y1 * (y₀ ^ β)⁻¹) = y1 * (y₀ ^ β)⁻¹ := fun V' z' d _ k => by
    by_cases d1 : d = 1
    · simp [d1]
    obtain ⟨q, e', hq, rfl⟩ := d0_cc c m1 X.dk.1 z0 (dn z') d1 k
    refine conj_cusp_mem_of_cuspGenerator_mem (H := (towerElementStabilizer T (y1 * (y₀ ^ β)⁻¹)).toSubgroup) (towerElementStabilizer T _).isClosed ?_ e'
    show T.af (cu S 0 q) (y1 * (y₀ ^ β)⁻¹) = y1 * (y₀ ^ β)⁻¹
    have z0' : algebraMap (Qb p) T.KK (ζ 1) ≠ 0 := by simpa using z1.ne_zero hp.out.ne_zero
    have e1 : T.af (cu S 0 q) y1 = (ζ 1 ^ β) • y1 := kummerRoot_action_eq_zpow_smul z1 k1 ⟨_, i' (cI 0 q)⟩ (he q _ rfl)
    rw [map_mul, map_inv₀, map_zpow₀, e1, R3 q V' z'.1 (fun a m => hVz z' a (chartLocalRing_mono (fixedField_antitone₂ le) m)) hq, Algebra.smul_def, Algebra.smul_def, mul_zpow, map_zpow₀]
    field_simp
  obtain ⟨g, mg, G, mG, η, eq, uE, -⟩ := a0 p Y T v D x X.fl X.na X.vc X.hx X.dx U' (X.gd U' i') (ζ 1) _ W.W z1 Y0 Yp X.dk.1 fxY
  have mE : 1 + η ^ p • G ∈ chartLocalRing (fx (Qb p) T.af U') y W.W := by
    refine add_mem (one_mem _) (H.sa (eL.ge mG) _ ?_)
    have := X.na (1 + η ^ p • G) (-1)
    rwa [add_neg_cancel_comm, abv_eq_one_of_valuation_eq_one X.dk.1 uE, AbsoluteValue.map_neg, map_one, max_self] at this
  generalize 1 + η ^ p • G = E at eq uE mE
  have g0 : g ≠ 0 := fun o => pow_ne_zero p Y0 (by rw [eq, o, zero_pow hp.out.ne_zero, zero_mul])
  have E0 := ne_zero_of_valuation_eq_one₂ uE
  have id : p * (D y1 / y1) - β * (p * (D y₀ / y₀)) = p * (D g / g) + D E / E := by
    have a := logDeriv_pow_eq_mul₂ D Y0 p
    rw [eq, d0_lm D (pow_ne_zero p g0) E0, logDeriv_pow_eq_mul₂ D g0, d0_lm D k1.1 (inv_ne_zero zb), logDeriv_inv_eq_neg D zb, logDeriv_zpow_eq_mul D R2] at a
    linear_combination -a
  rw [show p * (D y1 / y1) - D s / s = D s / s * (β * (p * D y₀ / y₀ * (s / D s)) - 1 - b' + b') + (p * (D g / g) + D s * ((D s)⁻¹ * D E * E⁻¹)) by
    rw [show D s * ((D s)⁻¹ * D E * E⁻¹) = D E / E by field_simp, ← id]; field_simp; ring]
  refine (d0_ad h.1 ?_ (d0_ad h.1 ?_ ?_).1).1
  · rw [map_mul]; exact mul_lt_of_lt_one_right (w.pos (div_ne_zero ds0 s0)) (d0_ad h.1 f3 ((d0_cl X cn hy ey R4).2 R5)).1
  · rw [map_mul, map_div₀]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (div_le_of_le_mul₀ (w.nonneg _) (w.nonneg _) (by rw [mul_comm]; exact (sm'.2.2.2.2 g mg).2)) (w.nonneg _)) wp
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) (d0_cl X cn hy ey (mul_mem (dv E mE) (inv_mem_chartLocalRing mE uE))).1) r1
end ProPGrothendieck.CurveTowers.W
