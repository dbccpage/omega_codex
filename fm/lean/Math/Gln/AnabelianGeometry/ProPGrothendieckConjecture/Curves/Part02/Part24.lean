import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {K : IntermediateField ℚ_[p] (Qb p)} {E b m d c i M : ℕ} {ϖ β : Qb p} {S Ψ A S₁ Ψ₁ A₁ : (Qb p)[X]} {R R₁ : Set (Qb p)} {γ : ℝ} {t t₁ : ℕ → Qb p} {Z : Subgroup (Qb p ≃ₐ[K] Qb p)}

theorem co_sc {k : ℕ} (ba : Ba K E ϖ) (mo : IsModelPolynomialWithSmallRoots K E b m d β S Ψ R) (bd : Bd p E b d c i k M (m / E) γ) (ap : HasRootOfUnityLeadingTerms K ϖ c M γ A Ψ t) :
    ‖ϖ ^ (p ^ c * M)‖ ≤ 1 ∧ ‖(p : Qb p)‖ ≤ ‖ϖ ^ (p ^ c * M)‖ ∧ ∀ w ∈ R, ‖ϖ ^ (p ^ c * M) * A.eval w‖ ≤ 1 := by
  obtain ⟨b1, b2, -⟩ := bd.2.2.2.2 _ rfl
  have γ0 : 0 < γ := lt_of_le_of_lt (by positivity) b2
  refine ⟨by rw [c2_e ba]; simpa using (prime_rpow_neg_le_rpow_neg_iff (p := p) (y := 0)).2 (by positivity), by rw [c2_e ba, norm_prime_eq_rpow_neg_one₂, prime_rpow_neg_le_rpow_neg_iff]; linarith, fun w hw => ?_⟩
  rw [mo.2.2.2.2.2.2.2.2.2.2.2.2] at hw
  simpa using r2_O.1 (eval_mem_subring_of_coeff_mem (T := (algebraicIntegerValuationSubring p).toSubring) (P := C (ϖ ^ (p ^ c * M)) * A) (fun i => r2_O.2 (by
    rw [coeff_C_mul]; simpa using r2_add ((ap i).2.2.1.trans (c2_r1.2 γ0).le) (c2_t1 (ap i).2.1))) (r2_O.2 hw.2.le))

theorem co_b (mo : IsModelPolynomialWithSmallRoots K E b m d (β ^ p ^ i) S Ψ R) : ValuationAtLeast₂ (β ^ p ^ i / β ^ p ^ i - 1) γ := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [div_self (norm_pos_iff.1 (mo.2.2.2.2.2.2.2.1 ▸ Real.rpow_pos_of_pos p0 _)), sub_self, ValuationAtLeast₂, norm_zero]
  positivity

theorem co_cl (cl : ProPGrothendieck.CurveTowers.R.RamificationAuxiliaryStatement) (ba : Ba K E ϖ) (zp : GaloisSubgroupCondition K Z) (mo : IsModelPolynomialWithSmallRoots K E b m d (β ^ p ^ i) S Ψ R) (hβ : β ∈ K) {n : ℕ} (bd : ∀ k ≤ n, Bd p E b d c i k M (m / E) γ) (ap : HasRootOfUnityLeadingTerms K ϖ c M γ A Ψ t)
    (n0 : ¬ p ∣ n) (t0 : t n ≠ 0) {w w' : Qb p} (hw : w ∈ R) (hw' : w' ∈ R) (e : w' ≠ w) : ∃ σ ∈ Z, (∀ z ∈ R, σ z = z) ∧ ∀ a a' : ℕ, characterValueIs σ (A.eval w) a → characterValueIs σ (A.eval w') a' → ¬ (p : ℤ) ∣ a' - a := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by rintro rfl; simp at n0)
  have h : ∃ j, ¬ p ∣ j + 1 ∧ t (j + 1) ≠ 0 := ⟨n, n0, t0⟩
  have bd := bd _ ((Nat.find_min' h ⟨n0, t0⟩).trans n.le_succ)
  obtain ⟨U, hU⟩ := exists_artinSchreier_root₅ (A.eval w' - A.eval w)
  obtain ⟨σ, s1, s2, s3⟩ := cl p K E ϖ Z b m d _ S Ψ R ba zp mo c i _ M γ A t β hβ bd ap ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩ (co_b mo) w hw w' hw' e U hU
  obtain ⟨e1, e2, e3⟩ := co_sc ba mo bd ap
  exact ⟨σ, s1, s2, fun a a' x y => not_dvd_of_characterValueIs (by push_cast; exact (co_sub ba.2.2.1 e1 e2 ⟨e3 _ hw', y⟩ ⟨e3 _ hw, x⟩).2) hU s3⟩

theorem co_c2 (c2 : ProPGrothendieck.CurveTowers.R.C2) (ba : Ba K E ϖ) (zp : GaloisSubgroupCondition K Z) (mo : IsModelPolynomialWithSmallRoots K E b m d (β ^ p ^ i) S Ψ R) (mo₁ : IsModelPolynomialWithSmallRoots K E b m d (β ^ p ^ i) S₁ Ψ₁ R₁) (hβ : β ∈ K) (bd : Bd p E b d c i 0 M (m / E) γ)
    (ap : HasRootOfUnityLeadingTerms K ϖ c M γ A Ψ t) (ap₁ : HasRootOfUnityLeadingTerms K ϖ c M γ A₁ Ψ₁ t₁) {w w' z z' : Qb p} (hw : w ∈ R) (hw' : w' ∈ R) (hz : z ∈ R₁) (hz' : z' ∈ R₁) (f : K⟮z⟯ = K⟮w⟯) (e : w' ≠ w) (e' : z' ≠ z)
    (ve : HasValuationEq (t 1 * (w' - w) - t₁ 1 * (z' - z)) (m / E / (p ^ b - 1))) : ∃ σ ∈ Z, (∀ x ∈ R ∪ R₁, σ x = x) ∧ ∀ a₀ a₁ a₂ a₃ : ℕ,
      characterValueIs σ (A.eval w') a₀ → characterValueIs σ (A.eval w) a₁ → characterValueIs σ (A₁.eval z') a₂ → characterValueIs σ (A₁.eval z) a₃ → ¬ (p : ℤ) ∣ a₀ - a₁ - (a₂ - a₃) := by
  obtain ⟨U, hU⟩ := exists_artinSchreier_root₅ (A.eval w' - A.eval w - (A₁.eval z' - A₁.eval z))
  obtain ⟨σ, s1, s2, s3⟩ := c2 p K E ϖ Z b m d _ S Ψ R ba zp mo c i M γ A t S₁ Ψ₁ R₁ A₁ t₁ β hβ mo₁ bd ap ap₁ (co_b mo) w hw w' hw' z hz z' hz' f e e' ve U (by rw [hU]; ring)
  obtain ⟨e1, e2, e3⟩ := co_sc ba mo bd ap
  obtain ⟨-, -, e4⟩ := co_sc ba mo₁ bd ap₁
  exact ⟨σ, s1, s2, fun _ _ _ _ x y x' y' => not_dvd_of_characterValueIs (by
    push_cast; exact (co_sub ba.2.2.1 e1 e2 (co_sub ba.2.2.1 e1 e2 ⟨e3 _ hw', x⟩ ⟨e3 _ hw, y⟩) (co_sub ba.2.2.1 e1 e2 ⟨e4 _ hz', x'⟩ ⟨e4 _ hz, y'⟩)).2) hU s3⟩
end

theorem co_v1 {t t' l c a a' D D' : Qb p} {q q' : ℕ} (ht : PadicElementCondition t) (ht' : PadicElementCondition t') (hl : ‖l * c‖ = 1) (ha : ‖a‖ ≤ ‖c‖) (ha' : ‖a'‖ ≤ ‖c‖) (h : ‖t ^ q - l * a‖ < 1) (h' : ‖t' ^ q - l * a'‖ < 1)
    (D0 : D ≠ 0) (hD : ‖D'‖ = ‖D‖) (n : ‖t * D - t' * D'‖ ≠ ‖D‖) : ‖(a / c) ^ q' - (a' / c) ^ q' * ((D' / D) ^ q) ^ q'‖ < 1 := by
  have d0 := norm_pos_iff.2 D0
  have c0 : c ≠ 0 := fun e => by simp [e] at hl
  have r1 : ‖D' / D‖ ≤ 1 := by rw [norm_div, hD, div_self d0.ne']
  have r2 : ‖(D' / D) ^ q‖ ≤ 1 := r2_O.1 (pow_mem (r2_O.2 r1) q)
  have a1 : ‖t - t' * (D' / D)‖ < 1 := (r2_sub (c2_t1 ht) (r2_mul (c2_t1 ht') r1)).lt_of_ne fun e => n (by
    rw [← one_mul ‖D‖, ← e, ← norm_mul]; congr 1; field_simp)
  have a2 := norm_add_lt_of_lt_of_lt (norm_sub_lt_of_lt_of_lt₂ ((norm_pow_sub_pow_le_norm_sub₄ (c2_t1 ht) (r2_mul (c2_t1 ht') r1) q).trans_lt a1) h) ((r2_mul le_rfl r2).trans_lt h')
  have b : ∀ {a : Qb p}, ‖a‖ ≤ ‖c‖ → ‖a / c‖ ≤ 1 := fun h => by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
  rw [← mul_pow]
  refine (norm_pow_sub_pow_le_norm_sub₄ (b ha) (r2_mul (b ha') r2) q').trans_lt (a2.trans_eq' ?_)
  rw [← one_mul ‖a / c - _‖, ← hl, ← norm_mul, mul_pow]
  congr 1
  generalize (D' / D) ^ q = r
  field_simp
  ring

theorem co_v2 {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {W W' : ValuationSubring F} (h : IsSpecialFibrePoint₂ p v W) (h' : IsSpecialFibrePoint₂ p v W')
    {u w : F} {α α' β β' b r : Qb p} (u1 : W.valuation u = 1) (u2 : W'.valuation u = 1) (b1 : W.valuation (w / u - algebraMap _ _ b) < 1) (b2 : W'.valuation (w / u - algebraMap _ _ b) = 1)
    (a1 : W.valuation (algebraMap _ _ α - u) < 1) (a2 : W'.valuation (algebraMap _ _ α' - u) < 1) (c1 : W.valuation (algebraMap _ _ β - w) < 1) (c2 : W'.valuation (algebraMap _ _ β' - w) < 1)
    (hβ : ‖β‖ ≤ 1) (hr : ‖r‖ = 1) (e : ‖α - α' * r‖ < 1) : ¬ ‖β - β' * r‖ < 1 := fun e' => by
  have u0 : u ≠ 0 := fun e => by simp [e] at u1
  have hb : ‖b‖ ≤ 1 := by
    have := W.valuation.map_sub_le (W.valuation.map_sub_le ((W.valuation_le_one_iff _).2 (h.2.2.1 β hβ)) c1.le) (y := (w / u - algebraMap _ _ b) * u) (by simpa [u1] using b1.le)
    rw [sub_sub_cancel, sub_mul, div_mul_cancel₀ _ u0, sub_sub_cancel, map_mul, u1, mul_one, W.valuation_le_one_iff] at this
    exact hc b ▸ h.1 _ this
  have k : ∀ (V : ValuationSubring F) (α β : Qb p), IsSpecialFibrePoint₂ p v V → V.valuation (algebraMap _ _ α - u) < 1 → V.valuation (algebraMap _ _ β - w) < 1 →
      V.valuation (algebraMap _ _ (β - b * α) - (w / u - algebraMap _ _ b) * u) < 1 := fun V α β h x y => by
    have := V.valuation.map_sub_lt y (y := (algebraMap _ _ α - u) * algebraMap _ _ b) (by
      rw [map_mul]; exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (h.2.2.1 b hb))).trans_lt x)
    convert this using 2
    rw [map_sub, map_mul]; field_simp; ring
  have k1 := W.valuation.map_add_lt (k W α β h a1 c1) (y := (w / u - algebraMap _ _ b) * u) (by simpa [u1] using b1)
  rw [sub_add_cancel] at k1
  have k2 : ‖β - b * α‖ < 1 := (hc _ ▸ h.1 _ ((W.valuation_le_one_iff _).1 k1.le)).lt_of_ne fun e => k1.ne (valuation_algebraMap_eq_one_of_norm_eq_one₂ h e)
  have k3 : ‖β' - b * α'‖ < 1 := by
    rw [← mul_one ‖_‖, ← hr, ← norm_mul, hr]
    exact (norm_add_lt_of_lt_of_lt (norm_sub_lt_of_lt_of_lt₂ k2 e') ((r2_mul le_rfl hb).trans_lt e)).trans_eq' (congrArg _ (by ring))
  have := W'.valuation.map_sub_lt (a4_lt h' (hc _ ▸ k3)) (k W' α' β' h' a2 c2)
  simp [u2, b2] at this

theorem co_M {K₁ K : IntermediateField ℚ_[p] (Qb p)} {e r k j n : ℕ} {ϖ c : Qb p} (ro : LocalFieldPairCondition K₁ K e r ϖ) (h : c ∈ K₁) (c1 : 1 < ‖c‖) (c2 : ‖c‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (k + 1) / p ^ j)) (kj : k + 1 ≤ j)
    (kn : p ^ (k + 1) < n) : ∃ a M, ¬ p ∣ M ∧ p ^ a * M ≤ e ∧ HasValuationEq c (-((p ^ a * M : ℕ) / e)) ∧ p ^ a * M * p ^ j < n * e ∧ ‖ϖ ^ (p ^ a * M * p ^ r) * c‖ = 1 := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have e0 : 0 < e := Nat.pos_of_ne_zero fun h => ro.2.1.2.1 (by simp [h])
  have e1 : (0 : ℝ) < e := by exact_mod_cast e0
  obtain ⟨m, hm⟩ := (ro.2.2.2 c h).1 fun h => by norm_num [h] at c1
  have m0 : (m / e : ℝ) < 0 := (prime_rpow_neg_lt_rpow_neg_iff (p := p)).1 (by rwa [← hm, neg_zero, Real.rpow_zero])
  rw [div_lt_iff₀ e1, zero_mul] at m0
  obtain ⟨M, rfl⟩ := Int.exists_eq_neg_ofNat (show m ≤ 0 by exact_mod_cast m0.le)
  obtain ⟨a, M, pM, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show M ≠ 0 by rintro rfl; simp at m0) p hp.out.ne_one
  rw [Int.cast_neg, Int.cast_natCast, neg_div] at hm
  rw [hm, ← neg_neg (_ / (p : ℝ) ^ j), prime_rpow_neg_le_rpow_neg_iff, neg_le_neg_iff, div_le_div_iff₀ e1 (by positivity)] at c2
  have c3 : p ^ a * M * p ^ j ≤ p ^ (k + 1) * e := by exact_mod_cast c2
  refine ⟨a, M, pM, Nat.le_of_mul_le_mul_right (c3.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos kj))) (pow_pos hp.out.pos j), hm,
    c3.trans_lt (Nat.mul_lt_mul_of_pos_right kn e0), ?_⟩
  rw [norm_mul, norm_pow, ro.2.1.2.2.2.2.1, hm, prime_rpow_neg_pow, ← Real.rpow_add p0]
  convert Real.rpow_zero _
  push_cast
  field_simp
  ring

theorem co_ap {a b c d : ℤ_[p]} (h : (p : ℤ_[p]) ∣ a - b - c + d) : (p : ℤ) ∣ a.appr 1 - b.appr 1 - (c.appr 1 - d.appr 1) := by
  have k : ∀ c : ℤ_[p], ((c.appr 1 : ℕ) : ZMod (p ^ 1)) = PadicInt.toZModPow 1 c := fun _ => rfl
  have : PadicInt.toZModPow 1 (a - b - c + d) = 0 := by rwa [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]
  rw [← pow_one (p : ℤ), ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← this]
  push_cast
  simp only [k, map_add, map_sub]
  ring

theorem dvd_appr_one_of_dvd {a : ℤ_[p]} (h : (p : ℤ_[p]) ∣ a) : p ∣ a.appr 1 := by
  have : PadicInt.toZModPow 1 a = 0 := by rwa [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]
  simpa using (ZMod.natCast_eq_zero_iff _ _).1 this

variable {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {W : ValuationSubring T.KK}

theorem co_u {j b : ℕ} {u : T.KK} (hζ : ζ j ^ p ^ j = 1) (h : IsLevelParameter T x ζ τ W j u) (l : j ≤ b) {d : Y.Q} (hd : d ∈ TowerLevelSet T v τ b) : T.af d u = u := by
  have := h.2.1.2 ⟨d, trivial⟩
  rwa [pow_appr_eq_pow_of_toZModPow_eq (a := 0) hζ (by rw [Nat.cast_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact co_le l hd.2), pow_zero, one_smul] at this

theorem co_nr {n : ℕ} {u : T.KK} {η : ℝ} {z z' : T.KK → ℂ_[p]} {w : Qb p} (h : TowerPointValueCondition T v x W n u η z w) (h' : IsPointOverUnramifiedPoint T v x W z') (e : z' u = z u) : TowerPointValueCondition T v x W n u η z' w :=
  ⟨h', fun ρ a => h.2 ρ (by unfold IsCoordinateRoot at a ⊢; rwa [← e])⟩

theorem co_mv {n : ℕ} {u : T.KK} {η : ℝ} {z z' : T.KK → ℂ_[p]} {w w' : Qb p} {σ : RingAut T.KK} (h : TowerPointValueCondition T v x W n u η z w) (h' : IsPointOverUnramifiedPoint T v x W z') (m : MovesPointTo₂ T x W σ z z') (hu : u ∈ DiscRegularFunctions₂ T x W) (e : σ u = u)
    (e' : σ (algebraMap _ _ w) = algebraMap _ _ w') : TowerPointValueCondition T v x W n u η z' w' := by
  obtain ⟨g, g1, g2⟩ := m
  obtain rfl : g w = w' := (algebraMap (Qb p) T.KK).injective ((g1 w).symm.trans e')
  refine ⟨h', fun ρ a => ?_⟩
  obtain ⟨ρ, rfl⟩ := g.surjective ρ
  have := g2 u hu
  rw [IsCoordinateRoot, ← e, this, ← galoisExtendCompletion_coe, padicAbsGalois_smul_def, ← map_pow, ← map_one (galoisExtendCompletion g), ← map_sub, ← map_sub, galoisExtendCompletion_norm] at a
  rw [ValuationAtLeast₂, ← map_sub, isom_bar]
  exact h.2 ρ a

theorem co_fr (ds : G.ResidueDiscLemma) (fr : G.TowerFrameLemma) (sp : S.ConstantFormsAreLeadingTerms) (fu : T.IsFreeOnPlacesWithGenus Y.g) (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (xT : x ∈ fx (Qb p) T.af ⊤) (dx : D x = 1)
    (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (oy : IsTowerFrame T v D x ⊤) (S : OpenSubgroup Y.Q) (hS : ∀ q, ∃ s ∈ S, s⁻¹ * q ∈ AuxiliaryGroupSubset T v) {n : ℕ} {y m : Fin n → T.KK} {c : Fin n → Qb p}
    (h : ∀ i, y i ^ p ∈ fx (Qb p) T.af ⊤ ∧ m i = p * D (y i) / y i ∧ ProPGrothendieck.CurveTowers.S.K0 T v D (c i)) : (∀ W, IsSpecialFibrePoint₂ p v W → ∃ s, O.DiscAuxiliaryCondition T v x W s ∧ v (D s) = 1) ∧ (∀ i, m i ∈ fx (Qb p) T.af ⊤ ∧ v (m i) ≤ 1) ∧
    ∃ t : Y.Q →* Y.Q, IsRetractionOfRank Y.g t ∧ (t.ker : Set Y.Q) = AuxiliaryGroupSubset T v ∧ ∃ H ≤ S, t.range ≤ H ∧ ∃ e : H.toSubgroup →* Multiplicative ℤ_[p], IsLeadApproximation T v D ζ e (∑ i, c i • m i) 1 := by
  have sm := oy.1.1
  refine ⟨fun W w => ?_, fun i => ?_, ?_⟩
  · obtain ⟨A, s, φ, eA, u, eφ, d1, -⟩ := (ds p Y T v D x fu hv hc xT dx ⊤ oy.1).2 W w
    have mA : ∀ a, a ∈ A ↔ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W := Set.ext_iff.1 eA
    have vs := (exists_pow_mul_mem_of_gauss_norm hv (A := A) (fun a ha aW => by simpa only [mA] using oy.1.2.2 W w a ha aW) s u.1 φ eφ fun a => (d1 a).2.1).1
    exact ⟨s, ⟨w, (mA _).1 s.2, u⟩, by simpa [dx] using (((s0_holds p T.KK v D _ Y.odd hv hc x sm).2 _ u.1).2.1 vs.le).1 (residueNotPthPower_of_isParameterAt w u vs u)⟩
  · by_cases y0 : y i = 0
    · simp [(h i).2.1, y0]
    have e : m i = 1 * D (y i ^ p) / y i ^ p := by
      rw [(h i).2.1, D.leibniz_pow, ← mul_pow_sub_one hp.out.ne_zero (y i), nsmul_eq_mul, smul_eq_mul]; field_simp
    exact ⟨e ▸ div_mem (mul_mem (one_mem _) (sm.2.2.2.2 _ (h i).1).1) (h i).1, e ▸ (kummerBound_le sm (h i).1 (pow_ne_zero _ y0) 1).trans (by simp [dx])⟩
  obtain ⟨hi, -, f⟩ := fr p Y T v D x fu hv hc xT dx oy
  obtain ⟨t, t1, t2, t3⟩ := f S hS
  have t4 := Set.ext_iff.1 t2
  have xa := gm_head.2.1 p Y T v D ζ t x hv hc hζ t1 hi t4 sm dx
  have ls := (allLayersSmoothWithCoordinate_holds p Y T v D ζ t x hv hc hζ t1 hi t4 sm dx).2
  obtain ⟨-, O, e, o1, -, ce, le⟩ : ∑ i, c i • m i ∈ LeadSet T v D ζ t := Finset.sum_induction _ _ (fun a b x y => by simpa using (xa.2 a x).2 _ ((xa.2 0 xa.1).2 b y)) xa.1 fun i _ =>
    (h i).2.1 ▸ sp p Y T v D x fu hv hc xT dx oy ζ t hζ t1 t2 _ _ (h i).2.2 (h i).1
  refine ⟨t, t1, t2, O ⊓ S, inf_le_right, fun d hd => ⟨o1 hd, t3 hd⟩, e.comp (Subgroup.inclusion fun _ h => h.1), ce.comp (continuous_subtype_val.subtype_mk _), ?_⟩
  obtain ⟨s, hs⟩ := (ls O).1
  obtain ⟨u, hu⟩ := (ls (O ⊓ S)).1
  filter_upwards [le, xa_small v hc (v (D u))] with k hk hu' w hw
  obtain ⟨z, hz⟩ := (kummerFormExists_holds p Y T v D ζ t x hv hc hζ t1 hi t4 sm dx O e s k ce hs).1
  have w0 := hw.1
  have z0 := hz.1
  have f : w / z ∈ fx (Qb p) T.af (O ⊓ S).toSubgroup := (tower_mem_fixedField_iff T _ _).2 fun d o => by
    rw [map_div₀, hw.2 ⟨d, o⟩, hz.2 ⟨d, o.1⟩, Algebra.smul_def, Algebra.smul_def]
    exact mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (pow_ne_zero _ ((hζ k).1.ne_zero (pow_ne_zero _ hp.out.ne_zero))))
  convert et_alt hv (xa_log hu f (div_ne_zero w0 z0) hu') (hk z hz) using 2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring
end ProPGrothendieck.CurveTowers.C
