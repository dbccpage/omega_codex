import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Deuring
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.IntegralParametrisation
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycle
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.DifferentialsThirdKind
open PowerSeries Filter Topology PeriodPair ArtinSoluble.L.Loc ArtinSoluble.L.Op ArtinSoluble.L.Op.WeierstrassTaylor ArtinSoluble.L.Op.EllipticFunctions ArtinSoluble.L.Op.EllipticFunctions.Ser
variable {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {Λ : PeriodPair} {x : ℂ → ℂ} {κ a : ℂ}

theorem exists_mont' {K : Type} [NormedField K] [IsUltrametricDist K] (ι : ℂ →+* K) (L : PeriodPair) :
    ∃ (x : ℂ → ℂ) (κ a : ℂ), (∃ ω, Half L ω ∧ x = fun z => κ ^ 2 * (℘[L] (z + ω) - ℘[L] ω)) ∧ IsMontgomeryCoord L x κ a ∧ ‖ι a‖ ≤ 1 := by
  obtain ⟨ω, b, c, h, hb, hc, n, sq⟩ : ∃ ω b c, Half L ω ∧ ℘[L] ω ≠ b ∧ ℘[L] ω ≠ c ∧ ‖ι (℘[L] ω - b)‖ = ‖ι (℘[L] ω - c)‖ ∧
      ∀ z ∉ L.lattice, ℘'[L] z ^ 2 = 4 * (℘[L] z - ℘[L] ω) * (℘[L] z - b) * (℘[L] z - c) := by
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc, sq⟩ := exists_halves L
    simp only [map_sub, ← dist_eq_norm]
    have (a b c : K) : dist a b = dist a c ∨ dist b a = dist b c ∨ dist c a = dist c b := by
      have := IsUltrametricDist.dist_eq_max_of_dist_ne_dist a b c
      rw [dist_comm b a, dist_comm c a, dist_comm c b]; grind
    obtain e | e | e := this (ι (℘[L] a)) (ι (℘[L] b)) (ι (℘[L] c))
    exacts [⟨a, _, _, ha, ab, ac, e, sq⟩, ⟨b, _, _, hb, ab.symm, bc, e, fun z h => by rw [sq z h]; ring⟩,
      ⟨c, _, _, hc, ac.symm, bc.symm, e, fun z h => by rw [sq z h]; ring⟩]
  obtain ⟨κ, e⟩ := IsAlgClosed.exists_pow_nat_eq ((℘[L] ω - b) * (℘[L] ω - c))⁻¹ four_pos
  rw [← mul_eq_one_iff_eq_inv₀ (mul_ne_zero (sub_ne_zero.2 hb) (sub_ne_zero.2 hc))] at e
  refine ⟨_, κ, κ ^ 2 * (℘[L] ω - b + (℘[L] ω - c)), ⟨ω, h, rfl⟩, h.isMontgomeryCoord_of_ode (by rintro rfl; simp at e) (fun _ => rfl) fun z hz => ?_, ?_⟩
  · rw [sq _ hz]; linear_combination 4 * κ ^ 2 * (℘[L] (z + ω) - ℘[L] ω) * e
  · grw [map_mul, map_add, norm_mul, EllipticFunctions.Ser.add_le n.le le_rfl]
    have := congrArg (‖ι ·‖) e
    simp only [map_mul, norm_mul, map_pow, norm_pow, n, map_one, norm_one] at this ⊢
    exact ((pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 (by linear_combination this)).le

theorem exists_par' (𝔈 : Curve p) (odd : p ≠ 2) (cm : Inert p Λ) (alg : ∀ z, ∃ y : PadicAlgCl p, y = ι z) {s} (h : IsMontgomeryCoord Λ x κ a) (ha : ‖ι a‖ ≤ 1) (J : Jac (ι a) s)
    (hs : rescale (ι κ) (tay ι x) = s ^ 2) : ∃ c, ‖c‖ = 1 ∧ sb (.C c * HondaQuasiLog₂ p 0) s ∈ IntegralSeries₂ ℂ_[p] ∧ Par ι Λ x (ι κ * c) := by
  obtain ⟨π, H⟩ := exists_isMul 𝔈 true (norm_p2.trans_le inv_lt.le)
  obtain ⟨⟨c, c1, hc, m⟩, near⟩ := exists_honda h ha J hs mixed odd cm (W := W2 p) ArtinSoluble.C.Rec.IsRingOfIntegersOfClosed.closed
    (fun a h k => one_div a ▸ ArtinSoluble.C.Rec.IsRingOfIntegersOfClosed.div 1 (one_mem _) a h (by simp [k])) (fun a e => (teich_mem a e).1)
    H.mem H.zero H.frob mk_typ_const_eq_C_mul_Lg (by rw [H.lg, map_natCast (e2 (p := p) true)])
  have κ0 : ι κ ≠ 0 := by simp [h.ne]
  have ex : ser ι (ι κ * c) x = sb (.C c * HondaQuasiLog₂ p 0) (s ^ 2) := by rw [← ser_scale, ser, tay_scale, hs]
  have ey : sb (.C c * HondaQuasiLog₂ p 0) (d⁄dX (s ^ 2)) = ser ι (ι κ * c) (deriv x) * .C (ι κ) := by
    rw [← ser_scale, ser, tay_scale, ← hs]; simp [rescale_eq_sb, derivative_sb, tay_deriv]
  refine ⟨c, c1, hc, ⟨κ, a, h⟩, alg, mul_ne_zero κ0 (by rintro rfl; simp at c1), by rwa [ex, map_pow], near,
    fun u k => k.tor h ha J hs mixed, fun u k => ?_⟩
  refine (existsUnique_congr fun t => ?_).1 (J.existsUnique (norm_two mixed odd) ha hc (by simpa) k.2 (z := ι (deriv x u) * ι κ)
    (by simpa [map_ofNat, mul_comm κ] using congrArg ι (h.ode u k.1)))
  rw [ey, ← ex]
  refine and_congr_right fun v => ⟨fun w => ?_, (·.mul (val_C v.lt _))⟩
  have := w.mul (val_C v.lt (ι κ)⁻¹)
  rwa [mul_assoc, ← map_mul, mul_assoc, mul_inv_cancel₀ κ0, map_one, mul_one, mul_one] at this

variable {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {s : Bool} {Ω : ℂ_[p]}

theorem jet_subst_period_mul_log (c : ℂ_[p]) (F r) : jet 𝔈 s (sb (.C (𝔈.per s s * c) * HondaQuasiLog₂ p 0) F) r 0 = c ^ r * r.factorial * coeff r F := by
  induction r generalizing F with
  | zero => simp [Kron.j_zero]
  | succ r ih =>
    have : der 𝔈 s (sb (.C (𝔈.per s s * c) * HondaQuasiLog₂ p 0) F) = c • sb (.C (𝔈.per s s * c) * HondaQuasiLog₂ p 0) (d⁄dX F) := by
      rw [der, derivative_sb, ← smul_eq_C_mul, Derivation.map_smul, mul_assoc, smul_mul_assoc, PowerSeries.mul_inv_cancel _ (by simp [Cv.const_dLg])]
      simp [smul_smul, 𝔈.per_ne_zero]
    rw [Kron.j_succ, this, Kron.j_smul, ih, coeff_derivative, Nat.factorial_succ]; push_cast; ring

theorem half_odd {ω} (h : Half Λ ω) {n : ℕ} (o : Odd n) : n * ω ∉ Λ.lattice := fun m => by
  obtain ⟨i, rfl⟩ := o
  exact h.ne (by convert sub_mem m (nsmul_mem h.two i) using 1; simp; ring)

theorem integral (P : IsParam Q s Ω) (R : IsRing (Q.emb s) Λ) {σ} (h : IsMontgomeryCoord Λ x κ a) (ha : ‖Q.ι a‖ ≤ 1) (J : Jac (Q.ι a) σ) (hs : rescale (Q.ι κ) (tay Q.ι x) = σ ^ 2) :
    ‖𝔈.per s s * (Ω * Q.ι κ)⁻¹‖ = 1 ∧ sb (.C (𝔈.per s s * (Ω * Q.ι κ)⁻¹) * HondaQuasiLog₂ p 0) σ ∈ IntegralSeries₂ ℂ_[p] := by
  have odd : p ≠ 2 := by have := Q.seven_le; omega
  obtain ⟨α, D, sq, nr⟩ := exists_nonresidue Q
  obtain ⟨c, c1, int, H⟩ := exists_par' 𝔈 odd ⟨Q.emb s α, D, by simp [← map_pow, sq], nr, R.mul (.of_pow two_pos (sq ▸ isIntegral_algebraMap (x := D)))⟩ (ι_alg Q) h ha J hs
  obtain ⟨b, b0, b1, v⟩ := H.exists_gen R
  have p0 : (p : k) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have p1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have un : ‖b‖ = 1 := by
    obtain l | ⟨n, e⟩ := Cv.levels b⁻¹
    · exact b1.antisymm ((inv_le_one₀ (norm_pos_iff.2 b0)).1 (norm_inv b ▸ l))
    have i : IsIntegral ℤ ((p : k) ^ 1 * (p : k)⁻¹) := by simp [p0, isIntegral_one]
    have np : ‖Q.e (p : k)⁻¹‖ = p := by rw [map_inv₀, map_natCast, norm_inv, Tr.norm_p, inv_inv]
    have := v _ _ i
    rw [(Cv.tor_eq_iff 𝔈 s (b := 0)).2, tor, zero_smul, lev_zero, H.at_zero ((H.near_iff R).2 ⟨_, i⟩).1, R.mem] at this
    · exact absurd (np ▸ Kron.norm_int Q this) p1.not_ge
    · rw [sub_zero, ← div_inv_eq_mul, norm_div, np, e]; exact div_le_one_of_le₀ (le_self_pow₀ p1.le n.succ_ne_zero) (by positivity)
  obtain ⟨g, bd, rep⟩ := P.rep 1 x ⟨⟨hp.out.not_dvd_one, h.ell.mero, fun z n => by
    obtain ⟨y, -, e⟩ := (R _).1 (not_not.1 fun m => n (h.an _ (h.reg_two m)))
    obtain rfl : z = Q.emb s (y / 2) := by simp [e, map_ofNat]
    exact ⟨y / 2, by simp, fun i m => n (h.an _ (h.reg_odd ((hp.out.odd_of_ne_two odd).pow (n := i)) (by simpa using R.mem.2 m)))⟩⟩,
    fun y i z => by simpa using h.ell.per _ (R.mem.2 i) z⟩
  obtain ⟨f, G⟩ := exists_isMul 𝔈 s b1
  have val (t) : Val (tor 𝔈 s t) (g - sb f (ser Q.ι (Q.ι κ * c) x)) 0 := by
    obtain ⟨L, l, j⟩ := rep.jets
    obtain ⟨_, ⟨y, m, rfl⟩, near⟩ := (dense_away Q (Kron.lat_inf l Kron.isLattice_OK)).exists_dist_lt t one_pos
    obtain ⟨m, n, i⟩ := Kron.away_inf m
    rw [(Cv.tor_eq_iff 𝔈 s).2 ((dist_eq_norm _ _).ge.trans near.le), ← sub_self (ev g (tor 𝔈 s (Q.e y)))]
    refine (val_ev Kron.tor_lt bd.bdd).sub ?_
    rw [show ev g _ = Q.ι (x (Q.emb s y)) by simpa [jet] using ((j y m).2 0).symm, tor]
    refine (G.val _).sb (SeriesWithCoeffIn.mem_integralSeries_of_coeff_mem G.mem) G.zero ?_
    rw [smul_smul, mul_comm b, ← tor]
    exact (v y n (by rwa [← Nat.cast_pow, ← nsmul_eq_mul])).1
  have eg : g = _ := sub_eq_zero.1 (PowerSeries.ext fun n => norm_le_zero_iff.1 (EllipticFunctions.Bdd.le_of_tor 𝔈 s (val 0).mem (fun t => by rw [(val t).ev, norm_zero]) n))
  have per := 𝔈.per_ne_zero s s
  have κ0 : Q.ι κ ≠ 0 := by simp [h.ne]
  have Ω0 := P.ne
  have e := rep.at_origin.2 2
  have ne : Q.ι (iteratedDeriv 2 x 0) ≠ 0 := fun z => by
    simpa [tay, z, pow_two σ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, J.zero, J.one] using congr(coeff 2 $hs)
  rw [eg, G.ser, ser, ← mul_inv_cancel_left₀ per (e2 s b * _), jet_subst_period_mul_log, tay, coeff_mk] at e
  obtain ⟨b, un, e⟩ : ∃ b : Q2 p, ‖b‖ = 1 ∧ 𝔈.per s s * (Ω * Q.ι κ)⁻¹ = e2 s b * c :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by field_simp at e ⊢; linear_combination e : (𝔈.per s s * (Ω * Q.ι κ)⁻¹) ^ 2 = (e2 s b * c) ^ 2)).elim
      (⟨b, un, ·⟩) fun e => ⟨-b, by rwa [norm_neg], by rwa [map_neg, neg_mul]⟩
  obtain ⟨f, G⟩ := exists_isMul 𝔈 s un.le
  have := sb_mem int (SeriesWithCoeffIn.mem_integralSeries_of_coeff_mem G.mem)
  rw [substitution_substitution, map_mul, G.lg, substitution_C, mul_left_comm] at this
  rw [e, map_mul, mul_assoc, norm_mul, ArtinSoluble.C.Rec.norm_emb, un, c1]
  exact ⟨one_mul _, this⟩

end ArtinAllFields.EF.Op.DifferentialsThirdKind
