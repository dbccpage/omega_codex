import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.Descent
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.MontgomeryCoordinate
noncomputable section
namespace ArtinSoluble.L.Op.EllipticFunctions.Ser
open PowerSeries WeierstrassTaylor
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
  {ι : ℂ →+* K} {Λ : PeriodPair} {x : ℂ → ℂ} {κ a u α : ℂ} {s : K⟦X⟧}

theorem norm_aeval {Q : Polynomial (O K)} (h : ‖(Q.eval 0).1‖ = 1) {y : K} (hy : ‖y‖ < 1) : ‖Q.aeval y‖ = 1 := by
  lift y to O K using hy.le
  rw [show Q.aeval y.1 = (Q.eval y).1 from Polynomial.aeval_algebraMap_apply K y Q, ← h]
  exact norm_eq ((dvd_O.1 (Q.sub_dvd_eval_sub y 0)).trans_lt (by rwa [h, sub_zero]))

theorem Jac.existsUnique {a y z : K} {f : K⟦X⟧} (J : Jac a s) (h2 : ‖(2 : K)‖ = 1) (ha : ‖a‖ ≤ 1) (hf : sb f s ∈ IntegralSeries₂ K)
    (f1 : ‖coeff 1 f‖ = 1) (hy : ‖y‖ < 1) (e : z ^ 2 = 4 * y * (1 + a * y + y ^ 2)) :
    ∃! t, Val t (sb f (s ^ 2)) y ∧ Val t (sb f (d⁄dX (s ^ 2))) z := by
  have γ0 : constantCoeff (sb f s) = 0 := by simp [J.zero]
  obtain ⟨l, hl, l0, lr, rl⟩ := exists_inv_mem hf γ0 (by simpa [J.one])
  have hw := J.deriv_mem h2 ha hf
  choose! G hG using fun (t : K) h => exists_val (x := t) h (bdd hf)
  choose! V hV using fun (t : K) h => exists_val (x := t) h (bdd hw)
  choose! I hI using fun (t : K) h => exists_val (x := t) h (bdd hl)
  have lt (g h) : ‖I g‖ < 1 := ((hI g h).le_self hl l0).trans_lt h
  have GI (g h) : G (I g) = g := ((hI g h).sb hl l0 (hG _ (lt g h))).unique (val_X h) lr
  have IG (t h) : I (G t) = t := ((hG t h).sb hf γ0 (hI _ (((hG t h).le_self hf γ0).trans_lt h))).unique (val_X h) rl
  have sq (t h) : V t ^ 2 = 1 + a * G t ^ 2 + (G t ^ 2) ^ 2 := ((hV t h).pow 2).unique
    (((val_C h 1).add ((val_C h a).mul ((hG t h).pow 2))).add (((hG t h).pow 2).pow 2)) (by rw [J.sb_derivative_sq, map_one]; ring)
  have VV {t t'} (h h') (e : G t ^ 2 = G t' ^ 2) : V t = V t' :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [sq t h, sq t' h', e])).resolve_right fun e => by
      have (t : K) (h) : ‖1 - V t‖ < 1 := (((val_C h 1).sub (hV t h)).le_self (sub_mem (by simp) hw) (by simp [J.const])).trans_lt h
      refine ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (this t h) (this t' h'))).ne ?_
      rw [← h2, e]; congr 1; ring
  have vx (t h) : Val t (sb f (s ^ 2)) (G t ^ 2) := map_pow (sb f) s 2 ▸ (hG t h).pow 2
  have vy (t) (h : ‖t‖ < 1) : Val t (sb f (d⁄dX (s ^ 2))) (2 * (G t * V t)) := by
    simpa [map_ofNat] using (val_C h 2).mul ((hG t h).mul (hV t h))
  refine existsUnique_of_exists_of_unique ?_ fun t t' ⟨a, b⟩ ⟨a', b'⟩ => ?_
  · obtain ⟨g, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y two_pos
    have h : ‖g‖ < 1 := by simpa using hy
    have h' : ‖-g‖ < 1 := by simpa
    obtain ⟨t, ht, a, b⟩ : ∃ t, ‖t‖ < 1 ∧ G t ^ 2 = g ^ 2 ∧ 2 * (G t * V t) = z := by
      obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 (show z ^ 2 = (2 * (g * V (I g))) ^ 2 by
        rw [e, mul_pow, mul_pow, sq _ (lt g h), GI g h]; ring)
      · exact ⟨_, lt g h, by simp [GI g h, e]⟩
      · exact ⟨_, lt _ h', by simp [GI _ h', e, VV (lt _ h') (lt g h), GI g h]⟩
    exact ⟨t, a ▸ vx t ht, b ▸ vy t ht⟩
  · have e := ((vy t a.lt).unique b).trans (b'.unique (vy t' a'.lt))
    have n : V t' ≠ 0 := fun e => by simpa [e, J.const] using (hV t' a'.lt).norm_eq hw
    rw [VV a.lt a'.lt (((vx t a.lt).unique a).trans (a'.unique (vx t' a'.lt)))] at e
    rw [← IG t a.lt, show G t = G t' by simpa [n] using e, IG t' a'.lt]

variable (ι x) in
def Near (u : ℂ) : Prop := Reg x u ∧ ‖ι (x u)‖ < 1

variable (p Λ) in
def Tor (u : ℂ) : Prop := ∃ n : ℕ, p ^ n * u ∈ Λ.lattice

variable (p Λ) in
def Inert : Prop := ∃ (α : ℂ) (D : ℤ), α ^ 2 = D ∧ ¬ IsSquare (D : ZMod p) ∧ ∀ l ∈ Λ.lattice, α * l ∈ Λ.lattice

theorem norm_two (m : P.Honda.Mixed p 2 K) (odd : p ≠ 2) : ‖(2 : K)‖ = 1 :=
  Cartier.norm_nat m (mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 odd)

variable (h : IsMontgomeryCoord Λ x κ a) (ha : ‖ι a‖ ≤ 1) (J : Jac (ι a) s) (hs : rescale (ι κ) (tay ι x) = s ^ 2)
include h hs

theorem frac_iff (P Q : Polynomial ℂ) (c : ℂ) : (P.map ι).aeval (s ^ 2) = rescale (ι c) s ^ 2 * (Q.map ι).aeval (s ^ 2) ↔
    Gen fun w => P.eval (x w) = x (c * w) * Q.eval (x w) := by
  have t := h.tay ι
  refine .trans ?_ (((t.poly P).iff ((t.scale c).mul (t.poly Q))).trans ⟨gen_eq (h.ell.poly P).mero
    fun z => ((h.ell.mero _).comp_analyticAt (g := (c * ·)) (by fun_prop)).mul ((h.ell.poly Q).mero z), (· 0)⟩)
  have (P : Polynomial K) : P.aeval (s ^ 2) = rescale (ι κ) (P.aeval (tay ι x)) := by
    rw [← hs, rescale_eq_sb, rescale_eq_sb, Polynomial.aeval_algHom_apply]
  rw [this, this, ← map_pow, ← hs, rescale_rescale, mul_comm (ι κ), ← rescale_rescale, ← map_mul]
  exact (rescale_injective (by simp [h.ne])).eq_iff

include ha J

theorem exists_Lad_montgomeryCoord_mul_formula {n : ℕ} (hn : n ≠ 0) : ∃ P Q : Polynomial (O K), IsMontgomeryLadderShape n P Q ∧
    ((.X * P : Polynomial (O K)).map (O K).subtype).aeval (s ^ 2) = rescale (n : K) s ^ 2 * (Q.map (O K).subtype).aeval (s ^ 2) ∧
    (∀ u, Near ι x u → Near ι x (n * u)) ∧
    ∀ u, Reg x u → Reg x (n * u) → ι (x u) * P.aeval (ι (x u)) = ι (x (n * u)) * Q.aeval (ι (x u)) := by
  let R := (O K).toSubring.comap ι
  let i : R →+* O K := (ι.comp R.subtype).codRestrict (O K) (·.2)
  obtain ⟨P, Q, l, e⟩ := J.ladder (ι.comp R.subtype) ⟨⟨a, ha⟩, rfl⟩ hn
  have g := (frac_iff h hs ((.X * P : Polynomial R).map R.subtype) (Q.map R.subtype) n).1 (by
    rwa [Polynomial.map_map, Polynomial.map_map, map_natCast])
  have ev (P : Polynomial R) (y) : ι ((P.map R.subtype).eval y) = (P.map i).aeval (ι y) := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
  have v (u) (a : Reg x u) (b : Reg x (n * u)) : ι (x u) * (P.map i).aeval (ι (x u)) = ι (x (n * u)) * (Q.map i).aeval (ι (x u)) := by
    simpa [ev] using congrArg ι (frac_val g (h.an u a) (WeierstrassTaylor.lim (analyticAt_comp_const_mul (h.an _ b)).continuousAt))
  refine ⟨_, _, l.map i, ?_, fun u k => ?_, v⟩
  · rw [← Polynomial.map_X i, ← Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map]; exact e
  have q := norm_aeval (Q := Q.map i) (by simp [l.den0]) k.2
  have r := (reg_scale (Nat.cast_ne_zero.2 hn)).1 (frac_reg g (h.an u k.1) fun e => by simp [← ev, e] at q)
  have e := congrArg norm (v u k.1 r)
  rw [norm_mul, norm_mul, q, mul_one] at e
  refine ⟨r, e ▸ mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) k.2 ?_⟩
  exact (congrArg norm (Polynomial.aeval_algebraMap_apply K (⟨_, k.2.le⟩ : O K) (P.map i))).trans_le (SetLike.coe_mem (p := O K) _)

variable (m : P.Honda.Mixed p 2 K)
include m

theorem Near.mem (k : Near ι x u) {n : ℕ} (hn : ¬ p ∣ n) (t : n * u ∈ Λ.lattice) : u ∈ Λ.lattice := by
  obtain ⟨P, Q, l, -, -, v⟩ := exists_Lad_montgomeryCoord_mul_formula h ha J hs (n := n) (by rintro rfl; simp at hn)
  have q := norm_aeval (Q := P) (by simp [l.num0, Cartier.norm_nat m hn]) k.2
  simpa [q, (h.zero _ (h.reg_mem t)).2 t, h.zero _ k.1] using congrArg norm (v u k.1 (h.reg_mem t))

theorem Near.tor (k : Near ι x u) {n : ℕ} (hn : n ≠ 0) (t : n * u ∈ Λ.lattice) : Tor p Λ u := by
  obtain ⟨e, n, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  obtain ⟨-, -, -, -, v, -⟩ := exists_Lad_montgomeryCoord_mul_formula h ha J hs (left_ne_zero_of_mul hn)
  exact ⟨e, by simpa using (v u k).mem h ha J hs m d (by convert t using 1; push_cast; ring)⟩

theorem exists_honda (odd : p ≠ 2) (cm : Inert p Λ) {W : Subring K} (cl : IsClosed (W : Set K)) (inv : ∀ a ∈ W, ‖a‖ = 1 → a⁻¹ ∈ W)
    (teich : ∀ a, a ^ p ^ 2 = a → a ∈ W) {π l : K⟦X⟧} (πW : π ∈ SeriesWithCoeffIn W) (π0 : constantCoeff π = 0) (hπ : CoeffsBoundedBy₂ ‖(p : K)‖ (π - X ^ p ^ 2))
    (hl : ∀ c : K, .mk (Cartier.typ p fun _ => c) = C c * l) (πl : sb π l = C (p : K) * l) :
    (∃ c : K, ‖c‖ = 1 ∧ sb (C c * l) s ∈ IntegralSeries₂ K ∧ sb (C c * l) s ^ 2 ∈ SeriesWithCoeffIn W) ∧ ∀ u, Tor p Λ u → Near ι x u := by
  obtain ⟨α, D, hα, hD, cm⟩ := cm
  have h2 := norm_two m odd
  have pD : ¬ p ∣ D.natAbs := fun d => hD (by simp [(ZMod.intCast_zmod_eq_zero_iff_dvd D p).2 (Int.natCast_dvd.2 d)])
  have ια : ι α ^ 2 = D := by simpa using congrArg ι hα
  have a1 : ‖ι α‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by
    rw [← norm_pow, ια, ← Cartier.norm_nat m pD, norm_natAbs])
  have act (f) : sb f s ∈ IntegralSeries₂ K → sb (C (ι α) * f) s ∈ IntegralSeries₂ K := by
    obtain ⟨P, Q, c, g⟩ := h.frac (by rintro rfl; simp at a1) cm
    have no (y : ℂ) (y0 : y ≠ 0) (hy : ‖ι y‖ < 1) : (P * Q).eval y ≠ 0 := by
      obtain ⟨u, r, rfl⟩ := h.surj y
      have n : 2 * (α * u) ∉ Λ.lattice := fun t => y0 ((h.zero u r).2 (Near.mem h ha J hs m ⟨r, hy⟩ (n := 2 * D.natAbs)
        (hp.out.not_dvd_mul (mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 odd) pD) (by
          convert zsmul_mem (cm _ t) D.sign using 1
          rw [Nat.cast_mul, ← Int.cast_natCast D.natAbs, ← Int.sign_mul_self, Int.cast_mul, ← hα, zsmul_eq_mul]; ring)))
      have v := frac_val g (h.an u r) (WeierstrassTaylor.lim (analyticAt_comp_const_mul (h.an _ (h.reg_two n))).continuousAt)
      have q : Q.eval (x u) ≠ 0 := fun q => c _ (by simp [v, q]) q
      simpa [v, q, h.zero _ (h.reg_two n)] using fun t => n (two_mul (α * u) ▸ add_mem t t)
    refine J.smul_mem h2 a1 (by simpa using c 0) (fun y y0 hy => ?_) ((frac_iff h hs P Q α).2 g)
    rw [← mul_ne_zero_iff, ← Polynomial.eval_mul, ← Polynomial.map_mul]
    intro e
    obtain ⟨y, rfl⟩ := (IsAlgClosed.splits (P * Q)).mem_range_of_isRoot
      (fun e => no p (mod_cast hp.out.ne_zero) (by simpa using m.lt) (by simp [e])) e
    rw [Polynomial.eval_map_apply, _root_.map_eq_zero] at e
    exact no y (by simpa using y0) hy e
  obtain ⟨P, Q, L, e, -, v⟩ := exists_Lad_montgomeryCoord_mul_formula h ha J hs hp.out.ne_zero
  obtain ⟨⟨c, c1, hc⟩, r, sat⟩ := J.euler_formalGroup_honda h2 ha m odd ια hD act L e
  refine ⟨⟨c, c1, hl c ▸ hc, ?_⟩, ?_⟩
  · refine descent odd m.lt cl inv teich (hl c ▸ hc) (by simp [J.zero]) (by simpa [← hl, J.one, Cartier.pTypical_one]) πW π0 hπ L r ?_
    have e := congrArg (sb (C c * l)) e
    rw [map_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, map_pow, map_pow] at e
    rw [e, map_pow, rescale_eq_sb, substitution_substitution, substitution_substitution]
    congr 2
    exact sb_congr_of_derivative_eq _ (by simp [πl, substitution_X, mul_left_comm])
  · rintro u ⟨n, t⟩
    induction n generalizing u with
    | zero => rw [pow_zero, one_mul] at t; exact ⟨h.reg_mem t, by simp [(h.zero _ (h.reg_mem t)).2 t]⟩
    | succ n ih =>
      have r := h.reg_odd (z := u) ((hp.out.odd_of_ne_two odd).pow (n := n + 1)) (by simpa)
      have k := ih (p * u) (by rwa [← mul_assoc])
      exact ⟨r, sat _ _ (v u r k.1) k.2⟩

end ArtinSoluble.L.Op.EllipticFunctions.Ser
