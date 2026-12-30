import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.HondaModule.VectorSpaceCover
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Loc.Curve
open C.Rec C.Rec.Tower₄ Std
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (IntegralType lg)
variable {p : ℕ} [hp : Fact p.Prime] (𝔈 : Curve p) (s t : Bool)

theorem quasiLog_eq_hondaQuasiLog (x : 𝔈.X) : 𝔈.q s x = HondaQuasiLog (frobeniusZPow p (rot s) (co 𝔈.D x ())) := (𝔈.q_eq s x).trans (hasSum_T _ s x).tsum_eq

theorem exists_toPt : ∃ e : 𝔈.X ≃ₗ[Q2 p] Pt p, ∀ x, (e x).c = co 𝔈.D x () := by
  let f (x : 𝔈.X) : Pt p := ⟨_, co_lt 𝔈.D x ()⟩
  have h s x : ql s (f x) = 𝔈.q s x := (𝔈.quasiLog_eq_hondaQuasiLog s x).symm
  exact ⟨.ofBijective ⟨⟨f, fun x y => eq_of_quasiLog_eq fun s => by simp only [map_add, h]⟩,
    fun k x => eq_of_quasiLog_eq fun s => by simp only [quasiLog_smul, h, 𝔈.q_smul, RingHom.id_apply]⟩
    ⟨fun x y e => co_inj (D := 𝔈.D) (funext fun _ => congrArg IntegralType.Pt.c e),
      fun y => (co_surj 𝔈.D fun _ => y.lt).imp fun _ e => IntegralType.Pt.ext (congrFun e ())⟩, fun _ => rfl⟩

def toPt : 𝔈.X ≃ₗ[Q2 p] Pt p := 𝔈.exists_toPt.choose

theorem c_toPt (x : 𝔈.X) : (𝔈.toPt x).c = co 𝔈.D x () := 𝔈.exists_toPt.choose_spec x
theorem quasiLog_toPt (x : 𝔈.X) : ql s (𝔈.toPt x) = 𝔈.q s x := by rw [quasiLog_eq_Lg, c_toPt, quasiLog_eq_hondaQuasiLog]
theorem norm_toPt (x : 𝔈.X) : ‖𝔈.toPt x‖ = 𝔈.D.rad x := by rw [rad_unit, ← c_toPt]; rfl
theorem rad_smul_rpow {k : Q2 p} (h : k ≠ 0) (x : 𝔈.X) : 𝔈.D.rad (k • x) = 𝔈.D.rad x ^ (‖k‖⁻¹ ^ 2) := by
  rw [← norm_toPt, map_smul, norm_qsmul h, norm_toPt]
theorem ξ_ne : 𝔈.ξ s ≠ 0 := fun h => one_ne_zero ((𝔈.zeros s).inj (by simp only [h, smul_zero]))

theorem exists_near_ξ (x : 𝔈.X) : ∃ k : Q2 p, 𝔈.D.rad (k • 𝔈.ξ s) ≤ 𝔈.D.rad x ∧ 𝔈.D.rad (x - k • 𝔈.ξ s) ^ p ^ rot s ≤ ‖𝔈.q s x‖ := by
  simpa only [← map_smul, ← map_sub, norm_toPt, quasiLog_toPt] using
    exists_approx (s := s) (𝔈.toPt.map_ne_zero_iff.2 (𝔈.ξ_ne s)) (by simpa [quasiLog_toPt] using (𝔈.zeros s).zero () 1) (𝔈.toPt x)

theorem hasSum_q (x : 𝔈.X) : HasSum (fun i : ℤ => (p : ℂ_[p]) ^ (-i) * 𝔈.D.T x () (ppow p (rot s + 2 * i))) (𝔈.q s x) :=
  𝔈.quasiLog_eq_hondaQuasiLog s x ▸ hasSum_T _ s x
theorem q_mem : ⇑(𝔈.q s) ∈ 𝔈.D.hol := (𝔈.zeros s).mem ()
theorem ext_q {x y : 𝔈.X} (h : ∀ s, 𝔈.q s x = 𝔈.q s y) : x = y := 𝔈.toPt.injective (eq_of_quasiLog_eq (by simpa only [quasiLog_toPt]))
theorem q_ξ_eq_zero : 𝔈.q t (𝔈.ξ s) = 0 ↔ t = s := by
  have z : 𝔈.q s (𝔈.ξ s) = 0 := by simpa using (𝔈.zeros s).zero () 1
  refine ⟨fun h => by_contra fun ne => 𝔈.ξ_ne s (𝔈.ext_q fun u => ?_), (· ▸ z)⟩
  cases s <;> cases t <;> cases u <;> simp_all
theorem per_ne_zero : 𝔈.per s t ≠ 0 := by cases s <;> cases t <;> simp [per, q_ξ_eq_zero, hp.1.ne_zero]
theorem per_mul_per : 𝔈.per s t * 𝔈.per (!s) t = ((p : ℂ_[p]) ^ rot t)⁻¹ := by
  have a : 𝔈.q true (𝔈.ξ false) ≠ 0 := by simp [q_ξ_eq_zero]
  have b : 𝔈.q false (𝔈.ξ true) ≠ 0 := by simp [q_ξ_eq_zero]
  cases s <;> cases t <;> simp [per] <;> field_simp
theorem coord_smul_ξ (k : Q2 p) : 𝔈.coord s t (k • 𝔈.ξ s) = if t = s then 0 else e2 t k := by
  rw [coord, 𝔈.q_smul, per]
  split_ifs with h
  · rw [(𝔈.q_ξ_eq_zero s t).2 h]; ring
  · have := mt (𝔈.q_ξ_eq_zero s t).1 h; field_simp
theorem padicLog_E_eq_sum_coord_mul_coord (x y : 𝔈.X) : P.padicLogarithm (𝔈.E x y) = ∑ t, 𝔈.coord s t x * 𝔈.coord (!s) t y :=
  (𝔈.log_E x y).trans (Finset.sum_congr rfl fun t _ => by rw [div_eq_mul_inv, ← 𝔈.per_mul_per s, coord, coord]; ring)
theorem T_teich {k : Q2 p} (h : k ^ p ^ 2 = k) (x : 𝔈.X) : 𝔈.D.T (k • x) () 1 = unramifiedQuadraticInclusion k * 𝔈.D.T x () 1 := by
  obtain ⟨a, rfl⟩ := exists_zq_eq_of_norm_le_one (digit_le h)
  have ha : a ^ p ^ 2 = a := zq_injective (by rwa [map_pow])
  rw [show (1 : PInvertedNaturals p) = ppow p 0 from Subtype.ext (zpow_zero _).symm, T_eq, T_eq, ← c_toPt, ← c_toPt, map_smul, cast_smul_compat,
    IntegralType.Pt.c_teich _ _ ha, map_mul, map_mul]
  exact congrArg (· * _) ((red_spec a true 0).2.2 ha)

structure IsHondaProjection (y : 𝔈.X → ℂ_[p]) : Prop where
  mem : y ∈ 𝔈.D.holIn (W2 p)
  near : ∀ x, ‖y x - 𝔈.D.T x () (ppow p (rot s))‖ ≤ (p : ℝ)⁻¹
  log : ∀ x, HasSum (fun i : ℕ => y x ^ p ^ (2 * i) / p ^ i) (𝔈.q s x)
  eq_iff : ∀ x x', y x = y x' ↔ ∃ k : Q2 p, ‖k‖ ≤ 1 ∧ x = x' + k • 𝔈.ξ s
  range : Set.range y = {c | ‖c‖ < 1}

theorem _root_.ArtinSoluble.L.Loc.Std.exists_hol_near {ι X : Type} [Fintype ι] {D : Disc p ι X} (n : ℕ) {t : X → TiltCp p} (h : Hol2 D t)
    (lt : ∀ x, ‖t x‖ < 1) : ∃ u : X → (PadicComplexEvaluation p true).Pt, (fun x => (u x).c) ∈ D.holIn (W2 p) ∧
      ∀ x, CongruentModP (t x) (u x).c ∧ ‖HondaQuasiLog (t x) - lg p 2 (u x).c‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  induction n generalizing t with
  | zero => exact ⟨fun x => ⟨_, sharp_lt (lt x) 0⟩, h 0, fun x => ⟨.self (lt x).le, (norm_Lg_sub_lg_le (lt x) (.self (lt x).le)).trans (mixed p).lt.le⟩⟩
  | succ n ih =>
    obtain ⟨u, m, hu⟩ := ih (h.frob (-2)) fun x => norm_frobenius_lt_one (lt x) _
    refine ⟨fun x => (p : Z2 p) • u x, Disc.Approx.mem fun ρ hρ ε hε => ?_, fun x => ⟨?_, ?_⟩⟩
    · have key U : (fun x => (PadicComplexEvaluation p true).ev ![(u x).c, 0] U) ∈ D.holIn (W2 p) := by
        induction U using MvPolynomial.induction_on with
        | C r => simp only [MvPolynomial.eval₂Hom_C]; exact Disc.const_mem (R := W2 p) ⟨r.1, r.2, rfl⟩
        | add U V a b => simp only [map_add]; exact add_mem a b
        | mul_X U i a => simp only [map_mul, MvPolynomial.eval₂Hom_X']; exact mul_mem a (by fin_cases i; exacts [m, zero_mem _])
      obtain ⟨r, r1, hr⟩ := Disc.exists_bound_lt (x₀ := D.nonempty.some) (Disc.holIn_mono IsRingOfIntegersOfClosed.le m) (u _).lt hρ
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε r1
      refine ⟨_, key (P.Honda.pol p 2 (p : Z2 p) n), fun x hx => ?_⟩
      have r0 := (norm_nonneg _).trans (hr x hx)
      exact (((PadicComplexEvaluation p true).law_spec (y := 0) _ r1 (hr x hx) (by simpa)).2 n).trans ((pow_le_pow_of_le_one r0 r1.le (by omega)).trans hn.le)
    · simpa [frobenius_pow_prime_pow] using ((hu x).1.pow (p ^ 2)).right ((norm_sub_rev _ _).trans_le (u x).c_p)
    · rw [(mixed p).hondaLog_p_smul, show HondaQuasiLog (t x) = p * HondaQuasiLog (frobeniusZPow p (-2) (t x)) by simpa using Lg_frobenius_even 1 (frobeniusZPow p (-2) (t x)), ← mul_sub, pow_succ']
      exact norm_mul_le_of_le le_rfl (hu x).2

theorem exists_isHonda : ∃ y, 𝔈.IsHondaProjection s y := by
  have M := mixed p
  let t x := frobeniusZPow p (rot s) (co 𝔈.D x ())
  have lt x : ‖t x‖ < 1 := norm_frobenius_lt_one (co_lt _ _ _) _
  have clt {x u} (h : CongruentModP (t x) u) : ‖u‖ < 1 := M.near_lt (sharp_lt (lt x) 0) ((norm_sub_rev _ _).trans_le h.2)
  have (x : 𝔈.X) : ∃ u, CongruentModP (t x) u ∧ lg p 2 u = 𝔈.q s x := by
    obtain ⟨u, a, b⟩ := M.exists_hondaLog_eq (sharp_lt (lt x) 0) ((norm_sub_rev _ _).trans_le (norm_Lg_sub_lg_le (lt x) (.self (lt x).le)))
    exact ⟨u, ⟨(lt x).le, (norm_sub_rev _ _).trans_le a⟩, b.trans (𝔈.quasiLog_eq_hondaQuasiLog s x).symm⟩
  choose y c l using this
  have iso {x u} (h : CongruentModP (t x) u) : ‖y x - u‖ = ‖𝔈.q s x - lg p 2 u‖ := by
    rw [← l]
    by_cases e : y x = u
    · simp [e]
    exact (neq ((M.norm_hondaLog_sub_sub_le (clt (c x)) (clt h) ((((c x).sub h).le_iff le_rfl).1 (by simp))).trans_lt
      (mul_lt_of_lt_one_left (norm_sub_pos_iff.2 e) M.lt))).symm
  have uniq {x u} (h : CongruentModP (t x) u) (e : 𝔈.q s x = lg p 2 u) : y x = u := by simpa [e, sub_eq_zero] using iso h
  have ker (k : Q2 p) x : ‖t (x + k • 𝔈.ξ s) - t x‖ ≤ ‖(p : ℂ_[p])‖ ↔ ‖k‖ ≤ 1 := by
    rcases eq_or_ne k 0 with rfl | k0
    · simp
    have e : 𝔈.D.rad (𝔈.ξ s) = r₁ p ^ p ^ (2 - rot s) := (pow_left_inj₀ (norm_nonneg _) (pow_pos r₁_pos _).le q1_pos.ne').1
      ((𝔈.rad_ξ s).trans (by rw [pow_right_comm, r₁_pow, np]))
    simp only [t]
    rw [← map_sub, norm_frobeniusIterate, ← c_toPt, ← c_toPt, IntegralType.Pt.norm_sub, ← map_sub, add_sub_cancel_left, norm_c, norm_toPt, 𝔈.rad_smul_rpow k0, e,
      ← Real.rpow_natCast (r₁ p), ← Real.rpow_mul r₁_pos.le, ← Real.rpow_mul r₁_pos.le, ← r₁_rpow, r₁_le_iff,
      show ((p ^ (2 - rot s) : ℕ) * ‖k‖⁻¹ ^ 2 * p ^ (rot s : ℤ) : ℝ) = (p * ‖k‖⁻¹) ^ 2 by cases s <;> simp <;> ring]
    have p0 := pR0 (p := p)
    refine ⟨fun h => le_of_not_gt fun g => ?_, fun h => (sub_le_self _ zero_le_one).trans
      (pow_le_pow_left₀ p0.le (le_mul_of_one_le_right p0.le ((one_le_inv₀ (norm_pos_iff.2 k0)).2 h)) 2)⟩
    have : ‖k⁻¹‖ ≤ ‖(p : Q2 p)‖ := (U2 p).max _ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ g)
    rw [LF.norm_p p, norm_inv, ← one_div (p : ℝ), le_div_iff₀' p0] at this
    linarith [pow_le_one₀ (n := 2) (by positivity) this, four (p := p)]
  refine ⟨y, Disc.Approx.mem fun ρ _ ε hε => ?_, fun x => by rw [T_eq, norm_sub_rev, ← np]; exact (c x).2,
    fun x => by simpa only [pow_mul, l] using M.hasSum (clt (c x)), fun x x' => ⟨fun e => ?_, ?_⟩, Set.ext fun w => ⟨?_, fun hw => ?_⟩⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε M.lt
    obtain ⟨u, m, hu⟩ := exists_hol_near (t := t) n ((Hol2.coord ()).frob _) lt
    exact ⟨_, m, fun x _ => by rw [iso (hu x).1, quasiLog_eq_hondaQuasiLog]; exact (hu x).2.trans hn.le⟩
  · obtain ⟨k, -, hk⟩ := 𝔈.exists_near_ξ s (x - x')
    rw [map_sub, ← l, ← l, e, sub_self, norm_zero, ← norm_toPt] at hk
    have := (pow_eq_zero_iff P.Honda.q_ne).1 (hk.antisymm (by positivity))
    rw [norm_eq_zero, 𝔈.toPt.map_eq_zero_iff, sub_sub, sub_eq_zero] at this
    exact ⟨k, (ker k x').1 (this ▸ (c x).dist (e ▸ c x')), this⟩
  · rintro ⟨k, hk, rfl⟩
    exact uniq ((c x').left ((ker k x').2 hk)) (by rw [l, map_add, 𝔈.q_smul, (𝔈.q_ξ_eq_zero s s).2 rfl]; ring)
  · rintro ⟨x, rfl⟩; exact clt (c x)
  · obtain ⟨u, u1, a, b⟩ := exists_lift (p := p) hw
    obtain ⟨x, hx⟩ := co_surj 𝔈.D fun _ => norm_frobenius_lt_one u1 (-rot s)
    obtain rfl : t x = u := by simp [t, hx]
    exact ⟨x, uniq a ((𝔈.quasiLog_eq_hondaQuasiLog s x).trans b)⟩

end ArtinSoluble.L.Loc.Curve
