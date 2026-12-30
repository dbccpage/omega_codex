import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.HondaModule.VectorSpaceCover
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.ArtinHasse
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
namespace ArtinSoluble.L.Loc.Std
open Filter Topology Function C.Rec C.Rec.Tower₄
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed exists_lim_pow q_ne IntegralType lg)
variable {p : ℕ} [hp : Fact p.Prime] (x y : Pt p)
open ArtinHasse₂

def cross (k : ℤ) : TiltCp p := frobeniusZPow p k x.c * frobeniusZPow p (-k) y.c

def weil : TiltCp p := ∏' k, ah (cross x y k)

theorem cross_neg (k : ℤ) : cross x y (-k) = cross y x k := by rw [cross, cross, neg_neg, mul_comm]

theorem cross_nat (n : ℕ) : ‖cross x y n‖ ≤ ‖x‖ ^ p ^ n := nmul' (by rw [frobeniusIterate_natCast, norm_pow]; rfl) (norm_frobenius_lt_one y.lt _).le

theorem cross_le {r : ℝ} (h : ‖x‖ ≤ r) (h' : ‖y‖ ≤ r) (r1 : r < 1) (k : ℤ) {N : ℕ} (hN : N ≤ k.natAbs + 1) : ‖cross x y k‖ ≤ r ^ N := by
  have key (x y : Pt p) (h : ‖x‖ ≤ r) : ‖cross x y k.natAbs‖ ≤ r ^ N := (cross_nat _ _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) h _).trans
    (pow_le_pow_of_le_one ((norm_nonneg _).trans h) r1.le (hN.trans (Nat.lt_pow_self hp.1.one_lt))))
  rcases k.natAbs_eq with e | e <;> rw [e]
  exacts [key x y h, cross_neg x y _ ▸ key y x h']

theorem cross_lt (k : ℤ) : ‖cross x y k‖ < 1 := (nmul' le_rfl (norm_frobenius_lt_one y.lt _).le).trans_lt (norm_frobenius_lt_one x.lt _)

theorem weil_spec : ‖weil x y - 1‖ < 1 ∧ HasSum (fun k => Lam (cross x y k)) (teichmullerLog (weil x y)) ∧
    ∀ (s : Finset ℤ) (ε : ℝ), (∀ k ∉ s, ‖cross x y k‖ ≤ ε) → ‖weil x y - ∏ k ∈ s, ah (cross x y k)‖ ≤ ε := by
  have r1 : max ‖x‖ ‖y‖ < 1 := max_lt x.lt y.lt
  have B k N h := (artinHasse_hasSum_and_norm_sub_le (cross_lt x y k)).1.trans (cross_le x y (le_max_left _ _) (le_max_right _ _) r1 k (N := N) h)
  have G := summable_geometric_of_lt_one (by positivity) r1
  obtain ⟨a, b, c⟩ := tprod_spec (by positivity) r1 (fun k => (B k 1 (by omega)).trans (pow_one _).le)
    (.of_nat_of_neg (G.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => B _ _ (by omega))
      (G.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => B _ _ (by omega)))
  exact ⟨a.trans_lt r1, b.congr_fun fun k => (teichmullerLog_artinHasse (cross_lt x y k)).symm, fun s ε h =>
    c s ε (s.exists_notMem.elim fun k hk => (norm_nonneg _).trans (h k hk)) fun k hk => (artinHasse_hasSum_and_norm_sub_le (cross_lt x y k)).1.trans (h k hk)⟩

theorem weil_comm : weil x y = weil y x := by rw [weil, ← (Equiv.neg ℤ).tprod_eq]; simp only [Equiv.neg_apply, cross_neg, weil]

@[simp] theorem weil_zero : weil x 0 = 1 := by simpa [cross, sub_eq_zero] using (weil_spec x 0).2.2 ∅ 0

theorem padicLog_sharp_weilPairing_eq_sum : P.padicLogarithm (sharp (weil x y)) = ∑ s, ql s x * ql s y / p ^ rot s := by
  have : NonarchimedeanRing ℂ_[p] := { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  let f (k : ℤ × ℤ) := (p : ℂ_[p]) ^ (-k.2) * sharp (frobeniusZPow p k.2 (cross x y k.1))
  let e (s : Bool) (i : ℤ × ℤ) : ℤ × ℤ := (i.1 - i.2, rot s + i.1 + i.2)
  have H s : HasSum (f ∘ e s) (ql s x * ql s y / p ^ rot s) := by
    have := ((hasSum_hondaQuasiLog (norm_frobenius_lt_one x.lt (rot s))).mul_of_nonarchimedean (hasSum_hondaQuasiLog (norm_frobenius_lt_one y.lt (rot s)))).div_const ((p : ℂ_[p]) ^ rot s)
    rw [quasiLog_eq_Lg, quasiLog_eq_Lg]
    exact this.congr_fun fun i => by
      simp only [comp, f, e, cross, map_mul, frobenius_frobenius, zpow_neg, zpow_add₀ (mixed p).ne, zpow_natCast]; ring_nf
  have b : Bijective (Sum.elim (e true) (e false)) := ⟨by rintro (a | a) (b | b) <;> simp [e, Prod.ext_iff] <;> omega, fun k => by
    obtain ⟨i, h | h⟩ := Int.even_or_odd' (k.1 + k.2)
    exacts [⟨.inl (i, i - k.1), by simp [e, Prod.ext_iff]; omega⟩, ⟨.inr (i, i - k.1), by simp [e, Prod.ext_iff]; omega⟩]⟩
  have : HasSum f _ := (Equiv.ofBijective _ b).hasSum_iff.1 (HasSum.sum (f := f ∘ Sum.elim (e true) (e false)) (H true) (H false))
  rw [Fintype.sum_bool]
  exact (weil_spec x y).2.1.unique (this.prod_fiberwise fun k => by dsimp only [f]; exact hasSum_Lam (cross_lt x y k))

section
variable {ι X : Type} [Fintype ι] {D : Disc p ι X} {t : X → TiltCp p}

theorem Hol2.ah (h : Hol2 D t) (lt : ∀ x, ‖t x‖ < 1) : Hol2 D fun x => ah (t x) := .of_approx fun ρ hρ ε hε => by
  obtain ⟨r, -, r1, hr⟩ := h.hol.bound lt hρ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε r1
  obtain ⟨P, hP⟩ := artinHasse_approx_polynomial p n
  refine ⟨_, ?_, fun x hx => (hP _ (lt x)).trans ((pow_le_pow_left₀ (norm_nonneg _) (hr x hx) n).trans hn.le)⟩
  clear hP
  induction P using Polynomial.induction_on with
  | C a => simpa using Hol2.const (D := D) a
  | add P Q a b => simpa only [map_add] using a.add b
  | monomial n a k => simpa [pow_succ, mul_assoc] using k.mul h
end

theorem hol_weil : Hol2 ((disc p).prod (disc p)) fun x => weil x.1 x.2 := .of_approx fun ρ hρ ε hε => by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ
  refine ⟨fun x => ∏ k ∈ Finset.Icc (-n : ℤ) n, ah (cross x.1 x.2 k), ?_, fun ⟨x, y⟩ h => (weil_spec _ _).2.2 _ _ fun k hk =>
    (cross_le x y ?_ ?_ hρ k (by simp at hk; omega)).trans hn.le⟩
  · rw [← Finset.prod_fn]
    exact Finset.prod_induction _ (Hol2 _) (fun _ _ => .mul) (by simpa [Pi.one_def] using Hol2.const (D := (disc p).prod (disc p)) 1)
      fun k _ => ((hol_fst.frob k).mul (hol_snd.frob (-k))).ah fun x => cross_lt _ _ _
  · simpa [co_prod, norm_c] using (co_le _ (.inl ())).trans h
  · simpa [co_prod, norm_c] using (co_le _ (.inr ())).trans h

theorem weil_mem : (fun y => sharp (weil x y)) ∈ (disc p).hol :=
  (Disc.IsMor.prod (E := disc p) (φ := fun _ => x) (fun _ _ => Disc.const_mem (Subring.mem_top _)) Disc.isMor_id).comp_mem (Disc.mem_hol (hol_weil 0))

theorem weil_unit : ‖sharp (weil x y) - 1‖ < 1 := sharp_unit (weil_spec x y).1

theorem weil_add (x x' y : Pt p) : sharp (weil (x + x') y) = sharp (weil x y) * sharp (weil x' y) := by
  refine congrFun (eq_of_plog_eq_of_apply_eq (weil_mem _) (mul_mem (weil_mem x) (weil_mem x')) (weil_unit _) (fun y => ?_) (fun y => ?_) 0 (by simp)) y
  · simpa only [mul_one, Pi.mul_apply] using (norm_mul_sub_mul_le (unit_norm (weil_unit x y)).le norm_one.le (le_max_left _ _) (le_max_right _ _)).trans_lt
      (max_lt (weil_unit x y) (weil_unit x' y))
  · rw [Pi.mul_apply, MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt (weil_unit _ _) (weil_unit _ _)]
    simp only [padicLog_sharp_weilPairing_eq_sum, map_add, add_mul, add_div, Finset.sum_add_distrib]

theorem weil_smul (k : Q2 p) (x y : Pt p) : sharp (weil (k • x) y) = sharp (weil x (k • y)) := by
  refine congrFun (eq_of_plog_eq_of_apply_eq (weil_mem _) (((smul_mor k).mono le_top).comp_mem (weil_mem x)) (weil_unit _)
    (fun y => weil_unit _ _) (fun y => ?_) 0 (by simp)) y
  simp only [comp, padicLog_sharp_weilPairing_eq_sum, quasiLog_smul, Fintype.sum_bool]; ring

variable {x y}

theorem r₁_anti {a b : ℕ} (h : a ≤ b) : r₁ p ^ b ≤ r₁ p ^ a := pow_le_pow_of_le_one r₁_pos.le r₁_lt.le h

theorem weil_lead (hx : ‖x‖ ≤ r₁ p) (hy : ‖y‖ ≤ r₁ p) : ‖weil x (frob 1 y) - 1‖ ≤ r₁ p ^ (p + 1) ∧
    ‖weil x (frob 1 y) - 1 - (x.c * y.c ^ p + x.c ^ p * y.c)‖ ≤ r₁ p ^ (p + 2) := by
  have p2 := hp.1.two_le
  have r0 := r₁_pos (p := p)
  have A := (weil_spec x (frob 1 y)).2.2 {0, 1} (r₁ p ^ (p + 2)) fun k hk => by
    have key {x : Pt p} (hx : ‖x‖ ≤ r₁ p) {l : ℤ} (h : 2 ≤ l) : ‖frobeniusZPow p l x.c‖ ≤ r₁ p ^ (p + 2) := by
      lift l to ℕ using by omega
      rw [frobeniusIterate_natCast, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (r₁_anti (le_trans (by nlinarith) (Nat.pow_le_pow_right hp.1.pos (i := 2) (by omega))))
    simp only [cross, frob, frobenius_frobenius]
    rcases (by simp at hk; omega : 2 ≤ k ∨ 2 ≤ -k + 1) with h | h
    exacts [nmul' (key hx h) (norm_frobenius_lt_one y.lt _).le, nmul (norm_frobenius_lt_one x.lt _).le (key hy h)]
  rw [Finset.prod_pair zero_ne_one] at A
  conv at A => enter [1, 1, 2]; simp only [cross, frob, frobenius_frobenius]; simp [frobenius_one_eq_pow]
  have a : ‖x.c * y.c ^ p‖ ≤ r₁ p ^ (p + 1) := by rw [norm_mul, norm_pow, pow_succ', norm_c, norm_c]; gcongr
  have b : ‖x.c ^ p * y.c‖ ≤ r₁ p ^ (p + 1) := by rw [norm_mul, norm_pow, pow_succ, norm_c, norm_c]; gcongr
  generalize x.c * y.c ^ p = u, x.c ^ p * y.c = v at *
  have l : r₁ p ^ (p + 1) < 1 := pow_lt_one₀ r0.le r₁_lt (by omega)
  have m {u v : TiltCp p} (a : ‖u‖ ≤ r₁ p ^ (p + 1)) (b : ‖v‖ ≤ r₁ p ^ (p + 1)) : ‖u * v‖ ≤ r₁ p ^ (p + 2) :=
    (norm_mul_le_of_le a b).trans (by rw [← pow_add]; exact r₁_anti (by omega))
  have n {u : TiltCp p} (a : ‖u‖ ≤ r₁ p ^ (p + 1)) : _ ≤ r₁ p ^ (p + 2) := (norm_artinHasse_sub_one_add_le (a.trans_lt l)).trans (by rw [sq, ← norm_mul]; exact m a a)
  have := norm_add_le_of_le_ultrametric₄ (norm_sub_le_trans_ultrametric₂ A (norm_mul_sub_mul_le (nle ((artinHasse_hasSum_and_norm_sub_le (a.trans_lt l)).1.trans (a.trans l.le)) norm_one.le)
    (norm_add_le_of_le_ultrametric₄ norm_one.le (b.trans l.le)) (n a) (n b))) (m a b)
  rw [show _ + u * v = weil x (frob 1 y) - 1 - (u + v) by ring] at this
  exact ⟨nle (this.trans (r₁_anti (by omega))) (norm_add_le_of_le_ultrametric₄ a b), this⟩

theorem weil_ne_one (odd : p ≠ 2) (hy : ‖y‖ = r₁ p) : ∃ a : Z2 p, sharp (weil (a • y) (frob 1 y)) ≠ 1 := by
  have p3 : 3 ≤ p := by have := hp.1.two_le; omega
  by_contra! h
  have key (t : Z2 p) (ht : t ^ p ^ 2 = t) : ‖(red t + red t ^ p) * y.c ^ (p + 1)‖ ≤ r₁ p ^ (p + 2) := by
    have c := CongruentModP.self (unit_norm (weil_spec (t • y) (frob 1 y)).1).le
    rw [h] at c
    have := norm_sub_le_of_le_ultrametric₂ ((c.dist .one).trans (r₁_pow.ge.trans (r₁_anti (a := p + 2) (by nlinarith [q1_succ (p := p)]))))
      (weil_lead ((y.smul_le t).trans hy.le) hy.le).2
    rw [sub_sub_cancel, IntegralType.Pt.c_teich _ _ ht] at this
    exact le_of_eq_of_le (congrArg _ (by rw [show (TiltEvaluation p).τ t = red t from rfl]; ring)) this
  have two : ‖(2 : TiltCp p)‖ = 1 := norm_eq_one_of_mem_Fb (ofNat_mem _ 2) (Ring.two_ne_zero (by rwa [ringChar.eq (TiltCp p) p]))
  have := key 1 (one_pow _)
  rw [map_one, one_pow, one_add_one_eq_two, norm_mul, two, one_mul, norm_pow, norm_c, hy] at this
  exact this.not_gt (pow_lt_pow_right_of_lt_one₀ r₁_pos r₁_lt (by omega))

theorem exists_dual (odd : p ≠ 2) (z : P.Roots p) : ∃ ξ : Bool → Pt p, (∀ s, ql s (ξ s) = 0) ∧ (∀ s, ‖ξ s‖ = r₁ p ^ p ^ (2 - rot s)) ∧
    ∀ k : Q2 p, sharp (weil (k • ξ true) (ξ false)) = psi z k := by
  obtain ⟨y, hy, y0⟩ : ∃ y : Pt p, ‖y‖ = r₁ p ∧ ql true y = 0 := (exists_zero p).elim fun y h => ⟨⟨y, h.1 ▸ r₁_lt⟩, h⟩
  have y1 : ql false (frob 1 y) = 0 := by
    have := quasiLog_frob true 1 y
    rw [y0] at this; simpa [quasiLog_eq_Lg, frob] using this
  let ψ : AddChar (Q2 p) ℂ_[p] := ⟨fun k => sharp (weil (k • y) (frob 1 y)), by rw [zero_smul, weil_comm, weil_zero, map_one],
    fun a b => by rw [add_smul, weil_add]⟩
  have p0 := LF.p_ne p (Q2 p)
  have triv (k : Q2 p) (hk : ‖k‖ ≤ ‖(p : Q2 p)‖) : ψ k = 1 := by
    obtain ⟨a, ha⟩ := exists_zq_eq_of_norm_le_one (k := k / (p : Q2 p)) (by rw [norm_div]; exact div_le_one_of_le₀ hk (norm_nonneg _))
    have e : ψ k = sharp (weil (a • y) (frob 1 y)) ^ p := by
      rw [← cast_smul_compat, show k = p • zq a by rw [ha, nsmul_eq_mul, mul_div_cancel₀ _ p0]]; exact ψ.map_nsmul_eq_pow _ _
    have : ‖ψ k - 1‖ ≤ ‖(p : ℂ_[p])‖ := by
      rw [e, ← (((CongruentModP.self (unit_norm (weil_spec _ _).1).le).pow p).sub .one).le_iff le_rfl, ← one_pow (M := TiltCp p) p, ← sub_pow_char,
        norm_pow, ← r₁_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) (weil_lead ((y.smul_le a).trans hy.le) hy.le).1 _).trans ?_
      rw [← pow_mul]; exact r₁_anti (by nlinarith [q1_succ (p := p)])
    rw [← sub_eq_zero, ← norm_eq_zero, ← MultiplicativeGroup.norm_padicLog_eq (this.trans (by
      rw [np, one_div]; exact inv_anti₀ three_pos (by have := hp.1.two_le; norm_cast; omega)))]
    simp [ψ, padicLog_sharp_weilPairing_eq_sum, quasiLog_smul, y0, y1]
  obtain ⟨u, hu, -⟩ := existsUnique_psi z ψ ((tendsto_norm_zero.eventually_le_const (norm_pos_iff.2 p0)).mono triv)
  have u1 : 1 < ‖u‖ := lt_of_not_ge fun h => (weil_ne_one odd hy).elim fun a ha =>
    ha (cast_smul_compat a y ▸ (hu (zq a)).trans (psi_eq_one (nmul (norm_zq_le_one a) h)))
  have u0 : u ≠ 0 := norm_pos_iff.1 (one_pos.trans u1)
  have un : ‖u⁻¹‖ = ‖(p : Q2 p)‖ := by
    refine le_antisymm ((U2 p).max _ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ u1)) (le_of_not_gt fun h => ?_)
    have := triv (u⁻¹ / (p : Q2 p)) ((U2 p).max _ (by rwa [norm_div, div_lt_one (norm_pos_iff.2 p0)]))
    rw [hu, show u⁻¹ / (p : Q2 p) * u = algebraMap ℚ_[p] _ (p : ℚ_[p])⁻¹ by rw [map_inv₀, map_natCast]; field_simp, psi,
      Algebra.trace_algebraMap, finrank_unramifiedQuadratic] at this
    have := (z.ker _).1 (Units.ext (UniformSpace.Completion.coe_injective _ this))
    rw [nsmul_eq_mul, norm_mul, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.1 Nat.prime_two).2 odd), norm_inv, Padic.norm_p,
      inv_inv, one_mul] at this
    exact this.not_gt p1
  refine ⟨fun s => bif s then u⁻¹ • y else frob 1 y, Bool.rec y1 (by simp [quasiLog_smul, y0]), Bool.forall_bool.2 ⟨?_, ?_⟩, fun k => ?_⟩
  · change ‖frobeniusZPow p 1 y.c‖ = _
    simp [frobenius_one_eq_pow, norm_c, hy]
  · change ‖u⁻¹ • y‖ = r₁ p ^ p ^ 2
    rw [norm_qsmul (inv_ne_zero u0), un, LF.norm_p p, inv_inv, hy]; norm_cast
  · simp only [cond, smul_smul]
    exact (hu _).trans (by rw [inv_mul_cancel_right₀ u0])

theorem exists_curve (odd : p ≠ 2) (z : P.Roots p) : ∃ 𝔈 : Curve p, 𝔈.toRoots = z := by
  obtain ⟨ξ, h1, h2, h3⟩ := exists_dual odd z
  exact ⟨{
    toRoots := z, X := Pt p, D := disc p, add_mor, smul_mor, q := ql, q_smul := quasiLog_smul, ξ, E := fun x y => sharp (weil x y)
    T_p x b := by
      obtain ⟨m, n, rfl⟩ := exists_eq_nsmul_ppow_neg b
      simp only [AddChar.map_nsmul_eq_pow, T_eq, co_disc, c_p, map_pow, pow_right_comm _ m]
    rad_add x y := by simpa only [rad_disc] using IsUltrametricDist.norm_add_le_max x y
    rad_smul k x h := by simpa only [rad_disc, one_smul] using norm_smul_mono (l := 1) (h.trans norm_one.ge) x
    q_eq s x := by rw [quasiLog₂, (hasSum_T _ s x).tsum_eq, co_disc]; rfl
    E_mem := hol_weil 0
    E_comm x y := by rw [weil_comm]
    E_zero y := by rw [weil_comm, weil_zero, map_one]
    E_add := weil_add, E_smul := weil_smul, log_E := padicLog_sharp_weilPairing_eq_sum, E_ξ := h3
    zeros s := isZeros (norm_pos_iff.1 (h2 s ▸ pow_pos r₁_pos _)) (h1 s)
    rad_ξ s := by rw [rad_disc, h2, pow_right_comm, r₁_pow, np] }, rfl⟩

end ArtinSoluble.L.Loc.Std
