import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.SubstitutionMatrices
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.MonomialMatrices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MvPolynomial hiding funext
open Vl
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open MumfordTateTateForms.AW
section
variable {σ R : Type} [Fintype σ] [CommRing R] {q w ν : ℕ} [hq : Fact q.Prime]
theorem monomialExponent_injective : Function.Injective (Pm.mo : Pm σ q w ν → _) := fun _ _ h => Subtype.ext (funext fun v => Fin.ext (DFunLike.congr_fun h v))
theorem le_wt (s : σ × Fin w → ℕ) (y) : s y ≤ ∑ y : σ × Fin w, q ^ (y.2 : ℕ) * s y :=
  (Nat.le_mul_of_pos_left _ (pow_pos hq.out.pos _)).trans (Finset.single_le_sum (f := fun y : σ × Fin w => q ^ (y.2 : ℕ) * s y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
theorem mem_range_monomialIndex_iff_weight_le {s} : s ∈ Set.range (Pm.mo : Pm σ q w ν → _) ↔ Finsupp.weight (wt q w) s ≤ ν := by
  rw [wt_eq]
  exact ⟨fun ⟨e, h⟩ => h ▸ e.2, fun h => ⟨⟨fun y => ⟨s y, Nat.lt_succ_of_le ((le_wt _ y).trans h)⟩, h⟩, Finsupp.ext fun _ => rfl⟩⟩
theorem weight_monomialIndex_le (e : Pm σ q w ν) : Finsupp.weight (wt q w) e.mo ≤ ν := mem_range_monomialIndex_iff_weight_le.1 ⟨e, rfl⟩
theorem lower_property (e : Pm σ q w ν) (s) (h : s ≤ e.mo) : s ∈ Set.range (Pm.mo : Pm σ q w ν → _) := mem_range_monomialIndex_iff_weight_le.2 (le_trans (by
  simp only [wt_eq]; exact Finset.sum_le_sum fun y _ => Nat.mul_le_mul_left _ (h y)) (weight_monomialIndex_le e))
theorem on_iff {p : Pu w σ R} : SupportedOnMonomials (Pm.mo : Pm σ q w ν → _) p ↔ p ∈ weightedDegreeSubgroup R (wt q w) ν := forall_congr' fun s => by rw [mem_range_monomialIndex_iff_weight_le, ← not_le, not_imp_comm]
theorem on_mo {f : Pu w σ R → Pu w σ R} (h : ∀ p, weightedTotalDegree (wt q w) (f p) ≤ weightedTotalDegree (wt q w) p) (e : Pm σ q w ν) :
    SupportedOnMonomials (Pm.mo : Pm σ q w ν → _) (f (monomial e.mo 1)) := on_iff.2 (mem_weightedDegreeSubgroup.2 ((h _).trans ((mem_weightedDegreeSubgroup.1 (monomial_mem_weightedDegreeSubgroup _ _ _)).trans (weight_monomialIndex_le e))))
theorem matP_eq (τ : Pu w σ R →ₐ[R] Pu w σ R) : matP q ν τ = cy Pm.mo (monomialCoefficientMap₂ R Pm.mo ∘ₗ τ.toLinearMap) := rfl
theorem sum_pow_mul_digit_add_residue (d r : σ × Fin w → ℕ) : ∑ y, q ^ (y.2 : ℕ) * (q ^ (w - 1 - y.2) * d y + r y) = q ^ (w - 1) * ∑ y, d y + ∑ y, q ^ (y.2 : ℕ) * r y := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by rw [← wt_mul (q := q) y, wt]; ring
theorem thin₀ {B B' a g k j : ℕ} (ha : B + B' ≤ a) (hg : g ≤ B') (u : k * a ≤ k * g + j * a) (p : 0 < k) : (k - j : ℝ) * B ≤ j * (B + B' : ℕ) := by
  rcases le_total (k - j : ℝ) 0 with z | z
  · exact (mul_nonpos_of_nonpos_of_nonneg z (Nat.cast_nonneg _)).trans (by positivity)
  have b₁ : k * B ≤ j * a := by linarith [Nat.mul_le_mul_left k ha, Nat.mul_le_mul_left k hg]
  have b₂ : k * a ≤ k * (B + B') + j * a := by linarith [Nat.mul_le_mul_left k hg, Nat.zero_le (k * B)]
  rify at b₁ b₂ p
  refine le_of_mul_le_mul_left ?_ p
  push_cast
  linarith [mul_le_mul_of_nonneg_left b₁ z, mul_le_mul_of_nonneg_left b₂ (Nat.cast_nonneg j)]
theorem thin₂ {a i k B t : ℕ} {ε : ℝ} (ha : 1 / (a + 1 : ℝ) < ε) (z : (a + 2) * i ≤ k) (p : 0 < k) (h : (k - i : ℝ) * B ≤ i * t) : B ≤ ε * t := by
  rify at z p
  have b : (a + 1 : ℝ) * B ≤ t := le_of_mul_le_mul_left (by
    linarith [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg B), mul_le_mul_of_nonneg_right z (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ a + 2 by positivity)]) p
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg t))
  rwa [one_div_mul_eq_div, le_div_iff₀' (by positivity)]
theorem thin₁ {k d N : ℕ} (e : ν = q ^ (w - 1) * k) (hN : N = card σ * w) (l : d + N ≤ k) (p : 0 < k) : (k - (d + N) * N : ℝ) *
    Set.ncard {s : Pm σ q w ν | ν < ∑ y, q ^ (y.2 : ℕ) * s.1 y + q ^ (w - 1) * d} ≤ (d + N) * N * card (Pm σ q w ν) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' l
  have hp : ∀ n, 0 < q ^ n := fun n => pow_pos hq.out.pos n
  have h0 := card_simplex (σ × Fin w) k
  have a := cnt_le (q := q) (w := w) (σ := σ) (k + (d + N))
  rw [← e, ← Nat.card_congr ((Equiv.ofInjective _ (monomialExponent_injective (ν := ν))).trans (Equiv.subtypeEquivRight fun _ => mem_range_monomialIndex_iff_weight_le)), ← hN] at a
  rw [Fintype.card_prod, Fintype.card_fin, ← hN] at h0
  generalize hB : {s : Pm σ q w ν | ν < ∑ y, q ^ (y.2 : ℕ) * s.1 y + q ^ (w - 1) * d} = B
  have wl : ∀ z : {d : σ × Fin w → ℕ // ∑ x, d x ≤ k} × ∀ x : σ × Fin w, Fin (q ^ (w - 1 - x.2)),
      ∑ y, q ^ (y.2 : ℕ) * (q ^ (w - 1 - y.2) * z.1.1 y + z.2 y) + q ^ (w - 1) * d ≤ ν := fun z => by
    have := Finset.sum_le_card_nsmul Finset.univ (fun y : σ × Fin w => q ^ (y.2 : ℕ) * z.2 y) (q ^ (w - 1)) fun y _ => by
      rw [← wt_mul (q := q) y, mul_comm]; exact Nat.mul_le_mul_right _ (z.2 y).2.le
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← hN, smul_eq_mul] at this
    rw [sum_pow_mul_digit_add_residue, e]; nlinarith [Nat.mul_le_mul_left (q ^ (w - 1)) z.1.2]
  have g := Nat.card_le_card_of_injective (β := ↥Bᶜ) (fun z => ⟨⟨fun y => ⟨_, Nat.lt_succ_of_le ((le_wt _ y).trans (le_of_add_le_left (wl z)))⟩,
    le_of_add_le_left (wl z)⟩, hB ▸ (wl z).not_gt⟩) fun z z' h => by
      have h : ∀ y, q ^ (w - 1 - y.2) * z.1.1 y + z.2 y = q ^ (w - 1 - y.2) * z'.1.1 y + z'.2 y := fun y => congrArg (fun s : ↥Bᶜ => (s.1.1 y : ℕ)) h
      have r : ∀ y, z.2 y = z'.2 y := fun y => Fin.ext (by simpa [Nat.mod_eq_of_lt] using congrArg (· % q ^ (w - 1 - y.2)) (h y))
      exact Prod.ext (Subtype.ext (funext fun y => Nat.eq_of_mul_eq_mul_left (hp _) (by have := h y; rwa [r, add_left_inj] at this))) (funext r)
  rw [Nat.card_prod, h0, Nat.card_pi, Nat.card_coe_set_eq] at g
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at g a
  have t := Set.ncard_add_ncard_compl B
  have u : (k + (d + N)) * lv (N + 1) (k + (d + N)) ≤ (k + (d + N)) * lv (N + 1) k + (d + N) * N * lv (N + 1) (k + (d + N)) := by
    rcases N with _ | n
    · simp [lv]
    nlinarith [Nat.mul_le_mul_left (k + (d + (n + 1))) (levelCount_add_le n k (d + (n + 1))), Nat.mul_le_mul_left (d + (n + 1)) (mul_levelCount_le (n + 1) (k + (d + (n + 1))))]
  rw [Nat.card_eq_fintype_card] at t
  have := thin₀ (j := (d + N) * N) (t.trans_le a) g (by linarith [Nat.mul_le_mul_right (∏ x : σ × Fin w, q ^ (w - 1 - x.2)) u]) p
  rwa [t, Nat.cast_mul, Nat.cast_add d] at this
end
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {j : ℕ} {R S : Type} [CommRing R] [CommRing S]
theorem evM_eq : evM v j R = cy Pm.mo (evL R Pm.mo) := Matrix.ext fun s e => (monomialMatrix_eval_apply (mo := Pm.mo) s e).symm
def indexDigit (s : (WindowMonomialIndex v).ι j) (y : c.LevelEntryIndex j × Fin (2 * k)) : ℕ := s.1 y / pw v (2 * k - 1 - y.2) j
def res (s : (WindowMonomialIndex v).ι j) : c.LevelEntryIndex j × Fin (2 * k) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun y => s.1 y % pw v (2 * k - 1 - y.2) j
variable (v j R) in
abbrev digitShift₂ (d : c.LevelEntryIndex j × Fin (2 * k) → ℕ) := MumfordTateTateForms.AW.sh (v j).p.1 (2 * k) R (MumfordTateTateForms.AW.node (v j).p.1 (2 * k) (fun _ d => d) d)
variable (v j R) in
def jetL : Pu (2 * k) (c.LevelEntryIndex j) R →ₗ[R] (WindowMonomialIndex v).ι j → R := .pi fun s => lcoeff R (res s) ∘ₗ (digitShift₂ v j R (indexDigit s)).toLinearMap
theorem jet_eq : jet v j R = cy Pm.mo (jetL v j R) := rfl
theorem eq_of_digit_eq_of_res_eq {s s' : (WindowMonomialIndex v).ι j} (a : indexDigit s = indexDigit s') (b : res s = res s') : s = s' := Subtype.ext (funext fun y => Fin.ext
  ((Nat.div_add_mod _ _).symm.trans ((congrArg₂ (fun a b => pw v (2 * k - 1 - y.2) j * a + b) (congrFun a y) (DFunLike.congr_fun b y)).trans (Nat.div_add_mod _ _))))
theorem res_lt (s : (WindowMonomialIndex v).ι j) (y) : res s y < pw v (2 * k - 1 - y.2) j := Nat.mod_lt _ (pow_pos (v j).p.2.pos _)
theorem weightedSum_eq_digit_add_residue (s : (WindowMonomialIndex v).ι j) : ∑ y, pw v y.2 j * s.1 y = pw v (2 * k - 1) j * ∑ y, indexDigit s y + ∑ y, pw v y.2 j * res s y :=
  Eq.trans (Finset.sum_congr rfl fun _ _ => congrArg (HMul.hMul _) (Nat.div_add_mod _ _).symm) (sum_pow_mul_digit_add_residue (indexDigit s) (res s))
theorem registerCount_ll_tau (c : Rc A 𝕂 k ℛ 𝒞) : IsSmallAgainst c.UU (fun j => card (c.LevelEntryIndex j) * (2 * k)) c.τ :=
  ((c.J_τ' 2).const (card ℛ * card 𝒞 * (2 * k))).mono (.of_forall fun j => by simp; exact le_of_eq (by ring)) (.of_forall fun _ => le_rfl)
theorem thin (h : c.WindowInRange v) (d : ℕ → ℕ) (l : ∀ᶠ j in c.UU, d j * c.τ j ≤ c.sc 2 j) :
    (WindowMonomialIndex v).Lil fun j => Set.ncard {s : (WindowMonomialIndex v).ι j | c.wt (pw v 1) j < ∑ y, pw v y.2 j * s.1 y + pw v (2 * k - 1) j * d j} := ExponentialSizeIndexSets.Lil.iff.2 fun ε e => by
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt e
  filter_upwards [h.wt, l, c.registerCount_ll_tau (2 * (a + 2)), (c.τ_sc 2 (i := 2) (by first | omega | (have := c.lam_ge; omega))).lt] with j w l t u
  generalize hN : card (c.LevelEntryIndex j) * (2 * k) = N at t
  have t' : N ≤ c.τ j := le_trans (N.le_succ.trans (Nat.le_mul_of_pos_left _ (by first | omega | (have := c.lam_ge; omega)))) t
  have z : (a + 2) * ((d j + N) * (N + 1)) ≤ c.sc 2 j := by linarith [Nat.mul_le_mul_left (d j) t, Nat.mul_le_mul t' t]
  have p : 0 < c.sc 2 j := Nat.zero_lt_of_lt u
  have := thin₁ (d := d j) w.2 hN.symm (le_trans ((Nat.le_mul_of_pos_right _ N.succ_pos).trans (Nat.le_mul_of_pos_left _ (by first | omega | (have := c.lam_ge; omega)))) z) p
  rw [abs_of_nonneg (Nat.cast_nonneg _), w.1.trans w.2.symm]
  exact thin₂ ha ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ N.le_succ)).trans z) p (by rw [Nat.cast_mul, Nat.cast_add]; exact this)
theorem rk_add' {K ι : Type} [Field K] [Fintype ι] (A B : Matrix ι ι K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [rank, mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
theorem jetMatrix_quasiInvertible (h : c.WindowInRange v) : IsQuasiIsomorphism₂ (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => jet v j (v j).k := by
  refine IsQuasiIsomorphism₂.iff.2 ⟨.refl _, (thin h (fun j => card (c.LevelEntryIndex j) * (2 * k)) ?_).of_le ?_⟩
  · filter_upwards [c.registerCount_ll_tau.lt, (c.τ_sc 2 (i := 2) (by first | omega | (have := c.lam_ge; omega))).lt] with j a b
    nlinarith
  filter_upwards [h.wt, h.bd, (c.sc_Q 0 (r := 0) (i := 2) (by first | omega | (have := c.lam_ge; omega)) (by have := c.E_pos; omega)).lt] with j w b u
  refine ⟨sub_nonneg.2 (Nat.cast_le.2 (rank_le_card_width _)), ?_⟩
  choose p a a' using fun e : (WindowMonomialIndex v).ι j => grid_onto (q := (v j).p.1) (w := 2 * k) (σ := c.LevelEntryIndex j) (R := (v j).k) (c.sc 2 j) (fun _ d => d)
    ((map_natCast (v j).ρ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (v j).mem))
    (fun _ i l i' l' z => by have := Int.le_of_dvd (by first | omega | (have := c.lam_ge; omega)) z; simp at u; omega) fun d => if d = indexDigit e then monomial (res e) 1 else 0
  let D := Matrix.of fun d e => monomialCoefficientMap₂ _ (Pm.mo : (WindowMonomialIndex v).ι j → _) (p e) d
  have r := rank_cols (1 - jet v j (v j).k * D)ᵀ (fun s => c.wt (pw v 1) j < ∑ y, pw v y.2 j * s.1 y + pw v (2 * k - 1) j * (card (c.LevelEntryIndex j) * (2 * k))) fun e s z => by
    rw [weightedSum_eq_digit_add_residue, w.1, not_lt] at z
    have := (mem_powerIdeal_iff_coeff_eq_zero _).1 (a' e (indexDigit s) (Nat.le_of_mul_le_mul_left (by rw [mul_add]; exact le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) z) (pow_pos (v j).p.2.pos (2 * k - 1)))) _ (res_lt s)
    rw [coeff_sub, sub_eq_zero] at this
    refine sub_eq_zero.2 (Eq.trans ?_ ((congrFun (monomialMatrix_mulVec_coeff monomialExponent_injective (jetL v j _) (on_iff.2 (mem_weightedDegreeSubgroup.2 ((a e).trans w.2.ge)))) s).trans this).symm)
    by_cases z : s = e
    · subst z; rw [if_pos rfl, coeff_monomial, if_pos rfl]; exact one_apply_eq _
    · refine (one_apply_ne z).trans ?_
      split_ifs with y
      exacts [by rw [coeff_monomial, if_neg fun y' => z (eq_of_digit_eq_of_res_eq y y'.symm)], rfl]
  have t := rk_add' (1 - jet v j (v j).k * D) (jet v j (v j).k * D)
  rw [rank_transpose] at r
  rw [sub_add_cancel, rank_one] at t
  have := rank_mul_le_left (jet v j (v j).k) D
  rify at t this
  linarith
theorem gam_unit {K : Type} [Field K] [CharZero K] : IsUnit (gamM v j K) :=
  mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (mulVecLin _)).2 fun y h => by
    obtain ⟨p, o, rfl⟩ := exists_supported_coefficientMap_eq monomialExponent_injective y
    have g := ghostStatement_holds (q := (v j).p.1) (w := 2 * k) (c.LevelEntryIndex j) K
    have h := (monomialMatrix_mulVec_coeff monomialExponent_injective (monomialCoefficientMap₂ K Pm.mo ∘ₗ (gam (v j).p.1 (2 * k) (c.LevelEntryIndex j) K).toLinearMap) o).symm.trans h
    rw [(map_eq_zero_iff _ (g.2.1 fun y z => (mul_eq_zero.1 z).resolve_left (Nat.cast_ne_zero.2 (v j).p.2.ne_zero))).1
      (show gam _ _ _ _ p = 0 from MvPolynomial.ext _ _ fun s => by_contra fun z => by
        obtain ⟨e, rfl⟩ := on_iff.2 (mem_weightedDegreeSubgroup.2 ((g.1 p).trans (mem_weightedDegreeSubgroup.1 (on_iff.1 o)))) s z
        exact z (congrFun h e)), map_zero])
theorem alg (h : c.WindowInRange v) : Alg v where
  ev j R _ a := by
    rw [evM_eq]
    exact ev_unit monomialExponent_injective lower_property fun e y i p l => a i p (by simpa [Rc.wt, pw] using l.trans (Nat.le_of_lt_succ (e.1 y).2))
  jetq := jetMatrix_quasiInvertible h
  jetK := by
    have := (c.g.r.hD v).op (WindowMonomialIndex v) (WindowMonomialIndex v) fun j => jet v j _
    rw [funext fun j => jet_map v j (v j).ρ, funext fun j => jet_map v j (algebraMap (𝓞 (c.F.L j)) (c.F.L j))] at this
    exact (this (jetMatrix_quasiInvertible h)).1
  gam := .of_forall fun _ => gam_unit
  thin := thin h
end Rc
theorem rAlg : PartsDef26 := fun _ _ _ => Rc.alg

end TranscendenceDegreeOne.E
