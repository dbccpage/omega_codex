import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part07
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.TruncatedPolynomials
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.DividedDerivatives.Defs

open Filter Matrix Fintype
open scoped NNReal
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices JetTheory Classical FiniteVariables
open MvPolynomial Vl
open MumfordTateTateForms.AS (hd)
variable {V σ : Type} [Fintype V] [Fintype σ] {K Q : ℕ}
theorem eval_hasseDeriv_eq_sum_box {e : V → ℕ} {g : MvPolynomial V ℤ} (h : ∀ v, g.degreeOf v < e v) (s : V → ℤ) (α : V →₀ ℕ) :
    eval s (hd α g) = ∑ c : ExponentBox₅ e, g.coeff (mon c) * ∏ v, ((c v : ℕ).choose (α v) : ℤ) * s v ^ (c v - α v) := by
  refine Eq.trans ?_ ((box_sum ((aeval s).toLinearMap ∘ₗ (lcoeff _ α).restrictScalars ℤ ∘ₗ (Vl.sh (V := V) (k := ℤ)).toLinearMap) g fun m z =>
    .inl fun v => (monomial_le_degreeOf v (mem_support_iff.2 z)).trans_lt (h v)).symm.trans (Finset.sum_congr rfl fun c _ => ?_))
  · simp [hd, Vl.sh, add_comm]
  · simp [sh_mon, eval_monomial, Finsupp.prod_fintype, Finset.prod_mul_distrib]
abbrev Bk (σ V : Type) (K : ℕ) := σ × (V → Fin (K + 1))
def pol (X : Bk σ V K → ℤ) (p : σ) : MvPolynomial V ℤ := ∑ α, monomial (mon α) (X (p, α))
omit [Fintype σ] in
theorem pol_coeff (X : Bk σ V K → ℤ) (y : Bk σ V K) : (pol X y.1).coeff (mon y.2) = X y := by simp [pol, coeff_sum, coeff_monomial, mon_inj]
omit [Fintype σ] in
theorem pol_deg (X : Bk σ V K → ℤ) (p u) : (pol X p).degreeOf u ≤ K := degreeOf_le_iff.2 fun m h => by
  obtain ⟨α, -, a⟩ := Finset.mem_biUnion.1 (support_sum h)
  exact Finset.mem_singleton.1 (support_monomial_subset a) ▸ Nat.lt_succ_iff.1 (α u).2
abbrev blockSide (Q : ℕ) (y : Bk σ V K) : ℕ := Q ^ (K * (card V * K + 1 - ∑ u, (y.2 u : ℕ)))
theorem sum_le (α : V → Fin (K + 1)) : ∑ u, (α u : ℕ) ≤ card V * K := Finset.sum_le_card_nsmul _ _ _ fun u _ => Nat.lt_succ_iff.1 (α u).2
omit [Fintype σ] in
theorem pow_le_blockSide (h : 0 < Q) (y : Bk σ V K) : Q ^ K ≤ blockSide Q y := Nat.pow_le_pow_right h (Nat.le_mul_of_pos_right _ (by have := sum_le y.2; omega))
theorem inv_le {t x y : ℝ} {r : ℕ} (t0 : 0 < t) (tQ : t ≤ Q) (x0 : 0 ≤ x) (y0 : 0 < y) (h : x * Q ^ r ≤ y) : x / y ≤ t⁻¹ ^ r := by
  rw [inv_pow, div_le_iff₀ y0, le_inv_mul_iff₀' (by positivity)]
  exact le_trans (by gcongr) h
variable {e : Bk σ V K → ℕ} {R : NameSampleSpace → σ → MvPolynomial V ℤ} (i : Indep (fun ω y => coord (blockSide Q y) (e y) ω) R) (ie : Function.Injective e)
  (KQ : K < Q) {t : ℝ} (t0 : 0 < t) (tQ : t ≤ Q)
include i ie KQ t0 tQ
theorem taylorCoefficients_hat (m w : ℕ) [NeZero m] (hm : m ≤ Q ^ w) (hσ : card σ ≤ Q) (hK : 1 + card V + w + 4 ≤ K) : ∃ E : Bk σ V K → NameSampleSpace → ZMod m,
    JetTheory.Unif (fun ω y => E y ω) ∧ pr (fun ω => ∃ y, E y ω ≠ (pol (fun y => iv (coord (blockSide Q y) (e y)) ω) y.1 + R ω y.1).coeff (mon y.2)) ≤ t⁻¹ ^ 4 := by
  have q : 0 < Q := by omega
  have l := pow_le_blockSide (σ := σ) (V := V) (K := K) q
  have : ∀ y : Bk σ V K, NeZero (blockSide Q y) := fun _ => ⟨(pow_pos q _).ne'⟩
  obtain ⟨E, u, a, b⟩ := hats m (unif_coords (fun y => le_trans (Nat.one_lt_pow (by omega) (by omega)) (l y)) fun _ _ z => ie (congrArg Prod.snd z)) i
    fun y => hm.trans ((Nat.pow_le_pow_right q (by omega)).trans (l y))
  refine ⟨_, (ShiftOrder.shift u a fun r y => ((r y.1).coeff (mon y.2) : ℤ)).1, (parts_lemma120 _).trans ((Finset.sum_le_card_nsmul _ _ ((m : ℝ) / Q ^ K) fun y _ =>
    le_trans (Vars.prob_mono₄ fun ω => mt fun z => ?_) ((b y).trans ?_)).trans ?_)⟩
  · rw [MvPolynomial.coeff_add, pol_coeff, Pi.add_apply, z, Int.cast_add]; rfl
  · gcongr; exact_mod_cast l y
  · rw [nsmul_eq_mul, ← mul_div_assoc, Finset.card_univ, card_prod, Fintype.card_fun, Fintype.card_fin]
    refine inv_le t0 tQ (by positivity) (by positivity) ?_
    exact_mod_cast le_trans (by simp only [pow_add, pow_one]; gcongr; exact KQ) (Nat.pow_le_pow_right q hK)
theorem admissible_taylorCoefficients [Nonempty V] (dR : ∀ ω p u, (R ω p).degreeOf u ≤ K) (bR : ∀ ω p α, |(R ω p).coeff α| ≤ Q ^ K) (hK : 1 + card V + 2 + 5 ≤ K) (y : Bk σ V K)
    (hy : ∀ u, y.2 u + 3 ≤ K) {s : V → ℤ} (hs : ∀ u, |s u| ≤ Q) :
    Adm t (blockSide Q y) fun ω => eval s (hd (mon y.2) (pol (fun y => iv (coord (blockSide Q y) (e y)) ω) y.1 + R ω y.1)) := by
  have q : 0 < Q := by omega
  have q1 : (1 : ℤ) ≤ Q := by omega
  have : ∀ y : Bk σ V K, NeZero (blockSide Q y) := fun _ => ⟨(pow_pos q _).ne'⟩
  have h2 : 2 ≤ blockSide Q y := le_trans (Nat.one_lt_pow (by omega) (by omega)) (pow_le_blockSide q y)
  have u := Vars.unif_coord_one h2 (e y)
  let O ω y' := if y' = y then 0 else iv (coord (blockSide Q y') (e y')) ω
  let w (c : V → Fin (K + 1)) := ∏ v, ((c v : ℕ).choose (y.2 v) : ℤ) * s v ^ (c v - y.2 v : ℕ)
  let Y ω := ∑ c, (O ω (y.1, c) + (R ω y.1).coeff (mon c)) * w c
  have iY : Indep (coord (blockSide Q y) (e y)) Y := ((i.symm.mono (funOf_refl _) (Y' := pair _ O) fun _ _ z => Prod.ext (congrFun z y :) (funext fun y' => by
    simp only [O, iv, congrFun z y'])).assoc (indep_of_disjoint (I' := (Finset.univ.erase y).image fun y => nm (blockSide Q y) (e y)) (Vars.dependsOn_coord _ _)
      (fun _ _ z => funext fun y' => if_ctx_congr Iff.rfl (fun _ => rfl) fun n => by
        simp only [iv, coord, z _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨n, Finset.mem_univ _⟩)))])
      (Finset.disjoint_singleton_left.2 fun z => let ⟨_, a, z⟩ := Finset.mem_image.1 z; (Finset.mem_erase.1 a).1 (ie (congrArg Prod.snd z))))).2.mono (funOf_refl _)
    fun _ _ z => by simp only [Y, (Prod.mk.inj z).1, (Prod.mk.inj z).2]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (sum_le y.2)
  have n3 : card V * 3 ≤ n := by
    have := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hy u
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this; omega
  have bY : ∀ ω, |(Y ω : ℝ)| ≤ ((K + 1) ^ card V * (2 * Q ^ (K * n + 2)) : ℤ) := fun ω => by
    rw [← Int.cast_abs, Int.cast_le]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * (Q : ℤ) ^ (K * n + 2)) fun c _ => ?_).trans_eq (by simp))
    by_cases l : ∀ v, (y.2 v : ℕ) ≤ c v
    swap
    · obtain ⟨v, l⟩ := not_forall.1 l
      rw [show w c = 0 from Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Nat.choose_eq_zero_of_lt (not_le.1 l)]), mul_zero, abs_zero]; positivity
    have δ : ∑ v, (y.2 v : ℕ) + ∑ v, (c v - y.2 v : ℕ) = ∑ v, (c v : ℕ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => Nat.add_sub_cancel' (l v)
    have bw : |w c| ≤ Q ^ (2 * ∑ v, (c v - y.2 v : ℕ)) := by
      rw [Finset.abs_prod, pow_mul, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => ?_
      rw [abs_mul, abs_pow, sq, mul_pow, Nat.abs_cast, ← Nat.choose_symm (l v)]
      gcongr
      exacts [by exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by have := (c v).2; omega) _), hs v]
    have z : c ≠ y.2 → ∑ v, (c v - y.2 v : ℕ) ≠ 0 := mt fun z => funext fun v => Fin.ext ((Nat.le_of_sub_eq_zero (Finset.sum_eq_zero_iff.1 z v (Finset.mem_univ v))).antisymm (l v))
    have sc := sum_le c
    have V1 := card_pos (α := V)
    generalize ∑ v, (c v - y.2 v : ℕ) = d at *
    have k : ∀ (a : ℤ) r, |a| ≤ Q ^ r → r + 2 * d ≤ K * n + 2 → |a * w c| ≤ Q ^ (K * n + 2) := fun a r h l => by
      rw [abs_mul]; exact (mul_le_mul h bw (abs_nonneg _) (by positivity)).trans ((pow_add _ _ _).ge.trans (pow_le_pow_right₀ q1 l))
    rw [add_mul, two_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (k _ K (bR _ _ _) (by nlinarith [Nat.mul_le_mul_left K n3]))) 
    unfold O
    split_ifs with r
    · rw [zero_mul, abs_zero]; positivity
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (z fun a => r (a ▸ rfl))
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
      refine k _ (K * n) ?_ (by nlinarith [Nat.mul_le_mul_right d (show 2 ≤ K by omega)])
      rw [iv, Nat.abs_cast, show n = card V * K + 1 - ∑ v, (c v : ℕ) by omega]
      exact_mod_cast (ZMod.val_lt _).le
  have eq : ∀ ω, eval s (hd (mon y.2) (pol (fun y => iv (coord (blockSide Q y) (e y)) ω) y.1 + R ω y.1)) = iv (coord (blockSide Q y) (e y)) ω + Y ω := fun ω => by
    rw [eval_hasseDeriv_eq_sum_box (e := fun _ => K + 1) fun v => Nat.lt_succ_of_le ((degreeOf_add_le _ _ _).trans (max_le (pol_deg _ _ _) (dR _ _ _))), ← sub_eq_iff_eq_add,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single y.2 (fun c _ r => ?_) (by simp)]
    · simp [w, O, pol_coeff]
    · have := pol_coeff (fun y => iv (coord (blockSide Q y) (e y)) ω) (y.1, c)
      simp only [O, MvPolynomial.coeff_add, this, if_neg fun a : (y.1, c) = y => r (congrArg Prod.snd a)]; exact sub_self _
  rw [funext eq]
  refine adm_of_near h2 (ShiftOrder.shift u iY Int.cast).1 (Vars.loc₂ (loc_iv _ _) iY.2.1 (· + ·)) ((JetTheory.prob_wrap_le u iY bY).trans
    (inv_le t0 tQ (by positivity) (by positivity) ?_))
  rw [blockSide, show card V * K + 1 - _ = n + 1 by omega]
  exact_mod_cast le_trans (show _ ≤ Q ^ card V * (Q * Q ^ (K * n + 2)) * Q ^ 5 by gcongr <;> omega) (by
    simp only [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right q (by rw [mul_add]; omega))

end JetModuleSystems.U
