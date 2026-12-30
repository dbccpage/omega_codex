import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section14.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {k : ℕ} {d σ : Y.Q} {V V' : ValuationSubring T.KK} {C : Subfield L.K}
section
variable {K : Type} [Field K] {f : Cubic K} {x y κ : K} {A : Subfield K}
def sc (f : Cubic K) (κ : K) : Cubic K := ⟨1, f.b - 3 * κ, f.c - 2 * f.b * κ + 3 * κ ^ 2, f.d - f.c * κ + f.b * κ ^ 2 - κ ^ 3⟩
theorem on_sc (h : LiesOnCubicCurve f x y) (κ : K) : LiesOnCubicCurve (sc f κ) (x + κ) y := by
  obtain ⟨a, b, c⟩ := w2_on.1 h
  exact w2_on.2 ⟨rfl, by convert b using 1; simp only [sc, Cubic.discr, a]; ring, by rw [c, sc]; ring⟩
theorem auxFunction_translation_invariant (u w : K) : ph (x + κ) y (u + κ) w = ph x y u w := by simp [ph]
theorem isAlgebraic_of_subfield_le₃ {B : Subfield K} (l : A ≤ B) (h : IsAlgebraic A x) : IsAlgebraic B x := (h.isIntegral.map_of_comp_eq (Subfield.inclusion l) (.id K) rfl).isAlgebraic
theorem exists_subfield_relative_algebraic_closure (A : Subfield K) : ∃ B : Subfield K, (∀ x, x ∈ B ↔ IsAlgebraic A x) ∧ A ≤ B ∧ ∀ x, IsAlgebraic B x → x ∈ B :=
  ⟨(algebraicClosure A K).toSubfield, fun _ => mem_algebraicClosure_iff, fun x h => (algebraicClosure A K).algebraMap_mem ⟨x, h⟩,
    fun x h => mem_algebraicClosure_iff'.2 (isIntegral_trans (A := algebraicClosure A K) x h.isIntegral)⟩
theorem mem_iff_mem_of_on_cubic (hA : ∀ x, IsAlgebraic A x → x ∈ A) (h : LiesOnCubicCurve f x y) (b : f.b ∈ A) (c : f.c ∈ A) (d : f.d ∈ A) : x ∈ A ↔ y ∈ A := by
  have q := (w2_on.1 h).2.2
  refine ⟨fun o => hA y (.of_pow two_pos (isAlgebraic_algebraMap (⟨y ^ 2, q ▸ add_mem (add_mem (add_mem (pow_mem o 3) (mul_mem b (pow_mem o 2))) (mul_mem c o)) d⟩ : A))), fun o => hA x (IsIntegral.isAlgebraic
    ⟨Polynomial.X ^ 3 + Polynomial.C ⟨_, b⟩ * Polynomial.X ^ 2 + Polynomial.C ⟨_, c⟩ * Polynomial.X + Polynomial.C ⟨_, sub_mem d (pow_mem o 2)⟩, by monicity!, ?_⟩)⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  change x ^ 3 + f.b * x ^ 2 + f.c * x + (f.d - y ^ 2) = 0
  rw [q]; ring
theorem linearIndependent_sq_self_one (hA : ∀ x, IsAlgebraic A x → x ∈ A) (n : x ∉ A) : LinearIndependent A ![x ^ 2, x, 1] := Fintype.linearIndependent_iff.2 fun g h => by
  have : Polynomial.C (g 0) * Polynomial.X ^ 2 + Polynomial.C (g 1) * Polynomial.X + Polynomial.C (g 2) = 0 := by_contra fun o => n (hA x ⟨_, o, by simpa [Fin.sum_univ_three, Algebra.smul_def] using h⟩)
  intro i; fin_cases i
  exacts [by simpa using congrArg (·.coeff 2) this, by simpa using congrArg (·.coeff 1) this, by simpa using congrArg (·.coeff 0) this]
theorem linearIndependent_self_ph_add_one (hA : ∀ x, IsAlgebraic A x → x ∈ A) (h : LiesOnCubicCurve f x y) (b : f.b ∈ A) (c : f.c ∈ A) (d : f.d ∈ A) (n : x ∉ A) {u w β : K} (hu : u ∈ A) (hw : w ∈ A) (hβ : β ∈ A) :
    LinearIndependent A ![x, ph x y u w + β, 1] := Fintype.linearIndependent_iff.2 fun g o => by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Subfield.smul_def, smul_eq_mul, mul_one] at o
  have g1 : g 1 = 0 := by_contra fun g1 => by
    have g1' : (g 1 : K) ≠ 0 := by simpa using g1
    have xu : x - u ≠ 0 := fun q => n (sub_eq_zero.1 q ▸ hu)
    let Q : Polynomial A := -(Polynomial.C (g 0 / g 1) * Polynomial.X + Polynomial.C (g 2 / g 1 + ⟨β, hβ⟩)) * (Polynomial.X - Polynomial.C ⟨u, hu⟩) - Polynomial.C ⟨w, hw⟩
    have e1 : Polynomial.aeval x Q = y := by
      simp only [Q, map_sub, map_mul, map_neg, map_add, Polynomial.aeval_C, Polynomial.aeval_X, map_div₀]
      change -(g 0 / g 1 * x + (g 2 / g 1 + β)) * (x - u) - w = y
      rw [ph] at o; field_simp at o ⊢; linear_combination -o
    let P : Polynomial A := Polynomial.X ^ 3 + Polynomial.C ⟨_, b⟩ * Polynomial.X ^ 2 + Polynomial.C ⟨_, c⟩ * Polynomial.X + Polynomial.C ⟨_, d⟩
    refine n (hA x ⟨Q ^ 2 - P, fun q => ?_, ?_⟩)
    · have := congrArg Polynomial.natDegree (sub_eq_zero.1 q)
      rw [Polynomial.natDegree_pow, show P.natDegree = 3 by simp only [P]; compute_degree!] at this; omega
    · rw [map_sub, map_pow, e1, (w2_on.1 h).2.2]; simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _
  rw [g1, ZeroMemClass.coe_zero, zero_mul, add_zero] at o
  have g0 : g 0 = 0 := by_contra fun g0 => n (by
    have g0' : (g 0 : K) ≠ 0 := by simpa using g0
    rw [show x = -g 2 / g 0 by field_simp; linear_combination o]; exact div_mem (neg_mem (g 2).2) (g 0).2)
  intro i; fin_cases i
  exacts [g0, g1, by simpa [g0] using o]
end
theorem prod_sum_action_pow_range_mul (d : Y.Q) (A B : ℕ) (y : ℕ → T.KK) : ∑ l ∈ range B, T.af ((d ^ A) ^ l) ∘ ∑ m ∈ range A, T.af (d ^ m) ∘ y = ∑ l ∈ range (A * B), T.af (d ^ l) ∘ y ∧
    ∑ m ∈ range A, T.af (d ^ m) ∘ ∑ l ∈ range B, T.af ((d ^ A) ^ l) ∘ y = ∑ l ∈ range (A * B), T.af (d ^ l) ∘ y := by
  have : ∑ l ∈ range B, T.af ((d ^ A) ^ l) ∘ ∑ m ∈ range A, T.af (d ^ m) ∘ y = ∑ l ∈ range (A * B), T.af (d ^ l) ∘ y := by
    induction B with
    | zero => simp
    | succ B ih => rw [sum_range_succ, ih, mul_add, mul_one, sum_range_add]; congr 1; ext a; simp only [Finset.sum_apply, Function.comp, map_sum, ← tower_action_mul₂, ← pow_mul, ← pow_add]
  refine ⟨this, this ▸ ?_⟩
  ext a; simp only [Finset.sum_apply, Function.comp, map_sum, ← tower_action_mul₂, ← pow_mul, ← pow_add]; rw [sum_comm]; simp only [add_comm]
variable (L) in
def LimitValueOfFamily (y : ℕ → T.KK) (ι : ℕ → T.KK →ₐ[Qb p] Ω) : L.K := L.lm fun a => ι a (y a)
theorem IsTowerLimit.limitValueOfFamily_eq_of_isTowerLimit {y x} (h : IsTowerLimit L ι y x) : LimitValueOfFamily L y ι = x := LimitField₂.HasLimitInField.lm h
theorem powerConvergence_cm {a b : ℕ → Qb p} {ρ ρ' : ℝ} (h : IsCompatibleSequence a) (h' : IsCompatibleSequence b) (r : 0 < ρ') (o : ∀ᶠ n in atTop, ‖a n‖ ^ p ^ n = ρ) (o' : ∀ᶠ n in atTop, ‖b n‖ ^ p ^ n = ρ') : IsCompatibleSequence (a / b) := by
  obtain ⟨c, c1, h⟩ := h
  obtain ⟨c', c2, h'⟩ := h'
  have m1 : max c c' < 1 := max_lt c1 c2
  have tp : Tendsto (fun β : ℝ => max c c' * β ^ 3) (nhdsWithin 1 (Set.Ioi 1)) (nhds (max c c')) := by simpa using (((continuous_pow 3).tendsto (1 : ℝ)).const_mul (max c c')).mono_left nhdsWithin_le_nhds
  obtain ⟨β, b1, b2⟩ := ((show ∀ᶠ β in nhdsWithin (1 : ℝ) (Set.Ioi 1), 1 < β from self_mem_nhdsWithin).and (tp.eventually (gt_mem_nhds m1))).exists
  have tq := (tendsto_pow_atTop_atTop_of_one_lt b1).comp (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)
  refine ⟨_, b2, ?_⟩
  filter_upwards [h, h', o, o', (tendsto_add_atTop_nat 1).eventually o', tq.eventually_ge_atTop ρ, tq.eventually_ge_atTop ρ'⁻¹] with n h h' o o' o'' q q'
  have q0 : p ^ n ≠ 0 := pow_ne_zero _ hp.1.ne_zero
  have a1 : ‖a n‖ ≤ β := le_of_pow_le_pow_left₀ q0 (by positivity) (o ▸ q)
  have a2 : ‖(b n)⁻¹‖ ≤ β := le_of_pow_le_pow_left₀ q0 (by positivity) (by rw [norm_inv, inv_pow, o']; exact q')
  have a3 : ‖(b (n + 1) ^ p)⁻¹‖ ≤ β := le_of_pow_le_pow_left₀ q0 (by positivity) (by rw [norm_inv, inv_pow, norm_pow, ← pow_mul, ← pow_succ', o'']; exact q')
  have n1 : b n ≠ 0 := fun z => by simp [z, zero_pow q0, r.ne] at o'
  have n2 : b (n + 1) ≠ 0 := fun z => by simp [z, hp.1.ne_zero, r.ne] at o''
  have c0 := (norm_nonneg _).trans h
  rw [show (a / b) (n + 1) ^ p - (a / b) n = (a (n + 1) ^ p - a n) * (1 * 1 * (b (n + 1) ^ p)⁻¹) - (b (n + 1) ^ p - b n) * (a n * (b n)⁻¹ * (b (n + 1) ^ p)⁻¹) by simp only [Pi.div_apply, div_pow]; field_simp; ring, pow_three']
  refine padicAlgCl_norm_sub_le ?_ ?_ <;> rw [norm_mul, norm_mul, norm_mul] <;> gcongr
  exacts [le_max_of_le_left h, by simpa using b1.le, by simpa using b1.le, le_max_of_le_right h']
theorem tendsto_norm_pow_sub_self_pow_zero (hv : ∀ c : Qb p, v (algebraMap _ Ω c) = ‖c‖) {a : ℕ → Qb p} {x m} (h : IsCompatibleSequence a) (ha : L.Lc a x) (hm : m ≠ 0) (q : x ^ p ^ m = x) : Tendsto (fun n => ‖a n ^ p ^ m - a n‖ ^ p ^ n) atTop (nhds 0) := by
  obtain ⟨c', c1, h⟩ := h
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  have pc : (p : ℝ)⁻¹ ≤ max c' (p : ℝ)⁻¹ := le_max_right _ _
  have hc : max c' (p : ℝ)⁻¹ < 1 := max_lt c1 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt))
  replace h := fun n o => (h n o).trans (le_max_left _ (p : ℝ)⁻¹)
  generalize max c' (p : ℝ)⁻¹ = c at pc hc h
  have c0 := (norm_nonneg _).trans (h N le_rfl)
  have x1 : ‖x‖ ≤ 1 := not_lt.1 fun o => by simpa [← norm_pow, q] using lt_self_pow₀ o (Nat.one_lt_pow hm hp.1.one_lt)
  have h1 : ∀ n ≥ N, ‖a n‖ ≤ 1 := fun n hn => not_lt.1 fun o => (one_lt_pow₀ o (pow_ne_zero n hp.1.ne_zero)).not_ge (norm_limit_eq_norm_pow_of_pow_sub_le hv ha hc (fun m hm => h m (hn.trans hm)) (hc.trans o) ▸ x1)
  have hw := mapsIntoFinitePadicExtension_sub (lc_pow_of_lc ha (p ^ m)) ha
  rw [q, sub_self] at hw
  refine squeeze_zero' (.of_forall fun _ => by positivity) (eventually_atTop.2 ⟨N, fun n hn => pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 fun o => ?_) _⟩) (tendsto_pow_prime_pow_atTop_zero c0 hc)
  exact (pow_pos (c0.trans_lt o) _).ne (norm_zero.symm.trans (norm_limit_eq_norm_pow_of_pow_sub_le hv hw hc (n := n) (fun i hi => norm_pow_sub_self_pow_sub_le pc hc (h1 i (hn.trans hi)) (h1 _ (by omega)) (h i (hn.trans hi)) m) o))
namespace Fa
variable (F : Fa t t' e α L C) {y : ℕ → T.KK}
include F
theorem rat {H} (h : AreApartOnHighLevels t t' k e.O V) (n : uu t t' e α L k V ≠ 0) (o : ∀ᶠ a in atTop, ∀ g ∈ H a, g (e.u (TowerLevelSubgroup t t' a k) V) = e.u (TowerLevelSubgroup t t' a k) V ∧ g (e.u (TowerLevelSubgroup t t' a k) (e.E 1)) = e.u (TowerLevelSubgroup t t' a k) (e.E 1)) :
    uu t t' e α L k (e.E 1) ≠ 0 ∧ SequenceCondition H (us t t' e α k V / us t t' e α k (e.E 1)) ∧ L.Lc (us t t' e α k V / us t t' e α k (e.E 1)) (uu t t' e α L k V / uu t t' e α L k (e.E 1)) := by
  have n1 : uu t t' e α L k (e.E 1) ≠ 0 := fun q => by simpa using (F.eE k).2.2 1 0 (q.trans (F.eE k).1.symm)
  have q : ∀ {W}, AreApartOnHighLevels t t' k e.O W → uu t t' e α L k W ≠ 0 → ∀ᶠ n in atTop, ‖us t t' e α k W n‖ ^ p ^ n = ‖uu t t' e α L k W‖ := fun h n => (F.lc _ (F.cm _ _ h).1).elim fun x o => by
    have := LimitField₂.HasLimitInField.uq o.1 (F.pt h).1; subst this; exact o.2.2 n
  refine ⟨n1, ⟨powerConvergence_cm (F.cm _ _ h).1 (F.cm _ _ (F.apE k 1)).1 (norm_pos_iff.2 n1) (q h n) (q (F.apE k 1) n1), o.mono fun a o g hg => ?_⟩, (LimitField₂.HasLimitInField.div (F.pt h).1 (F.pt (F.apE k 1)).1 n1).cg (.of_forall fun a => by simp)⟩
  rw [Pi.div_apply, us, us, div_div_div_cancel_right₀ (pow_ne_zero _ (F.a0 a)), map_div₀, (o g hg).1, (o g hg).2]
theorem fr (hα : L.Lc (fun n => α (n - 1) / (p * α n)) 1) {a b : ℕ → Qb p} {x x'} {m : ℕ} (h : IsCompatibleSequence fun n => a n / α n ^ m) (hx : L.Lc (fun n => a n / α n ^ m) x) (hx' : L.Lc (fun n => b n / α n ^ m) x') (o : ∀ n, a n = p ^ m * b (n + 1)) : x' = x ^ p := by
  obtain ⟨_, h1, h2, -⟩ := F.lc _ h
  have := LimitField₂.HasLimitInField.uq h1 hx; subst this
  have := LimitField₂.HasLimitInField.uq hx' ((LimitField₂.HasLimitInField.mul (h2 1) (LimitField₂.HasLimitInField.pow hα m)).cg (((eventually_ge_atTop 1).filter_mono L.le).mono fun n hn => by
    have := F.a0 n; have := F.a0 (n - 1); have : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
    simp only [Pi.mul_apply, Pi.pow_apply, ← map_pow, ← map_mul]; congr 1; rw [o, Nat.sub_add_cancel hn, div_pow, mul_pow]; field_simp))
  simpa using this
theorem cy {ρ : Y.Q} (p2 : p ≠ 2) (r1 : t ρ = 1) (r2 : ∀ a (i : ℕ), ρ ^ i ∈ TowerLevelSubgroup t t' a k ↔ p ^ 2 ∣ i) (hy : ∀ᶠ a in L.F, y a ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k)) {c : ℕ} (c0 : (c : L.K) ≠ 0) (hc : FamilyLimitCondition t t' e α L (∑ j ∈ range (p ^ 2), T.af (ρ ^ j) ∘ y) c)
    {ζ : ℕ → L.K} (hζ : ∀ j, 0 < j → j < p ^ 2 → FamilyLimitCondition t t' e α L (∑ l ∈ range j, T.af (ρ ^ l) ∘ y - M.fs t t' e α k (mv T (ρ ^ j) e.O)) (ζ j)) {κ} (hκ : κ = (uu t t' e α L k (mv T (ρ ^ 1) e.O) + (ff t t' e α L k).b) / 2) {ξ η : ℕ → L.K}
    (hξ : ∀ j, 0 < j → j < p ^ 2 → ξ j = uu t t' e α L k (mv T (ρ ^ j) e.O) + κ ∧ η j = ww t t' e α L k (mv T (ρ ^ j) e.O)) (G : IsGenericPointOfLimitCurve t t' e α L ι 0) :
    TorsionTranslatesData p (sc (ff t t' e α L k) κ) ξ η ζ c (fun n => XX t t' e α L k (tl ι (ρ ^ n)) + κ) (fun n => LimitCoordinate t t' e α L k (tl ι (ρ ^ n))) fun n => LimitValueOfFamily L y (tl ι (ρ ^ n)) := by
  have q1 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.1.one_lt
  have nn : ∀ j, 0 < j → j < p ^ 2 → ∀ a, ρ ^ j ∉ TowerLevelSubgroup t t' a k := fun j j0 j1 a o => (Nat.le_of_dvd j0 ((r2 a j).1 o)).not_gt j1
  have ap := fun j j0 j1 => F.apart_move_of_eventually_not_mem F.ok.1 (.of_forall (nn j j0 j1))
  have Gn : ∀ {ι}, IsGenericPointOfLimitCurve t t' e α L ι 0 → ∀ n : ℤ, IsGenericPointOfLimitCurve t t' e α L (tl ι (ρ ^ n)) 0 := fun G n => G.tl F.ab F.ok (by simp [r1])
  have tt : ∀ (n : ℤ) (j : ℕ), tl ι (ρ ^ (n + j)) = tl (tl ι (ρ ^ n)) (ρ ^ j) := fun n j => by rw [tl_tl, zpow_add, zpow_natCast]
  have ly : ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → IsTowerLimit L ι y (LimitValueOfFamily L y ι) := fun ι G => by
    have := ((F.fs G (ap 1 one_pos q1)).add ((hζ 1 one_pos q1).2 ι G)).cg (g := y) (.of_forall fun a => by simp)
    rwa [this.limitValueOfFamily_eq_of_isTowerLimit]
  have ls : ∀ (n : ℤ) j, IsTowerLimit L (tl ι (ρ ^ n)) (∑ l ∈ range j, T.af (ρ ^ l) ∘ y) (∑ l ∈ range j, LimitValueOfFamily L y (tl ι (ρ ^ (n + l)))) := fun n j => isTowerLimit_sum _ fun l _ => li_tl_iff_li_af_comp.1 (tt n l ▸ ly _ (Gn G _))
  have two : (2 : L.K) ≠ 0 := fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 ((CharP.cast_eq_zero_iff L.K p 2).1 (by simpa using o)))
  have inv : ∀ a, e.u (TowerLevelSubgroup t t' a k) (mv T (ρ ^ (p ^ 2 - 1)) e.O) = e.u (TowerLevelSubgroup t t' a k) (mv T (ρ ^ 1) e.O) ∧ e.w (TowerLevelSubgroup t t' a k) (mv T (ρ ^ (p ^ 2 - 1)) e.O) = -e.w (TowerLevelSubgroup t t' a k) (mv T (ρ ^ 1) e.O) := fun a => by
    have w := ((F.w2 a k).2.2 _).2 (nn 1 one_pos q1 a) _ rfl
    have := ((F.w2 a k).2.1 _ _ (translate_isPlace F.ok.1 (ρ ^ 1)⁻¹) (translate_isPlace F.ok.1 (ρ ^ (p ^ 2 - 1))) (fun o => nn 1 one_pos q1 a (inv_mem_iff.1 ((w2_st F.ab (ker_inf_ker_le_level a k) F.ok.1).1 o)))
      (fun o => nn _ (by omega) (by omega) a ((w2_st F.ab (ker_inf_ker_le_level a k) F.ok.1).1 o))).1 ⟨ρ ^ p ^ 2, (r2 a _).2 dvd_rfl, by rw [← translate_mul_eq_translate_translate, pow_sub _ q1.le]⟩
    exact ⟨this.1.symm.trans w.1, this.2.symm.trans w.2.1⟩
  have h1 := hξ 1 one_pos q1
  have h2 := hξ (p ^ 2 - 1) (by omega) (by omega)
  refine ⟨c0, by rw [h1.1, hκ, sc]; field_simp; ring, by rw [h1.1, h2.1]; simp only [uu, us, inv], ?_, by simpa [V.tr] using (ls 0 _).uq (hc.2 _ (Gn G 0)), fun i => ?_⟩
  · rw [h1.2, h2.2]; exact LimitField₂.HasLimitInField.uq (F.pt (ap _ (by omega) (by omega))).2 ((LimitField₂.HasLimitInField.neg (F.pt (ap 1 one_pos q1)).2).cg (.of_forall fun a => by simp only [ws, inv, neg_div, map_neg, Pi.neg_apply]))
  have pr := F.per (ι := tl ι (ρ ^ i)) fun a => (r2 a _).2 dvd_rfl
  have t2 := tt i (p ^ 2)
  push_cast at t2
  refine ⟨by simp only [t2, pr], by simp only [t2, pr], ?_, on_sc (F.xy (Gn G i) k).2.2.1 κ, fun j φ j0 j1 hφ => ?_⟩
  · simp only [t2]; exact (li_tl_iff_li_af_comp.2 ((ly _ (Gn G i)).cg (hy.mono fun a o => (tower_mem_fixedField_iff₂.1 o _ ((r2 a _).2 dvd_rfl)).symm))).limitValueOfFamily_eq_of_isTowerLimit
  obtain ⟨e1, e2⟩ := hξ j j0 j1
  simp only [e1, e2, auxFunction_translation_invariant] at hφ ⊢
  obtain ⟨u1, u2⟩ := F.tr (Gn G i) (by simp [r1]) (nn j j0 j1) hφ
  refine ⟨on_sc (F.onp (ap j j0 j1)) κ, fun o => F.xne (Gn G i) (ap j j0 j1) (add_right_cancel o), ?_, by rw [tt, u1, sc]; ring, by rw [tt, u2]; ring⟩
  exact (ls i j).uq (by simpa [-map_pow, hφ] using (F.fs (Gn G i) (ap j j0 j1)).add ((hζ j j0 j1).2 _ (Gn G i)))
end Fa
end ProPGrothendieck.CurveTowers.U.M
