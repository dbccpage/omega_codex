import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.M Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
theorem l2_of (lu : T.K.SmoothLayersFormModPower) (w2 : W.W2) (w3 : W.W3) (_ : W.W5) (sw : W.BestShiftCoordinate) (_ : W.EllipticPeriodsLemma) (sd : W.SizesBecomeSmall) (sp : W.OneStepIsFrobenius) (l1 : W.L1) (uc : N.ConstantsAndShiftsAreRoots) : M.L2 := by
  intro p hp Ω _ _ _ v p2 na vc Y T t t' e ζ α L ι₀ ab ok z N₀
  have nc : ∀ ι : T.KK →ₐ[Qb p] Ω, IsNonarchimedean (v.comp ι.injective) ∧ ∀ c : Qb p, v.comp ι.injective (algebraMap _ _ c) = ‖c‖ := fun ι =>
    ⟨fun a b => (congrArg v (map_add ι a b)).trans_le (na _ _), fun c => (congrArg v (ι.commutes c)).trans (vc c)⟩
  obtain ⟨⟨C, hC, -, al⟩, cm⟩ := uc p Ω v p2 na vc L
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have a0 : ∀ a, α a ≠ 0 := fun a => norm_pos_iff.1 (by rw [(N₀.2.2 a).1]; exact mul_pos (norm_pos_iff.2 N₀.2.1) (pow_pos p0 _))
  have lv := fun k a => coordinate_translation_identity a k ab ok (a0 a) rfl rfl (fun _ => rfl) (fun _ => rfl) w2
  have sz := fun k a (ι : T.KK →ₐ[Qb p] Ω) s => l2_sz a k ab ok (a0 a) rfl rfl sw (nc ι).1 (nc ι).2 (s := s)
  replace l1 := fun k => (l1 p Y T t t' e ab ok _ ζ (nc ι₀).1 (nc ι₀).2 z α k _ _ N₀ rfl rfl).1
  have pE := fun k a => (ok.2.2 (lvO ab a k) (ker_inf_ker_le_level a k)).2.2.2.2.1
  have aE : ∀ k i, W.AreApartOnHighLevels t t' k e.O (e.E i) := fun k i => ⟨ok.1, (pE 0 0 i).1, .of_forall fun a => (pE k a i).2⟩
  choose ε hε using fun k i => (cm _ (l1 k _ (aE k i)).1).imp fun _ o => o.1
  have sq : ∀ x : L.K, x ^ 2 ∈ C → x ∈ C := fun x m => al x (.of_pow two_pos (isAlgebraic_algebraMap (⟨_, m⟩ : C)))
  have yy : ∀ {ι k X}, M.IsTowerLimit L ι (xs t t' e α k) X → ∃ Z, M.IsTowerLimit L ι (ys t t' e α k) Z ∧ Z ^ 2 = X * (X - ε k 1) * (X - ε k 2) := fun {ι k X} h => by
    have q : M.IsTowerLimit L ι (ys t t' e α k ^ 2) _ := ((h.mul (h.sub (isTowerLimit_algebraMap_iff.2 (hε k 1)))).mul (h.sub (isTowerLimit_algebraMap_iff.2 (hε k 2)))).cg (.of_forall fun a => (lv k a).2.1.symm)
    obtain ⟨Z, o⟩ := LimitField₂.HasLimitInField.sq (a := fun a => ι a (ys t t' e α k a)) (LimitField₂.HasLimitInField.cg q (.of_forall fun a => map_pow ..))
    exact ⟨Z, o, (M.IsTowerLimit.pow o 2).uq q⟩
  have pw : ∀ {x y : ℝ} (n : ℕ), 0 ≤ x → x ≤ y → x ^ n ≤ y ^ n := fun n a b => pow_le_pow_left₀ a b n
  refine ⟨fun ι N => ?_, fun ι k g => ?_⟩
  · obtain ⟨β, b, c, sp⟩ := sp p
    obtain ⟨-, -, sp⟩ := sp p Y T t t' e ab ok _ ζ (nc ι).1 (nc ι).2 z rfl
    obtain ⟨m, s, S, l⟩ := (sd p Y T t t' e ab ok _ ζ (nc ι).1 (nc ι).2 z α 0 N √β (Real.lt_sqrt_of_sq_lt (by simpa using b))).exists
    obtain ⟨R, H⟩ : ∃ R, ∀ a ≥ m, ∃ s, IsSmoothWithCoordinate (v.comp ι.injective) e.D (fx _ T.af (TowerLevelSubgroup t t' a 0)) s ∧ (v (ι (e.D s)) / ‖α a‖) ^ 2 ≤ β ∧ (v (ι (e.D s)) / ‖α a‖) ^ p ^ a = R := ⟨_, fun a o => by
      induction a, o using Nat.le_induction with
      | base => exact ⟨s, S, (pw 2 (by positivity) ((div_le_iff₀ (norm_pos_iff.2 (a0 m))).2 l)).trans_eq (Real.sq_sqrt (by linarith)), (rfl : _ = (v (ι (e.D s)) / ‖α m‖) ^ p ^ m)⟩
      | succ a _ i =>
        obtain ⟨s, S, l, r⟩ := i
        obtain ⟨s', S', q⟩ := (sp α 0 a s _ _ N S (by rwa [div_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (a0 a)) 2)] at l) rfl rfl).1
        replace q : (v (ι (e.D s')) / ‖α (a + 1)‖) ^ p = v (ι (e.D s)) / ‖α a‖ := q
        refine ⟨s', S', (le_total _ 1).elim (fun o => (pow_le_one₀ (by positivity) o).trans b.le) fun o => (pw 2 (by positivity) (q ▸ le_self_pow₀ o hp.out.ne_zero)).trans l, by rw [pow_succ', pow_mul, q, r]⟩⟩
    replace H := (eventually_atTop.2 ⟨m, H⟩).filter_mono L.le
    obtain ⟨X, hX, -⟩ := LimitField₂.exists_hasLimitInField_norm_le (L := L) (a := fun a => ι (xs t t' e α 0 a)) (C := R ^ 2) (H.mono fun a ⟨s, S, _, r⟩ => by
      obtain ⟨_, -, -, o, -⟩ := sz 0 a ι s S
      rw [← r, ← pow_mul, mul_comm, pow_mul]
      exact pw _ (v.nonneg _) o)
    replace hX : M.IsTowerLimit L (fun _ => ι) (xs t t' e α 0) X := hX
    refine ⟨⟨X, hX, fun c hc => ?_⟩, H.mono fun a o => o.imp fun _ o => o.1⟩
    have bq : ∀ c : ℕ → Qb p, ∃ Q, M.IsTowerLimit L (fun _ => ι) (ys t t' e α 0 / (xs t t' e α 0 - fun a => algebraMap _ _ (c a))) Q := fun c =>
      (LimitField₂.exists_hasLimitInField_norm_le (C := R) (H.mono fun a ⟨s, S, _, r⟩ => by
        obtain ⟨b, o, o', -⟩ := sz 0 a ι s S
        rw [← r]
        refine pw _ (v.nonneg _) ?_
        rw [Pi.div_apply, map_div₀, map_div₀]
        exact div_le_of_le_mul₀ (v.nonneg _) (by positivity) (o'.trans_le (mul_le_mul_of_nonneg_left (o _) (by positivity))))).imp fun _ o => o.1
    obtain ⟨Q, hQ⟩ := bq c
    have y0 : M.IsTowerLimit L (fun _ => ι) (ys t t' e α 0) _ := (hQ.mul (hX.sub (isTowerLimit_algebraMap_iff.2 hc))).cg (.of_forall fun a => div_mul_cancel₀ _ ((lv 0 a).2.2.1 _))
    have k : ∀ i j l, (∀ x : Fin 3 → T.KK, x i * (x j * x l) = x 0 * x 1 * x 2) → X = ε 0 j ∨ X = ε 0 l := fun i j l o => by
      obtain ⟨Q, hQ⟩ := bq (us t t' e α 0 (e.E i))
      have := ((hX.sub (isTowerLimit_algebraMap_iff.2 (hε 0 j))).mul (hX.sub (isTowerLimit_algebraMap_iff.2 (hε 0 l)))).uq ((hQ.mul y0).cg (.of_forall fun a => mul_left_cancel₀ ((lv 0 a).2.2.1 (us t t' e α 0 (e.E i) a)) (by
        refine Eq.trans ?_ (o fun i => xs t t' e α 0 a - algebraMap _ _ (us t t' e α 0 (e.E i) a)).symm
        simp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, ← mul_assoc, mul_div_cancel₀ _ ((lv 0 a).2.2.1 _), (lv 0 a).1, map_zero, sub_zero, ← (lv 0 a).2.1, pow_two])))
      simpa [sub_eq_zero] using this
    have wz : ∀ i a, ws t t' e α 0 (e.E i) a = 0 := fun i a => pow_eq_zero_iff two_ne_zero |>.1 (((lv 0 a).2.2.2.1 _ (pE 0 a i).1 (pE 0 a i).2).1.trans (by fin_cases i <;> simp [(lv 0 a).1]))
    have ne : ∀ i j, X = ε 0 i → X = ε 0 j → i = j := fun i j a b => by_contra fun n => by
      obtain ⟨δ, d0, h⟩ := (l1 0 _ (aE 0 i)).2.2 _ (aE 0 j) ⟨(pE 0 0 i).1, (pE 0 0 j).1, .of_forall fun a o => n ((lv 0 a).2.2.2.2.1 i j o)⟩
      exact l2_ne vc (c := us t t' e α 0 (e.E i) - us t t' e α 0 (e.E j)) ((LimitField₂.HasLimitInField.sub (hε 0 i) (hε 0 j)).cg (.of_forall fun _ => by simp)) d0 (h.mono fun a o => by simpa [wz] using o) (by rw [← a, ← b, sub_self])
    rcases k 0 1 2 (fun _ => by ring) with a | a
    · rcases k 1 0 2 (fun _ => by ring) with b | b <;> exact absurd (ne _ _ a b) (by decide)
    · rcases k 2 0 1 (fun _ => by ring) with b | b <;> exact absurd (ne _ _ a b) (by decide)
  obtain ⟨σ, hσ⟩ := ab.2.2.2.1 (1, ofAdd 1)
  obtain ⟨h, h'⟩ : t σ = 1 ∧ t' σ = ofAdd 1 := Prod.ext_iff.1 hσ
  have nd : ∀ i ∈ Ico 1 (p ^ k), ∀ a, σ ^ (2 * i) ∉ TowerLevelSubgroup t t' a k := fun i m a o => (mem_Ico.1 m).2.not_ge (Nat.le_of_dvd (mem_Ico.1 m).1
    ((((Nat.coprime_primes hp.out Nat.prime_two).2 p2).pow_left k).dvd_of_dvd_mul_left ((pow_mem_level_iff_dvd a k h h' _).1 o)))
  have nd' : ∀ i ∈ Ico 1 (p ^ k), ∀ a, σ ^ i ∉ TowerLevelSubgroup t t' a k := fun i m a o => nd i m a (pow_mul' σ 2 i ▸ pow_mem o 2)
  have tr := fun i m a => (lv k a).2.2.2.2.2 _ (nd' i m a) _ rfl
  choose! Ξ H hΞ hH H0 HΞ using fun i (m : i ∈ Ico 1 (p ^ k)) => show ∃ Ξ H, L.Lc (us t t' e α k (mv T (σ ^ i) e.O)) Ξ ∧ L.Lc (ws t t' e α k (mv T (σ ^ i) e.O)) H ∧ H ≠ 0 ∧ H ^ 2 = Ξ * (Ξ - ε k 1) * (Ξ - ε k 2) from by
    have cw := fun a => mt (w2_st ab (ker_inf_ker_le_level a k) ok.1).1 (nd' i m a)
    obtain ⟨c1, c2, c3⟩ := l1 k (mv T (σ ^ i) e.O) ⟨ok.1, translate_isPlace ok.1 _, .of_forall cw⟩
    obtain ⟨δ, d0, d⟩ := c3 (mv T (σ ^ i)⁻¹ e.O) ⟨ok.1, translate_isPlace ok.1 _, .of_forall fun a o => nd' i m a (inv_mem_iff.1 ((w2_st ab (ker_inf_ker_le_level a k) ok.1).1 o))⟩ ⟨translate_isPlace ok.1 _, translate_isPlace ok.1 _, .of_forall fun a o =>
      nd i m a (inv_mem_iff.1 ((w2_st ab (ker_inf_ker_le_level a k) (translate_isPlace ok.1 (σ ^ i))).1 (by rwa [← translate_mul_eq_translate_translate, two_mul, pow_add, mul_inv_rev, inv_mul_cancel_right])))⟩
    obtain ⟨Ξ, a, -⟩ := cm _ c1
    obtain ⟨H, b, -⟩ := cm _ c2
    refine ⟨Ξ, H, a, b, l2_ne vc b d0 (d.mono fun a o => ?_), (LimitField₂.HasLimitInField.pow b 2).uq (((LimitField₂.HasLimitInField.mul a (LimitField₂.HasLimitInField.sub a (hε k 1))).mul (LimitField₂.HasLimitInField.sub a (hε k 2))).cg (.of_forall fun a => ?_))⟩
    · rwa [(tr i m a).1, (tr i m a).2.1, sub_self, norm_zero, sub_neg_eq_add, ← two_mul, norm_mul, l1_two p2, one_mul, max_eq_right (norm_nonneg _)] at o
    · simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, ← map_pow, ((lv k a).2.2.2.1 _ (translate_isPlace ok.1 _) (cw a)).1, map_mul, map_sub]
  have Ξ0 : ∏ i ∈ Ico 1 (p ^ k), Ξ i ≠ 0 := prod_ne_zero_iff.2 fun i m o => H0 i m (pow_eq_zero_iff two_ne_zero |>.1 (by rw [HΞ i m, o, zero_mul, zero_mul]))
  have id := fun a => l2_id a k ab ok (a0 a) rfl rfl (fun _ => rfl) (fun _ => rfl) w2 w3 h h'
  have bd : ∀ ι, M.IsGenericPointOfLimitCurve t t' e α L ι 0 → ∃ X, M.IsTowerLimit L ι (xs t t' e α k) X := fun ι ⟨⟨X, hX, _⟩, _⟩ => (exists_limit_or_inv_limit_zero _).resolve_right fun o => Ξ0 (by
    replace o : M.IsTowerLimit L ι (xs t t' e α k)⁻¹ 0 := .of o
    have := (isTowerLimit_prod _ fun i m => (((isTowerLimit_algebraMap_iff.2 (hΞ i m)).sub (((isTowerLimit_algebraMap_iff.2 (hε k 1)).mul (isTowerLimit_algebraMap_iff.2 (hε k 2))).mul o)).div ((show M.IsTowerLimit L ι 1 1 from .of LimitField₂.hasLimitInField_one).sub ((isTowerLimit_algebraMap_iff.2 (hΞ i m)).mul o)) (by simp)).pow 2).uq
      (((((isTowerLimit_prod _ fun i m => isTowerLimit_algebraMap_iff.2 (hΞ i m)).mul hX).pow 2).mul (o.pow 2)).cg (.of_forall fun a => by
        have x0 : xs t t' e α k a ≠ 0 := by simpa using (lv k a).2.2.1 0
        simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Pi.div_apply, Pi.sub_apply, Pi.one_apply, Finset.prod_apply, ← id a]
        rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ x0, one_pow, one_mul]
        refine prod_congr rfl fun i _ => congrArg (· ^ 2) ?_
        rw [← mul_div_mul_left _ (1 - _) x0]
        congr 1 <;> field_simp))
    simpa [prod_pow] using this)
  obtain ⟨X, hX⟩ := bd ι g
  obtain ⟨Z, hZ, ZX⟩ := yy hX
  have XC : X ∉ C := fun m => by
    obtain ⟨⟨X₀, x0, n⟩, -⟩ := _root_.id g
    have ne : ∀ i ∈ Ico 1 (p ^ k), X - Ξ i ≠ 0 := fun i o q => by
      obtain ⟨A, a⟩ := bd _ (g.tl ab ok (d := σ ^ i) (by simp [h]))
      obtain ⟨B, b⟩ := bd _ (g.tl ab ok (d := (σ ^ i)⁻¹) (by simp [h]))
      have := ((((li_tl_iff_li_af_comp.1 a).sub (li_tl_iff_li_af_comp.1 b)).mul ((hX.sub (isTowerLimit_algebraMap_iff.2 (hΞ i o))).pow 2)).cg (.of_forall fun a => (tr i o a).2.2.1)).uq (((hZ.zsmul 4).mul (isTowerLimit_algebraMap_iff.2 (hH i o))).cg (.of_forall fun a => by simp))
      rw [sub_eq_zero.1 q, ← HΞ i o] at ZX
      have f : ((4 : ℤ) : L.K) ≠ 0 := fun f => p2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow (n := 2) ((CharP.cast_eq_zero_iff L.K p 4).1 (by exact_mod_cast f))))
      exact mul_ne_zero (mul_ne_zero f fun z : Z = 0 => pow_ne_zero 2 (H0 i o) (by rw [← ZX, z, zero_pow two_ne_zero])) (H0 i o) (by rw [← this, q, zero_pow two_ne_zero, mul_zero])
    have := ((hX.pow 2).mul (isTowerLimit_prod _ fun i o => (((hX.mul (isTowerLimit_algebraMap_iff.2 (hΞ i o))).sub ((isTowerLimit_algebraMap_iff.2 (hε k 1)).mul (isTowerLimit_algebraMap_iff.2 (hε k 2)))).div (hX.sub (isTowerLimit_algebraMap_iff.2 (hΞ i o))) (ne i o)).pow 2)).uq
      ((((isTowerLimit_prod _ fun i m => isTowerLimit_algebraMap_iff.2 (hΞ i m)).mul x0).pow 2).cg (.of_forall fun a => by
        simp only [Pi.mul_apply, Pi.pow_apply, Pi.div_apply, Pi.sub_apply, Finset.prod_apply, ← id a]))
    have c1 : ∀ i ∈ Ico 1 (p ^ k), Ξ i ∈ C := fun i o => (hC _).2 ⟨_, hΞ i o⟩
    have c2 : ∀ i, ε k i ∈ C := fun i => (hC _).2 ⟨_, hε k i⟩
    have := mul_mem (inv_mem (prod_mem c1)) (sq _ (this ▸ mul_mem (pow_mem m 2) (prod_mem fun i o => pow_mem (div_mem (sub_mem (mul_mem m (c1 i o)) (mul_mem (c2 1) (c2 2))) (sub_mem m (c1 i o))) 2)))
    rw [inv_mul_cancel_left₀ Ξ0] at this
    exact ((hC _).1 this).elim n
  have sm : ∀ᶠ a in L.F, ∃ s, IsSmoothWithCoordinate (v.comp (ι a).injective) e.D (fx _ T.af (TowerLevelSubgroup t t' a k)) s := g.2.mono fun a ⟨s, S⟩ =>
    ((lu p Y T _ e.D ζ (lvO ab a 0) s (nc _).1 (nc _).2 z S).2.2.1 (lvO ab a k) (level_antitone₂ a k.zero_le)).1
  refine ⟨⟨⟨X, hX, fun c o => XC ((hC _).2 ⟨c, o⟩)⟩, sm⟩, ?_⟩
  obtain ⟨b, hb⟩ := (sm.mono fun a ⟨s, S⟩ => (sz k a (ι a) s S).imp fun b o => (⟨o.1, o.2.2.2, fun s' S' => absoluteValue_derivation_eq_of_sm S S' ▸ o.2.1⟩ : _ ∧ _ ∧ ∀ s', IsSmoothWithCoordinate (v.comp (ι a).injective) e.D (fx _ T.af (TowerLevelSubgroup t t' a k)) s' →
    v.comp (ι a).injective (ys t t' e α k a) = v.comp (ι a).injective (e.D s') / ‖α a‖ * v.comp (ι a).injective (xs t t' e α k a - algebraMap _ _ b))).choice
  have ev : ∀ {f : ℕ → Ω} {x}, L.HasLimitInField f x → ∀ D, ‖x‖ < D → ∀ᶠ a in L.F, v (f a) ^ p ^ a ≤ D := fun o D l => o.nrm.eventually (ge_mem_nhds l)
  obtain ⟨β, hβ, -⟩ := LimitField₂.exists_hasLimitInField_norm_le (L := L) (a := fun a => algebraMap _ _ (b a)) ((hb.and (ev hX _ (lt_add_one _))).mono fun a o => (pw _ (v.nonneg _) ((vc _).trans_le o.1.2.1)).trans o.2)
  have hW := LimitField₂.HasLimitInField.inv (hX.sub (isTowerLimit_algebraMap_iff.2 hβ)) fun o => XC ((hC _).2 ⟨b, sub_eq_zero.1 o ▸ hβ⟩)
  obtain ⟨D, d0, d1, d2, d3, d4, d5⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_gt_atTop ‖X‖).and ((eventually_gt_atTop ‖Z‖).and ((eventually_gt_atTop ‖ε k 1‖).and ((eventually_gt_atTop ‖ε k 2‖).and (eventually_gt_atTop ‖(X - β)⁻¹‖)))))).exists
  refine ⟨D ^ 3, ?_⟩
  filter_upwards [hb, ev hX D d1, ev hZ D d2, ev (hε k 1) D d3, ev (hε k 2) D d4, ev hW D d5] with a ⟨b1, _, b3⟩ e1 e2 e3 e4 e5
  have n0 := pow_ne_zero a hp.out.ne_zero
  obtain ⟨B, B1, rfl⟩ : ∃ B, 1 ≤ B ∧ B ^ p ^ a = D := ⟨D ^ ((p ^ a : ℕ) : ℝ)⁻¹, Real.one_le_rpow d0 (by positivity), Real.rpow_inv_natCast_pow (by linarith) n0⟩
  rw [pow_le_pow_iff_left₀ (v.nonneg _) (by linarith) n0] at e1 e2 e3 e4 e5
  rw [vc] at e3 e4
  rw [Pi.inv_apply, map_inv₀] at e5
  have w0 := (v.comp (ι a).injective).pos ((lv k a).2.2.1 (b a))
  rw [← pow_mul, mul_comm, pow_mul]
  refine ⟨fun s S => pw _ (by positivity) ?_, fun V o => ?_⟩
  · refine (eq_div_of_mul_eq w0.ne' (b3 s S).symm).trans_le ((mul_le_mul e2 e5 (inv_nonneg.2 w0.le) (by linarith)).trans ?_)
    nlinarith
  by_cases c : PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) e.O V
  · exact ⟨0, pw _ (v.nonneg _) (by rw [fs, El.φ, if_pos c]; simp; positivity), .inl c⟩
  obtain ⟨q1, q2⟩ := (lv k a).2.2.2.1 V o c
  exact ⟨_, pw _ (v.nonneg _) (q2 ▸ abv_chord_slope_sub_le_cube (nc (ι a)).1 (nc _).2 B1 e1 e2 e3 e4 ((lv k a).2.2.1 _) ((inv_anti₀ w0 (b1 _)).trans e5) q1), .inr rfl⟩
end ProPGrothendieck.CurveTowers.U
