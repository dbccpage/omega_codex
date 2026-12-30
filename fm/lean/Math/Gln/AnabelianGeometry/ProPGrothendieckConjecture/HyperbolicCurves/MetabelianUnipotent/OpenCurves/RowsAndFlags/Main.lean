import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.ValuesAtPlace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.RowsAsCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.Counting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.Jet

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
set_option maxHeartbeats 800000 in
theorem rows_of_weightOne_form {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) {l G} (hl : IsBoundedHom ⊤ l) (wv : A.HasWeight₂ ⊤ 1 l) (x0 : l (Y.x 0) ≠ 0) (lw : A.Lw ⊤ G) (rg : ∀ W, A.IsRegularAtPlace ⊤ G W)
    (hG : ∀ W, A.bz 1 l W = X.ev W G) : A.HasRowsAtZeros l G := by
  classical
  have g0 := form_on_line_ne_zero hl tg x0 lw rg hG
  have G0 : G ≠ 0 := fun o => g0 (funext fun W => by rw [hG, o, place_ev_zero W.2.1, coe_Qb_eq_algebraMap, map_zero]; rfl)
  obtain ⟨𝒱, cv, uq⟩ := exists_place_conjugacy_representatives A
  obtain ⟨τ, hτ⟩ : ∃ τ : A.P → Prop, ∀ V, τ V ↔ V.1.valuation G = V.1.valuation (A.t - X.c (X.ev V A.t)) := ⟨_, fun _ => Iff.rfl⟩
  have si : ∀ V n, τ V → isCoeffOfOrder V 1 l n 0 → n = 0 := fun V n o a => by_contra fun y => parameter_pow_div_notMem_of_isCoeffOfOrder_zero lw G0 hG a ((div_mem_iff_valuation_le G0).2 (by
    rw [(hτ V).1 o, map_pow]; exact pow_le_of_le_one zero_le (valuation_sub_placeValue_lt_one V.2.1 V.2.2.1).le y))
  obtain ⟨pt, γ, hpt, gi, g1, g2⟩ := exists_injective_germ_at_one hl
  have := gi.isDomain γ
  obtain ⟨t, B, μ, H'⟩ := exists_flag_coeffOrderGraph hl leadingCoefficientEstimate_holds jetGauge_holds tg x0 lw rg hG cv τ
  have H := fun n => (⟨(H' n).1, (H' n).2.1, (H' n).2.2.1⟩ : _ ∧ _ ∧ _)
  obtain ⟨B, rfl⟩ := Matrix.of.symm.surjective B
  obtain ⟨m0, d0⟩ := prod_ne_zero_and_det_ne_zero₂ hl (B := B) H
  have u1 : ∀ n, ¬ ∀ q : identityComponentPoints l, (fun k => (B n k).1 q, 0) ∈ coeffOrderGraph (t n).1.1 (t n).1.2 q.1.2 := fun n o => (H n).1 (Subtype.ext (funext fun q => isCoeffOfOrder_unique ((H n).2.1 q).2 (o q).2))
  have z0 : ∀ n, A.bz 1 l (t n).1.1 = 0 := fun n => isCoeffOfOrder_at ((t n).2.2 0 (Nat.zero_le _))
  have up : ∀ n m, n ≤ m → τ (t n).1.1 → τ (t m).1.1 := fun n m y o => by_contra fun w => u1 m ((H' n).2.2.2 o m y _ (t m).2.1 w _ (t m).2.2)
  obtain ⟨R, R1, R2⟩ : ∃ R : Matrix (Fin Y.r) (Fin Y.r) (identityComponentFunctions l), (∀ n, τ (t n).1.1 → R n = formValueRow hl (t n).1.1) ∧ ∀ n, ¬ τ (t n).1.1 → R n = fun k => μ n * B.adjugate k n :=
    ⟨fun n => if τ (t n).1.1 then _ else _, fun n o => if_pos o, fun n o => if_neg o⟩
  have ij : ∀ a b, A.AreConjugatePlaces₂ ⊤ (t a).1.1 (t b).1.1 → (t a).1.2 = (t b).1.2 → a = b := fun a b c f =>
    have : t a = t b := Subtype.ext (Prod.ext (uq _ (t a).2.1 _ (t b).2.1 c) f)
    le_antisymm (not_lt.1 fun y => u1 a (by rw [this]; exact (H b).2.2 a y)) (not_lt.1 fun y => u1 b (by rw [← this]; exact (H a).2.2 b y))
  have dR : (γ.mapMatrix R).det ≠ 0 := by
    have k : ∀ n m, n ≤ m → (R * Bᵀ) n m = if n = m then μ n * (if τ (t n).1.1 then 1 else B.det) else 0 := fun n m y => by
      change R n ⬝ᵥ B m = _
      by_cases o : τ (t n).1.1
      · have w := (H n).2
        rw [si _ _ o ((t n).2.2 _ le_rfl)] at w
        rw [R1 n o, if_pos o, mul_one]
        refine Subtype.ext (funext fun q => (formValueRow_v hl _ q).trans (isCoeffOfOrder_at ?_))
        split_ifs with c
        exacts [c ▸ (w.1 q).2, (w.2 m (lt_of_le_of_ne y c) q).2]
      · have := congrFun (congrFun B.mul_adjugate m) n
        simp only [R2 n o, dotProduct, mul_assoc, ← Finset.mul_sum, mul_comm (B.adjugate _ n), if_neg o]
        rw [show ∑ k, B m k * _ = _ from this]
        simp [Matrix.one_apply, eq_comm]
    rw [← RingHom.map_det, map_ne_zero_iff γ gi]
    refine left_ne_zero_of_mul (b := Bᵀ.det) ?_
    rw [← Matrix.det_mul, Matrix.det_of_isLowerTriangular _ fun n m y => (k n m (le_of_lt y)).trans (if_neg (ne_of_lt (show n < m from y)))]
    refine Finset.prod_ne_zero_iff.2 fun n _ => ?_
    rw [k n n le_rfl, if_pos rfl]
    exact mul_ne_zero (H n).1 (by split_ifs; exacts [one_ne_zero, d0])
  obtain ⟨E, hE, eE⟩ := exists_universal_formalCocycle_basis hl hpt
  have ψe : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (fun u => exp (z * l u)) = (pt z).1.2.1 := fun z y => (funext (hpt z y).2).symm
  have gE : ∀ m u, (E m u, fun z => ec ⊤ Y.x (pt z).1.2.1 (Pi.single m 1) u) ∈ k2T p := fun m u => ((hE m).2.2 u).2.2
  have hF := fun k : Fin Y.r => (⟨(hE k.succ).1, (hE k.succ).2.1⟩ : _ ∧ _)
  have o1 := fun W d (fd : IsFormalCocycle l d) => coeff_zero_and_one_row_eq_form_and_corner A W hl hpt _ (fun m => g2 (formValuesAt hl W m)) fd
  have sp := fun (W : A.P) d => formValuesAt_dotProduct_exp_sub_one hl hpt g2 (V := W) ▸ dotProduct_z3P_add_eq (l := l) (x := Y.x) (fun k => γ (formValuesAt hl W k)) d
  have a1 := z3_d x0
  obtain ⟨L, L1, L2⟩ : ∃ L : (Y.Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin Y.r → ℂ_[p]⟦X⟧, (∀ d j, τ (t j).1.1 → L d j = (fun k => γ (formValuesAt hl (t j).1.1 k)) ⬝ᵥ (d ∘ Y.x)) ∧
      ∀ d j, ¬ τ (t j).1.1 → L d j = γ.mapMatrix R j ⬝ᵥ freeClassCoordinates l Y.x d :=
    ⟨.pi fun j => if τ (t j).1.1 then dotProductBilin ℂ_[p]⟦X⟧ _ (fun k => γ (formValuesAt hl (t j).1.1 k)) ∘ₗ .funLeft _ _ Y.x else dotProductBilin ℂ_[p]⟦X⟧ _ (γ.mapMatrix R j) ∘ₗ freeClassCoordinates l Y.x,
      fun d j o => by rw [LinearMap.pi_apply, if_pos o]; rfl, fun d j o => by rw [LinearMap.pi_apply, if_neg o]; rfl⟩
  obtain ⟨c1, c2⟩ := exists_isActionMatrix_of_det_ne_zero rowFlag_U hl.1 hF x0 exp_sub_one_mem_ring_of_range (fun k u => ((hE _).2.2 u).1) L (.diagonal (fun j => if τ (t j).1.1 then 1 else ex (l (Y.x 0)) - 1) * γ.mapMatrix R) (fun j k => by
      rw [Matrix.diagonal_mul]
      exact mul_mem (by split_ifs; exacts [one_mem _, exp_sub_one_mem_ring_of_range _]) (g1 _)) (by
      rw [Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => by split_ifs; exacts [one_ne_zero, a1]) dR) fun d => funext fun j => by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    split_ifs with o
    · rw [L1 d j o, ← sp, z0, zero_smul, mul_zero, add_zero, one_mul]
      exact congrArg (· ⬝ᵥ _) (funext fun k => congrArg γ (congrFun (R1 j o) k).symm)
    · rw [L2 d j o]; rfl
  refine ⟨_, L, fun n => (t n).1.1, {n | τ (t n).1.1}, fun n => if τ (t n).1.1 then 1 else γ B.det * (ex (l (Y.x 0)) - 1), c1, c2, fun n => ⟨?_, ?_,
    (algebraMap (Qb p) ℂ_[p]).injective ((hG _).symm.trans ((z0 n).trans (map_zero _).symm)), hτ _, fun o => ⟨fun k c => ij n k c ((si _ _ o ((t n).2.2 _ le_rfl)).trans
      (si _ _ (uq _ (t n).2.1 _ (t k).2.1 c ▸ o) ((t k).2.2 _ le_rfl)).symm), fun d fd => by rw [L1 d n o]; exact o1 _ d fd⟩⟩,
    nearOne_mono (nearOne_and ⟨{A.t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩ wv.2) fun s ⟨st, b⟩ κ g ga u j => ?_, fun d fd b0 r0 c0 => ?_⟩
  · beta_reduce; split_ifs
    exacts [one_mem _, mul_mem (g1 _) (exp_sub_one_mem_ring_of_range _)]
  · beta_reduce; split_ifs
    exacts [one_ne_zero, mul_ne_zero ((map_ne_zero_iff γ gi).2 d0) a1]
  · replace b : ∀ u, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u := fun u => by rw [b κ ga u trivial, pow_one]; rfl
    simp only [Set.mem_ofPred_eq]
    by_cases w : τ (t j).1.1
    · refine ⟨1, 0, one_ne_zero, one_mem _, fun _ => ⟨zero_mem _, fun _ => rfl⟩, fun d fd => ?_⟩
      simp only [if_pos w, L1 _ j w, show HyperbolicCurves.ga (X.res s) 1 = 1 from map_one (seriesGaloisRingEquiv (X.res s)), one_mul, mul_one, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      exact sub_eq_zero.2 (formValuesAt_dotProduct_galois_twist hl hpt g2 (z0 j) ga st b (u j) gE (eE d fd))
    have x1 := fun u => sub_mem (exp_mem_seriesOnDisc (hl.2 u trivial)) (one_mem _)
    obtain ⟨c, a, c0, c3, c4, e⟩ := galois_adjugate_eq_sum_lower hl (B := B) H tg (fun n => (t n).2.2) hpt gi g1 g2 (M := .of fun n m => freeClassCoordinates l Y.x (seriesGaloisRingEquiv (X.res s) ∘ E m.succ ∘ κ.symm) n) ga st b u
      (fun n m => z3P_mem_subring exp_sub_one_mem_ring_of_range (fun _ => ga_mem_RR_range b ((hE _).2.2 _).1) n) (fun n m => seriesFunctionPair_congr (sub_mem (mul_mem (x1 (Y.x 0)) (galoisSeries_mem_seriesOnDisc (X.res s) (gE m.succ (κ.symm (Y.x n.succ)))))
        (mul_mem (x1 (Y.x n.succ)) (galoisSeries_mem_seriesOnDisc (X.res s) (gE m.succ (κ.symm (Y.x 0)))))) fun z y => by rw [← ψe z y]; rfl) j
    refine ⟨c, fun n => if n < j then a n else 0, c0, c3, fun n => ⟨by beta_reduce; split_ifs; exacts [c4 n, zero_mem _], fun y => if_neg fun lt => w (up n j lt.le (y.resolve_left w))⟩, fun d fd => ?_⟩
    have tr := freeClassCoordinates_transport rowFlag_U hl.1 hF (seriesGaloisRingEquiv (X.res s)) κ.symm (fun u => (galoisSeries_exp _ _).trans (by rw [← b]; simp)) fd
    have q : ∀ n, ¬ τ (t n).1.1 → ∀ d, L d n = ∑ k, γ (μ n * B.adjugate k n) * freeClassCoordinates l Y.x d k := fun n o d => (L2 d n o).trans (Finset.sum_congr rfl fun k _ => congrArg (γ · * _) (congrFun (R2 n o) k))
    rw [if_neg w, q j w, q j w]
    simp only [Matrix.of_apply] at e
    rw [← show ⇑(seriesGaloisRingEquiv (X.res s)) = HyperbolicCurves.ga (X.res s) from rfl] at e ⊢
    refine (row_sum_twist_eq_sum (seriesGaloisRingEquiv (X.res s)) (R := fun n k => γ (μ n * B.adjugate k n)) (j := j) tr e).trans (Finset.sum_congr rfl fun n y => ?_)
    beta_reduce
    rw [if_pos (Finset.mem_filter.1 y).2, q n fun o => w (up n j (Finset.mem_filter.1 y).2.le o)]
  replace c0 := fun n (o : τ (t n).1.1) => (o1 _ d fd).2.symm.trans ((congrArg (coeff 1) (L1 d n o)).symm.trans (c0 n o))
  replace r0 := fun n (o : ¬ τ (t n).1.1) => (L2 d n o).symm.trans (r0 n o)
  have ho : ∀ W, ∃ E, (fun k => γ (formValueRow hl W k)) ⬝ᵥ freeClassCoordinates l Y.x d + d (Y.x 0) * A.bz 1 l W • .X = (ex (l (Y.x 0)) - 1) * E ∧ coeff 0 E = A.bz 1 (fun y => coeff 0 (d y)) W ∧
    coeff 1 E = A.co 1 l (fun y => coeff 0 (d y)) (fun y => coeff 1 (d y)) W := fun W => ⟨_, sp W d, o1 W d fd⟩
  generalize freeClassCoordinates l Y.x d = v at r0 ho
  have hv : γ B.det • v = v ᵥ* γ.mapMatrix B.adjugate ᵥ* γ.mapMatrix B := by rw [Matrix.vecMul_vecMul, γ.map_adjugate, Matrix.adjugate_mul, γ.map_det, Matrix.vecMul_smul, Matrix.vecMul_one]
  have a0 : ∀ n, ¬ τ (t n).1.1 → (v ᵥ* γ.mapMatrix B.adjugate) n = 0 := fun n o => (mul_eq_zero.1 (Eq.trans (by
    simp only [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, R2 n o, map_mul, Finset.mul_sum, mul_assoc, mul_comm (v _)]) (r0 n o))).resolve_left ((map_ne_zero_iff γ gi).2 (H n).1)
  have D := first_order_cocycle_of_isFormalCocycle hl.1 fd
  refine congrFun (eq_zero_of_norm_corner_le tg G0 lw rg D hG b0 fun W w η => ?_)
  obtain ⟨V, m, cj⟩ := cv W
  refine exists_norm_corner_mul_localParameterAt_le lw hG D b0 cj ?_
  obtain ⟨n, n1, n2⟩ := exists_order_of_form_ne_zero (V := V) leadingCoefficientEstimate_holds jetGauge_holds hl.1 g0
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    obtain ⟨q, a, b⟩ := cj
    obtain ⟨_, _, _, _, y, k⟩ := n2.bound
    have := k _ y.2.1
    rw [Set.mem_ofPred_eq, hG, ← ev_smul_apply_of_fixes_c V.2.1 (mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 a.1)) (lw.2.1 V), lw.1 q a, b, w, PadicComplex.norm_extends] at this
    norm_num at this)
  replace n1 := fun k (y : k ≤ j) => n1 k (Nat.lt_succ_of_le y)
  have jt := fun ν => corner_jet_isLittleO hl hpt g2 a1 ho b0 ((map_ne_zero_iff γ gi).2 d0) hv n1 (ν := ν)
  refine (((IsLittleO.mul_isBigO ?_ (isBigO_refl _ _)).congr_right fun W => (pow_succ _ j).symm)).trans_isBigO n2
  by_cases o : τ V
  · obtain rfl := si V j o (n1 j le_rfl)
    choose ν v1 v2 using fun n => exists_identityComponentFunctions_isCoeffOfOrder hl leadingCoefficientEstimate_holds jetGauge_holds n1 (B n) fun _ _ y => (Nat.not_lt_zero _ y).elim
    obtain ⟨L, -, y⟩ := jt (fun n => ⟨ν n, v1 n⟩) fun n => .inr fun q => ⟨fun _ y => (Nat.not_lt_zero _ y).elim, v2 n q⟩
    obtain ⟨n, rfl⟩ : ∃ n, (t n).1.1 = V := by_contra fun k => by
      have := card_zeros_logForm_le tg lw G0 (I := Option (Fin Y.r)) (·.elim V fun n => (t n).1.1) (·.elim 0 fun n => (t n).1.2) (by
        rintro (_ | n)
        exacts [parameter_pow_div_notMem_of_isCoeffOfOrder_zero lw G0 hG (n1 0 le_rfl), parameter_pow_div_notMem_of_isCoeffOfOrder_zero lw G0 hG ((t n).2.2 _ le_rfl)]) (by
        rintro (_ | a) (_ | b) c f
        · rfl
        · exact (k ⟨b, (uq _ m _ (t b).2.1 c).symm⟩).elim
        · exact (k ⟨a, uq _ (t a).2.1 _ m c⟩).elim
        exact congrArg some (ij a b c f))
      simp only [Fintype.card_option, Fintype.card_fin] at *
      omega
    obtain rfl : L = 0 := norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε a => by
      obtain ⟨_, _, _, y, w⟩ := isLittleO_iff.1 y a
      simpa only [Set.mem_ofPred_eq, c0 n o, pow_zero, mul_one, zero_sub, norm_neg, norm_one, zero_add] using w _ y.2.1)
    exact y.congr_left fun W => by rw [zero_mul, sub_zero]
  · obtain ⟨L, y0, y⟩ := jt 0 fun n => (em' (τ (t n).1.1)).imp (a0 n) fun w => (H' n).2.2.2 w n le_rfl V m o j n1
    exact y.congr_left fun W => by rw [y0 rfl, zero_mul, sub_zero]
theorem field_statement_holds : ProPGrothendieck.HyperbolicCurves.RowsAtZerosSecondCase := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg l G hl wv l0 lw rg hG
  obtain ⟨i, x0⟩ : ∃ i, l (x i) ≠ 0 := by_contra fun o => l0 (funext fun u => dp_ext (rowFlag_U (Y := ⟨Q, r, x, hp, r1, fr⟩)) hl.1 (d1_zero _) (fun i => not_not.1 fun y => o ⟨i, y⟩) trivial)
  exact rows_of_weightOne_form (Y := ⟨Q, r, x ∘ Equiv.swap 0 i, hp, r1, z3_perm fr _⟩) tg hl wv (by simpa using x0) lw rg hG
end ProPGrothendieck.HyperbolicCurves
