import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.ZeroCount
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.CoefficientJets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.LeadingTerm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.SmallRepresentationGauge
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.Nonvanishing

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Z : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {l : Y.Q → ℂ_[p]} {d : Y.Q → ℂ_[p]⟦X⟧} (S : NodalCurveWithGroup p Y.Q Y.g) {h r : ℕ} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf ⊤ x) {A : Cu Z Y.Q} (i : Ix h) (e : Fin r → Ix h)
  (hl : IsBoundedHom ⊤ l) {V : A.P} {pt : ℂ_[p] → identityComponentPoints₂ l} {γ : identityComponentFunctions₂ l →+* ℂ_[p]⟦X⟧} (hpt : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (pt z).1.1 = z ∧ ∀ u, (pt z).1.2.1 u = exp (z * l u)) (g2 : ∀ F, (γ F, F.1 ∘ pt) ∈ k2T p)
variable (A) in
theorem exists_conjugacy_representatives_places : ∃ 𝒱 : Set A.P, (∀ W, ∃ V ∈ 𝒱, A.AreConjugatePlaces₂ ⊤ V W) ∧ ∀ V ∈ 𝒱, ∀ W ∈ 𝒱, A.AreConjugatePlaces₂ ⊤ V W → V = W := by
  let s : Setoid A.P := ⟨A.AreConjugatePlaces₂ ⊤, fun _ => ⟨1, ⟨one_mem _, trivial⟩, one_smul _ _⟩, fun ⟨s, a, b⟩ => ⟨s⁻¹, ⟨inv_mem a.1, trivial⟩, inv_smul_eq_iff.2 b.symm⟩,
    fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨t * s, ⟨mul_mem c.1 a.1, trivial⟩, by rw [mul_smul, b, d]⟩⟩
  exact ⟨.range (Quotient.out (s := s)), fun W => ⟨_, ⟨⟦W⟧, rfl⟩, Quotient.mk_out W⟩, by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ c; exact congrArg _ ((Quotient.out_equiv_out (x := a) (y := b)).1 c)⟩
include hl hpt g2
theorem corner_sub_jet_isLittleO {v a} (vc : HasCocycleCoordinates x i e l d a v) (b0 : A.bz 1 (fun y => coeff 0 (d y)) = 0) {B : Matrix (Fin r) (Fin r) (identityComponentFunctions₂ l)} {α} {δ : ℂ_[p]⟦X⟧} (d0 : δ ≠ 0) (hv : δ • v = α ᵥ* γ.mapMatrix B)
    {j : ℕ} (t : ∀ n ≤ j, isJetCoefficient V 1 l n 0) {ν : Fin r → identityComponentFunctions₂ l} (m : ∀ n, α n = 0 ∨ (B n, ν n) ∈ jetCoeffGraphOverRing S hx i e V j l) :
    ∃ L, (ν = 0 → L = 0) ∧ (fun W => A.co 1 l (fun y => coeff 0 (d y)) (fun y => coeff 1 (d y)) W - L * localParameterAt₂ V W ^ j) =o[j3F V] fun W => localParameterAt₂ V W ^ j := by
  obtain ⟨fd, a0, b, hb⟩ := vc
  obtain ⟨N, u, hu, u0⟩ : ∃ (N : ℕ) (u : ℂ_[p]⟦X⟧), X ^ N * u = δ * a ∧ coeff 0 u ≠ 0 := ⟨_, _, X_pow_order_mul_divXPowOrder, by simpa using coeff_order (mul_ne_zero d0 a0)⟩
  refine ⟨(coeff 0 u)⁻¹ * ∑ n, ∑ k ∈ Finset.HasAntidiagonal.antidiagonal (1 + N), coeff k.1 (α n) * coeff k.2 (γ (ν n)), by rintro rfl; simp, (isLittleO_const_mul_left_iff u0).1 (((IsLittleO.sum (s := .univ) fun n _ =>
    IsLittleO.sum (s := Finset.HasAntidiagonal.antidiagonal (1 + N)) (A := fun (k : ℕ × ℕ) (W : A.P) => coeff k.1 (α n) * (coeff k.2 (γ (valueRowAt S hx i e hl W ⬝ᵥ B n)) - coeff k.2 (γ (ν n)) * localParameterAt₂ V W ^ j)) fun k _ => ?_).add
      ((t j le_rfl).const_mul_left (coeff (1 + N) (δ * (b * X))))).congr_left fun W => ?_)⟩
  · exact (m n).elim (fun o => by simp [o]) fun o => (coeff_valueRowAt_sub_jet_isLittleO S hx i e hl hpt g2 leadingCoefficientEstimate_holds jetGauge_holds t o _).const_mul_left _
  obtain ⟨E, e1, e2, e3⟩ := row_coeff_zero_and_coeff_one S hx i e hl (isRow_valueRowAt S hx i e hl hpt g2 (V := W)) fd hb
  have := congrArg (fun y => coeff (1 + N) (δ * y)) e1
  rw [b0] at e2
  simp only [mul_add, ← mul_assoc δ a, ← hu, mul_assoc, coeff_X_pow_mul, mul_smul_comm, map_add, map_smul] at this
  generalize coeff (1 + N) (δ * (b * X)) = y at this ⊢
  rw [← smul_eq_mul, ← dotProduct_smul, hv, show _ ⬝ᵥ _ = ∑ n, α n * γ (valueRowAt S hx i e hl W ⬝ᵥ B n) by
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]; simp [Matrix.mulVec, dotProduct, mul_comm], map_sum, coeff_one_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, e2, e3] at this
  simp only [coeff_mul _ (α _), smul_eq_mul, Pi.zero_apply] at this
  simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, mul_inv_cancel₀ u0]
  linear_combination this
theorem valueRowAt_eigenrow (en : EnumeratesComplementOfPair₂ i e) (x0 : l (x i) ≠ 0) (z0 : A.bz 1 l V = 0) {s g : Z.Au} {κ} {o : CharacterSpace₂ p ⊤} {M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧} (G : A.IsCompatibleAutomorphismPair s κ) (st : s A.t = A.t)
    (b : ∀ u, l (κ u) = cyclotomicScalar (Z.res s) * Z.res s • l u) (u : g ∈ A.J ∧ s • V.1 = g • V.1) (o1 : o.1 = 1) (hM : ∀ j k, IsGermAt l o (fun ψ => my ⊤ x i e κ ψ.1 j k) (M j k)) (k) :
    zC p (Z.χ s) • ex (l (A.π g)) * ∑ n, γ (valueRowAt S hx i e hl V n) * M n k = (ex (l (x i)) - 1) ^ 2 * ga (Z.res s) (γ (valueRowAt S hx i e hl V k)) := by
  have gM : ∀ n m, (M n m, fun z => my ⊤ x i e κ (pt z).1.2.1 n m) ∈ k2T p := fun n m => ⟨(hM n m).1, fun z y => ((hM n m).2 z _ y fun u _ => by rw [(hpt z y).2, o1, Pi.one_apply, one_mul]).symm⟩
  have y := seriesOnDisc_fst_eq (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (Z.res s))) (exp_mem_seriesOnDisc (hl.2 (A.π g) trivial))) (sum_mem (t := Finset.univ) fun j _ => mul_mem (g2 (valueRowAt S hx i e hl V j)) (gM j k)))
    (mul_mem (pow_mem (sub_mem (exp_mem_seriesOnDisc (hl.2 (x i) trivial)) (one_mem _)) 2) (galoisSeries_mem_seriesOnDisc (Z.res s) (g2 (valueRowAt S hx i e hl V k)))) fun z o => by
      simp only [Prod.snd_mul, Prod.pow_snd, Pi.pow_apply, Prod.snd_sum, Prod.snd_sub, Prod.snd_one, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply]
      by_cases z0' : z = 0
      · subst z0'
        simp [my_apply, signedCocycleCoordinates, (hpt 0 o).2]
      have w := q2_row A V x i (characterDiscOfFreeGroup_holds p Y S ⊤ h x hx characteristic_top_surfaceGroup).2.2 (koszulCocycleRows_holds p Y S ⊤ h x hx characteristic_top_surfaceGroup Z A i i).2.1 (pt z).1.2.2.1 (by rw [formValue_sub_one_eq_mul_on_identityComponent S hx i hl, z0, mul_zero]) (fun w => mul_ne_zero z0' x0 (by
        rwa [← norm_eq_zero, ← (norm_exp_sub_one_and_norm_exp_le Y.odd (norm_mul_line_le_inv hl o trivial)).1, ← (hpt z o).2, norm_eq_zero])) hx G st ⟨u.1, trivial⟩ u.2 en characteristic_top_surfaceGroup (pt ((Z.res s)⁻¹ • (cyclotomicScalar (Z.res s) * z))).1.2.2.1
        (fun u => by rw [(hpt z o).2, (hpt _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ o)).2, k2_exp, b u]) k
      rwa [(hpt z o).2 (A.π _), (hpt z o).2 (x i)] at w
  simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_sum, Prod.fst_sub, Prod.fst_one] at y
  rw [smul_eq_C_mul]
  exact y
end
set_option maxHeartbeats 400000 in
theorem j4_holds : ProPGrothendieck.HyperbolicCurves.J4 := by
  classical
  rintro p _ Y S _ h x fr ch X A tg nc rfl r i e l G en hl wv x0 lw rg hG
  have g0 := formValue_hom_ne_zero S fr i hl b9_holds tg nc x0 lw rg hG
  have G0 : G ≠ 0 := fun o => g0 (funext fun W => by rw [hG, o, place_ev_zero W.2.1, coe_Qb_eq_algebraMap, map_zero]; rfl)
  obtain ⟨𝒱, cv, uq⟩ := exists_conjugacy_representatives_places A
  obtain ⟨τ, hτ⟩ : ∃ τ : A.P → Prop, ∀ V, τ V ↔ V.1.valuation G = V.1.valuation (A.t - X.c (X.ev V A.t)) := ⟨_, fun _ => Iff.rfl⟩
  have si : ∀ V n, τ V → isJetCoefficient V 1 l n 0 → n = 0 := fun V n o a => by_contra fun y => pow_div_not_mem_of_isJetCoefficient_zero lw G0 hG a ((div_mem_iff_valuation_le G0).2 (by
    rw [(hτ V).1 o, map_pow]; exact pow_le_of_le_one zero_le (valuation_sub_placeValue_lt_one V.2.1 V.2.2.1).le y))
  obtain ⟨pt, γ, hpt, gi, g1, g2⟩ := exists_injective_germ_hom_at_one hl
  have := gi.isDomain γ
  obtain ⟨t, B, μ, H'⟩ := exists_jet_flag_ordered_places S fr i e hl leadingCoefficientEstimate_holds jetGauge_holds b9_holds tg nc en x0 lw rg hG cv τ
  have H := fun n => (⟨(H' n).1, (H' n).2.1, (H' n).2.2.1⟩ : _ ∧ _ ∧ _)
  obtain ⟨B, rfl⟩ := Matrix.of.symm.surjective B
  obtain ⟨m0, d0⟩ := prod_ne_zero_and_det_ne_zero S fr i e hl (B := B) H
  have u1 : ∀ n, ¬ ∀ q : identityComponentPoints₂ l, (fun k => (B n k).1 q, 0) ∈ jetCoeffGraph S fr i e (t n).1.1 (t n).1.2 q.1.2 := fun n o => (H n).1 (Subtype.ext (funext fun q => isJetCoefficient_unique ((H n).2.1 q).2 (o q).2))
  have z0 : ∀ n, A.bz 1 l (t n).1.1 = 0 := fun n => formValue_eq_of_isJetCoefficient_zero ((t n).2.2 0 (Nat.zero_le _))
  have up : ∀ n m, n ≤ m → τ (t n).1.1 → τ (t m).1.1 := fun n m y o => by_contra fun w => u1 m ((H' n).2.2.2 o m y _ (t m).2.1 w _ (t m).2.2)
  obtain ⟨R, R1, R2⟩ : ∃ R : Matrix (Fin r) (Fin r) (identityComponentFunctions₂ l), (∀ n, τ (t n).1.1 → R n = valueRowAt S fr i e hl (t n).1.1) ∧ ∀ n, ¬ τ (t n).1.1 → R n = fun k => μ n * B.adjugate k n :=
    ⟨fun n => if τ (t n).1.1 then _ else _, fun n o => if_pos o, fun n o => if_neg o⟩
  refine ⟨fun n => (t n).1.1, {n | τ (t n).1.1}, γ.mapMatrix R, fun n => if τ (t n).1.1 then 1 else γ B.det, fun n => ⟨(algebraMap (Qb p) ℂ_[p]).injective ((hG _).symm.trans ((z0 n).trans (map_zero _).symm)),
    hτ _, fun o => ⟨if_pos o, (show _ = γ.mapMatrix R n from funext fun k => congrArg γ (congrFun (R1 n o) k).symm) ▸ isRow_valueRowAt S fr i e hl hpt g2⟩⟩, ⟨fun n => ?_, fun n k => g1 (R n k), ?_,
    nearOne_mono (nearOne_and (galois_adjugate_row_eq_sum_earlier_rows S fr i e hl (B := B) H tg en wv (fun n => (t n).2.2) hpt gi g2) (nearOne_and ⟨{A.t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩ wv.2))
      fun s ⟨E, st, b⟩ κ g o M ga u o1 hM j => ?_⟩, fun d a v vc b0 r0 c0 => ?_⟩
  · beta_reduce; split_ifs
    exacts [⟨one_mem _, one_ne_zero⟩, ⟨g1 _, (map_ne_zero_iff γ gi).2 d0⟩]
  · have k : ∀ n m, n ≤ m → (R * Bᵀ) n m = if n = m then μ n * (if τ (t n).1.1 then 1 else B.det) else 0 := fun n m y => by
      change R n ⬝ᵥ B m = _
      by_cases o : τ (t n).1.1
      · have w := (H n).2
        rw [si _ _ o ((t n).2.2 _ le_rfl)] at w
        rw [R1 n o, if_pos o, mul_one]
        refine Subtype.ext (funext fun q => (valueRowAt_dotProduct_apply S fr i e hl _ q).trans (formValue_eq_of_isJetCoefficient_zero ?_))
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
  · simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Set.mem_ofPred_eq]
    by_cases w : τ (t j).1.1
    · refine ⟨1, 0, one_ne_zero, fun _ _ => rfl, fun k => ?_⟩
      simp only [if_pos w, R1 j w, show HyperbolicCurves.ga (X.res s) 1 = 1 from map_one (seriesGaloisRingEquiv (X.res s)), one_mul, mul_one, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      exact sub_eq_zero.2 (valueRowAt_eigenrow S fr i e hl hpt g2 en x0 (z0 j) ga st (fun y => by rw [b κ ga y trivial, pow_one]; rfl) (u j) o1 hM k)
    · obtain ⟨c, a, c0, E⟩ := E κ g o M ga u o1 hM j
      refine ⟨c, fun n => if n < j then a n else 0, c0, fun n y => if_neg fun lt => w (up n j lt.le (y.resolve_left w)), fun k => ?_⟩
      rw [if_neg w, R2 j w]
      exact (E k).trans (Finset.sum_congr rfl fun n y => by beta_reduce; rw [if_pos (Finset.mem_filter.1 y).2, R2 n fun o => w (up n j (Finset.mem_filter.1 y).2.le o)])
  have hv : γ B.det • v = v ᵥ* γ.mapMatrix B.adjugate ᵥ* γ.mapMatrix B := by rw [Matrix.vecMul_vecMul, γ.map_adjugate, Matrix.adjugate_mul, γ.map_det, Matrix.vecMul_smul, Matrix.vecMul_one]
  have a0 : ∀ n, ¬ τ (t n).1.1 → (v ᵥ* γ.mapMatrix B.adjugate) n = 0 := fun n o => (mul_eq_zero.1 (Eq.trans (by
    simp only [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, R2 n o, map_mul, Finset.mul_sum, mul_assoc, mul_comm (v _)]) (r0 n o))).resolve_left ((map_ne_zero_iff γ gi).2 (H n).1)
  have D := firstOrderCocycle_of_isFormalCocycle hl.1 vc.1
  refine congrFun (firstOrderClass_eq_zero_of_corner_le tg G0 lw rg D hG b0 fun W w η => ?_)
  obtain ⟨V, m, cj⟩ := cv W
  refine exists_sheet_norm_corner_le lw hG D b0 cj ?_
  obtain ⟨n, n1, n2⟩ := exists_order_of_formValue_ne_zero (V := V) leadingCoefficientEstimate_holds jetGauge_holds hl.1 g0
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    obtain ⟨q, a, b⟩ := cj
    obtain ⟨_, _, _, _, y, k⟩ := n2.bound
    have := k _ y.2.1
    rw [Set.mem_ofPred_eq, hG, ← ev_smul_apply_of_fixes_c V.2.1 (mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 a.1)) (lw.2.1 V), lw.1 q a, b, w, PadicComplex.norm_extends] at this
    norm_num at this)
  replace n1 := fun k (y : k ≤ j) => n1 k (Nat.lt_succ_of_le y)
  have jt := fun ν => corner_sub_jet_isLittleO S fr i e hl hpt g2 vc b0 ((map_ne_zero_iff γ gi).2 d0) hv n1 (ν := ν)
  refine (((IsLittleO.mul_isBigO ?_ (isBigO_refl _ _)).congr_right fun W => (pow_succ _ j).symm)).trans_isBigO n2
  by_cases o : τ V
  · obtain rfl := si V j o (n1 j le_rfl)
    choose ν v1 v2 using fun n => exists_jetCoefficient_mem_identityComponentFunctions S fr i e hl leadingCoefficientEstimate_holds jetGauge_holds n1 (B n) fun _ _ y => (Nat.not_lt_zero _ y).elim
    obtain ⟨L, -, y⟩ := jt (fun n => ⟨ν n, v1 n⟩) fun n => .inr fun q => ⟨fun _ y => (Nat.not_lt_zero _ y).elim, v2 n q⟩
    obtain ⟨n, rfl⟩ : ∃ n, (t n).1.1 = V := by_contra fun k => by
      have := card_zeros_add_two_le_two_mul_genus lw G0 tg nc fr (I := Option (Fin r)) (·.elim V fun n => (t n).1.1) (·.elim 0 fun n => (t n).1.2) (by
        rintro (_ | n)
        exacts [pow_div_not_mem_of_isJetCoefficient_zero lw G0 hG (n1 0 le_rfl), pow_div_not_mem_of_isJetCoefficient_zero lw G0 hG ((t n).2.2 _ le_rfl)]) (by
        rintro (_ | a) (_ | b) c f
        · rfl
        · exact (k ⟨b, (uq _ m _ (t b).2.1 c).symm⟩).elim
        · exact (k ⟨a, uq _ (t a).2.1 _ m c⟩).elim
        have : t a = t b := Subtype.ext (Prod.ext (uq _ (t a).2.1 _ (t b).2.1 c) f)
        exact congrArg some (le_antisymm (not_lt.1 fun y => u1 a (by rw [this]; exact (H b).2.2 a y)) (not_lt.1 fun y => u1 b (by rw [← this]; exact (H a).2.2 b y))))
      have := add_self_le_of_enumeratesComplementOfPair en
      simp only [Fintype.card_option, Fintype.card_fin] at *
      omega
    obtain rfl : L = 0 := norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε a => by
      obtain ⟨_, _, _, y, w⟩ := isLittleO_iff.1 y a
      simpa only [Set.mem_ofPred_eq, c0 n o, pow_zero, mul_one, zero_sub, norm_neg, norm_one, zero_add] using w _ y.2.1)
    exact y.congr_left fun W => by rw [zero_mul, sub_zero]
  · obtain ⟨L, y0, y⟩ := jt 0 fun n => (em' (τ (t n).1.1)).imp (a0 n) fun w => (H' n).2.2.2 w n le_rfl V m o j n1
    exact y.congr_left fun W => by rw [y0 rfl, zero_mul, sub_zero]
end ProPGrothendieck.HyperbolicCurves
