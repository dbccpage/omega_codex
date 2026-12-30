import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part23

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Polynomial
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {B : Subring F} {y : F} {W W' : ValuationSubring F}
theorem eq_ev {S : Type} [SetLike S F] [SubringClass S F] (U : S) (h : ∀ b ∈ B, b ∈ U) (hy : y ∈ U) (P : B[X]) : aeval y P ∈ U := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (h _ (P.coeff i).2) (pow_mem hy i)
theorem mem_of_mul_aeval_mem_of_unit_coeff (L : Subring F) (l : ∀ b ∈ B, b ∈ L ∧ b ∈ W) (yL : y ∈ L) (yW : y ∈ W) (nr : ∀ a ∈ L, IsIntegral (Subring.closure (B : Set F)) a → a ∈ B) (iv : ∀ a ∈ B, W.valuation a = 1 → a⁻¹ ∈ B)
    (G : B[X]) (h : y * aeval y G ∈ B) (u : ∃ k, W.valuation (G.coeff k) = 1) : y ∈ B := by
  induction hn : G.natDegree using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  have m : aeval y G ∈ B := nr _ (eq_ev L (fun b o => (l b o).1) yL G) (iInf_valuationSubring_superset.le (Subring.mem_iInf.2 fun V => by
    by_cases o : y ∈ V.1
    · exact eq_ev V.1 (fun _ o => V.2 o) o G
    · have y0 : y ≠ 0 := fun e => o (e ▸ zero_mem _)
      simpa [y0] using mul_mem ((V.1.mem_or_inv_mem y).resolve_left o) (show _ ∈ V.1 from V.2 h)))
  have e : y * aeval y G.divX + G.coeff 0 = aeval y G := by
    conv_rhs => rw [← X_mul_divX_add G, map_add, map_mul, aeval_X, aeval_C]
    rfl
  by_cases c : ∃ k, W.valuation (G.divX.coeff k) = 1
  · refine ih _ ?_ G.divX (by rw [eq_sub_of_add_eq e]; exact sub_mem m (G.coeff 0).2) c rfl
    obtain ⟨k, c⟩ := c
    have := le_natDegree_of_ne_zero (p := G) (n := k + 1) fun o => by simp [coeff_divX, o] at c
    rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  have y1 := (W.valuation_le_one_iff y).2 yW
  have s : W.valuation (y * aeval y G.divX) < 1 := by
    rw [map_mul, aeval_eq_sum_range]
    refine (mul_le_of_le_one_left' y1).trans_lt (W.valuation.map_sum_lt one_ne_zero fun i _ => ?_)
    rw [Subring.smul_def, smul_eq_mul, map_mul, map_pow]
    exact (mul_le_of_le_one_right' (pow_le_one' y1 i)).trans_lt (((W.valuation_le_one_iff _).2 (l _ (G.divX.coeff i).2).2).lt_of_ne fun o => c ⟨i, o⟩)
  obtain ⟨_ | k, u⟩ := u
  · have w : W.valuation (aeval y G) = 1 := by rw [← e, W.valuation.map_add_eq_of_lt_right (s.trans_eq u.symm), u]
    have : aeval y G ≠ 0 := fun o => by simp [o] at w
    simpa [this] using mul_mem h (iv _ m w)
  · exact (c ⟨k, by rwa [coeff_divX]⟩).elim
theorem integral_root_valuation_lemma (l : ∀ b ∈ B, b ∈ W) {s : F} (sB : s ∈ B) (s0 : s ≠ 0) (s1 : W.valuation s < 1) (Q : B[X]) (k : ℕ) (q : Q.coeff k = 1) (h : IsIntegral (aeval (R := B) y).toRingHom.range (aeval y Q * s⁻¹)) :
    ∃ G : B[X], aeval y G = 0 ∧ ∃ k, W.valuation (G.coeff k) = 1 := by
  obtain ⟨P, m, e⟩ := h
  obtain ⟨⟨_, H, rfl⟩, o⟩ := dvd_pow_natDegree_of_eval₂_eq_zero Subtype.val_injective m ⟨s, C ⟨s, sB⟩, aeval_C _ _⟩ ⟨_, Q, rfl⟩ _ e (show s * (aeval y Q * s⁻¹) = aeval y Q by field_simp)
  refine ⟨Q ^ P.natDegree - C ⟨s, sB⟩ * H, by rw [map_sub, map_pow, map_mul, aeval_C, sub_eq_zero]; exact congrArg Subtype.val o, by_contra fun n => ?_⟩
  let π : B →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp (B.subtype.codRestrict W fun b => l b b.2)
  have z : ∀ b : B, W.valuation b < 1 → π b = 0 := fun b o => (IsLocalRing.residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 o)
  have : (Q ^ P.natDegree - C (⟨s, sB⟩ : B) * H).map π = 0 := Polynomial.ext fun i => (coeff_map _ _).trans (z _ (((W.valuation_le_one_iff _).2 (l _ (Subtype.property _))).lt_of_ne fun o => n ⟨i, o⟩))
  rw [Polynomial.map_sub, Polynomial.map_mul, map_C, z _ s1, C_0, zero_mul, sub_zero, Polynomial.map_pow] at this
  simpa [q] using congrArg (coeff · k) (eq_zero_of_pow_eq_zero this)
variable {σ : F ≃+* F} (h : ∀ a, σ a ∈ W' ↔ a ∈ W)
include h
theorem eq_vle (a b : F) : W'.valuation (σ a) ≤ W'.valuation (σ b) ↔ W.valuation a ≤ W.valuation b := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  exact ⟨fun ⟨c, e⟩ => ⟨⟨σ.symm c, (h _).1 (by simp)⟩, σ.injective (by simpa using e)⟩, fun ⟨c, e⟩ => ⟨⟨σ c, (h _).2 c.2⟩, by simp [← e]⟩⟩
theorem eq_vlt (a : F) : W'.valuation (σ a) < 1 ↔ W.valuation a < 1 := by simpa using (eq_vle h 1 a).not
end
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {x y : F} {W W' : ValuationSubring F}
theorem eq_ring (g : Gd v D L x) (P : IsSpecialFibrePoint₂ p v W) : ∃ B : Subring F, (B : Set F) = ModelLocalRing L x W ∧ (x ∈ B ∨ x⁻¹ ∈ B) ∧ (∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ B) ∧ (∀ a ∈ B, W.valuation a = 1 → a⁻¹ ∈ B) ∧
    (∀ a ∈ L, IsIntegral (Subring.closure (B : Set F)) a → a ∈ B) ∧ ∀ a ∈ B, ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ B := by
  obtain ⟨y, m, e⟩ : ∃ y ∈ W, y = x ∨ y = x⁻¹ := (W.mem_or_inv_mem x).elim (fun o => ⟨_, o, .inl rfl⟩) fun o => ⟨_, o, .inr rfl⟩
  have xL := g.1.1.1
  have yL : y ∈ L := by rcases e with rfl | rfl; exacts [xL, inv_mem xL]
  have y1 : y ∈ chartLocalizationAt L y W := a4_le (a4_gen yL (Subring.subset_closure (.inl rfl)))
  refine ⟨chartLocalizationAt L y W, Set.ext fun a => ⟨fun o => ⟨y, m, e, o⟩, a4_lr le_rfl xL m e⟩, e.imp (fun o => by rwa [← o]) (fun o => by rwa [← o]), fun _ => a4_con, fun _ => a4_inv,
    fun a l i => a4_int l (isIntegral_of_subring_le (Subring.closure_eq _).le i), fun a ⟨b, b1, b2, b3⟩ c o => ⟨b, b1, b2, ?_⟩⟩
  rw [smul_mul_assoc]
  exact g.2.1 y e _ b3 c (by rwa [← smul_mul_assoc, map_mul, a1_unit P b2, mul_one])
theorem eq_alg (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) (e : y = x ∨ y = x⁻¹) (a : F) : IsAlgebraic (integralPolynomialRing p y) a := by
  have : (Qb p)⟮x⟯ = (Qb p)⟮y⟯ := by
    rcases e with rfl | rfl
    · rfl
    · exact le_antisymm (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self _ _))) (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self _ _)))
  rw [this] at al
  let _ := dsA p y
  have : IsScalarTower (integralPolynomialRing p y) (Qb p)⟮y⟯ F := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (integralPolynomialRing p y) (Qb p)⟮y⟯ := ⟨fun ⟨r, o⟩ => by
    refine (isAlgebraic_algebraMap_iff (algebraMap (Qb p)⟮y⟯ F).injective).1 ?_
    change IsAlgebraic _ r
    induction o using adjoin_induction with
    | mem z o => exact o ▸ isAlgebraic_algebraMap (⟨_, self_mem_integralPolynomialRing⟩ : integralPolynomialRing p y)
    | algebraMap c =>
      rcases (unitBallValuationSubring₂ p).mem_or_inv_mem c with o | o
      · exact isAlgebraic_algebraMap (⟨_, algebraMap_mem_integralPolynomialRing ⟨_, o⟩⟩ : integralPolynomialRing p y)
      · rw [← inv_inv c, map_inv₀]; exact (isAlgebraic_algebraMap (⟨_, algebraMap_mem_integralPolynomialRing ⟨_, o⟩⟩ : integralPolynomialRing p y)).inv
    | add _ _ _ _ a b => exact a.add b
    | inv _ _ a => exact a.inv
    | mul _ _ _ _ a b => exact a.mul b⟩
  exact (al.isAlgebraic a).restrictScalars _
theorem eq_den (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) (g : Gd v D L x) (P : IsSpecialFibrePoint₂ p v W) (m : y ∈ W) (yL : y ∈ L) (e : y = x ∨ y = x⁻¹) {a : F} (h : a ∈ L) (a1 : v a ≤ 1) :
    ∃ (Q : (unitBallValuationSubring₂ p)[X]) (k : ℕ), Q.coeff k = 1 ∧ aeval y Q * a ∈ G.ModelChart L y := by
  obtain ⟨d, d0, hd⟩ := (eq_alg al e a).exists_integral_multiple
  obtain ⟨R, hR⟩ := mem_integralPolynomialRing_iff.1 d.2
  obtain ⟨k, k1, k2⟩ := R.support.exists_max_image (fun i => ‖(R.coeff i).1‖) (support_nonempty.2 fun o => d0 (Subtype.ext (by rw [← hR, o, map_zero]; rfl)))
  have c0 : (R.coeff k).1 ≠ 0 := fun o => mem_support_iff.1 k1 (Subtype.ext o)
  obtain ⟨Q, hQ⟩ : C (R.coeff k) ∣ R := (C_dvd_iff_dvd_coeff _ _).2 fun i => ⟨⟨(R.coeff i).1 / (R.coeff k).1, mem_unitBallValuationSubring_iff.2 (by
    rw [norm_div, div_le_one (norm_pos_iff.2 c0)]
    by_cases o : i ∈ R.support
    · exact k2 i o
    · simp [notMem_support_iff.1 o])⟩, Subtype.ext (mul_div_cancel₀ _ c0).symm⟩
  have q := congrArg (coeff · k) hQ
  simp only [coeff_C_mul] at q
  have e2 : (R.coeff k).1⁻¹ • (d.1 * a) = aeval y Q * a := by
    rw [← hR, inv_smul_eq_iff₀ c0, Algebra.smul_def, ← mul_assoc]
    conv_lhs => rw [hQ, map_mul, aeval_C]
    rfl
  refine ⟨Q, k, (mul_eq_left₀ (mem_support_iff.1 k1)).1 q.symm, e2 ▸ g.2.1 y e _ ⟨mul_mem (mem_of_mem_integralPolynomialRing L (fun c _ => L.algebraMap_mem c) yL d.2) h, hd⟩ _ ?_⟩
  rw [e2]
  exact st_mul (P.1 _ (mem_of_mem_integralPolynomialRing W P.2.2.1 m (mem_integralPolynomialRing_iff.2 ⟨Q, rfl⟩))) a1
theorem isIntegral_apply_of_mem_chart (σ : F ≃+* F) {S : Subring F} (hy : σ y ∈ S) (hc : ∀ c : Qb p, ‖c‖ ≤ 1 → σ (algebraMap _ F c) ∈ S) {a : F} (h : a ∈ G.ModelChart L y) : IsIntegral S (σ a) :=
  h.2.map_of_comp_eq ((σ.toRingHom.comp (integralPolynomialRing p y).subtype).codRestrict S fun b => mem_of_mem_integralPolynomialRing (S.comap σ.toRingHom) hc hy b.2) σ.toRingHom rfl
variable (v L) in
structure eq_Z (σ : F ≃+* F) (g : Qb p ≃+* Qb p) : Prop where
  mem : ∀ a, σ a ∈ L ↔ a ∈ L
  abs : ∀ a, v (σ a) = v a
  cst : ∀ c, σ (algebraMap _ F c) = algebraMap _ F (g c)
  nrm : ∀ c, ‖g c‖ = ‖c‖
variable {σ : F ≃+* F} {g : Qb p ≃+* Qb p}
theorem eq_Z.symm (Z : eq_Z v L σ g) : eq_Z v L σ.symm g.symm :=
  ⟨fun a => by simp [← Z.mem (σ.symm a)], fun a => by simp [← Z.abs (σ.symm a)], fun c => σ.injective (by simp [Z.cst]), fun c => by simp [← Z.nrm (g.symm c)]⟩
theorem eq_Z.pt (Z : eq_Z v L σ g) (h : ∀ a, σ a ∈ W' ↔ a ∈ W) (P : IsSpecialFibrePoint₂ p v W) : IsSpecialFibrePoint₂ p v W' := by
  obtain ⟨a, b, c, d, e, f⟩ := P
  refine ⟨σ.surjective.forall.2 fun z => ?_, σ.surjective.forall.2 fun z => ?_, g.surjective.forall.2 fun z => ?_, σ d, (Z.abs d).trans_le e, mt (h d).1 f⟩
  · rw [h, Z.abs]; exact a z
  · rw [h, Z.abs]; exact b z
  · rw [← Z.cst, h, Z.nrm]; exact c z
theorem eq_lr (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) (gd : Gd v D L x) (Z : eq_Z v L σ g) (h : ∀ a, σ a ∈ W' ↔ a ∈ W) (P : IsSpecialFibrePoint₂ p v W) {s : F} (m : s ∈ ModelLocalRing L x W') (s1 : W'.valuation s < 1) (s2 : v s = 1)
    {a : F} (ha : a ∈ ModelLocalRing L x W) : σ a ∈ ModelLocalRing L x W' := by
  have P' := Z.pt h P
  obtain ⟨B, hB, -, cB, iv, nr, -⟩ := eq_ring gd P'
  have l : ∀ b ∈ B, b ∈ L ∧ b ∈ W' := fun b o => a1_lr P' (hB.le o)
  rw [← hB] at m ⊢
  obtain ⟨y, yW, e, b, b1, b2, b3⟩ := ha
  have yL : y ∈ L := by rcases e with rfl | rfl; exacts [gd.1.1.1, inv_mem gd.1.1.1]
  have cs : ∀ c : Qb p, ‖c‖ ≤ 1 → σ (algebraMap _ F c) ∈ B := fun c o => Z.cst c ▸ cB _ ((Z.nrm c).trans_le o)
  obtain ⟨Q, k, q1, q2⟩ := eq_den al gd P yW yL e (a := σ.symm s⁻¹) ((Z.symm.mem _).2 (inv_mem (l s m).1)) (by simp [Z.symm.abs, s2])
  let ψ : unitBallValuationSubring₂ p →+* B := (σ.toRingHom.comp (algebraMap _ F)).codRestrict B fun c => cs c c.2
  obtain ⟨H, h1, h2⟩ := integral_root_valuation_lemma (y := σ y) (fun b o => (l b o).2) m (fun o => by simp [o] at s2) s1 (Q.map ψ) k (by rw [coeff_map, q1, map_one]) (by
    have := isIntegral_apply_of_mem_chart σ (S := (aeval (R := B) (σ y)).toRingHom.range) ⟨X, aeval_X _⟩ (fun c o => ⟨C ⟨_, cs c o⟩, aeval_C _ _⟩) q2
    rwa [map_mul, σ.apply_symm_apply, show σ (aeval y Q) = aeval (σ y) (Q.map ψ) from (hom_eval₂ Q _ σ.toRingHom y).trans (eval₂_map ψ (algebraMap B F) (σ y)).symm] at this)
  have y1 := mem_of_mul_aeval_mem_of_unit_coeff L.toSubring l ((Z.mem y).2 yL) ((h y).2 yW) nr iv H (by rw [h1, mul_zero]; exact zero_mem _) h2
  have k : ∀ c ∈ G.ModelChart L y, σ c ∈ B := fun c o => nr _ ((Z.mem c).2 o.1) (isIntegral_apply_of_mem_chart σ (Subring.subset_closure y1) (fun c o => Subring.subset_closure (cs c o)) o)
  have : b ≠ 0 := fun c => by simp [c] at b2
  simpa [this] using mul_mem (k _ b3) (iv _ (k _ b1) (((W'.valuation_le_one_iff _).2 (l _ (k _ b1)).2).eq_of_not_lt fun o => ((eq_vlt h b).1 o).ne b2))
theorem eq_d0 (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) (E : Derivation (Qb p) F F) (h : E x = 0) (a : F) : E a = 0 := by
  have k : ∀ r ∈ (Qb p)⟮x⟯, E r = 0 := fun r o => by
    induction o using adjoin_induction with
    | mem z o => exact o ▸ h
    | algebraMap c => exact E.map_algebraMap c
    | add _ _ _ _ a b => simp [a, b]
    | inv _ _ a => simp [E.leibniz_inv, a]
    | mul _ _ _ _ a b => simp [a, b]
  let E' : Derivation (Qb p)⟮x⟯ F F := .mk' ⟨E.toAddHom, fun r b => (E.leibniz r b).trans (by rw [k r r.2, smul_zero, add_zero]; rfl)⟩ E.leibniz
  have := E'.map_aeval (minpoly _ a) a
  rw [minpoly.aeval, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((Algebra.IsSeparable.isSeparable _ a).aeval_derivative_ne_zero (minpoly.aeval _ a))
theorem eq_d1 (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) (dx : D x = 1) (Z : eq_Z v L σ g) (a : F) : D (σ a) = D (σ x) * σ (D a) := by
  let E : Derivation (Qb p) F F := .mk' ⟨⟨fun a => σ.symm (D (σ a)), by simp⟩, fun c b => σ.injective (by simp [Algebra.smul_def, Z.cst])⟩ (by simp)
  have := eq_d0 al (E - E x • D) (by simp [dx]) a
  simpa [E, sub_eq_zero] using congrArg σ this
theorem eq_d2 (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) (dx : D x = 1) (gd : Gd v D L x) (Z : eq_Z v L σ g) : v (D (σ x)) = 1 := by
  have k : ∀ {σ g}, eq_Z v L σ g → v (D (σ x)) ≤ 1 := fun Z => (gd.1.2.2.2.2 _ ((Z.mem x).2 gd.1.1.1)).2.trans (by simpa [dx, Z.abs] using gd.1.1.2.1)
  have := congrArg v (eq_d1 al dx Z (σ.symm x))
  rw [σ.apply_symm_apply, dx, map_one, map_mul, Z.abs] at this
  exact (k Z).antisymm (this.le.trans (mul_le_of_le_one_right (v.nonneg _) (k Z.symm)))
theorem eq_par (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (P : IsSpecialFibrePoint₂ p v W) {B : Subring F} (l : ∀ b ∈ B, b ∈ W) (iv : ∀ a ∈ B, W.valuation a = 1 → a⁻¹ ∈ B) {s r : F} (rB : r ∈ B) (u : IsParameterAt L W r) (r1 : v r = 1) (d0 : D r ≠ 0)
    (h : ∀ b ∈ B, D b / D r ∈ B ∧ ∃ c : Qb p, ∃ b' ∈ B, b = algebraMap _ F c + r * b') (sB : s ∈ B) (u' : IsParameterAt L W s) :
    ∃ t ∈ B, W.valuation t < 1 ∧ (∃ c : Qb p, s = algebraMap _ F c + t) ∧ D s ≠ 0 ∧ ∀ b ∈ B, D b / D s ∈ B ∧ ∃ c : Qb p, ∃ b' ∈ B, b = algebraMap _ F c + t * b' := by
  obtain ⟨-, c, e, m, rfl⟩ := h s sB
  have r0 : r ≠ 0 := fun o => by simp [o] at r1
  have sm : ∀ b ∈ B, W.valuation (r * b) < 1 := fun b o => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (l b o))).trans_lt u.2.1
  have c1 : ‖c‖ < 1 := not_le.1 fun o => by
    have := W.valuation.map_sub_lt u'.2.1 (sm e m)
    rw [add_sub_cancel_right, valuation_lt_one_iff_eq_zero_or_inv_notMem, ← map_inv₀, map_eq_zero] at this
    exact this.elim (fun z => by simp [z, not_le.2 one_pos] at o) (· (P.2.2.1 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ o)))
  have e1 : W.valuation e = 1 := ((W.valuation_le_one_iff _).2 (l e m)).eq_of_not_lt fun o => by
    have := W.valuation.map_add_lt (a1_small P (a := algebraMap _ F c / r) (by rwa [map_div₀, r1, div_one, vc])) o
    rw [div_add' _ _ _ r0, map_div₀, div_lt_one₀ (by simpa [pos_iff_ne_zero] using r0), mul_comm] at this
    exact this.not_ge (u'.2.2 r u.1 u.2.1)
  have e0 : e ≠ 0 := fun o => by simp [o] at e1
  have n := add_mem m (mul_mem rB (h e m).1)
  have w : W.valuation (e + r * (D e / D r)) = 1 := by rw [W.valuation.map_add_eq_of_lt_left ((sm _ (h e m).1).trans_eq e1.symm), e1]
  have w0 : e + r * (D e / D r) ≠ 0 := fun o => by simp [o] at w
  have d : D (algebraMap _ F c + r * e) = D r * (e + r * (D e / D r)) := by
    simp only [map_add, D.map_algebraMap, D.leibniz, smul_eq_mul]
    field_simp
    ring
  refine ⟨r * e, mul_mem rB m, sm e m, ⟨c, rfl⟩, d ▸ mul_ne_zero d0 w0, fun b o => ⟨?_, ?_⟩⟩
  · rw [d, ← div_div, div_eq_mul_inv]
    exact mul_mem (h b o).1 (iv _ n w)
  · obtain ⟨-, c, b', m', rfl⟩ := h b o
    exact ⟨c, e⁻¹ * b', mul_mem (iv e m e1) m', by rw [mul_assoc, mul_inv_cancel_left₀ e0]⟩
end ProPGrothendieck.CurveTowers.O
