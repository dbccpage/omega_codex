import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
  {x y a b : F} {W : ValuationSubring F}
theorem a0_lr (m : y ∈ W) (e : y = x ∨ y = x⁻¹) (h : a ∈ ModelChart L y) : a ∈ ModelLocalRing L x W := ⟨y, m, e, 1, ⟨one_mem _, isIntegral_one⟩, map_one _, by rwa [mul_one]⟩
theorem a0_c {c : Qb p} (h : ‖c‖ ≤ 1) : algebraMap _ F c ∈ ModelLocalRing L x W := by
  have (y : F) : algebraMap _ F c ∈ ModelChart L y := ⟨L.algebraMap_mem c, isIntegral_algebraMap (A := F) (x := (⟨_, Subring.subset_closure (.inr ⟨c, h, rfl⟩)⟩ : Subring.closure _))⟩
  exact (W.mem_or_inv_mem x).elim (fun m => a0_lr m (.inl rfl) (this _)) fun m => a0_lr m (.inr rfl) (this _)
theorem a0_inv (h : a ∈ ModelLocalRing L x W) (o : W.valuation a = 1) : a⁻¹ ∈ ModelLocalRing L x W := by
  obtain ⟨y, m, e, b, b1, b2, b3⟩ := h
  exact ⟨y, m, e, _, b3, by rw [map_mul, o, b2, mul_one], by rwa [inv_mul_cancel_left₀ (by rintro rfl; simp at o)]⟩
theorem a0_L (h : a ∈ ModelLocalRing L x W) : a ∈ L := by
  obtain ⟨y, m, e, b, b1, b2, b3⟩ := h
  rw [← mul_div_cancel_right₀ a (show b ≠ 0 by rintro rfl; simp at b2)]
  exact div_mem b3.1 b1.1
theorem a0_fr (mx : x ∈ L) (h : a ∈ L) (al : IsAlgebraic (Qb p)⟮x⟯ a) : ∃ b ∈ ModelLocalRing L x W, b ≠ 0 ∧ b * a ∈ ModelLocalRing L x W := by
  obtain ⟨y, m, e⟩ : ∃ y ∈ W, y = x ∨ y = x⁻¹ := (W.mem_or_inv_mem x).elim (fun m => ⟨_, m, .inl rfl⟩) fun m => ⟨_, m, .inr rfl⟩
  let R := Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}))
  have le : R ≤ (Qb p)⟮x⟯.toSubring := Subring.closure_le.2 (by
    rintro _ (rfl | ⟨c, -, rfl⟩)
    · rcases e with rfl | rfl
      exacts [mem_adjoin_simple_self _ _, (Qb p)⟮x⟯.inv_mem (mem_adjoin_simple_self _ _)]
    · exact (Qb p)⟮x⟯.algebraMap_mem c)
  have i : ∀ z ∈ R, IsIntegral R z := fun z o => isIntegral_algebraMap (x := (⟨z, o⟩ : R))
  let _ : Algebra R (Qb p)⟮x⟯ := (Subring.inclusion le).toAlgebra
  have : IsScalarTower R (Qb p)⟮x⟯ F := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic R (Qb p)⟮x⟯ := ⟨fun ⟨z, o⟩ => (isAlgebraic_algebraMap_iff (A := F) Subtype.val_injective).1 (by
    change IsAlgebraic R z
    induction o using adjoin_induction with
    | mem z o =>
      have j := (i y (Subring.subset_closure (.inl rfl))).isAlgebraic
      obtain rfl := o
      rcases e with rfl | rfl
      exacts [j, IsAlgebraic.inv_iff.1 j]
    | algebraMap c =>
      rcases le_total ‖c‖ 1 with l | l
      · exact (i _ (Subring.subset_closure (.inr ⟨c, l, rfl⟩))).isAlgebraic
      · exact IsAlgebraic.inv_iff.1 (i _ (Subring.subset_closure (.inr ⟨c⁻¹, (norm_inv c).trans_le (inv_le_one_of_one_le₀ l), map_inv₀ _ _⟩))).isAlgebraic
    | add _ _ _ _ a b => exact a.add b
    | inv _ _ a => exact a.inv
    | mul _ _ _ _ a b => exact a.mul b)⟩
  obtain ⟨r, r0, o⟩ := (al.restrictScalars R).exists_integral_multiple
  have mr : r.1 ∈ L := adjoin_simple_le_iff.2 mx (le r.2)
  exact ⟨r, a0_lr m e ⟨mr, i _ r.2⟩, fun u => r0 (Subtype.ext u), a0_lr m e ⟨mul_mem mr h, o⟩⟩
variable (pt : IsSpecialFibrePoint₂ p v W)
include pt
theorem a0_lt (h : v a < 1) : W.valuation a < 1 := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (or_iff_not_imp_left.2 fun o m => by
  have := pt.1 _ m
  rw [map_inv₀, inv_le_one₀ (v.pos o)] at this
  exact h.not_ge this)
theorem a0_v1 (h : W.valuation a = 1) : v a = 1 := le_antisymm (pt.1 _ ((W.valuation_le_one_iff _).1 h.le)) (not_lt.1 fun o => (a0_lt pt o).ne h)
theorem a0_W (h : a ∈ ModelLocalRing L x W) : a ∈ W := by
  obtain ⟨y, m, e, b, b1, b2, b3⟩ := h
  have le : Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1})) ≤ W.toSubring := Subring.closure_le.2 (by
    rintro _ (rfl | ⟨c, o, rfl⟩)
    exacts [m, pt.2.2.1 c o])
  have : a * b ∈ W := Subring.isIntegrallyClosedIn_iff.mp (inferInstanceAs (IsIntegrallyClosedIn W F)) (b3.2.map_of_comp_eq (Subring.inclusion le) (RingHom.id _) rfl)
  rwa [← W.valuation_le_one_iff, map_mul, b2, mul_one, W.valuation_le_one_iff] at this
theorem a0_sat (gd : Gd v D L x) (h : a ∈ ModelLocalRing L x W) {c : Qb p} (o : v (c • a) ≤ 1) : c • a ∈ ModelLocalRing L x W := by
  obtain ⟨y, m, e, b, b1, b2, b3⟩ := h
  exact ⟨y, m, e, b, b1, b2, smul_mul_assoc c a b ▸ gd.2.1 y e _ b3 c (by rwa [← smul_mul_assoc, map_mul, a0_v1 pt b2, mul_one])⟩
theorem exists_valuation_lt_one_zero_in_disc [Algebra.IsAlgebraic (Qb p)⟮x⟯ F] (gd : Gd v D L x) {A : Subring F} (hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing L x W) (h : a ∈ A) (o : v a = 1) (l : W.valuation a < 1) :
    ∃ V, PlaceLiesInResidueDisc L x W V ∧ V.valuation a < 1 := by
  let M : Subring F :=
    { carrier := {z | ∃ c ≠ 0, algebraMap (Qb p) F c ∈ A ∧ algebraMap _ F c * z ∈ A}
      one_mem' := ⟨1, one_ne_zero, by simp⟩
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      mul_mem' := fun ⟨c, c0, c1, c2⟩ ⟨d, d0, d1, d2⟩ => ⟨c * d, mul_ne_zero c0 d0, map_mul (algebraMap _ F) c d ▸ ⟨mul_mem c1 d1, by convert mul_mem c2 d2 using 1; ring⟩⟩
      add_mem' := fun ⟨c, c0, c1, c2⟩ ⟨d, d0, d1, d2⟩ => ⟨c * d, mul_ne_zero c0 d0, map_mul (algebraMap _ F) c d ▸ ⟨mul_mem c1 d1, by convert add_mem (mul_mem d1 c2) (mul_mem c1 d2) using 1; ring⟩⟩
      neg_mem' := fun ⟨c, c0, c1, c2⟩ => ⟨c, c0, c1, by simpa using c2⟩ }
  have le : A ≤ M := fun z m => ⟨1, one_ne_zero, by simpa using m⟩
  have a0 : a ≠ 0 := by rintro rfl; simp at o
  have iv : ∀ {c : Qb p}, 1 ≤ ‖c‖ → algebraMap _ F c⁻¹ ∈ A := fun {c} l => hA.2 (a0_c ((norm_inv c).trans_le (inv_le_one_of_one_le₀ l)))
  obtain ⟨V, v1, v2⟩ := (Ideal.span {(⟨a, le h⟩ : M)}).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨⟨z, c, c0, c1, c2⟩, e⟩ := isUnit_iff_exists_inv.1 (Ideal.span_singleton_eq_top.1 e)
    replace e : a * z = 1 := congrArg Subtype.val e
    obtain rfl : z = a⁻¹ := eq_inv_of_mul_eq_one_right e
    rw [← Algebra.smul_def] at c2
    have := a0_sat pt gd (hA.1 c2) (c := c⁻¹)
    rw [inv_smul_smul₀ c0] at this
    exact ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 l).elim a0 (· (a0_W pt (this (by simp [o]))))
  have lt : V.valuation a < 1 := v2 ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
  have pl : IsPlaceTrivialOnConstants (Qb p) V := SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed (by rintro rfl; exact ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 lt).elim a0 (· trivial)) fun c => v1 ((le_total ‖c‖ 1).elim (fun l => le (hA.2 (a0_c l))) fun l =>
    have c0 : c ≠ 0 := norm_pos_iff.1 (one_pos.trans_le l)
    ⟨c⁻¹, inv_ne_zero c0, iv l, by simp [c0]⟩)
  refine ⟨V, ⟨pl, fun b m => ?_⟩, lt⟩
  obtain ⟨c, e⟩ := SurfaceActionLimitTower.A.place_exists_residue x pl (v1 (le (hA.2 m)))
  refine ⟨c, e, fun u => not_le.1 fun l => ?_⟩
  have c0 : algebraMap _ F c ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 (one_pos.trans_le l))
  have w : W.valuation (1 - algebraMap _ F c⁻¹ * b) = 1 := W.valuation.map_one_sub_of_lt (by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (a0_W pt (hA.1 (iv l))))).trans_lt u)
  have := mul_mem (hA.2 (a0_inv (hA.1 (sub_mem (one_mem A) (mul_mem (iv l) (hA.2 m)))) w)) (iv l)
  rw [map_inv₀, ← mul_inv, sub_mul, one_mul, mul_right_comm, inv_mul_cancel₀ c0, one_mul] at this
  rw [V.valuation.map_sub_swap] at e
  refine ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 e).elim (fun k => ?_) (· (v1 (le this)))
  simp [← sub_eq_zero.1 k, c0] at w
theorem abv_smul_principalPart_lt_one (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {t : F} (t1 : v t = 1) (t2 : W.valuation t < 1) (h : ∀ c : Qb p, c • a ∈ W → v (c • a) < 1) (d c : Qb p)
    (m : c • ((algebraMap _ F d + a) / t) ∈ W) : v (c • ((algebraMap _ F d + a) / t)) < 1 := by
  have t0 : t ≠ 0 := by rintro rfl; simp at t1
  have e : t * c • ((algebraMap _ F d + a) / t) = algebraMap _ F (c * d) + c • a := by rw [mul_smul_comm, mul_div_cancel₀ _ t0, smul_add, map_mul, Algebra.smul_def]
  generalize c • ((algebraMap _ F d + a) / t) = w at *
  have w1 : W.valuation (t * w) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 m)).trans_lt t2
  rw [← one_mul (v w), ← t1, ← map_mul, t1, e]
  rcases lt_or_ge ‖c * d‖ 1 with l | l
  · exact abv_add_lt_of_lt_of_lt na (vc _ ▸ l) (h c (by simpa [e] using sub_mem ((W.valuation_le_one_iff _).1 w1.le) (pt.2.2.1 _ l.le)))
  have c0 : c * d ≠ 0 := norm_pos_iff.1 (one_pos.trans_le l)
  have w2 : W.valuation (1 + ((c * d)⁻¹ * c) • a) < 1 := by
    rw [show 1 + ((c * d)⁻¹ * c) • a = algebraMap _ F (c * d)⁻¹ * (t * w) by rw [e, mul_add, ← map_mul, inv_mul_cancel₀ c0, map_one, mul_smul, Algebra.smul_def], map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (pt.2.2.1 _ ((norm_inv _).trans_le (inv_le_one_of_one_le₀ l))))).trans_lt w1
  exact absurd (W.valuation.map_one_add_of_lt (a0_lt pt (h _ (by simpa using sub_mem ((W.valuation_le_one_iff _).1 w2.le) (one_mem W))))) w2.ne
end ProPGrothendieck.CurveTowers.G
