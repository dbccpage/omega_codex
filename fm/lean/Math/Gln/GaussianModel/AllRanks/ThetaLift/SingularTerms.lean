import Gln.GaussianModel.AllRanks.ThetaLift.Poisson
import Gln.GaussianModel.AllRanks.ThetaLift.EisensteinOrthogonality

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal Classical
variable {m n : ℕ} {E : Type} [Field E] [NumberField E] {φ : GA n E → ℂ}

theorem IsCusp.pairs_rows (c : IsCusp φ) {Φ : Mat m n E → ℂ} (r : Continuous Φ) {S : Set (Matrix (Fin m) (Fin n) E)} (inv : ∀ γ : GL (Fin n) E, ∀ t ∈ S, t * γ.1 ∈ S)
    (sing : ∀ t ∈ S, rows t ≠ ⊤) (fin : ∫⁻ h, ‖φ h‖ₑ * mass Φ 1 h ∂vol n E < ⊤) : Pairs φ (fun h => ∑' t : ↥(S \ {0}), Φ (rationalMatrix t.1 * h.1)) 0 := by
  have keep (γ t) : t ∈ S \ {0} ↔ onRight γ t ∈ S \ {0} :=
    and_congr ⟨inv γ t, fun h => (onRight γ).left_inv t ▸ inv γ⁻¹ _ h⟩ ((onRight γ).injective.eq_iff' (b := 0) (c := 0) (by simp)).not.symm
  refine c.orthogonal (X := ↥(S \ {0})) (F := fun t h => Φ (rationalMatrix t.1 * h.1)) (V := fun t => rows t.1) (e := fun γ => (onRight γ⁻¹).subtypeEquiv (keep _))
    (fun γ t _ => mem_rows_mul (t := t.1) (γ := γ))
    (fun t => (r.comp' (continuous_const.matrix_mul Units.continuous_val)).measurable) (fun γ t g => ?_) (fun t u h g => ?_)
    (fun t _ h => (h.elim (t.2.2 ∘ eq_zero_of_rows) (sing _ t.2.1)).elim) ((lintegral_mono fun g => mul_le_mul' le_rfl ?_).trans_lt fin)
  · rw [Equiv.subtypeEquiv_apply, Subtype.coe_mk, onRight_apply, rationalMatrix_mul₃, rationalMatrix_val, Matrix.mul_assoc, ← Units.val_mul, map_inv, inv_mul_cancel_left]
  · rw [Units.val_mul, ← Matrix.mul_assoc, mul_radical h]
  · simpa using tsum_le_mass Subtype.val_injective (fun t : ↥(S \ {0}) => t.2.2) Φ 1 g

theorem IsCusp.pairs_columns (c : IsCusp φ) {Φ : Mat n m E → ℂ} (r : Continuous Φ) {S : Set (Matrix (Fin n) (Fin m) E)} (inv : ∀ γ : GL (Fin n) E, ∀ t ∈ S, γ.1 * t ∈ S)
    (sing : ∀ t ∈ S, t.vecMulLinear.ker ≠ ⊥) (fin : ∫⁻ g, ‖φ g‖ₑ * mass Φ g 1 ∂vol n E < ⊤) : Pairs φ (fun g => ∑' t : ↥(S \ {0}), Φ (g⁻¹.1 * rationalMatrix t.1)) 0 := by
  have keep (γ t) : t ∈ S \ {0} ↔ onLeft γ t ∈ S \ {0} :=
    and_congr ⟨inv γ t, fun h => (onLeft γ).left_inv t ▸ inv γ⁻¹ _ h⟩ ((onLeft γ).injective.eq_iff' (b := 0) (c := 0) (by simp)).not.symm
  refine c.orthogonal (V := fun t => t.1.vecMulLinear.ker) (e := fun γ => (onLeft γ).subtypeEquiv (keep _)) (by simp)
    (fun t => (r.comp (Units.continuous_coe_inv.matrix_mul continuous_const)).measurable) (fun γ t g => ?_) (fun t u h g => ?_)
    (fun t _ h => (h.elim (sing _ t.2.1) fun e => t.2.2 (ext_iff_vecMul.2 fun v => by simpa using Submodule.eq_top_iff'.1 e v)).elim)
    ((lintegral_mono fun g => mul_le_mul' le_rfl ?_).trans_lt fin)
  · rw [Equiv.subtypeEquiv_apply, Subtype.coe_mk, onLeft_apply, rationalMatrix_mul₃, rationalMatrix_val, ← Matrix.mul_assoc, ← Units.val_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
  · rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, radical_mul (inv_mem h) fun _ => id]
  · simpa using tsum_le_mass Subtype.val_injective (fun t : ↥(S \ {0}) => t.2.2) Φ g 1

theorem tsum_split {X : Type} [Zero X] {f : X → ℂ} (s : Summable f) (S : Set X) : ∑' t : ↥(S \ {0}), f t + S.indicator f 0 = ∑' t : S, f t := by
  rw [tsum_subtype, tsum_subtype, (s.indicator S).tsum_eq_add_tsum_ite 0, add_comm]
  exact congrArg _ (tsum_congr fun t => by by_cases z : t = 0 <;> simp [z, Set.indicator])

theorem IsRapid.theta_split {Φ : Mat m n E → ℂ} (r : IsRapid Φ) (g h) :
    ∑' t : ↥((.univ : Set (Matrix (Fin m) (Fin n) E)) \ {0}), Φ (g⁻¹.1 * rationalMatrix t.1 * h.1) = theta Φ g h - Φ 0 := by
  rw [theta, ← tsum_univ fun t => Φ (g⁻¹.1 * rationalMatrix t * h.1), ← tsum_split (r.slide g⁻¹ h).summable .univ]; simp

omit [NumberField E] in
theorem rows_eq_top {t : Matrix (Fin n) (Fin n) E} : rows t = ⊤ ↔ IsUnit t := LinearMap.range_eq_top.trans vecMul_surjective_iff_isUnit

omit [NumberField E] in
theorem isUnit_iff_det {t : Matrix (Fin n) (Fin n) E} : IsUnit t ↔ t.det ≠ 0 := (isUnit_iff_isUnit_det t).trans isUnit_iff_ne_zero

omit [NumberField E] in
theorem tsum_regular {f : Matrix (Fin n) (Fin n) E → ℂ} (s : Summable f) : ∑' t : {t : Matrix (Fin n) (Fin n) E // t.det = 0}, f t + ∑' γ : GL (Fin n) E, f γ.1 = ∑' t, f t := by
  rw [← tsum_range f Units.val_injective, tsum_congr_set_coe f (show Set.range Units.val = {t | t.det = 0}ᶜ from Set.ext fun _ => isUnit_iff_det)]
  exact s.tsum_subtype_add_tsum_subtype_compl _

theorem IsCusp.pairs_theta_zero_of_lt_columns (c : IsCusp φ) (l : m < n) {Φ : Mat n m E → ℂ} (r : IsRapid Φ) (z : Φ 0 = 0) {A} (b : Below (-(A + 1)) (-A) φ) (big : rate n m E ≤ A) (h) :
    Pairs φ (theta Φ · h) 0 := by
  have : NeZero n := .of_gt l
  refine (c.pairs_columns (r.right h).continuous (S := .univ) (by simp) (fun _ _ => LinearMap.ker_ne_bot_of_finrank_lt (by simpa)) ((r.right h).left_lt_top b big)).congr (fun g => ?_) rfl
  rw [r.theta_split, z, sub_zero]

structure IsTame (φ : GA n E → ℂ) : Prop extends IsCusp φ where
  below (s A : ℝ) : Below s A φ

theorem IsCusp.isTame (c : IsCusp φ) (d : ∀ s, Grows s φ) {η : ℝ → ℂ} (m : Measurable η) (b : ∃ C, ∀ p, ‖η p‖ ≤ C) (k : HasCompactSupport η) :
    IsTame fun g => η (detPos g) * φ g := ⟨c.weight m, fun s => (below_of_grows (d s) c.left).weight b k⟩

namespace IsTame
variable (c : IsTame φ)
include c

protected theorem power (z) : IsTame fun g => power z g * φ g := ⟨c.1.power z, fun s A => by simpa using (c.below s (A - finrank ℚ E * n * z.re)).power z⟩

theorem lt_top [NeZero n] {Φ : Mat n n E → ℂ} (r : IsRapid Φ) : ∫⁻ g, ‖φ g‖ₑ * ∑' γ, ‖Φ (global γ * g).1‖ₑ ∂vol n E < ⊤ :=
  (lintegral_mono fun g => mul_le_mul' le_rfl (by simpa [rationalMatrix_val] using tsum_le_mass Units.val_injective Units.ne_zero Φ 1 g)).trans_lt (r.right_lt_top (c.below _ _) le_rfl)

theorem integrable [NeZero n] {Φ : Mat n n E → ℂ} (r : IsRapid Φ) : Integrable (fun g => φ g * Φ g.1) .haar :=
  integrable_unfold c.1 (r.continuous.comp Units.continuous_val).measurable (c.lt_top r)

variable (l : 2 ≤ n)
include l

theorem pairs_const (z : ℂ) : Pairs φ (fun _ => z) 0 := by
  have : NeZero n := .of_gt l
  obtain ⟨Φ, b, u, v⟩ : ∃ Φ : Mat 1 n E → ℂ, IsBruhat Φ ∧ Φ 0 = z ∧ hat Φ 0 = 0 := by
    have := (AdeleRing.algebraMap_injective (𝓞 E) E).nontrivial
    obtain ⟨b, B, -, o, s⟩ := exists_bump (isOpen_ne.mem_nhds (zero_ne_one' (Fin 1 × Fin n → Adele E)))
    refine ⟨fun X => z * b (fun p => X p.1 p.2) + -z * b ((fun p => X p.1 p.2) + 1), (B.const_mul z).add ((B.translate 1).const_mul (-z)), ?_, ?_⟩
    · change z * b 0 + -z * b (0 + 1) = z
      simp [o, not_not.1 fun z => s 1 z rfl]
    · refine ((B.1.const_mul z).transform_add ((B.1.translate 1).const_mul (-z)) 0).trans ?_
      rw [transform_const_mul, transform_const_mul, transform_translate fun y => (b y : ℂ)]; simp
  have p := c.1.pairs_rows b.rapid.continuous (S := .univ) (by simp) (fun t _ e => by simpa using l.trans (le_card_of_rows e .univ (by simp)))
    (b.rapid.right_lt_top (c.below _ _) le_rfl)
  have q := (c.power (-1)).1.pairs_theta_zero_of_lt_columns l (isBruhat_iff.1 b).2 v ((c.power _).below _ _) le_rfl 1
  refine (q.move.sub p).congr (fun g => ?_) (sub_self _)
  have := b.rapid.theta_split 1 g
  simp only [inv_one, Units.val_one, Matrix.one_mul] at this
  rw [this, b.theta_eq]; simp [u, power]

theorem pairs_rows {Φ : Mat m n E → ℂ} (r : IsRapid Φ) {S : Set (Matrix (Fin m) (Fin n) E)} (inv : ∀ γ : GL (Fin n) E, ∀ t ∈ S, t * γ.1 ∈ S)
    (sing : ∀ t ∈ S, rows t ≠ ⊤) : Pairs φ (fun h => ∑' t : S, Φ (rationalMatrix t.1 * h.1)) 0 :=
  have : NeZero n := .of_gt l
  ((c.1.pairs_rows r.continuous inv sing (r.right_lt_top (c.below _ _) le_rfl)).add (c.pairs_const l (if 0 ∈ S then Φ 0 else 0))).congr
    (fun g => by simpa [Set.indicator] using tsum_split (r.right g).summable S) (add_zero _)

theorem pairs_columns {Φ : Mat n m E → ℂ} (r : IsRapid Φ) {S : Set (Matrix (Fin n) (Fin m) E)} (inv : ∀ γ : GL (Fin n) E, ∀ t ∈ S, γ.1 * t ∈ S)
    (sing : ∀ t ∈ S, t.vecMulLinear.ker ≠ ⊥) : Pairs φ (fun g => ∑' t : S, Φ (g⁻¹.1 * rationalMatrix t.1)) 0 :=
  have : NeZero n := .of_gt l
  ((c.1.pairs_columns r.continuous inv sing (r.left_lt_top (c.below _ _) le_rfl)).add (c.pairs_const l (if 0 ∈ S then Φ 0 else 0))).congr
    (fun g => by simpa [Set.indicator] using tsum_split (r.left g⁻¹).summable S) (add_zero _)

theorem singular {Φ : Mat n n E → ℂ} (r : IsRapid Φ) : Pairs φ (fun g => ∑' t : {t : Matrix (Fin n) (Fin n) E // t.det = 0}, Φ (rationalMatrix t.1 * g.1)) 0 :=
  c.pairs_rows l r (S := {t | t.det = 0}) (by simp +contextual) fun _ z e => isUnit_iff_det.1 (rows_eq_top.1 e) z

theorem pairs_theta {Φ : Mat n n E → ℂ} (r : IsRapid Φ) : Pairs φ (fun g => ∑' t : Matrix (Fin n) (Fin n) E, Φ (rationalMatrix t * g.1)) (∫ g, φ g * Φ g.1 ∂.haar) :=
  have : NeZero n := .of_gt l
  ((c.singular l r).add (.unfold c.1 (r.continuous.comp' Units.continuous_val).measurable (c.lt_top r))).congr (fun g => tsum_regular (r.right g).summable) (zero_add _)

end IsTame
end Grand.Edge
