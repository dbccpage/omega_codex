import Gln.GaussianModel.AllRanks.ThetaLift.SingularTerms

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal Classical
variable {m n k : ℕ} {E R : Type} [Field E] [NumberField E] [CommRing R] {φ : GA n E → ℂ} {Ψ : Mat m n E → ℂ} {t : Matrix (Fin m) (Fin n) E} {A : ℝ}

variable (m R) in
def cut (k : ℕ) : Matrix (Fin m) (Fin m) R := diagonal fun i => if k ≤ i then 1 else 0

theorem cut_mul (X : Matrix (Fin m) (Fin n) R) (i : Fin m) : (cut m R k * X) i = if k ≤ i then X i else 0 := funext fun j => by split <;> simp [cut, *]

theorem unipotent_eq (x : Matrix (Fin m) (Fin m) R) : (unipotent k x).1 = 1 + (x - cut m R k * x) * cut m R k := Matrix.ext fun i j => by
  rw [val_unipotent]; simp only [cut, Matrix.add_apply, mul_diagonal, Matrix.sub_apply, diagonal_mul, of_apply]; grind

theorem cut_unipotent (x) : cut m R k * (unipotent k x).1 = cut m R k := Matrix.ext fun i j => by
  rw [cut, diagonal_mul, unipotent_apply, diagonal_apply]; grind

def space (k : ℕ) (t : Matrix (Fin m) (Fin n) E) : Submodule E (Fin n → E) := rows (if cut m E k * t = 0 then t else cut m E k * t)

section
omit [NumberField E]

theorem mem_space_mul {γ : GL (Fin n) E} {v} : v ∈ space k (t * γ⁻¹.1) ↔ v ᵥ* γ.1 ∈ space k t := by
  have : cut m E k * t * γ⁻¹.1 = 0 ↔ cut m E k * t = 0 := (onRight γ⁻¹).injective.eq_iff' (b := 0) (c := 0) (by simp)
  simp only [space, ← Matrix.mul_assoc, this]; split <;> exact mem_rows_mul

theorem space_unipotent (a) : space k ((unipotent k a).1 * t) = space k t := by
  simp only [space, ← Matrix.mul_assoc, cut_unipotent]
  exact congrArg rows (ite_congr rfl (fun z => by rw [unipotent_eq, Matrix.add_mul, Matrix.mul_assoc, z]; simp) fun _ => rfl)

variable (m n E k) in
def orbits : Setoid (Matrix (Fin m) (Fin n) E) where
  r s t := ∃ a, (unipotent k a).1 * t = s
  iseqv := ⟨fun _ => ⟨0, by simp⟩, fun ⟨a, e⟩ => ⟨-a, by rw [← e, ← unipotent_inv, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]⟩,
    fun ⟨a, e⟩ ⟨b, f⟩ => ⟨a + b, by rw [unipotent_add, Units.val_mul, Matrix.mul_assoc, f, e]⟩⟩

theorem orbits_mul (γ s t) : orbits m n k E s t ↔ orbits m n k E (onRight γ s) (onRight γ t) :=
  exists_congr fun a => by rw [← (onRight γ).injective.eq_iff]; simp only [onRight_apply, Matrix.mul_assoc]

end

theorem exists_unipotent {u} (h : u ∈ radical (space k t)) : ∃ y, rationalMatrix t * u.1 = (unipotent k y).1 * rationalMatrix t := by
  rw [space] at h; split at h
  · exact ⟨0, by simp [mul_radical h]⟩
  obtain ⟨Y, e⟩ := exists_of_radical h
  have z := mul_radical h
  have c : rationalMatrix (cut m E k) = cut m _ k := by simp [rationalMatrix, cut]
  rw [e, Matrix.mul_add, Matrix.mul_one, add_eq_left] at z
  simp only [rationalMatrix_mul₃, c, Matrix.mul_assoc] at e z
  exact ⟨rationalMatrix t * Y, by simp [e, unipotent_eq, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, z]⟩

theorem hasSum_integral_of_le {X Y : Type} [Countable X] [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ] {F : X → Y → ℂ} (m : ∀ i, Measurable (F i)) {b}
    (s : Summable b) (l : ∀ᵐ x ∂μ, ∀ i, ‖F i x‖ ≤ b i) : HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, ∑' i, F i x ∂μ) :=
  hasSum_integral_of_dominated_convergence (fun i _ => b i) (fun i => (m i).aestronglyMeasurable) (ae_all_iff.1 l) (.of_forall fun _ => s) (integrable_const _)
    (l.mono fun _ h => (s.of_norm_bounded h).hasSum)

def term (k : ℕ) (Ψ : Mat m n E → ℂ) (X : Mat m n E) : ℂ := ∫ x, Ψ ((unipotent k x)⁻¹.1 * X) ∂box m E

namespace IsRapid
variable (r : IsRapid Ψ)
include r

variable (k) in
theorem measurable_box (X : Mat m n E) : Measurable fun x : Box m E => Ψ ((unipotent k x)⁻¹.1 * X) :=
  (r.continuous.comp ((Units.continuous_coe_inv.comp continuous_unipotent).matrix_mul continuous_const)).measurable

theorem measurable_term (X : Mat m n E) : Measurable fun h : GA n E => term k Ψ (X * h.1) :=
  (StronglyMeasurable.integral_prod_right' (f := fun p : GA n E × Box m E => Ψ ((unipotent k p.2)⁻¹.1 * (X * p.1.1))) (r.continuous.comp <|
    (Units.continuous_coe_inv.comp continuous_unipotent.snd').matrix_mul (continuous_const.matrix_mul Units.continuous_val.fst')).stronglyMeasurable).measurable

variable (k) in
theorem dominated_box (h : GA n E) : ∃ b, Summable b ∧ ∀ᵐ x ∂box m E, ∀ t : Matrix (Fin m) (Fin n) E, ‖Ψ ((unipotent k x)⁻¹.1 * (rationalMatrix t * h.1))‖ ≤ b t := by
  obtain ⟨C, c, mem⟩ := exists_box m E
  obtain ⟨b, s, l⟩ := r.dominated (c.image (continuous_unipotent (k := k))) (isCompact_singleton (x := h))
  exact ⟨b, s, mem.mono fun x p t => by rw [← Matrix.mul_assoc]; exact l t _ ⟨x, p, rfl⟩ h rfl⟩

variable (k) in
theorem hasSum_term {X : Type} {j : X → Matrix (Fin m) (Fin n) E} (i : j.Injective) (h : GA n E) :
    HasSum (fun i => term k Ψ (rationalMatrix (j i) * h.1)) (∫ x, ∑' i, Ψ ((unipotent k x)⁻¹.1 * (rationalMatrix (j i) * h.1)) ∂box m E) :=
  have ⟨_, s, l⟩ := r.dominated_box k h
  have := i.countable
  hasSum_integral_of_le (fun _ => r.measurable_box k _) (s.comp_injective i) (l.mono fun _ l _ => l _)

theorem tsum_orbit {u} (mem : u ∈ radical (space k t)) (h : GA n E) : ∑' s : Quotient.mk (orbits m n k E) ⁻¹' {⟦t⟧}, term k Ψ (rationalMatrix s.1 * (u * h).1) =
    ∑' s : Quotient.mk (orbits m n k E) ⁻¹' {⟦t⟧}, term k Ψ (rationalMatrix s.1 * h.1) := by
  obtain ⟨y, e⟩ := exists_unipotent mem
  have mul (x y : Box m E) (X : Mat m n E) : (unipotent k x).1 * ((unipotent k y).1 * X) = (unipotent k (x + y)).1 * X := by rw [unipotent_add, Units.val_mul, Matrix.mul_assoc]
  rw [(r.hasSum_term k Subtype.val_injective _).tsum_eq, (r.hasSum_term k Subtype.val_injective _).tsum_eq]
  refine .trans ?_ (integral_box_add (fun a x => ?_) (-y))
  · refine integral_congr_ae (.of_forall fun x => tsum_congr fun s => ?_)
    obtain ⟨a, q⟩ := Quotient.exact s.2
    rw [← q, rationalMatrix_mul₃, rationalMatrix_val, global_unipotent, Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rationalMatrix t), e]
    simp only [unipotent_inv, Matrix.mul_assoc, mul]; congr 4; abel
  · have keep (s) : s ∈ Quotient.mk (orbits m n k E) ⁻¹' {⟦t⟧} ↔ onLeft (unipotent k a) s ∈ Quotient.mk (orbits m n k E) ⁻¹' {⟦t⟧} :=
      (Quotient.sound (s := orbits m n k E) (a := onLeft (unipotent k a) s) (b := s) ⟨a, rfl⟩).symm.congr_left
    rw [← ((onLeft (unipotent k a)).subtypeEquiv keep).tsum_eq]
    refine tsum_congr fun s => ?_
    simp only [Equiv.subtypeEquiv_apply, onLeft_apply, rationalMatrix_mul₃, rationalMatrix_val, global_unipotent, unipotent_inv, Matrix.mul_assoc, mul, neg_add_rev, neg_add_cancel_right]

variable [NeZero n] (z : Ψ 0 = 0) (c : IsCusp φ) (b : Below (-(A + 1)) A φ) (big : rate m n E ≤ A)
include z b big

variable (k) in
theorem term_lt_top : ∫⁻ h, ‖φ h‖ₑ * ∑' t : Matrix (Fin m) (Fin n) E, ‖term k Ψ (rationalMatrix t * h.1)‖ₑ ∂vol n E < ⊤ := by
  obtain ⟨C, c, mem⟩ := exists_box m E
  obtain ⟨B, i, l⟩ := r.right_le b big (c.image (continuous_unipotent (k := k)))
  refine (lintegral_mono fun h => ?_).trans_lt i
  refine (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun t => enorm_integral_le_lintegral_enorm _)).trans ?_
  rw [← lintegral_tsum fun t => (r.measurable_box k _).enorm.aemeasurable, ← lintegral_const_mul' _ _ enorm_ne_top]
  exact lintegral_le_const (mem.mono fun x p => by simpa only [mass_eq z, Matrix.mul_assoc] using l _ ⟨x, p, rfl⟩ h)

include c

theorem pairs_singular : Pairs φ (fun h => ∑' t : Matrix (Fin m) (Fin n) E, if space k t = ⊤ then 0 else term k Ψ (rationalMatrix t * h.1)) 0 := by
  let G (t : Matrix (Fin m) (Fin n) E) (h : GA n E) := if space k t = ⊤ then 0 else term k Ψ (rationalMatrix t * h.1)
  let V : Quotient (orbits m n k E) → _ := Quotient.lift (space k) fun s t ⟨a, e⟩ => e ▸ space_unipotent a
  let π := Quotient.mk (orbits m n k E)
  have sum (t h) : ∑' s : π ⁻¹' {π t}, G s h = if space k t = ⊤ then 0 else ∑' s : π ⁻¹' {π t}, term k Ψ (rationalMatrix s.1 * h.1) := by
    have (s : π ⁻¹' {π t}) : space k s.1 = space k t := congrArg V s.2
    simp only [G, this]; split <;> simp
  have le (t h) : ‖G t h‖ ≤ ‖term k Ψ (rationalMatrix t * h.1)‖ := by simp only [G]; split <;> simp
  refine (c.orthogonal (V := V) (e := fun γ => Quotient.congr (onRight γ⁻¹) (orbits_mul _)) (F := fun O h => ∑' s : π ⁻¹' {O}, G s h)
    (fun γ => Quotient.ind fun t v => mem_space_mul) (fun O => .tsum fun s => .ite (.const _) measurable_const (r.measurable_term _)) (fun γ => Quotient.ind fun t h => ?_)
    (Quotient.ind fun t u m h => ?_) (Quotient.ind fun t h e => ?_) ((lintegral_mono fun h => mul_le_mul' le_rfl ?_).trans_lt (r.term_lt_top k z b big))).congr (fun h => ?_) rfl
  · rw [← ((onRight γ⁻¹).subtypeEquiv (p := (· ∈ π ⁻¹' {π t})) fun s => Quotient.eq.trans ((orbits_mul γ⁻¹ s t).trans Quotient.eq.symm)).tsum_eq]
    refine tsum_congr fun s => if_congr ?_ rfl ?_ <;> rw [Equiv.subtypeEquiv_apply, Subtype.coe_mk, onRight_apply]
    · simp only [Submodule.eq_top_iff', mem_space_mul]; exact (vecMul_surjective_iff_isUnit.2 γ.isUnit).forall.symm
    · rw [rationalMatrix_mul₃, rationalMatrix_val, Matrix.mul_assoc, ← Units.val_mul, map_inv, inv_mul_cancel_left]
  · exact (sum t _).trans ((if_congr .rfl rfl (r.tsum_orbit m h)).trans (sum t h).symm)
  · refine (sum t h).trans (ite_eq_left_iff.2 fun ne => (tsum_congr fun s => ?_).trans tsum_zero)
    obtain rfl : t = 0 := by have := eq_zero_of_rows (e.resolve_right ne); split at this <;> tauto
    obtain ⟨a, q⟩ := Quotient.exact s.2
    simp [← q, term, z]
  · rw [← ENNReal.tsum_fiberwise _ π]
    exact ENNReal.tsum_le_tsum fun O => enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun s => enorm_le_iff_norm_le.2 (le _ _))
  · exact (((r.hasSum_term k Function.injective_id h).summable.norm.of_norm_bounded (le · h)).hasSum.tsum_fiberwise π).tsum_eq

theorem pairs_constant {Y : Type} [Countable Y] (t : Y → Matrix (Fin m) (Fin n) E) (inj : Function.Injective fun p : GL (Fin n) E × Y => t p.2 * p.1.1)
    (reg : ∀ s, space k s = ⊤ ↔ ∃ (γ : GL (Fin n) E) (y : Y), t y * γ.1 = s) :
    Pairs φ (fun h => ∫ x, theta Ψ (unipotent k x) h ∂box m E) (∫ h, φ h * ∑' y, term k Ψ (rationalMatrix (t y) * h.1) ∂.haar) := by
  have e (γ y) (h : GA n E) : rationalMatrix (t y) * (global γ * h).1 = rationalMatrix (t y * γ.1) * h.1 := by rw [rationalMatrix_mul₃, rationalMatrix_val, Units.val_mul, Matrix.mul_assoc]
  refine ((r.pairs_singular (k := k) z c b big).add (.unfold c (.tsum fun y => r.measurable_term (rationalMatrix (t y)))
    ((lintegral_mono fun h => mul_le_mul' le_rfl ?_).trans_lt (r.term_lt_top k z b big)))).congr (fun h => ?_) (zero_add _)
  · refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective inj _)
    rw [ENNReal.tsum_prod']; simp only [e]; exact ENNReal.tsum_le_tsum fun _ => enorm_tsum_le_tsum_enorm
  · have s := r.hasSum_term k Function.injective_id h
    simp only [e, theta, Matrix.mul_assoc]
    refine .trans ?_ ((s.summable.tsum_subtype_add_tsum_subtype_compl (.range fun p : GL (Fin n) E × Y => t p.2 * p.1.1)).trans s.tsum_eq)
    rw [add_comm]; congr 1
    · exact ((tsum_range (fun t => term k Ψ (rationalMatrix t * h.1)) inj).trans (s.summable.comp_injective inj).tsum_prod).symm
    · exact ((tsum_subtype _ fun t => term k Ψ (rationalMatrix t * h.1)).trans (tsum_congr fun s => by simp [Set.indicator, reg, ← not_exists])).symm

end IsRapid
end Grand.Edge
