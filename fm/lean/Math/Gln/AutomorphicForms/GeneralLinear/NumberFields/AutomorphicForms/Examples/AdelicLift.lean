import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RankTwoLemmas
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.Main

open NumberField Filter Complex RamanujanSelberg CongruenceSubgroup
open UpperHalfPlane hiding I
open FiniteCoverTheory.Rational
open GeneralLinearForms.ConverseTheoremPreliminaries (IsSmoothOnRealGroup wd)
open scoped MatrixGroups Classical ContDiff Topology

noncomputable section
namespace GeneralLinearForms.Examples₂
namespace Lift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top Matrix.GeneralLinearGroup
open Automorphic.Example (real rat)

def sg (w : InfinitePlace ℚ) (e : w.Completion ≃+* ℝ) (x : ℝ) : Ad ℚ := (Pi.single (M := fun w : InfinitePlace ℚ => w.Completion) w (e.symm x), 0)

theorem real_single (w : InfinitePlace ℚ) (e : w.Completion ≃+* ℝ) (x : ℝ) : real (sg w e x) = x := by
  obtain rfl : w = Rat.infinitePlace := Subsingleton.elim _ _
  have h : (InfinitePlace.Completion.extensionEmbeddingOfIsReal (v := Rat.infinitePlace) (IsTotallyReal.isReal _)).comp e.symm.toRingHom = RingHom.id ℝ :=
    Subsingleton.elim _ _
  have := RingHom.congr_fun h x
  refine Eq.trans ?_ this
  change InfinitePlace.Completion.extensionEmbeddingOfIsReal (v := Rat.infinitePlace) (IsTotallyReal.isReal _)
    (Pi.single (M := fun w : InfinitePlace ℚ => w.Completion) Rat.infinitePlace (e.symm x) Rat.infinitePlace) = _
  rw [Pi.single_eq_same]; rfl

variable (w : InfinitePlace ℚ) (e : w.Completion ≃+* ℝ)

theorem jInf_apply (h : GL (Fin 2) ℝ) (a b) : (infinitePlaceEmbedding w e h).val a b = (1 : Matrix (Fin 2) (Fin 2) (Ad ℚ)) a b + sg w e ((h.val - 1) a b) := rfl

theorem part_jInf (h : GL (Fin 2) ℝ) : part (infinitePlaceEmbedding w e h) = h.val := by
  ext a b
  rw [part_apply, jInf_apply, map_add, real_single]
  by_cases c : a = b <;> simp [Matrix.one_apply, c]

theorem level_jInf (N : ℕ) [NeZero N] {h : GL (Fin 2) ℝ} (p : 0 < h.val.det) : infinitePlaceEmbedding w e h ∈ level N := by
  refine level_of_real (fun v => ?_) (by rwa [part_jInf])
  refine Units.ext (Matrix.ext fun a b => ?_)
  change GaussianFoundations.Ideles.ev v ((infinitePlaceEmbedding w e h).val a b) = _
  have z (x) : GaussianFoundations.Ideles.ev v (sg w e x) = 0 := rfl
  rw [jInf_apply, map_add, z]
  by_cases c : a = b <;> simp [Matrix.one_apply, c]

variable {N : ℕ} [NeZero N] {Φ : Mat → ℂ} {φ : G ℚ 2 → ℂ}

theorem exists_left (L : Lifts N Φ φ) (g : G ℚ 2) : ∃ y : GL (Fin 2) ℝ, 0 < y.val.det ∧
    ∀ h : GL (Fin 2) ℝ, 0 < h.val.det → φ (g * infinitePlaceEmbedding w e h) = Φ (y * h).val := by
  obtain ⟨γ, u, m, rfl⟩ := exists_level N g
  refine ⟨map real u, det_part m.1, fun h p => ?_⟩
  rw [mul_assoc, L γ _ (mul_mem m (level_jInf w e N p)), map_mul, part_jInf]; rfl

theorem det_auxMatrix_eq : (LaplaceEigenvalues.ep (n := 2)).val.det = -1 := by simp [LaplaceEigenvalues.ep]

theorem auxMatrix_mul_eq : (LaplaceEigenvalues.ep (n := 2)) * LaplaceEigenvalues.ep = 1 := Units.ext LaplaceEigenvalues.ep.val_inv

theorem exists_two_left (L : Lifts N Φ φ) (g : G ℚ 2) : ∃ y y' : GL (Fin 2) ℝ, ∀ h, φ (g * infinitePlaceEmbedding w e h) = cut Φ (y * h) + cut Φ (y' * h) := by
  obtain ⟨y, p, a⟩ := exists_left w e L g
  obtain ⟨y', p', a'⟩ := exists_left w e L (g * infinitePlaceEmbedding w e LaplaceEigenvalues.ep)
  refine ⟨y, y' * LaplaceEigenvalues.ep, fun h => ?_⟩
  have d : (y * h).val.det = y.val.det * h.val.det := Matrix.det_mul ..
  have d1 : (LaplaceEigenvalues.ep * h).val.det = -h.val.det := by rw [Units.val_mul, Matrix.det_mul, det_auxMatrix_eq]; ring
  have d' : (y' * LaplaceEigenvalues.ep * h).val.det = y'.val.det * -h.val.det := by rw [mul_assoc, ← d1]; exact Matrix.det_mul ..
  obtain q | q := lt_or_gt_of_ne h.det_ne_zero
  · have := a' (LaplaceEigenvalues.ep * h) (by rw [d1]; linarith)
    rw [mul_assoc, ← map_mul, ← mul_assoc _ _ h, auxMatrix_mul_eq, one_mul, ← mul_assoc] at this
    rw [this, cut, cut, ite_eq_right (by rw [d]; nlinarith), ite_eq_left (by rw [d']; nlinarith), zero_add]
  · rw [a h q, cut, cut, ite_eq_left (by rw [d]; positivity), ite_eq_right (by rw [d']; nlinarith), add_zero]

theorem infAt (L : Lifts N Φ φ) {l} (H : InfAt (MonoidHom.id _) (cut Φ) l) : InfAt (infinitePlaceEmbedding w e) φ l := by
  refine (s_ClassicalMaassForms_St_inf1 _ _ _ _ _).2 fun g => ?_
  obtain ⟨y, y', a⟩ := exists_two_left w e L g
  obtain ⟨P, m, t⟩ := s_ClassicalMaassForms_St_infL 2 _ (MonoidHom.id _) l H.1
  have := P.add_mem (t _ ((m _).2 H) y).1 (t _ ((m _).2 H) y').1
  rw [funext a]; exact (m _).1 this

theorem turn_eq (k : ℤ) (f : ℍ → ℂ) {g : GL (Fin 2) ℝ} (p : 0 < g.val.det) : turn k (f ∘ ofComplex) g.val I =
    f (g • UpperHalfPlane.I) * (((√g.val.det : ℝ) : ℂ) / ((g.val 1 0 : ℝ) * I + (g.val 1 1 : ℝ))) ^ k := by
  rw [turn, Function.comp, ofComplex_apply_of_im_pos (act_pos p I_pos)]
  congr 2
  exact UpperHalfPlane.ext (coe_smul_of_det_pos (g := g) p UpperHalfPlane.I).symm

theorem rot_I {o : GL (Fin 2) ℝ} (h : o.val * o.val.transpose = 1) (d : o.val.det = 1) : o • UpperHalfPlane.I = UpperHalfPlane.I := by
  have p : 0 < o.val.det := by rw [d]; exact one_pos
  have a := congrFun₂ h 0 0
  have b := congrFun₂ h 1 1
  rw [Matrix.det_fin_two] at d
  simp [Matrix.mul_apply] at a b
  have e1 : o.val 0 0 = o.val 1 1 := by nlinarith [sq_nonneg (o.val 0 0 - o.val 1 1), sq_nonneg (o.val 0 1 + o.val 1 0)]
  have e2 : o.val 0 1 = -o.val 1 0 := by nlinarith [sq_nonneg (o.val 0 0 - o.val 1 1), sq_nonneg (o.val 0 1 + o.val 1 0)]
  refine UpperHalfPlane.ext ?_
  rw [coe_smul_of_det_pos (g := o) p, div_eq_iff (denom_ne_zero _ _)]
  simp only [num, denom, e1, e2, coe_I]
  push_cast
  linear_combination (-(o.val 1 0 : ℝ) : ℂ) * I_mul_I

end Lift
open Lift GeneralLinearForms.Main.Top

theorem s_lift (h2 : St_one ℚ) (h3 : ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) b s k f, St_cut χ b s k f)
    (N : ℕ) (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) (s : ℂ) (k : ℤ) (f : ℍ → ℂ) : St_lift χ b s k f := fun G => by
  have := NeZero.of_pos G.1
  have H := G.2.2
  obtain ⟨φ, L⟩ := H.exists_lift
  obtain ⟨E, rfl, l, e⟩ := L.exists_eigenform H
  obtain ⟨c, S⟩ := h2 E
  let F : RamanujanSelberg.Form ℚ := ⟨2, two_pos, E.φ, c⟩
  have sat (v : Pl ℚ) (n : ¬nm v ∣ N) : Sat v E.φ (two (b (nm v)) (χ (nm v))) := by
    have := S v (l ▸ mt dvd_level_iff.1 n)
    rwa [← two_eq, (e v).1, (e v).2] at this
  have inf (τ : ℚ →+* ℂ) : RamanujanSelberg.HasInfinitesimalCharacter τ E.φ {s, -s} := (s_ClassicalMaassForms_St_q2 2 τ
    (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal _)) E.φ).1 _ (infAt _ _ L (h3 N χ b s k f G)) τ
  refine ⟨E.φ, c, fun w e g p => ?_, fun w e k0 o a d g => ?_, fun v a n => ⟨fun h => ?_, fun h => h ▸ sat v n⟩, fun τ l => ⟨fun h => ?_, fun h => h ▸ inf τ⟩⟩
  · rw [L.eq (level_jInf w e N p), part_jInf, turn_eq k f p]
  · obtain ⟨y, p, t⟩ := exists_left w e L g
    have t1 := t 1 (by simp)
    rw [map_one, mul_one, mul_one] at t1
    have q : 0 < (y * o).val.det := by rw [Units.val_mul, Matrix.det_mul, d, mul_one]; exact p
    rw [t o (by rw [d]; exact one_pos), t1, turn_eq k f p, turn_eq k f q, k0, zpow_zero, zpow_zero, mul_smul, rot_I a d]
  · exact satake_uniqueness ℚ F v _ _ h (sat v n)
  · obtain ⟨M, -, u⟩ := (exact_transfers_aux_one ℚ).2.2.2.1 F (fun v => two (b (nm v)) (χ (nm v))) ((eventually_not_dvd N).mono sat)
    exact (u τ _ h).trans (u τ _ (inf τ)).symm

end GeneralLinearForms.Examples₂
