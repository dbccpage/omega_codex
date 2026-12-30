import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.RankinSelbergZeros
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.GaugeEstimate
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSupportGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.SmoothVectorGaugeEstimate GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def IO (o : G k n) : Prop := ∀ a b, IsIntegralAdele₂ (o.val a b) ∧ IsIntegralAdele₂ (o.inv a b)
theorem io_of_mem_Om {C : ℝ} {o : G k n} (hO : o ∈ BoundedEntriesSet₂ C) : IO o := fun a b => ⟨(hO a b).1.2, (hO a b).2.2⟩
theorem localComponent_mem_KO_of_io (hc : AdelicGLComponentProperties k n) {o : G k n} (hO : IO o) (w : Pl k) : gv w o ∈ KO w n :=
  (hc.ko w _).2 fun a b => ⟨(hO a b).1 w, (hO a b).2 w⟩

theorem itg (A : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hp : St_psi) (M : MatApi (Ad k) n) {c : k} {D W₀ : (Ad k)ˣ} (hD : IsDif D) (iW : IsIntegralAdele₂ W₀.val)
    {W : G k n → ℂ} (hN : ∀ y g, Uni y → W (y * g) = psi (algebraMap k _ c * sup 0 y) * W g)
    (lev : ∀ y g, Near Set.univ 0 W₀ y → W (g * y) = W g)
    {y o : G k n} {t : Fin n → (Ad k)ˣ} (hy : Uni y) (hO : IO o) (ne : W (y * dg t * o) ≠ 0) (i : Fin n) (b : i.val + 1 < n) (v : Pl k) :
    ‖pv v (algebraMap k _ c * (W₀ * D⁻¹ * rt t i).val)‖ ≤ 1 := by
  have key : ∀ x, W (y * dg t * o * (o⁻¹ * el i x * o)) = psi (algebraMap k _ c * ((rt t i).val * x)) * W (y * dg t * o) := fun x => by
    obtain ⟨d1, -, d2⟩ := M.col (i + 1) (Pi.single (.last _) ((rt t i).val * x)) 0
    have e : dg t * el i x = el i ((rt t i).val * x) * dg t := Units.ext (by
      rw [Units.val_mul, Units.val_mul, (elementary_val_inv i b _).1, (elementary_val_inv i b _).1]
      rw [mul_add, add_mul, mul_one, one_mul, add_right_inj]
      refine Matrix.ext fun a' b' => ?_
      simp only [dg, diagonal_mul, mul_diagonal, Matrix.single_apply]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e
        simp [rt, b, mul_right_comm _ x]
      · simp)
    have s := M.sup 0 _ _ hy d1.1
    rw [d2, if_pos ⟨by omega, b⟩, lst_eq_apply_last₂, Pi.single_eq_same] at s
    have u : Uni (y * el i ((rt t i).val * x)) := (M.z0 _).2.1.2 ((M.zs 0).2.1 _ _ ((M.z0 _).2.1.1 hy) ((M.z0 _).2.1.1 d1.1))
    rw [show y * dg t * o * (o⁻¹ * el i x * o) = y * (dg t * el i x) * o by group, e,
      show y * (el i ((rt t i).val * x) * dg t) * o = (y * el i ((rt t i).val * x)) * (dg t * o) by group, hN _ _ u,
      show y * dg t * o = y * (dg t * o) by group, hN _ _ hy, el, s, mul_add, (hp k).1]
    ring
  have mp := fun (R' : Type) [CommRing R'] (f : Ad k →+* R') (i : Fin n) x =>
    show GeneralLinearGroup.map f (el i x) = el i (f x) from ((M.map R' f).1 _ _).trans (congrArg _ (funext fun j =>
      Pi.apply_single (fun _ => f) (fun _ => map_zero f) _ _ _))
  have e0 : ∀ (R' : Type) [CommRing R'] (i : Fin n), i.val + 1 < n → el i (0 : R') = 1 := fun R' _ i b =>
    Units.ext (by simp [(elementary_val_inv i b _).1])
  refine (hD.2.2 v _).1 fun x hx => ?_
  have x1 : ∀ w, ‖pv w (W₀.val * ev v x)‖ ≤ ‖pv w W₀.val‖ := fun w => by
    rw [map_mul, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    by_cases e : w = v
    · subst e; rwa [(A.ev w x).2.1]
    · simp [(A.ev v x).2.2 w e]
  have g := fun w => show gv w (el i _) = _ from mp _ (pv w) i (W₀.val * ev v x)
  have k1 := key (W₀.val * ev v x)
  rw [lev _ _ ⟨?_, fun w e => absurd trivial e, fun w => ⟨?_, fun a' b' => ?_⟩⟩, right_eq_mul₀ ne] at k1
  · rw [← k1]
    refine congrArg psi (A.ext _ _ (by simp [(A.ev v _).1]) fun w => ?_)
    by_cases e : w = v
    · subst e
      have : pv w D.val * pv w (D⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      simp only [map_mul, (A.ev w _).2.1, Units.val_mul]
      linear_combination (pv w (algebraMap k _ c) * pv w W₀.val * pv w (rt t i).val * x) * this
    · simp [(A.ev v _).2.2 w e]
  · rw [map_mul, map_mul, show glInfiniteComponent (el i _) = _ from mp _ pinf i _]
    simp [(A.ev v _).1, e0 _ i b]
  · have o1 := localComponent_mem_KO_of_io hc hO w
    rw [map_mul, map_mul, map_inv, g]
    refine mul_mem (mul_mem (inv_mem o1) ((hc.ko w _).2 fun a' b' => ?_)) o1
    have := (x1 w).trans (iW w)
    simp only [(elementary_val_inv i b _).1, (elementary_val_inv i b _).2, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp [-map_mul, this]
  · rw [map_mul, map_mul, map_inv, g, Units.val_mul, Units.val_mul, (elementary_val_inv i b _).1, mul_add, add_mul, mul_one, Units.inv_mul,
      add_sub_cancel_left, show (((gv w o)⁻¹).val * single i (⟨i + 1, b⟩ : Fin n) (pv w (W₀.val * ev v x)) * (gv w o).val) a' b' = pv w (o.inv a' i) * pv w (W₀.val * ev v x) *
        pv w (o.val ⟨i + 1, b⟩ b') by simp [Matrix.mul_apply, Matrix.single_apply, ite_and, -map_mul, -coe_units_inv]; rfl, norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) ((hO _ _).1 w)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ((hO _ _).2 w)).trans (x1 w))

end GeneralLinearForms.Proofs₂.WhittakerSupportGauge
