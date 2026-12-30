import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.CasimirOperator

open NumberField Filter Complex RamanujanSelberg CongruenceSubgroup
open UpperHalfPlane hiding I
open FiniteCoverTheory.Rational
open GeneralLinearForms.ConverseTheoremPreliminaries (IsSmoothOnRealGroup wd)
open scoped MatrixGroups Classical ContDiff Topology

noncomputable section
namespace GeneralLinearForms.Examples₂
namespace Cut
open GeneralLinearForms.Main.Top

theorem smooth_turn {k : ℤ} {F : ℂ → ℂ} (smooth : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}) {g : Fin 2 → Fin 2 → ℝ} (p : 0 < (Matrix.of g).det) :
    ContDiffAt ℝ ∞ (fun A => turn k F (.of A) I) g := by
  have c : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have r (i) : ContDiffAt ℝ ∞ (fun A : Fin 2 → Fin 2 → ℝ => A i 0 * I + A i 1) g := by fun_prop
  have n := (r 1).inv (den_ne p I_pos)
  have d : ContDiffAt ℝ ∞ (fun A => (Matrix.of A).det) g := by simp only [Matrix.det_fin_two, Matrix.of_apply]; fun_prop
  have w := ((analyticAt_id (𝕜 := ℂ)).zpow (n := k) (factor_ne p I_pos)).contDiffAt (n := ∞) |>.restrict_scalars ℝ
  have x := ContDiffAt.comp (f := fun A => √(Matrix.of A).det / den (.of A) I) g w ((c.comp_contDiffAt g (d.sqrt p.ne')).mul n)
  exact (ContDiffAt.comp (f := fun A => act (.of A) I) g (smooth.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds (act_pos p I_pos))) ((r 0).mul n)).mul x

variable {Φ : Mat → ℂ}

theorem smooth_extension_by_zero (H : ∀ g : Fin 2 → Fin 2 → ℝ, 0 < (Matrix.of g).det → ContDiffAt ℝ ∞ (fun A => Φ (.of A)) g) : IsSmoothOnRealGroup (cut Φ) := fun g => by
  refine ⟨fun A => if 0 < (g.val * Matrix.of A).det then Φ (g.val * Matrix.of A) else 0, fun A n => ContDiffAt.contDiffWithinAt ?_, fun h => rfl⟩
  have c : ContDiff ℝ ∞ fun (A : Fin 2 → Fin 2 → ℝ) i j => (g.val * Matrix.of A) i j := by
    simp only [Matrix.mul_apply, Matrix.of_apply]; fun_prop
  have d : Continuous fun A : Fin 2 → Fin 2 → ℝ => (g.val * Matrix.of A).det := Continuous.matrix_det c.continuous
  have n' : (g.val * Matrix.of A).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero g.det_ne_zero n
  obtain q | q := lt_or_gt_of_ne n'
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (((d.tendsto A).eventually_lt_const q).mono fun B b => ite_eq_right b.not_gt)
  · exact ((H _ q).comp A c.contDiffAt).congr_of_eventuallyEq (((d.tendsto A).eventually_const_lt q).mono fun B b => ite_eq_left b)

theorem wd_cut (S : IsSmoothOnRealGroup (cut Φ)) (a b : Fin 2) : wd [(a, b)] (cut Φ) = cut (der a b Φ) := by
  ext x
  let z (t : ℝ) : GL (Fin 2) ℝ := if h : 0 < (1 + t • Matrix.single a b (1 : ℝ)).det then x * .mkOfDetNeZero _ h.ne' else x
  have zv : ∀ᶠ t in 𝓝 0, (z t).val = x.val * (1 + t • Matrix.single a b 1) ∧ 0 < (1 + t • Matrix.single a b (1 : ℝ)).det :=
    (eventually_line _).mono fun t h => ⟨by simp only [z, dite_eq_left h]; rfl, h⟩
  have z0 : z 0 = x := Units.ext (by simpa using zv.self_of_nhds.1)
  have D := ((s_converseTheoremPreliminaries_St_r1 2 _ S).2.2.2.2 z (x.val * Matrix.single a b 1) 0
    (zv.mono fun t h => by rw [h.1, z0, mul_add, mul_one, sub_zero, mul_smul_comm])).deriv
  rw [z0, ← mul_assoc, x.inv_val, one_mul] at D
  have : deriv (fun u => cut Φ (z u)) 0 = wd [(a, b)] (cut Φ) x := by
    rw [D]; fin_cases a <;> fin_cases b <;> simp
  rw [← this]
  by_cases p : 0 < x.val.det
  · rw [cut, ite_eq_left p]
    exact EventuallyEq.deriv_eq (zv.mono fun t h => by
      simp only [cut]; rw [h.1, ite_eq_left (by rw [Matrix.det_mul]; exact mul_pos p h.2)])
  · rw [cut, ite_eq_right p, ← deriv_const (0 : ℝ) (0 : ℂ)]
    exact EventuallyEq.deriv_eq (zv.mono fun t h => by
      simp only [cut]; rw [h.1, ite_eq_right (by rw [Matrix.det_mul]; exact fun q => p ((mul_pos_iff_of_pos_right h.2).1 q))])

theorem wd_wd_cut (S : IsSmoothOnRealGroup (cut Φ)) (a b c d : Fin 2) : wd [(a, b), (c, d)] (cut Φ) = cut (der a b (der c d Φ)) := by
  have := ((s_converseTheoremPreliminaries_St_r1 2 _ S).2.2.2.1 (c, d)).1
  rw [wd_cut S] at this
  rw [← wd_cut this, ← wd_cut S]; rfl

end Cut
open Cut

theorem s_cut (N : ℕ) (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) (s : ℂ) (k : ℤ) (f : ℍ → ℂ) : St_cut χ b s k f := fun G => by
  have S : IsSmoothOnRealGroup (cut (turn k (f ∘ ofComplex) · I)) := smooth_extension_by_zero fun _ => smooth_turn G.2.1
  refine s_cap _ s S (fun x => ?_) fun x => ?_
  · change ∑ a, wd [(a, a)] (cut (turn k (f ∘ ofComplex) · I)) x = 0
    simp only [wd_cut S, cut]
    split_ifs with p
    exacts [G.2.2.centre p, by simp]
  · simp only [LaplaceEigenvalues.om, wd_wd_cut S, cut]
    split_ifs with p
    exacts [G.2.2.casimir p, by simp]

end GeneralLinearForms.Examples₂
