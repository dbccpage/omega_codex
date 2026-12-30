import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.ChangeOfRing
import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Core
open GaussianVarieties GaussianVarieties.Jets MulOpposite Finset Arakelov.Theta.Core.Right Both TensorProduct
open GaussianVarieties.Heart (Toric toric)

variable {G A R M : Type} [AddCommGroup G] [Ring A] [Ring R] [Algebra Qbar R] [AddCommGroup M] {𝒜 : Graded G A} {r : ℕ} {b g : ℤ}
  (x : 𝒜.Axes r) (c : Const R 𝒜) (e : G)

def along : Both (toric R r) A := .ofRing (eval x c.ring) (fun j => by simpa using x.central j) (fun g => 𝒜.deg (e + g • x.unit))
  fun h k => ⟨Graded.mul_mem (eval_mem x c.mem h) k, Graded.mul_mem k (eval_mem x c.mem h)⟩

@[simp] theorem mem_along {f} : f ∈ (along x c e).deg g ↔ f ∈ 𝒜.deg (e + g • x.unit) := .rfl
@[simp] theorem along_act (t f) : (along x c e).act t f = f * eval x c.ring t.unop := rfl
@[simp] theorem along_left (t f) : (along x c e).left t f = eval x c.ring t * f := rfl

theorem along_pow (j) (k : ℕ) (f) : ((along x c e).axial.axis j ^ k) f = f * x.form j ^ k := by
  rw [axis_pow, along_act, unop_op, map_pow, Heart.toric_axis, eval_axis]

variable {x e}

theorem reg_along (h : x.IsRegular) (l : e + (b - 1) • x.unit ∈ x.cone) : Reg (along x c e).axial b := fun g o z m k => by
  have this (v U) : (𝒜.self.koszul x.form (x.from (e + g • x.unit)) v U).1 = kos ((along x c e).axial.axis · ^ 1) (v · |>.1) U := by
    rw [Graded.self_koszul]; simp [kos_apply]
  obtain ⟨y, w⟩ := h (e + g • x.unit) (by convert add_mem l (x.zsmul_mem_cone (sub_nonneg.2 o)) using 0; simp only [Set.mem_ofPred]; congr! 1; module)
    (x := fun U => ⟨z U, Graded.cast ((mem_along x c e).1 (m U))⟩) (funext fun U => Subtype.ext ((this _ U).trans (congrFun k U)))
  exact ⟨(y · |>.1), fun U => (mem_along x c e).2 (Graded.cast (y U).2), funext fun U => by rw [← this, w]⟩

variable (R 𝒜) in
abbrev fresh : Const R (𝒜.tensor R) := ⟨Algebra.TensorProduct.includeRight.toRingHom, Graded.tmul_mem 𝒜.one_mem⟩

def slicedTensorProduct : Sliced (along (x.tensor R) (fresh R 𝒜) e) where
  slice φ := ((Algebra.linearMap _ R ∘ₗ φ).toAddMonoidHom.toIntLinearMap.lTensor A).toAddMonoidHom
  mem φ g v h := Graded.tensor_induction (fun _ m _ => Graded.tmul_mem m _) (fun _ _ _ _ p q => by rw [map_add]; exact Submodule.add_mem _ p q) h
  central φ f v := show Commute _ (eval _ _ f) by
    induction v using TensorProduct.inductionOn with
    | add _ _ p q => rw [map_add]; exact p.add_left q
    | tmul => induction f using Heart.toric_induction with
      | const t => rw [eval_const]; exact .tmul (.one_right _) (Algebra.commutes ..)
      | add _ _ p q => rw [map_add]; exact p.add_right q
      | mul f j p => rw [map_mul, Heart.toric_axis, eval_axis]; exact p.mul_right ((x.tensor R).central j _).symm
  left φ ψ f v := by
    simp only [along_left]
    induction v using TensorProduct.inductionOn with
    | add => simp only [mul_add, map_add, *]
    | tmul a u => induction f using Heart.toric_induction generalizing a with
      | const t => simp [← Algebra.commutes _ t, ← Algebra.smul_def _ t, ← map_mul, mul_comm (ψ _), Algebra.smul_def _ (algebraMap _ R _)]
      | add => simp only [add_mul, map_add, *]
      | mul f j p =>
        have : (Algebra.linearMap _ R ∘ₗ φ).rTensor _ (f * (toric R r).axis j) = (Algebra.linearMap _ R ∘ₗ φ).rTensor _ f * (toric R r).axis j := by
          clear p; induction f using TensorProduct.inductionOn <;> simp_all [add_mul]
        rw [this]; simpa [mul_assoc] using p (x.form j * a)
  sum v := by
    let B := Module.Free.chooseBasis Qbar R
    have : ∀ᶠ s in Filter.atTop, ∑ i ∈ s, 1 ⊗ₜ B i * (Algebra.linearMap _ R ∘ₗ B.coord i).toAddMonoidHom.toIntLinearMap.lTensor A v = v := by
      induction v using TensorProduct.inductionOn with
      | add _ _ p q => exact (p.and q).mono (by simp +contextual [mul_add, sum_add_distrib])
      | tmul a t => exact (eventually_sum t).mono fun s e => by simpa [tmul_sum] using congr(a ⊗ₜ[ℤ] $e)
    obtain ⟨s, e⟩ := this.exists
    exact Set.mem_of_eq_of_mem e.symm (AddSubgroup.sum_mem _ fun i _ => AddSubgroup.subset_closure ⟨B i, B.coord i, by simp⟩)

theorem isRegular_tensor (h : x.IsRegular) : (x.tensor R).IsRegular :=
  have := Graded.flat_of_rat R ((algebraMap Qbar R).comp (algebraMap ..)); h.tensor

theorem fine_tensor (Θ : Linear R r) {c k a a'} {T : Ray (toric R r) c} (h : ((line R r 0).dual Θ.L 0).Fine k a T) (reg : x.IsRegular)
    (l : e + b • x.unit ∈ x.cone) (o : Θ.bound ≤ a ∧ a + b + (r + 1) * (r + 1) < a') : ((along (x.tensor R) (fresh R 𝒜) e).dual Θ.L 0).Fine k a' T :=
  (slicedTensorProduct.fine Θ h o.1 (reg_along (b := b + 1) _ (isRegular_tensor reg) (by simpa))).mono

namespace Tate
variable (Θ : Tate R r) {N : Both (toric R r) M}

theorem exact_rows {S : Right (toric R r) M} (h : Reg S.axial b) (l : b + r + 2 ≤ g) (t : 0 ≤ Θ.t) : S.Exact Θ.gen (Θ.T.d 0) (fun _ => g) fun _ => g + 1 + Θ.t := by
  have p := Local.cons (c := Θ.c) (a := Θ.t) (fun p => splits_mono (Θ.resolves.splits p) Θ.le) (splits_cast Θ.first)
  suffices S.Exact Θ.gen (Θ.T.d 0) (fun _ => g + 1 + (-1 - (min 0 (r + 2) : ℕ))) fun _ => g + 1 + Θ.t by convert this; omega
  exact exact_of_local_of_reg (g := g + 1) (p.cons (a := Θ.t + Θ.c) (d := Θ.T.d 0) (splits_cast Θ.second (by simp; omega))) h (by rintro (_ | p) - <;> simp <;> omega)

variable {Θ} in
theorem Generates.columns (h : Θ.Generates) (reg : Reg N.axial b) (l : b + r ≤ g) (t : Θ.bound ≤ Θ.t) :
    (N.dual Θ.L 0).deg (g + Θ.t) ≤ ((N.pi _ 0).deg g).map (N.col Θ.gen) := fun v o => by
  unfold Linear.bound at t; push_cast at t
  obtain ⟨y, m, rfl⟩ := (reg_dual Θ.resolves reg (r + 2) 0 (by simp)).generate o Θ.resolves.pos (by simp; linarith)
  refine sum_mem fun j _ => ?_
  obtain ⟨u, h⟩ := h j
  set k := (toric R r).pow (Θ.L.V 0) j Θ.b - u * Θ.L.d 0
  have this (n : ℕ) : ∀ l : List _, Θ.b + l.length + n = Θ.t + 1 → ∀ y ∈ (N.axial.pi _ 0).deg (g + n),
      N.col ((l.map (toric R r).axis).prod • k) y ∈ ((N.pi _ 0).deg g).map (N.col Θ.gen) := by
    induction n with
    | zero =>
      intro l e y m
      obtain ⟨w, p, q⟩ := h l (by simpa using e)
      exact ⟨N.col w y, (N.hom_col p).mem (by simpa using m), by rw [col_col, q]⟩
    | succ n ih =>
      intro l e y o
      obtain ⟨z, m, rfl⟩ := (reg.pi (b := b)).generate o one_pos (by simp; omega)
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      convert ih (i :: l) (by grind) (z i) (by simpa [← add_assoc] using m i) using 1
      rw [← col_pow, col_col, ← Scale.pow_comm]; congr 2; ext1; simp [Scale.pow, mul_assoc]
  obtain ⟨n, e⟩ := Int.le.dest (show (Θ.b : ℤ) ≤ Θ.t + 1 by nlinarith [show 0 ≤ (r * (r * Θ.b) : ℤ) by positivity, show 0 ≤ (r * Θ.b : ℤ) by positivity])
  convert this n [] (by simpa) (y j) (fun i t => (congrArg N.deg (by dsimp only; omega)).le ((m j).1 i t)) using 1
  refine (N.col_pow (e := -(-1 - min 0 (r + 2) : ℤ)) j _).symm.trans ?_
  rw [← sub_add_cancel ((toric R r).pow _ j Θ.b) (u * Θ.L.d 0), col_add, ← col_col, (m j).2]; simp [k]

end Tate
end Arakelov.Theta.Core
