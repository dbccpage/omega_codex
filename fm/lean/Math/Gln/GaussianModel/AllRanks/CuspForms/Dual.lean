import Gln.GaussianModel.AllRanks.CuspForms.Operations
import Gln.GaussianModel.AllRanks.CuspForms.LinearSubstitution

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {S : Finset (Place E)} {α : Place E → Fin n → ℂ} {f : GA n E → ℂ} {p : Place E}

theorem IsCusp.conjugate (c : IsCusp f) : IsCusp fun g => conj (f g) :=
  ⟨c.1.star, by simpa using c.bounded, by simp [c.left], fun k p q g => by rw [integral_conj, c.cuspidal k p q, map_zero]⟩

theorem IsForm.conjugate (c : IsForm S α f) : IsForm S (fun p i => conj (α p i)) fun g => conj (f g) :=
  .of_hecke c.1.conjugate (fun p o k m g => congrArg conj ((c.satake p o).1 k m g)) fun p o j g => by
    simpa [heckeOp, RamanujanBound.heckeValue, RamanujanBound.esym] using congrArg conj (c.hecke o j g)

variable (n) in
theorem exists_reverse : ∃ w : GL (Fin n) E, ∀ g h : GA n E, (∀ i j, g i j = h i.rev j.rev) → global w * g = h * global w := by
  let P : Matrix (Fin n) (Fin n) E := Fin.revPerm.toPEquiv.toMatrix
  have e : P * P = 1 := by ext i j; simp [P, PEquiv.toMatrix_toPEquiv_mul, Matrix.one_apply]
  refine ⟨⟨P, P, e, e⟩, fun g h r => Units.ext ?_⟩
  have : (global ⟨P, P, e, e⟩).1 = Fin.revPerm.toPEquiv.toMatrix := PEquiv.map_toMatrix ..
  ext i j
  simp [this, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, r]

protected theorem IsCusp.dual (c : IsCusp f) : IsCusp fun g => f (dual g) := by
  refine ⟨c.1.comp' continuous_dual, c.bounded.imp fun _ b _ => b _, by simp [dual_global, c.left], fun k p q g => ?_⟩
  obtain ⟨w, h⟩ := exists_reverse (E := E) n
  have (x : Fin n → Fin n → Adele E) : f (dual (unipotent k x * g)) = f (unipotent (n - k) (fun i j => -x j.rev i.rev) * (global w * dual g)) := by
    rw [← mul_assoc, ← h (dual (unipotent k x)), mul_assoc, c.left, map_mul]
    intro i j
    simp only [dual_apply, Bounded.unipotent_inv, unipotent_apply, Fin.rev_rev, Fin.val_rev, Fin.rev_inj, eq_comm (a := j)]
    exact congrArg _ (if_congr (by omega) rfl rfl)
  simp only [this]
  rw [← c.cuspidal (n - k) (by omega) (by omega) (global w * dual g), integral_box, integral_box]
  generalize global w * dual g = g
  refine .trans ?_ (integral_cell_equiv (.neg _) (Measure.measurePreserving_neg _) (.neg _) (fun v x => by simp [add_comm]) fun v x => ?_)
  · exact (measurePreserving_piCongrLeft (fun _ => volume.restrict (domain E))
      ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm))).symm.integral_comp' fun y => f (unipotent (n - k) (-y).curry * g)
  · rw [← c.left (unipotent (n - k) v.curry) (unipotent _ x.curry * g), map_unipotent, ← mul_assoc, ← unipotent_add]; rfl

open RamanujanBound.Lat

def dualLat (A : LatAt n p) : LatAt n p := dual A.rep • std _ _ n

theorem dualLat_smul_std (h : GL (Fin n) (p.adicCompletion E)) : dualLat (p := p) (h • std _ _ n) = dual h • (std _ _ n : LatAt n p) := by
  have := QuotientGroup.eq.1 (smul_std_eq_iff.1 (rep_smul (A := (h • std _ _ n : LatAt n p))))
  exact smul_std_eq_iff.2 (QuotientGroup.eq.2 (by simpa only [map_mul, map_inv] using dual_mem_maximalCompact this))

theorem dualLat_involutive : Function.Involutive (dualLat (n := n) (p := p)) := fun A => (dualLat_smul_std _).trans rep_smul

theorem dualLat_mem_up {j} (A : LatAt n p) : A ∈ down j (std _ _ n) ↔ dualLat A ∈ up j (std _ _ n) := by
  obtain ⟨k, μ, e, rfl⟩ := exists_adapted (std _ _ n) A
  have e' : dual k • std _ _ n = (std _ _ n : LatAt n p) := smul_std_eq.2 (dual_mem_maximalCompact (smul_std_eq.1 e))
  have : dualLat (p := p) (k • RamanujanBound.Lat.diag _ _ μ) = dual k • RamanujanBound.Lat.diag _ _ (-μ) := by
    have (t : Fin n → (p.adicCompletion E)ˣ) : dual (RamanujanBound.Lat.torus t) = RamanujanBound.Lat.torus t⁻¹ := Units.ext (diagonal_transpose _)
    rw [RamanujanBound.Lat.diag, ← mul_smul, dualLat_smul_std, map_mul, mul_smul, this]
    simp [RamanujanBound.Lat.diag, Pi.inv_def]
  rw [this, mem_down]
  conv_lhs => rw [← e]
  conv_rhs => rw [← e']
  rw [smul_mem_up, smul_mem_up, ← RamanujanBound.Lat.diag_zero]
  simp only [mem_up, scale_diag, diag_le_diag, level_diag, Pi.le_def, Pi.neg_apply, Pi.zero_apply, Finset.sum_neg_distrib, Finset.sum_const_zero]
  exact and_congr (forall_congr' fun _ => by omega) (and_congr (forall_congr' fun _ => by omega) (by omega))

protected theorem IsForm.dual (c : IsForm S α f) : IsForm S α⁻¹ fun g => f (dual g) := by
  obtain rfl | ne := eq_or_ne f 0
  · exact .zero
  refine .of_hecke c.1.dual (fun p o k m g => ?_) fun p o j g => ?_
  · simpa only [map_mul, dual_matrixAt] using (c.satake p o).1 _ (dual_mem_maximalCompact m) _
  have s := c.satake p o
  have := congrFun (isEigen_latFun (isCuspForm_iff.2 ⟨ne, c.1⟩) s j (std _ _ n)) (dual g)
  rw [latFun_std s.1, residues_eq, Finset.sum_apply] at this
  refine (Finset.sum_bijective _ dualLat_involutive.bijective dualLat_mem_up fun A _ => ?_).trans this
  rw [dualLat, latFun_smul_std s.1, ← dual_matrixAt, ← map_mul]

end Grand.Cusp
