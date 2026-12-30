import Gln.GaussianModel.FiniteCovers.Assembly.LinearQuotients
import Gln.GaussianModel.FiniteCovers.Cells.FinePartitions
import Gln.GaussianModel.Foundations.Flow.Constructions

noncomputable section
namespace FiniteCoverTheory.Converse
open GaussianFoundations GaussianFoundations.Motives Filter Topology MeasureTheory Set Metric

variable {Z Z' X Y : Flow} {Γ : Type} [Group Γ]

open Classical in
structure Sheets (Y X : Flow) (Γ : Type) [Group Γ] where
  g : Onto Y X
  σ : Y →* Γ
  dist_eq (x y) : dist x y = max (dist (g x) (g y)) (if σ x = σ y then 0 else 1)

namespace Sheets

theorem exists_of_hom (f : Z.Hom X) (σ : Z →* Γ) (lc : IsLocallyConstant σ) :
    ∃ (Y : Flow) (r : Z.Hom Y) (P : Sheets Y X Γ), (∀ z, P.g (r z) = f z) ∧ ∀ z, P.σ (r z) = σ z := by
  classical
  let N := f.1.1.ker ⊓ σ.ker
  let P := Z.preQuotient N fun z m => Z.mem_ker.2 (by rw [← f.pos_map, show f z = 1 from m.1, X.pos_one])
  let g := QuotientGroup.lift N f.1.1 inf_le_left
  let s := QuotientGroup.lift N σ inf_le_right
  have cg : Continuous g := (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 f.1.continuous
  let ν : GroupNorm (Z ⧸ N) := {
    toFun y := max (dist (g y) 1) (if s y = 1 then 0 else 1)
    map_one' := by simp
    mul_le' x y := le_trans (max_le_max (by simpa using X.dist_mul_mul_le (g x) (g y) 1 1) (by split_ifs <;> simp_all)) max_add_add_le_max_add_max
    inv' y := by rw [← dist_inv_inv]; simp
    eq_one_of_map_eq_zero' := QuotientGroup.forall_mk.2 fun z e => by
      obtain ⟨a, b⟩ := max_le_iff.1 e.le
      exact (QuotientGroup.eq_one_iff z).2 ⟨dist_le_zero.1 a, by_contra fun n => by rw [ite_eq_right (show ¬s z = 1 from n)] at b; linarith⟩ }
  have e (y) : ν y = max (dist (g y) 1) (if s y = 1 then 0 else 1) := rfl
  have h : P.IsNorm ν := {
    comm x y := by
      rw [e, e, ← Cells.dist_conj (g y) (g (x * y))]
      simp [mul_assoc, mul_eq_one_comm (a := s x)]
    continuous := (cg.dist continuous_const).max ((QuotientGroup.isQuotientMap_mk N).continuous_iff.2
      (lc.comp fun γ => if γ = 1 then (0 : ℝ) else 1).continuous)
    abs_pos_le := QuotientGroup.forall_mk.2 fun z => le_max_of_le_left (by simpa using! X.abs_pos_sub_le (f z) 1)
    real_le t := by
      rw [e, show g (P.real t) = X.real t from f.map_real t, show s (P.real t) = 1 from Cells.real_mem (H := σ.ker) (lc {1}) t]; simp }
  refine ⟨h.flow, ⟨⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩, QuotientGroup.mk_surjective, fun _ => rfl, fun _ => rfl⟩,
    ⟨⟨⟨g, cg⟩, fun x => let ⟨z, e⟩ := f.surjective x; ⟨(z : Z ⧸ N), e⟩, QuotientGroup.forall_mk.2 f.pos_map⟩, s, fun (x y : Z ⧸ N) => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  change ν (x⁻¹ * y) = max (dist (g x) (g y)) (if s x = s y then 0 else 1)
  simp only [e, map_mul, map_inv, Cells.dist_inv_mul, inv_mul_eq_one, dist_comm (g x)]

theorem exists_linear [l : Linear Z'] (q : Onto Z Z') : ∃ (X : Flow) (_ : Linear X) (f : Z.Hom X) (C : ℝ), ∀ u, dist (q u) 1 ≤ C * dist (f u) 1 := by
  obtain ⟨X, _, f, -, -, k⟩ := Join.exists_quotient (Z := Z) ⟨⊤, 0, 1, fun _ _ => rfl, 0⟩ (l.π.comp q.hom)
  have le : f.1.1.ker ≤ q.hom.1.ker := fun z (m : f z = 1) => show q z = 1 from dist_eq_zero.1 <| by
    rw [l.dist_eq, show l.π (q z) = 1 from k z m, q.pos_hom, ← f.pos_map, m]; simp
  let h := f.1.1.liftOfSurjective f.surjective ⟨_, le⟩
  have e (z) : h (f z) = q z := MonoidHom.liftOfRightInverse_comp_apply f.1.1 ..
  obtain ⟨C, -, lip⟩ := Linear.lipschitz_hom ⟨h, (Onto.ofHom f).isOpenQuotientMap.continuous_comp_iff.1 (q.hom.continuous.congr fun z => (e z).symm)⟩
  exact ⟨X, ‹_›, f, C, fun u => le_of_eq_of_le (congrArg₂ dist (e u) (map_one h)).symm (lip (f u) 1)⟩

variable (P : Sheets Y X Γ) {x y : Y} {U : Set X}

theorem dist_le (x y) : dist (P.g x) (P.g y) ≤ dist x y := P.dist_eq x y ▸ le_max_left ..

theorem dist_of_eq (e : P.σ x = P.σ y) : dist x y = dist (P.g x) (P.g y) := by simp [P.dist_eq, e]

theorem eq_of_lt (l : dist x y < 1) : P.σ x = P.σ y := by_contra fun n => by simp [P.dist_eq, n] at l

theorem locallyConstant : IsLocallyConstant P.σ :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => mem_of_superset (ball_mem_nhds x one_pos) fun _ => P.eq_of_lt

include P in
theorem lie (l : X.Lie) : Y.Lie := by
  obtain ⟨V, n, k⟩ := l
  refine ⟨P.g ⁻¹' V ∩ ball 1 1, inter_mem (P.g.hom.continuous.tendsto' 1 1 (map_one P.g.hom) n) (ball_mem_nhds _ one_pos), fun N s => ?_⟩
  refine (Subgroup.eq_bot_iff_forall _).2 fun y m => dist_eq_zero.1 ?_
  rw [P.dist_of_eq (P.eq_of_lt (s m).2), dist_eq_zero, map_one]
  exact (k (N.map P.g.hom.1) (image_subset_iff.2 fun _ m => (s m).1)).le ⟨y, m, rfl⟩

def above (U : Set X) (γ : Γ) : Set Y := P.σ ⁻¹' {γ} ∩ P.g ⁻¹' U

theorem isOpen_above (o : IsOpen U) (γ) : IsOpen (P.above U γ) := (P.locallyConstant _).inter (o.preimage P.g.hom.continuous)

theorem sum_volume [Fintype Γ] (o : IsOpen U) : ∑ γ, volume (P.above U γ) = volume U := by
  rw [← P.g.measurePreserving.measure_preimage o.nullMeasurableSet, ← measure_biUnion_finset
    (fun _ _ _ _ n => disjoint_left.2 fun _ a b => n (a.1.symm.trans b.1)) fun γ _ => (P.isOpen_above o γ).measurableSet]
  congr 1; ext; simp [above]

theorem isFine {I : Type} {U : I → Set X} {a b N : ℝ} (f : IsFine (X.pos ⁻¹' Icc a b) N U) (n : 0 ≤ N) (l : b - a ≤ N) :
    IsFine (Y.pos ⁻¹' Icc a b) N fun i : I × Γ => P.above (U i.1) i.2 := by
  refine ⟨fun _ => P.isOpen_above (f.isOpen _) _, fun i j n => disjoint_left.2 fun y u v =>
    n (Prod.ext (f.disjoint.eq (not_disjoint_iff.2 ⟨_, u.2, v.2⟩)) (u.1.symm.trans v.1)), fun η p => ?_⟩
  obtain k | k := le_total η 1
  · refine ((P.g.measurePreserving.measure_preimage_le _).trans (f.le η p)).trans' (measure_mono fun y ⟨m, e⟩ => ?_)
    exact ⟨by simpa using m, fun i s => e (i, P.σ y) fun x d => ⟨P.eq_of_lt (lt_of_lt_of_le d k), s ((P.dist_le x y).trans_lt d)⟩⟩
  · grw [inter_subset_left, Y.volume_preimage_pos measurableSet_Icc, Real.volume_Icc, l, ← k, mul_one]

end Sheets
end FiniteCoverTheory.Converse
