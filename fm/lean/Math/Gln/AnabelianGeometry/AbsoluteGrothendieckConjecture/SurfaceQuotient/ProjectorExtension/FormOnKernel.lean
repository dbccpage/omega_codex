import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.DivisionByPrime
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.CrossedHom

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W : Subgroup F} {L : SurfaceTowerFloor p ρ W} {V : Subgroup F}
open MvPowerSeries
variable {N : Subgroup F}

theorem ex_b_left (L : SurfaceTowerFloor p ρ W) (a : padicIntMvPowerSeries p L.h) (z z' w : L.P) :
    L.b (a • z + z') w = a * L.b z w + L.b z' w := by
  simp only [SurfaceTowerFloor.b, ProPSurfaceGroupDuality.bf, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem ex_b_right (A : Act L V) (a : padicIntMvPowerSeries p L.h) (z w w' : L.P) :
    L.b z (a • w + w') = A.ι a * L.b z w + L.b z w' := by
  simp only [SurfaceTowerFloor.b, ProPSurfaceGroupDuality.bf, ← A.ι_eq, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem quotForm_smul_add_left (A : Act L V) (a : padicIntMvPowerSeries p L.h) {x x' w : TT L} (hx : A.dT x = 0) (hx' : A.dT x' = 0)
    (hw : A.dT w = 0) : A.bT (a • x + x') w = a * A.bT x w + A.bT x' w := by
  have h : A.dT (a • x + x') = 0 := by rw [map_add, map_smul, hx, hx', smul_zero, add_zero]
  obtain ⟨x, rfl⟩ := ex_cl_surj L x
  obtain ⟨x', rfl⟩ := ex_cl_surj L x'
  obtain ⟨w, rfl⟩ := ex_cl_surj L w
  rw [← map_smul, ← map_add] at h ⊢
  rw [A.degree_class] at h hx hx' hw
  rw [A.bilinear_class _ _ h hw, A.bilinear_class _ _ hx hw, A.bilinear_class _ _ hx' hw, ex_b_left]

theorem quotForm_smul_add_right (A : Act L V) (a : padicIntMvPowerSeries p L.h) {x w w' : TT L} (hx : A.dT x = 0) (hw : A.dT w = 0)
    (hw' : A.dT w' = 0) : A.bT x (a • w + w') = A.ι a * A.bT x w + A.bT x w' := by
  have h : A.dT (a • w + w') = 0 := by rw [map_add, map_smul, hw, hw', smul_zero, add_zero]
  obtain ⟨x, rfl⟩ := ex_cl_surj L x
  obtain ⟨w', rfl⟩ := ex_cl_surj L w'
  obtain ⟨w, rfl⟩ := ex_cl_surj L w
  rw [← map_smul, ← map_add] at h ⊢
  rw [A.degree_class] at h hx hw' hw
  rw [A.bilinear_class _ _ hx h, A.bilinear_class _ _ hx hw, A.bilinear_class _ _ hx hw', ex_b_right A]

theorem quotForm_zero_left (A : Act L V) {w : TT L} (hw : A.dT w = 0) : A.bT 0 w = 0 := by
  have h := quotForm_smul_add_left A 1 (map_zero _) (map_zero _) hw
  rw [smul_zero, add_zero] at h
  linear_combination -h

theorem quotForm_zero_right (A : Act L V) {x : TT L} (hx : A.dT x = 0) : A.bT x 0 = 0 := by
  have h := quotForm_smul_add_right A 1 hx (map_zero _) (map_zero _)
  rw [smul_zero, add_zero, map_one] at h
  linear_combination -h

theorem quotForm_smul_left (A : Act L V) (a : padicIntMvPowerSeries p L.h) {x w : TT L} (hx : A.dT x = 0) (hw : A.dT w = 0) :
    A.bT (a • x) w = a * A.bT x w := by
  have h := quotForm_smul_add_left A a hx (map_zero _) hw
  rwa [add_zero, quotForm_zero_left A hw, add_zero] at h

theorem quotForm_sub_left (A : Act L V) {x x' w : TT L} (hx : A.dT x = 0) (hx' : A.dT x' = 0) (hw : A.dT w = 0) :
    A.bT (x - x') w = A.bT x w - A.bT x' w := by
  have h := quotForm_smul_add_left A (-1) hx' hx hw
  rw [neg_one_smul, neg_add_eq_sub] at h
  linear_combination h

def ex_J (L : SurfaceTowerFloor p ρ W) (N : Subgroup F) : Submodule (padicIntMvPowerSeries p L.h) (TT L) := (L.ChainSpan N).map (cl L)

theorem ex_D_mem (A : Act L V) (y : W) (hy : (y : F) ∈ N) : A.D y ∈ ex_J L N := by
  obtain ⟨k, hk⟩ := ex_cl_surj L (A.D y)
  exact ⟨k, Submodule.subset_span ⟨y, hy, (A.Related_iff_class_eq y k).mpr hk⟩, hk⟩

theorem ex_J_ind (A : Act L V) (Q : TT L → Prop) (h0 : Q 0) (h1 : ∀ y : W, (y : F) ∈ N → Q (A.D y))
    (h2 : ∀ s t : TT L, Q s → Q t → Q (s + t)) (h3 : ∀ (a : padicIntMvPowerSeries p L.h) (t : TT L), Q t → Q (a • t))
    (t : TT L) (ht : t ∈ ex_J L N) : Q t := by
  obtain ⟨k, hk, rfl⟩ := ht
  induction hk using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨y, hy, hc⟩ := hk
    rw [(A.Related_iff_class_eq y k).mp hc]
    exact h1 y hy
  | zero => rwa [map_zero]
  | add k k' _ _ hk hk' =>
    rw [map_add]
    exact h2 _ _ hk hk'
  | smul a k _ hk =>
    rw [map_smul]
    exact h3 _ _ hk

theorem ex_th_zero {h : ℕ} : th p (0 : Fin h → ℤ_[p]) = 1 := AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.grp_zero_eq_one (p := p)

theorem ex_J_d (A : Act L V) (hNab : ∀ y ∈ N, L.ab y = 0) (t : TT L) (ht : t ∈ ex_J L N) : A.dT t = 0 :=
  ex_J_ind A (fun t => A.dT t = 0) (map_zero _)
    (fun y hy => by rw [A.degree_distinguished_class, hNab _ hy, ex_th_zero, sub_self])
    (fun s t hs ht => by rw [map_add, hs, ht, add_zero]) (fun a t ht => by rw [map_smul, ht, smul_zero]) t ht

theorem ex_J_τ (A : Act L V) (hNW : N ≤ W) (hNn : ∀ v ∈ V, ∀ y ∈ N, v * y * v⁻¹ ∈ N) (v : V) (t : TT L)
    (ht : t ∈ ex_J L N) : A.τ v t ∈ ex_J L N :=
  ex_J_ind A (fun t => A.τ v t ∈ ex_J L N) (by rw [map_zero]; exact zero_mem _)
    (fun y hy => by
      rw [A.τ_D v y ⟨_, hNW (hNn v v.2 y hy)⟩ rfl]
      exact ex_D_mem A _ (hNn v v.2 y hy))
    (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
    (fun a t ht => by rw [A.τ_smul]; exact Submodule.smul_mem _ _ ht) t ht

theorem relation_mem_chainSpan_of_ab_eq_zero (A : Act L V) (hNab : ∀ y ∈ N, L.ab y = 0) : L.rel ∈ L.ChainSpan N := by
  refine Submodule.subset_span ⟨1, N.one_mem, (A.Related_iff_class_eq 1 _).mpr ?_⟩
  have h := A.D_mul 1 1
  rw [mul_one, hNab ((1 : W) : F) N.one_mem, ex_th_zero, one_smul] at h
  rw [ex_cl_rel]
  exact (left_eq_add.mp h).symm

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
