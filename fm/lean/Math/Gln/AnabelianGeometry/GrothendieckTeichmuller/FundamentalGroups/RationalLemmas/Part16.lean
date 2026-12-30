import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Value
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem levelTwo_one : G2 1 := fun i j => by simp

private theorem map_zpow_mul_of_map_eq_one {A B : Type} [Group A] [Monoid B] (S : Subgroup A) (f : A → B)
    (hm : ∀ a ∈ S, ∀ b ∈ S, f (a * b) = f a * f b) {z y : A} (hz : z ∈ S) (hy : y ∈ S) (h : f z = 1)
    (n : ℤ) : f (z ^ n * y) = f y := by
  have key : ∀ k : ℤ, f (z ^ (k + 1) * y) = f (z ^ k * y) := fun k => by
    rw [add_comm, _root_.zpow_one_add, mul_assoc, hm _ hz _ (S.mul_mem (S.zpow_mem hz k) hy), h, one_mul]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [key, ih]
  | pred n ih => rw [← key, sub_add_cancel, ih]

private theorem monodromy_lp_of_sq_eq_one (e : El) (K : Type) [Finite K] (x : X K) (u : K) (y : G (MM K))
    (hy : y ∈ ProfiniteFundamentalGroup (e.Wm K x)) (h : e.om x u (y * y) = 1) (m : ProfiniteInt₃) :
    e.om x u (lp y m) = e.om x u y := by
  have hc : Continuous (zp y) := (Hat.lift (zpowersHom _ y)).continuous
  have hn : ∀ n : Multiplicative ℤ, zp y (Hat.of n) = y ^ n.toAdd := fun n => Hat.lift_of _ n
  have hmem : ∀ m, zp y m ∈ ProfiniteFundamentalGroup (e.Wm K x) := fun m =>
    Hat.dense.induction_on m ((Subgroup.isClosed_topologicalClosure _).preimage hc)
      fun n => by rw [hn]; exact Subgroup.zpow_mem _ hy _
  have hl : Continuous (lp y) := (hc.mul hc).mul continuous_const
  have h1 : Continuous fun m => e.om x u (lp y m) :=
    (e.omega_compatibility K x u).1.comp_continuous hl fun m =>
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (hmem m) (hmem m)) hy
  refine congrFun (Hat.ext (g := fun _ => e.om x u y) h1 continuous_const fun n => ?_) m
  rw [lp, hn, ← (Commute.refl y).mul_zpow]
  exact map_zpow_mul_of_map_eq_one _ _ (e.omega_compatibility K x u).2 (Subgroup.mul_mem _ hy hy) hy h _

private theorem om_eq_one_of_pu_of_ne (k2 : K2) (co : UniformizationAuxStatement) (e : El) (K : Type) [Finite K] (x : X K) (u i : K)
    (hi : i ≠ u) (y : G (MM K)) (hy : IsPointPushingLoop (e.Wm K x) (.inr i) y) : e.om x u y = 1 := by
  have hc := (k2 e K x i).2.2
  refine Set.EqOn.of_subset_closure (f := e.om x u) (g := fun _ => 1)
    (s := {q | ∃ s t, e.PointMovesAlone x i s t q}) (t := {y | IsPointPushingLoop (e.Wm K x) (.inr i) y}) ?_
    ((e.omega_compatibility K x u).1.mono fun a ha => ha.1) continuousOn_const (hc ▸ subset_closure) hc.subset hy
  rintro _ ⟨s, t, z, p, hz, rfl⟩
  have hd : IsDeckRelated x z.1 1 (Function.update 1 i s) (Function.update 0 i t) := by
    refine ⟨levelTwo_one, by rw [one_smul, z.2.1], fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      rw [hz]; ext k; simp [rm, rv]
    · rw [z.2.2 j hj]; ext k; simp [rm, hj]
  have := e.auxiliaryActionDatum K x z.1 (p.map (fb x i).continuous) _ _ _ u hd
  rw [gmap_cls_eq_cls_map]
  refine this.trans ?_
  rw [← co.2.1]
  congr 1
  · simp [hi.symm]
  · ext k; simp [hi.symm]

private theorem monodromy_translation_change (k0 : K0) (co : UniformizationAuxStatement) (e : El) (K : Type) [Finite K] (x x' : X K) (u : K)
    (t : K → Fin 2 → ℤ) (hx : IsDeckRelated x x' 1 1 t) (y : G (MM K)) (hy : y ∈ ProfiniteFundamentalGroup (e.Wm K x)) :
    oo 1 (zv (t u)) * e.om x' u y = e.om x u y * oo 1 (zv (t u)) := by
  obtain ⟨hA, hB, hC, -, hE⟩ := k0 e K
  have hW : e.Wm K x = e.Wm K x' := (e.cov.fib K x x').2 ⟨_, _, _, hx⟩
  have hc := hE x
  refine Set.EqOn.of_subset_closure (f := fun y => oo 1 (zv (t u)) * e.om x' u y)
    (g := fun y => e.om x u y * oo 1 (zv (t u))) (t := (ProfiniteFundamentalGroup (e.Wm K x) : Set _)) ?_
    (continuousOn_const.mul (hW ▸ (e.omega_compatibility K x' u).1)) ((e.omega_compatibility K x u).1.mul continuousOn_const)
    (subset_closure.trans hc.superset) hc.subset hy
  rintro _ ⟨z, p, hz, rfl⟩
  obtain ⟨g, s, r, hd⟩ := (e.cov.fib K x z).1 hz.symm
  obtain ⟨h, hh, hw⟩ := hA 1 1 t levelTwo_one
  obtain rfl : x' = h x :=
    Subtype.ext (Prod.ext (smul_left_cancel _ (hx.2.1.symm.trans (hh x).2.1))
      (funext fun i => (hx.2.2 i).trans ((hh x).2.2 i).symm))
  have h1 := e.auxiliaryActionDatum K _ _ (p.map h.continuous) _ _ _ u
    (hB _ _ _ _ _ _ _ _ _ (hB _ _ _ _ _ _ _ _ _ (hC _ _ _ _ _ hx) hd) (hh z))
  rw [← gmap_cls_eq_cls_map, ← profinitePathMap_comp, hw] at h1
  have h2 := e.auxiliaryActionDatum K _ _ p _ _ _ u hd
  simp only [El.w]
  rw [h1, h2, oo, co.1, co.1]
  congr 1
  · simp
  · ext k
    fin_cases k <;> simp [zv, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.intCast_apply] <;> ring

theorem k4_of_lib_k0_k2_co (L : BaseFacts) (k0 : K0) (k2 : K2) (co : UniformizationAuxStatement) : K4 := fun e K _ x u y hy =>
  ⟨by obtain ⟨g, t, h1, h2, h3⟩ := exists_monodromy_eq_affine e K x u y hy; exact ⟨g, t, ⟨h1, h2⟩, h3⟩,
    fun i hi h => om_eq_one_of_pu_of_ne k2 co e K x u i hi y h,
    fun x' t hx => monodromy_translation_change k0 co e K x x' u t hx y hy,
    monodromy_lp_of_sq_eq_one e K x u y hy⟩

end PadicSections.GrothendieckTeichmullerTheory.R
