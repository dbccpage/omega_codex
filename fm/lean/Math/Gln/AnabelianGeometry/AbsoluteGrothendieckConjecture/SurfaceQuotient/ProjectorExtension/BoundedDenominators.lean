import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.GramSpan

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W : Subgroup F} {L : SurfaceTowerFloor p ρ W} {V : Subgroup F}
open MvPowerSeries
variable {N : Subgroup F}

def ex_τJ (A : Act L V) (hNW : N ≤ W) (hNn : ∀ v ∈ V, ∀ y ∈ N, v * y * v⁻¹ ∈ N) :
    V →* AddMonoid.End (ex_J L N) where
  toFun v := AddMonoidHom.mk' (fun t => ⟨A.τ v t, ex_J_τ A hNW hNn v _ t.2⟩)
    fun s t => Subtype.ext (map_add (A.τ v) (s : TT L) (t : TT L))
  map_one' := AddMonoidHom.ext fun t => Subtype.ext (by
    show A.τ 1 (t : TT L) = t
    rw [map_one]
    rfl)
  map_mul' v v' := AddMonoidHom.ext fun t => Subtype.ext (chainAction_mul A v v' (t : TT L))

theorem ex_den (hExp : Exp_Cut p) (A : Act L V) (κ : W.subgroupOf V →* (padicIntMvPowerSeries p L.h)ˣ)
    (r c : ℕ) (hNW : N ≤ W) (hidx : W.relIndex V ≠ 0) (hNn : ∀ v ∈ V, ∀ y ∈ N, v * y * v⁻¹ ∈ N)
    (hNab : ∀ y ∈ N, L.ab y = 0) (hκ : ∀ w : W.subgroupOf V, (κ w : padicIntMvPowerSeries p L.h) = th p (L.ab ((w : V) : F)))
    (hCro : Cro (W.subgroupOf V) A.θ κ) (hDvP : DvP p (W.subgroupOf V) A.θ κ) (hSpl : L.Spl N r)
    (hGram : Gram L N r (c * W.relIndex V)) (x : TT L) (hx : A.dT x = 0) :
    ∃ (a : padicIntMvPowerSeries p L.h) (z : TT L), ¬ (p : padicIntMvPowerSeries p L.h) ∣ a ∧ z ∈ ex_J L N ∧
      ∀ w ∈ ex_J L N, (p : padicIntMvPowerSeries p L.h) ^ c * a * A.bT x w = A.bT z w := by
  obtain ⟨k, v, u, hk, hv, hu, hdet⟩ := hGram
  have hh : 1 ≤ L.h := le_trans (by norm_num) hSpl.1
  have hkJ : ∀ i : Fin r, k i ∈ L.ChainSpan N := fun i => Submodule.subset_span (hk i)
  have hd : ∀ t : ex_J L N, A.dT (t : TT L) = 0 := fun t => ex_J_d A hNab _ t.2
  have hdet0 : (Matrix.of fun i j : Fin r => L.b (k i) (k j)).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ ex_p_ne_zero) fun h => hu (h ▸ dvd_zero _)
  let y : Fin r → ex_J L N := fun i => ⟨cl L (k i), k i, hkJ i, rfl⟩
  have hdom : IsDomain (padicIntMvPowerSeries p L.h) := NoZeroDivisors.to_isDomain _
  obtain ⟨a, z, ha, hz⟩ := hExp V (padicIntMvPowerSeries p L.h) (W.subgroupOf V) A.θ κ A.ι (ex_J L N) (ex_τJ A hNW hNn)
    (fun s t => A.bT s t) r y v c u ex_p_prime hCro hidx hDvP
    ⟨fun g a m => Subtype.ext (A.τ_smul g a (m : TT L)), fun w m => Subtype.ext (by
      show A.τ (w : V) (m : TT L) = (κ w : padicIntMvPowerSeries p L.h) • (m : TT L)
      rw [A.τ_W (w : V) ⟨_, w.2⟩ rfl, hd, zero_smul, sub_zero, hκ]
      rfl)⟩
    (fun a z h => (A.tf a z (congrArg Subtype.val h)).imp_right fun h' => Subtype.ext h') A.θ_ι
    (fun w => by
      refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
      rw [hκ, A.ι_th, ← show th p (L.ab ((w : V) : F) + -L.ab ((w : V) : F)) =
        th p (L.ab ((w : V) : F)) * th p (-L.ab ((w : V) : F)) from
        AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.grp_add_eq_mul _ _, add_neg_cancel, ex_th_zero])
    (fun a z z' w => quotForm_smul_add_left A a (hd z) (hd z') (hd w))
    (fun a z w w' => quotForm_smul_add_right A a (hd z) (hd w) (hd w'))
    (fun g z w => A.bilinear_action g _ _ (hd z) (hd w))
    (fun z => by
      obtain ⟨_, z, hz, rfl⟩ := z
      obtain ⟨a, g, ha, hg⟩ := ex_span A hh hNab hSpl.2.1 k hkJ hdet0 z hz
      refine ⟨a, ha, (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨g, Subtype.ext ?_⟩⟩
      rw [Submodule.coe_sum]
      exact hg.symm)
    (by
      rw [← hdet]
      refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
      exact A.bilinear_class _ _ (boundary_eq_zero_of_mem_chainSpan A hNab _ (hkJ i)) (boundary_eq_zero_of_mem_chainSpan A hNab _ (hkJ j)))
    hu hv (fun w => A.bT x w) fun a w w' => quotForm_smul_add_right A a hx (hd w) (hd w')
  exact ⟨a, z, ha, z.2, fun w hw => hz ⟨w, hw⟩⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
