import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Assembly.Chain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Assembly.Covering
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.GroupElements
import Mathlib.LinearAlgebra.Dimension.Localization

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rankDivisibilityLevel_holds : FloorRanksDivisibleByIndex p := by
  intro hDv hDiv H0 F _ _ _ _ _ _ ρ V W W' L A κ hle hn hW' hn' hc hκ
  have hC : Cro (W.subgroupOf V) A.θ κ := by
    refine ⟨⟨fun y hy v => hn v v.2 y hy⟩, fun w hw => A.θ_W w hw, fun y w w' e => ?_⟩
    rw [hκ, hκ, e]
    exact A.θ_th y ⟨_, w.2⟩
  let ab : W.subgroupOf V →* Multiplicative (Fin L.h → ℤ_[p]) :=
    MonoidHom.mk' (fun w => Multiplicative.ofAdd (L.ab ((w : V) : F))) fun y z => by
      rw [← ofAdd_add]
      exact congrArg _ (funext fun j => (L.hom j).2 _ y.2 _ z.2)
  refine ⟨hC, hDv hDiv V L.h _ (W'.subgroupOf V) A.θ κ ab hC (fun c => ?_) hκ
    (fun y hy => ((hW' y).1 hy).1) ⟨fun y hy v => hn' v v.2 y hy⟩ (fun w => ?_) hc⟩
  · obtain ⟨v, hv, e⟩ := L.onto c.toAdd
    exact ⟨⟨⟨v, hle hv⟩, hv⟩, congrArg Multiplicative.ofAdd e⟩
  · exact (hW' _).trans ⟨fun h => h.2, fun h => ⟨w.2, h⟩⟩

section
variable {p} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W V : Subgroup F}

def floorCharacterOnSubgroupOf (L : SurfaceTowerFloor p ρ W) (V : Subgroup F) : W.subgroupOf V →* (padicIntMvPowerSeries p L.h)ˣ :=
  L.ψ.comp (MonoidHom.mk' (fun w : W.subgroupOf V => (⟨((w : V) : F), w.2⟩ : W)) fun _ _ => rfl)

theorem floorCharacterOnSubgroupOf_eq (L : SurfaceTowerFloor p ρ W) (V : Subgroup F) (w : W.subgroupOf V) :
    (floorCharacterOnSubgroupOf L V w : padicIntMvPowerSeries p L.h) = th p (L.ab ((w : V) : F)) := L.ψ_eq _

theorem surfaceRelator_floor_units_eq_one (L : SurfaceTowerFloor p ρ W) : ProPSurfaceGroupDuality.surfaceRelator₄ L.u = 1 := by
  have h0 := congrArg L.ψ L.sys.2.1
  rw [map_list_prod, List.map_ofFn, map_one] at h0
  unfold ProPSurfaceGroupDuality.surfaceRelator₄
  simpa [Function.comp_def, SurfaceTowerFloor.u] using h0

theorem as_rel_ne (L : SurfaceTowerFloor p ρ W) (A : Act L V) (hh : 1 ≤ L.h) : L.rel ≠ 0 := by
  intro h0
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ _ L.g 0 L.u (surfaceRelator_floor_units_eq_one L)
  obtain ⟨-, -, -, -, -, h6, -⟩ := ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ _ L.g 0 L.u (surfaceRelator_floor_units_eq_one L)
  have h1 : ∀ j, ProPSurfaceGroupDuality.bd L.u j = 0 := fun j => by
    have := h6 (Pi.single j 1)
    have e : ProPSurfaceGroupDuality.rho L.u = 0 := h0
    rw [e] at this
    simp only [ProPSurfaceGroupDuality.bf, mulVec_zero, dotProduct_zero, dotProduct_single, mul_one, ProPSurfaceGroupDuality.bd, Pi.inv_apply] at this
    have h2 : (L.u j)⁻¹ = 1 := Units.ext (sub_eq_zero.1 this.symm)
    rw [inv_eq_one] at h2
    simp [ProPSurfaceGroupDuality.bd, h2]
  obtain ⟨v, hv, e⟩ := L.onto (Pi.single ⟨0, hh⟩ 1)
  obtain ⟨k, hk⟩ := Submodule.mkQ_surjective _ (A.D ⟨v, hv⟩)
  have h3 := A.degree_distinguished_class ⟨v, hv⟩
  rw [← hk, A.degree_class] at h3
  have h4 : L.d k = 0 := by simp [SurfaceTowerFloor.d, dotProduct, h1]
  have h5 : th p (Pi.single ⟨0, hh⟩ 1 : Fin L.h → ℤ_[p]) = 1 + MvPowerSeries.X ⟨0, hh⟩ := DeterminantFactorization.IntegralLogarithm₃.grp_single _
  rw [h4, e, h5, add_sub_cancel_left] at h3
  have := congrArg (MvPowerSeries.coeff (Finsupp.single ⟨0, hh⟩ 1)) h3
  simp [MvPowerSeries.coeff_X] at this

def as_res {G M S : Type} [Group G] [CommRing S] [AddCommGroup M] [Module S M] (τ : G →* AddMonoid.End M)
    (J : Submodule S M) (h : ∀ g : G, ∀ m ∈ J, τ g m ∈ J) : G →* AddMonoid.End J where
  toFun g := AddMonoidHom.mk' (fun m : J => (⟨τ g m, h g m m.2⟩ : J)) fun a b => Subtype.ext (map_add (τ g) _ _)
  map_one' := AddMonoidHom.ext fun m => Subtype.ext (by
    show τ 1 m = m
    rw [map_one]; rfl)
  map_mul' g g' := AddMonoidHom.ext fun m => Subtype.ext (by
    show τ (g * g') m = τ g (τ g' m)
    rw [map_mul]; rfl)
end

theorem as_rk (hAct : Act_Cut p) (hDv : SemilinearDivisibilityOverGroupRing p) (hDiv : Div_Cut p) : RanksOfTower p := by
  intro hTow H0 F _ _ _ _ _ _ ρ g a b s hH V hV i L M h4 hrel hd hK
  obtain ⟨h1, -⟩ := hTow H0 F ρ g a b s hH V hV
  obtain ⟨-, h2⟩ := towerIndexPChains_holds p hTow H0 F ρ g a b s hH V hV
  have cj : ∀ v ∈ V, ∀ y : F, v * y * v⁻¹ ∈ V ↔ y ∈ V := fun v hv y => by
    rw [V.mul_mem_cancel_right (V.inv_mem hv), V.mul_mem_cancel_left hv]
  have hP : ProP p F := hH.1.2.2.1
  obtain ⟨-, k2, -, k4, -⟩ := (h1 i).2.2.2.2 L
  have hn : ∀ j, ∀ v ∈ V, ∀ y ∈ tow p ρ V j, v * y * v⁻¹ ∈ tow p ρ V j := fun j v hv => (h1 j).2.2.1 v (cj v hv)
  obtain ⟨A⟩ := hAct (as_cov p) H0 F ρ V _ L hP hV (OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hH.1.2.2.2.1 V hV) (h1 i).1 (h2 i).1
    (hn i) k4 (by omega)
  obtain ⟨-, hR, -⟩ := rankDivisibilityLevel_holds p hDv hDiv H0 F ρ V _ _ L A (floorCharacterOnSubgroupOf L V) (h2 i).1 (hn i) k2 (hn (i + 1)) (h2 i).2
    (floorCharacterOnSubgroupOf_eq L V)
  have hz : ∀ t ∈ M.map (cl L), A.dT t = 0 := by
    rintro _ ⟨k, hk, rfl⟩
    rw [A.degree_class]; exact hd k hk
  have hst : ∀ v : V, ∀ t ∈ M.map (cl L), A.τ v t ∈ M.map (cl L) := by
    intro v t ht
    obtain ⟨y, hy, e⟩ := A.D_onto t (hz t ht)
    obtain ⟨k, hk, rfl⟩ := ht
    let y' : tow p ρ V i := ⟨v * y * (v : F)⁻¹, hn i v v.2 y y.2⟩
    obtain ⟨k', hk'⟩ := Submodule.mkQ_surjective _ (A.D y')
    refine ⟨k', hK v v.2 y y' k k' rfl hy ((A.Related_iff_class_eq y k).2 e.symm) ((A.Related_iff_class_eq y' k').2 hk') hk, ?_⟩
    rw [← e, A.τ_D v y y' rfl]; exact hk'
  obtain ⟨t, ht⟩ := hR (M.map (cl L)) (as_res A.τ _ hst) ⟨fun y c m => Subtype.ext (A.τ_smul y c m), fun w m =>
    Subtype.ext (by
      show A.τ w m = _
      rw [A.τ_W w ⟨_, w.2⟩ rfl, hz _ m.2, zero_smul, sub_zero, floorCharacterOnSubgroupOf_eq]; rfl)⟩
  refine ⟨t, ?_⟩
  let f : M →ₗ[padicIntMvPowerSeries p L.h] TT L := (cl L).comp M.subtype
  have e1 : LinearMap.range f = M.map (cl L) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have e2 : LinearMap.ker f = Submodule.span _ {(⟨L.rel, hrel⟩ : M)} := by
    ext z
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    show Submodule.Quotient.mk (z : L.P) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact exists_congr fun c => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have : IsDomain (padicIntMvPowerSeries p L.h) := NoZeroDivisors.to_isDomain _
  have e3 := (LinearMap.ker f).finrank_quotient_add_finrank
  have e4 : (⟨L.rel, hrel⟩ : M) ≠ 0 := fun h => as_rel_ne L A (by omega) (congrArg Subtype.val h)
  have e5 : Module.finrank (padicIntMvPowerSeries p L.h) (Submodule.span (padicIntMvPowerSeries p L.h) {(⟨L.rel, hrel⟩ : M)}) = 1 := by
    rw [← (LinearEquiv.toSpanNonzeroSingleton (padicIntMvPowerSeries p L.h) M _ e4).finrank_eq, Module.finrank_self]
  rw [f.quotKerEquivRange.finrank_eq, e1, ht, e2, e5] at e3
  rw [← e3, mul_comm]
  rfl

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
