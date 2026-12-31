import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.Conjugations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.UniformWeightSurfaceGroups MvPowerSeries Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {W : Subgroup F}
  {L : SurfaceTowerFloor p ρ W}

theorem ac_rel_map {G G' : Type} [Group G] [Group G'] (f : G →* G') {g : ℕ} {a b : Fin g → G}
    (h : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1) :
    (List.ofFn fun i => f (a i) * f (b i) * (f (a i))⁻¹ * (f (b i))⁻¹).prod = 1 := by
  have h0 := congrArg f h
  rw [map_list_prod, List.map_ofFn, map_one] at h0
  simpa [Function.comp_def] using h0

theorem ac_surf_tr {G G' : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
    {U : Subgroup G} {U' : Subgroup G'} (e : U ≃* U') (he : Continuous e) (he' : Continuous e.symm)
    {g : ℕ} {a b : Fin g → U} (h : SurfSys p U g a b) : SurfSys p U' g (fun i => e (a i)) (fun i => e (b i)) := by
  refine ⟨h.1, ac_rel_map e.toMonoidHom h.2.1, fun Q _ _ hQ α β hr => ?_⟩
  obtain ⟨t, ⟨t1, t2, t3⟩, hu⟩ := h.2.2 Q hQ α β hr
  refine ⟨t.comp e.symm.toMonoidHom, ⟨t1.comp_continuous he', fun i => by simpa using t2 i,
    fun i => by simpa using t3 i⟩, ?_⟩
  rintro t' ⟨s1, s2, s3⟩
  rw [← hu (t'.comp e.toMonoidHom) ⟨s1.comp_continuous he, s2, s3⟩]
  ext x
  simp

theorem padicInt_hom_conj_eq {V : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p V l) {v y : F} (hv : v ∈ V) (hy : y ∈ V) :
    l (v * y * v⁻¹) = l y := by
  have e1 := hl.2 (v * y * v⁻¹) (V.mul_mem (V.mul_mem hv hy) (V.inv_mem hv)) v hv
  rw [inv_mul_cancel_right, hl.2 v hv y hy] at e1
  linear_combination -e1

theorem ac_nz (hC : OpenSubgroupFormUnitIndex p) (hy : FloorHypotheses L) {V : Subgroup F} (hV : IsOpen (V : Set F)) (hS : Surf p V)
    (hWV : W ≤ V) : ∃ l l' : F → ℤ_[p], IsHom p V l ∧ IsHom p V l' ∧
      SecondMomentModules.om p (fun i => L.s (ProPSurfaceGroupDuality.ga i)) (fun i => L.s (ProPSurfaceGroupDuality.gb i)) l l' ≠ 0 := by
  have := ac_cpt hV
  obtain ⟨g, a, b, hS⟩ := hS
  obtain ⟨l, l', hl, hl', h1⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hS
  have hW' : IsOpen (W.subgroupOf V : Set V) := hy.op.preimage continuous_subtype_val
  have s1 := ac_surf_tr (Subgroup.topEquiv (G := V)).symm (continuous_id.subtype_mk _) continuous_subtype_val hS
  have s2 := ac_surf_tr (Subgroup.subgroupOfEquivOfLe hWV).symm
    ((continuous_subtype_val.subtype_mk _).subtype_mk _)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) L.sys
  have hr : ∀ m : F → ℤ_[p], IsHom p V m → IsHom p (⊤ : Subgroup V) fun x : V => m x := fun m hm =>
    ⟨hm.1.domRestrict.continuousOn, fun x _ y _ => hm.2 _ x.2 _ y.2⟩
  obtain ⟨u, hu⟩ := hC V g _ _ (W.subgroupOf V) L.g _ _ (proP_of_isOpen_subgroup₃ hy.pro hV) s1 hW' s2
  have e : SecondMomentModules.om p (fun i => L.s (ProPSurfaceGroupDuality.ga i)) (fun i => L.s (ProPSurfaceGroupDuality.gb i)) l l' =
      (u : ℤ_[p]) * ((W.subgroupOf V).index : ℤ_[p]) * SecondMomentModules.om p a b l l' := hu _ _ (hr l hl) (hr l' hl')
  refine ⟨l, l', hl, hl', ?_⟩
  rw [e, h1, mul_one]
  have := Subgroup.quotient_finite_of_isOpen _ hW'
  exact mul_ne_zero u.ne_zero (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite)

theorem ac_deg (hC : OpenSubgroupFormUnitIndex p) (hy : FloorHypotheses L) {V : Subgroup F} (hV : IsOpen (V : Set F)) (hS : Surf p V)
    (hWV : W ≤ V) (hn : ∀ v ∈ V, ∀ y ∈ W, v * y * v⁻¹ ∈ W) (v : V) :
    ProPSurfaceGroupDuality.Over p L.s (conjAutOfNormalising hn v ∘ L.s) 1 (Equiv.refl (Fin 0)) (fun _ => 1) Fin.elim0 := by
  classical
  refine ⟨ProPSurfaceGroupDuality.DualityTheorem.as_rel_aut _ _ (ac_pres L).1, ⟨Fin.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0⟩,
    fun c => c.elim0, fun _ m m' hm hm' => ?_⟩
  obtain ⟨y, hy1⟩ := OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p F W L.g L.g _ _ (fun i => conjAutOfNormalising hn v (L.s (ProPSurfaceGroupDuality.ga i)))
    (fun i => conjAutOfNormalising hn v (L.s (ProPSurfaceGroupDuality.gb i))) L.sys (ac_rel_map (conjAutOfNormalising hn v).toMonoidHom L.sys.2.1)
  obtain ⟨l, l', hl, hl', hne⟩ := ac_nz hC hy hV hS hWV
  have hr : ∀ m : F → ℤ_[p], IsHom p V m → IsHom p W m := fun m hm =>
    ⟨hm.1.mono hWV, fun x hx z hz => hm.2 _ (hWV hx) _ (hWV hz)⟩
  have y1 : y = 1 := by
    have e := hy1 l l' (hr l hl) (hr l' hl')
    apply mul_right_cancel₀ hne
    rw [← e, one_mul]
    simp only [SecondMomentModules.om, coe_conjAutOfNormalising]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [padicInt_hom_conj_eq hl v.2 (hWV (L.s _).2), padicInt_hom_conj_eq hl v.2 (hWV (L.s _).2), padicInt_hom_conj_eq hl' v.2 (hWV (L.s _).2),
      padicInt_hom_conj_eq hl' v.2 (hWV (L.s _).2)]
  have ex : ∀ n : W → ℤ_[p], IsHom p ⊤ n → ∃ n' : F → ℤ_[p], IsHom p W n' ∧ ∀ x : W, n' x = n x := by
    intro n hn'
    have e : ∀ x : W, (fun z : F => if h : z ∈ W then n ⟨z, h⟩ else 0) x = n x := fun x => dif_pos x.2
    refine ⟨fun z : F => if h : z ∈ W then n ⟨z, h⟩ else 0, ⟨continuousOn_iff_continuous_domRestrict.2
      ((continuousOn_univ.1 hn'.1).congr fun x => (e x).symm),
      fun x hx z hz => ?_⟩, e⟩
    exact (e (⟨x, hx⟩ * ⟨z, hz⟩)).trans ((hn'.2 _ trivial _ trivial).trans (by rw [← e, ← e]))
  obtain ⟨n, hn1, hn2⟩ := ex m hm
  obtain ⟨n', hn1', hn2'⟩ := ex m' hm'
  have e := hy1 n n' hn1 hn1'
  simp only [SecondMomentModules.om, hn2, hn2', y1] at e
  exact e

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
