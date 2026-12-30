import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.MaximalCyclicOrbits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ExactCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.VertexGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open scoped Pointwise
section
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {j : Q →* E} {κ : E →* MulAut Q}
theorem g1_h2 {p : ℕ} [Fact p.Prime] {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)) (φ : MulAut Q) (u : ℤ_[p]) (q : Q) (h : NodalSurfaceGroup.ActsOnSecondHomologyBy p a b φ u) : NodalSurfaceGroup.ActsOnSecondHomologyBy p a b (MulAut.conj q * φ : MulAut Q) u := by
  intro l l' hl hl'
  have e : ∀ l : Q → ℤ_[p], IsHom p ⊤ l → (fun z => l (φ z)) = fun z => l (q * φ z * q⁻¹) := fun l hl => funext fun z => by
    have h1 := hl.2 (q * φ z) trivial q⁻¹ trivial
    have h2 := hl.2 q trivial (φ z) trivial
    have h3 := hl.2 q trivial q⁻¹ trivial
    have h4 := hl.2 1 trivial 1 trivial
    rw [mul_inv_cancel] at h3
    rw [mul_one] at h4
    rw [h1, h2]
    linear_combination h3 + h4
  have h5 := h l l' hl hl'
  rw [e l hl, e l' hl'] at h5
  exact h5
theorem g1_con [CompactSpace Q] [T2Space E] (cj : Continuous j) (ij : Injective j) (hk : ∀ e q, j (κ e q) = e * j q * e⁻¹) (e : E) : Continuous (κ e) := by
  rw [(cj.isClosedEmbedding ij).isInducing.continuous_iff, show j ∘ κ e = fun q => e * j q * e⁻¹ from funext (hk e)]
  exact (continuous_const.mul cj).mul continuous_const
variable [IsTopologicalGroup Q]
theorem g1_max (φ : MulAut Q) (h : Continuous φ) (h' : Continuous (φ⁻¹ : MulAut Q)) {c : Q} (m : MaxCyc c) : MaxCyc (φ c) := by
  have f1 : ∀ {x y}, x ∈ Cyc y → φ x ∈ Cyc (φ y) := fun o => map_mem_procyclic_closure φ.toMonoidHom h o
  have f2 : ∀ {x y}, x ∈ Cyc y → φ⁻¹ x ∈ Cyc (φ⁻¹ y) := fun o => map_mem_procyclic_closure (φ⁻¹ : MulAut Q).toMonoidHom h' o
  refine ⟨fun e => m.1 (φ.injective (e.trans (map_one φ).symm)), fun c' a x hx => ?_⟩
  have a1 : Cyc c ≤ Cyc (φ⁻¹ c') := fun y hy => by
    have h1 := f2 (a (f1 hy))
    rwa [MulAut.inv_apply_self] at h1
  have h2 := f1 (m.2 _ a1 (f2 hx))
  rwa [MulAut.apply_inv_self] at h2
theorem eventually_mem_procyclic_conj_apply (kc : ∀ e, Continuous (κ e)) (e : E) {z : Q} (h : ∀ᶠ e in 𝓝 (1 : E), ∃ q, κ e z ∈ Cyc (q * z * q⁻¹)) : ∀ᶠ e' in 𝓝 (1 : E), ∃ q, κ e' (κ e z) ∈ Cyc (q * κ e z * q⁻¹) := by
  have t : Tendsto (fun e' : E => e⁻¹ * e' * e) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine (t.eventually h).mono fun e' o => o.elim fun q hq => ⟨κ e q, ?_⟩
  have h2 : κ e (κ (e⁻¹ * e' * e) z) ∈ Cyc (κ e (q * z * q⁻¹)) := map_mem_procyclic_closure (κ e).toMonoidHom (kc e) hq
  have e1 : κ e (κ (e⁻¹ * e' * e) z) = κ e' (κ e z) := by
    show (κ e * κ (e⁻¹ * e' * e)) z = (κ e' * κ e) z
    rw [← map_mul, ← map_mul, show e * (e⁻¹ * e' * e) = e' * e by group]
  rwa [e1, map_mul, map_mul, map_inv] at h2
theorem eventually_mem_procyclic_iff_open_subgroup [TotallyDisconnectedSpace E] (U : Subgroup E) [CompactSpace U] (oU : IsOpen (U : Set E)) (z : Q) :
    MarkedSurfaceGroups.HasFiniteOrbitUnder (κ.comp U.subtype) Set.univ z ↔ ∀ᶠ e in 𝓝 (1 : E), ∃ q, κ e z ∈ Cyc (q * z * q⁻¹) := by
  constructor
  · rintro ⟨U', h⟩
    refine mem_of_superset ((oU.isOpenMap_subtype_val _ U'.isOpen).mem_nhds ⟨(1 : U), U'.one_mem, rfl⟩) ?_
    rintro _ ⟨e, he, rfl⟩
    exact h e he trivial
  · intro h
    have a : {e : U | ∃ q, κ e.1 z ∈ Cyc (q * z * q⁻¹)} ∈ 𝓝 (1 : U) := (continuous_subtype_val.tendsto (1 : U)).eventually h
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 a)
    exact ⟨N.toOpenSubgroup, fun e he _ => (interior_subset (hN he) :)⟩
end
theorem g1_of : G1 := by
  intro p _ Y E _ _ _ j κ r ax wg h2
  obtain ⟨hp, pp, cj, ij, cr, ro, rj, hk, nr, -⟩ := ax
  have : T2Space E := t2Space_of_profinite E
  have kc := g1_con cj ij hk
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (nr.and h2))
  have nj : j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨κ e q, hk e q⟩⟩
  obtain ⟨U, eU⟩ : ∃ U : Subgroup E, U = j.range ⊔ V.toSubgroup := ⟨_, rfl⟩
  have hU : ∀ e ∈ U, ∃ q, ∃ v ∈ V.toSubgroup, e = j q * v := fun e he => by
    have h1 : e ∈ (j.range : Set E) * (V.toSubgroup : Set E) := by rw [← Subgroup.normal_mul, ← eU]; exact he
    obtain ⟨_, ⟨q, rfl⟩, v, hv, rfl⟩ := h1
    exact ⟨q, v, hv, rfl⟩
  have oU : IsOpen (U : Set E) := Subgroup.isOpen_mono (H₁ := V.toSubgroup) (eU ▸ le_sup_right) V.isOpen
  have mj : ∀ q, j q ∈ U := fun q => eU ▸ Subgroup.mem_sup_left ⟨q, rfl⟩
  have rq : ∀ q, r (j q) = 1 := fun q => DFunLike.congr_fun rj q
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hk, MulAut.conj_apply, map_mul, map_mul, map_inv])
  have un : ∀ e : U, r.comp U.subtype e = 1 → ∃ q, κ.comp U.subtype e = MulAut.conj q := by
    rintro ⟨e, he⟩ o
    obtain ⟨q, v, hv, rfl⟩ := hU e he
    have o' : r (j q * v) = 1 := o
    rw [map_mul, rq, one_mul] at o'
    obtain ⟨q', rfl⟩ := (interior_subset (hV hv)).1 o'
    exact ⟨q * q', (congrArg κ (map_mul j q q').symm).trans (kj _)⟩
  have u2 : ∀ e ∈ U, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (κ e) (padicCyclotomicChar (r e) : ℤ_[p]ˣ) := fun e he => by
    obtain ⟨q, v, hv, rfl⟩ := hU e he
    rw [map_mul κ, map_mul r, rq, one_mul, kj]
    exact g1_h2 _ _ _ _ q (interior_subset (hV hv)).2
  have : CompactSpace U := isCompact_iff_compactSpace.mp (OpenSubgroup.isClosed ⟨U, oU⟩).isCompact
  have c1 : Continuous (j.codRestrict U mj) := continuous_induced_rng.2 cj
  have c2 : Injective (j.codRestrict U mj) := fun a b h => ij (congrArg Subtype.val h)
  have c3 : Continuous (r.comp U.subtype) := cr.comp continuous_subtype_val
  have c4 : IsOpen ((r.comp U.subtype).range : Set (padicAbsGaloisGroup p)) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact isOpenMap_of_isOpen_range_of_compact r cr ro _ oU
  have c5 : (r.comp U.subtype).comp (j.codRestrict U mj) = 1 := MonoidHom.ext rq
  have c6 : ∀ e q, j.codRestrict U mj (κ.comp U.subtype e q) = e * j.codRestrict U mj q * e⁻¹ := fun e q => Subtype.ext (hk e.1 q)
  have wU : HasWeightsZeroOneAlong p (κ.comp U.subtype ·) (r.comp U.subtype) Set.univ := fun O f c => Submodule.span_mono (by
    rintro ψ ⟨a, b, m, d, e⟩
    exact ⟨a, b, m, d, (continuous_subtype_val.tendsto (1 : U)).eventually e⟩) (wg O f c)
  by_cases nf : ∀ y, MaxCyc y → ¬ MarkedSurfaceGroups.HasFiniteOrbitUnder (κ.comp U.subtype) Set.univ y
  · let Z : Ac Y := { E := U, j := j.codRestrict U mj, κ := κ.comp U.subtype, pr := r.comp U.subtype, con := ⟨c1, c2, c3⟩, inn := fun e q => ⟨c6 e q, rq q⟩ }
    have lo : Z.Lo ⊤ := ⟨isClosed_univ, le_top, by rwa [← MonoidHom.range_eq_map], fun e _ => un e⟩
    have w1 := (MarkedSurfaceGroups.h1_holds p Y Z ⊤ lo (MarkedSurfaceGroups.closed_weights_of_weights wU)).1.2 ⟨⊤, fun e _ _ => u2 e.1 e.2⟩
    obtain ⟨k, fd, Ω, i1, i2, i3, M, C, θ, h, mc, H⟩ := MarkedSurfaceGroups.l0_of MarkedSurfaceGroups.h1_holds p Y.Q U _ _ _ hp c1 c2 c3 c4 c5 c6 un Y.g Y.a Y.b pp Y.sf wU w1 nf
    refine .inl ⟨fun e x hx => ?_, ⟨U, oU⟩, k, fd, Ω, i1, i2, i3, M, C, θ, h, mc, fun s σ c a ⟨e, he, e1, e2⟩ => H s σ c a ⟨⟨e, he⟩, trivial, e1, e2⟩⟩
    rw [Set.sUnion_singleton] at hx ⊢
    rw [show x = 1 from hx, map_one]
    rfl
  · obtain ⟨z, hz⟩ := not_forall.1 nf
    obtain ⟨mz, fz⟩ := Classical.not_imp.1 hz
    replace fz := not_not.1 fz
    have pq : MarkedSurfaceGroups.IsHyperbolicProPPresentation p Y.a Y.b (Fin.elim0 : Fin 0 → Y.Q) := ⟨pp, .inl ⟨rfl, Y.sf⟩⟩
    obtain ⟨k, G, gd, fo, cm⟩ := MarkedSurfaceGroups.localMarkedGraph_holds p Y.Q U _ _ _ hp c1 c2 c3 c4 c5 c6 un Y.g 0 Y.a Y.b Fin.elim0 pq wU (fun _ c => c.elim0) fun _ => ⟨fun e => u2 e.1 e.2, z, mz, fz⟩
    have nc : ∀ x, x ∉ Cusp (Fin.elim0 : Fin 0 → Y.Q) := fun x o => o.elim fun c _ => c.elim0
    obtain ⟨i0, -⟩ := (fo z mz (nc z)).1 fz
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0.pos.ne'
    obtain ⟨rig, nat⟩ := MarkedSurfaceGroups.graphOfGroups_holds p Y.Q Y.g 0 _ Y.a Y.b Fin.elim0 G hp pq gd
    have key : ∀ (e : E) i, ∃ l, ConjCyc (G.c l) (κ e (G.c i)) := fun e i =>
      (fo _ (g1_max (κ e) (kc e) (by rw [← map_inv]; exact kc _) (gd.2.1.1 i).1) (nc _)).1
        ((eventually_mem_procyclic_iff_open_subgroup U oU _).2 (eventually_mem_procyclic_conj_apply kc e ((eventually_mem_procyclic_iff_open_subgroup U oU _).1 ((fo _ (gd.2.1.1 i).1 (nc _)).2 ⟨i, 1, by simp⟩))))
    refine .inr ⟨k, G, ⟨U, oU⟩, gd, rig, fun e => nat (κ e) (kc e) (fun c => c.elim0) fun i => ⟨key e i, by rw [← map_inv]; exact key _ i⟩, fun v => ?_⟩
    obtain ⟨L, fd, Ω, i1, i2, i3, M, C, θ, h, mc, H⟩ := cm v
    exact ⟨L, fd, Ω, i1, i2, i3, M, C, θ, h, mc, fun s σ c a ⟨e, he, e1, e2⟩ => H s σ c a ⟨⟨e, he⟩, e1, e2⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.W
