import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.LevelTreeComparison (Op)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up QuotientKernel ListsCuspDoubleCosets Img)
variable {p : ℕ} [Fact p.Prime] {Q Q' G G' : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group Q'] [TopologicalSpace Q'] [IsTopologicalGroup Q']
  [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] {N V : Subgroup Q}
set_option linter.unusedSectionVars false

theorem mem_pResidual_iff (u : N) : u.1 ∈ Op p N ↔ ∀ W : Subgroup N, W.Normal → IsOpen (W : Set N) → (∃ a, W.index = p ^ a) → u ∈ W :=
  (Subgroup.mem_map_iff_mem N.subtype_injective).trans (Subgroup.mem_iInf.trans ⟨fun h W a b c => h ⟨W, a, b, c⟩, fun h W => h W.1 W.2.1 W.2.2.1 W.2.2.2⟩)
theorem pResidual_le : Op p N ≤ N := Subgroup.map_subtype_le _
theorem maxProPQuotient_eq_one_iff_mem_pResidual {q : N →* G} (h : Up p N q) (u : N) : q u = 1 ↔ u.1 ∈ Op p N := (h.2.2 u).trans (mem_pResidual_iff u).symm
theorem Nq_eq_pResidual {q : N →* G} (h : Up p N q) : QuotientKernel q = Op p N := by
  ext u
  exact ⟨fun ⟨v, hv, e⟩ => e ▸ (maxProPQuotient_eq_one_iff_mem_pResidual h v).1 hv, fun hu => ⟨⟨u, pResidual_le hu⟩, (maxProPQuotient_eq_one_iff_mem_pResidual h _).2 hu, rfl⟩⟩
theorem map_mem_pResidual (f : Q →* Q') (fc : Continuous f) {N' : Subgroup Q'} (h : ∀ u ∈ N, f u ∈ N') {u : Q} (hu : u ∈ Op p N) : f u ∈ Op p N' := by
  let g : N →* N' := (f.comp N.subtype).codRestrict N' fun u => h _ u.2
  refine (mem_pResidual_iff (g ⟨u, pResidual_le hu⟩)).2 fun W _ o ⟨a, ha⟩ => (mem_pResidual_iff ⟨u, pResidual_le hu⟩).1 hu (W.comap g) inferInstance
    (o.preimage ((fc.comp continuous_subtype_val).subtype_mk _)) ?_
  have := Subgroup.relIndex_dvd_index_of_normal W g.range
  rw [← Subgroup.index_comap, ha] at this
  exact ((Nat.dvd_prime_pow Fact.out).1 this).imp fun _ h => h.2
theorem pResidual_mono (h : N ≤ V) : Op p N ≤ Op p V := fun _ hu => map_mem_pResidual (.id Q) continuous_id h hu
theorem conj_mem_pResidual {s u : Q} (h : ∀ v ∈ N, s * v * s⁻¹ ∈ N) (hu : u ∈ Op p N) : s * u * s⁻¹ ∈ Op p N :=
  map_mem_pResidual (MulAut.conj s).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) h hu
theorem pResidual_normal [n : N.Normal] : (Op p N).Normal := ⟨fun _ hu s => conj_mem_pResidual (fun v hv => n.conj_mem v hv s) hu⟩
variable [CompactSpace Q]
theorem pResidual_eq_of_relIndex_pow (h : N ≤ V) (o : IsOpen (N : Set Q)) (n : (N.subgroupOf V).Normal) {a : ℕ} (i : N.relIndex V = p ^ a) : Op p V = Op p N := by
  refine le_antisymm (fun u hu => ?_) (pResidual_mono h)
  have hp : p.Prime := Fact.out
  have : CompactSpace V := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono h o)).isCompact
  have o' : IsOpen (N.subgroupOf V : Set V) := o.preimage continuous_subtype_val
  have k := (mem_pResidual_iff ⟨u, pResidual_le hu⟩).1 hu
  have uN : u ∈ N := k _ n o' ⟨a, i⟩
  refine (mem_pResidual_iff ⟨u, uN⟩).2 fun W _ oW ⟨e, he⟩ => ?_
  let t := (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
  obtain ⟨C, c1, c2, c3, c4⟩ := ProSigmaSurfaceGroups.exists_open_normal_core_prime_dvd_index hp (N.subgroupOf V) o' (W.comap t) (oW.preimage ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    ((W.index_comap_of_surjective (Subgroup.subgroupOfEquivOfLe h).surjective).trans he)
  have := Subgroup.quotient_finite_of_isOpen _ c2
  obtain ⟨y, hy, e⟩ := c3 (k C c1 c2 ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd C.index_ne_zero_of_finite fun hl hd => (c4 _ hl hd).elim id fun d =>
    (Nat.prime_dvd_prime_iff_eq hl hp).1 (hl.dvd_of_dvd_pow (d.trans i.dvd))⟩)
  exact (show t y = ⟨u, uN⟩ from Subtype.ext (congrArg Subtype.val e :)) ▸ hy
variable [IsTopologicalGroup G] [T2Space G] [IsTopologicalGroup G'] [T2Space G']
theorem maxProPQuotient_unique (c : IsClosed (N : Set Q)) {q : N →* G} {q' : N →* G'} (h : Up p N q) (h' : Up p N q') : ∃ e : G ≃ₜ* G', ∀ u, e (q u) = q' u := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 c.isCompact
  obtain ⟨f, fc, hf⟩ := CurveSurfaceGroup.as_lift q q' h.1 h.2.1 h'.1 fun u e => (h'.2.2 u).2 ((h.2.2 u).1 e)
  obtain ⟨g, gc, hg⟩ := CurveSurfaceGroup.as_lift q' q h'.1 h'.2.1 h.1 fun u e => (h.2.2 u).2 ((h'.2.2 u).1 e)
  exact ⟨⟨⟨⟨f, g, fun x => by obtain ⟨u, rfl⟩ := h.2.1 x; rw [hf, hg], fun x => by obtain ⟨u, rfl⟩ := h'.2.1 x; rw [hg, hf]⟩, f.map_mul⟩, fc, gc⟩, hf⟩
variable [T2Space Q] [TotallyDisconnectedSpace Q]
theorem maxProPQuotient_proP (o : IsOpen (N : Set Q)) {q : N →* G} (h : Up p N q) : CompactSpace G ∧ TotallyDisconnectedSpace G ∧ ProP p G := by
  obtain ⟨⟨F, _, _, _, _, _, _, q', h'⟩, H⟩ := ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q N o
  obtain ⟨e, -⟩ := maxProPQuotient_unique (N.isClosed_of_isOpen o) h' h
  have := e.toHomeomorph.compactSpace
  have := e.toHomeomorph.totallyDisconnectedSpace
  exact ⟨‹_›, ‹_›, (H G q h).1⟩
theorem isClosed_pResidual (o : IsOpen (N : Set Q)) : IsClosed (Op p N : Set Q) := by
  obtain ⟨⟨F, _, _, _, _, _, _, q, h⟩, H⟩ := ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q N o
  exact Nq_eq_pResidual h ▸ (H F q h).2.1
theorem maxProPQuotient_hyperbolic_type {g n : ℕ} {a b : Fin g → Q} {x : Fin n → Q} (h : IsHyperbolicProfinitePresentation a b x) (o : IsOpen (V : Set Q)) {q : V →* G} (hq : Up p V q) :
    ∃ (g₁ n₁ : ℕ) (a₁ b₁ : Fin g₁ → G) (y : Fin n₁ → G) (cb : Fin n₁ → Fin n) (tb : Fin n₁ → Q), IsHyperbolicProPPresentation p a₁ b₁ y ∧ (n₁ = 0 ↔ n = 0) ∧ ListsCuspDoubleCosets x V cb tb ∧ Img x q cb tb y ∧
      2 * g₁ + n₁ = V.index * (2 * g + n - 2) + 2 := by
  obtain ⟨_, _, pr⟩ := maxProPQuotient_proP o hq
  obtain ⟨h3, h⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · obtain rfl : x = ClosedSurfaceTowers.nil Q := funext fun c => c.elim0
    obtain ⟨α, β, h1, -⟩ := ProfiniteSurfaceLocalTheorem.openSubgroupIsSurfaceGroup_holds Q g a b V (by omega) h o
    have := Subgroup.quotient_finite_of_isOpen _ o
    have hg : 2 ≤ V.index * (g - 1) + 1 := Nat.succ_le_succ (Nat.mul_pos (Nat.pos_of_ne_zero V.index_ne_zero_of_finite) (by omega))
    refine ⟨_, 0, _, _, Fin.elim0, Fin.elim0, Fin.elim0, ⟨pr, .inl ⟨rfl, ProSigmaSurfaceGroups.isProPSurfaceGroup_comp_proP_quotient o hq (ProSigmaSurfaceGroups.sf_of_sfS (Set.mem_univ p) (ProSigmaSurfaceGroups.profiniteSurface_of_preAll hg h1))⟩⟩, Iff.rfl,
      fun c => c.elim0, fun c => c.elim0, ?_⟩
    rw [show 2 * g + 0 - 2 = 2 * (g - 1) by omega]; ring
  · obtain ⟨-, ⟨n₁, cb, tb, l⟩, H⟩ := ProfiniteSurfaceGroupLocal.openSubgroupProPQuotientType_holds p Q g n a b x V n0 h3 h o
    obtain ⟨-, g₁, a₁, b₁, y, u, h1, h2, h4, h5⟩ := H G q n₁ cb tb hq l
    obtain ⟨c, -⟩ := l ⟨0, n0⟩ 1
    exact ⟨g₁, n₁, a₁, b₁, y, cb, _, ⟨pr, .inr h4⟩, iff_of_false c.pos.ne' n0.ne', h1, h2, h5⟩
variable (p) in
theorem exists_maxProPQuotient_hyperbolic_type {g n : ℕ} {a b : Fin g → Q} {x : Fin n → Q} (h : IsHyperbolicProfinitePresentation a b x) (o : IsOpen (V : Set Q)) : ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
    (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (q : V →* F) (g₁ n₁ : ℕ) (a₁ b₁ : Fin g₁ → F) (y : Fin n₁ → F) (cb : Fin n₁ → Fin n) (tb : Fin n₁ → Q),
      Up p V q ∧ IsHyperbolicProPPresentation p a₁ b₁ y ∧ (n₁ = 0 ↔ n = 0) ∧ ListsCuspDoubleCosets x V cb tb ∧ Img x q cb tb y ∧ 2 * g₁ + n₁ = V.index * (2 * g + n - 2) + 2 := by
  obtain ⟨⟨F, _, _, _, _, _, _, q, hq⟩, -⟩ := ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q V o
  obtain ⟨g₁, n₁, a₁, b₁, y, cb, tb, H⟩ := maxProPQuotient_hyperbolic_type h o hq
  exact ⟨F, _, _, ‹_›, ‹_›, ‹_›, ‹_›, q, g₁, n₁, a₁, b₁, y, cb, tb, hq, H⟩
end ProPGrothendieck.MarkedSurfaceGroups
