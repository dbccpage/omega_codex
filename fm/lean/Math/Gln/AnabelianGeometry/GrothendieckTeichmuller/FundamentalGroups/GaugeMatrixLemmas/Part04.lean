import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part13
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part10

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem ql1_of_rl1_k2_ql0_zd_k0 (_l : BaseFacts) (hRL1 : DivisionIsGraph) (hK2 : K2) (hQL0 : DivisionClosedGroup) (hZD : ProfiniteRingProperties) (hK0 : K0) : DivisionFact1 := by
  intro e K _ L x x' u s
  obtain ⟨r1, r2, -⟩ := hRL1 e K L x x' s.1 s.2.1 s.2.2
  obtain ⟨⟨h, hh⟩, -, q0⟩ := hQL0 e K L x x' s
  obtain ⟨-, k2, k3⟩ := hK2 e K x u
  obtain ⟨-, z2, z3, -, z5⟩ := hZD.2 L s.1.pos
  have L0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 s.1.pos.ne'
  have cP : IsClosed (ProfiniteFundamentalGroup (e.Wm K x) : Set (G (MM K))) := Subgroup.isClosed_topologicalClosure _
  have key : ∀ C : Set _, C ⊆ e.DivisionRelation L x x' ∩ {q | IsPointPushingLoop (e.Wm K x) (.inr u) q.1} →
      (∀ s t q, e.PointMovesAlone x u s ((L : ℤ) • t) q → q ∈ Prod.fst '' C) →
      e.DivisionRelation L x x' ∩ {q | IsPointPushingLoop (e.Wm K x) (.inr u) q.1} = closure C := fun C h1 h2 => by
    have h3 := closure_minimal h1 (isClosed_closure.inter
      ((k3 ▸ isClosed_closure : IsClosed {y | IsPointPushingLoop (e.Wm K x) (.inr u) y}).preimage continuous_fst))
    refine Set.Subset.antisymm (fun q hq => ?_) h3
    have c1 : IsClosed {A : M3 | ∀ k, (L : ProfiniteIntegerRing₂) ∣ A (.inr ()) (.inl k)}ᶜ := by
      rw [isClosed_compl_iff, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun k => z2.2.preimage (f := fun A : M3 => A _ _) (by fun_prop)
    rcases closure_minimal (by
        rintro q ⟨s, t, hq⟩
        by_cases d : ∀ k, (L : ProfiniteIntegerRing₂) ∣ e.om x u q (.inr ()) (.inl k)
        · rw [(k2 s t q hq).1] at d
          choose t' ht using fun k => (z3 (t k)).1 (z5 ‹Sc L x x'›.1 _ (by
            simpa [oo, aff, zv] using d k))
          obtain rfl : t = (L : ℤ) • t' := funext ht
          exact Or.inl (Set.image_mono subset_closure (h2 s t' q hq))
        · exact Or.inr ⟨((Set.ext_iff.1 k3 q).2 (subset_closure ⟨s, t, hq⟩)).1, d⟩)
      (((isClosed_closure (s := C)).isCompact.image continuous_fst).isClosed.union
        ((e.omega_compatibility K x u).1.preimage_isClosed_of_isClosed cP c1)) ((Set.ext_iff.1 k3 _).1 hq.2) with
      ⟨⟨_, b⟩, m, rfl : _ = q.1⟩ | m
    · rwa [r1 _ _ _ (h3 m).1 hq.1] at m
    · exact (m.2 (((Set.ext_iff.1 r2 _).1 ⟨q, hq.1, rfl⟩).2 u)).elim
  refine key _ ?_ ?_
  · rintro _ ⟨y, y', p, p', hp, hy, rfl⟩
    have m : (e.w (profinitePathMap (fb x u) (cls p)), e.w (profinitePathMap (fb x' u) (cls p'))) ∈ e.DivisionRelation L x x' :=
      subset_closure ⟨y.1, y'.1, p.map (fb x u).continuous, p'.map (fb x' u).continuous,
        fun a => (hp a).2, hy, by rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]; rfl⟩
    let k : {i // i ≠ u} ↪ K := .subtype _
    refine ⟨m, (q0 _ m).1, fg_fac (sb k) _ ?_ ?_⟩
    · rintro ⟨i | i, hi⟩
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr ⟨i, by simpa using hi⟩, rfl⟩
    · show profinitePathMap _ (profinitePathMap (e.Wm K) (profinitePathMap (fb x u) _)) = 1
      rw [← profinitePathMap_comp, (hK0 e K).2.2.2.1 _ k, ← profinitePathMap_comp]
      exact gmap_eq_one_of_const (((e.Wm _).comp (sx k)).comp (fb x u)) (e.Wm _ (sx k x)) (fun z => congrArg (e.Wm _)
        (Subtype.ext (Prod.ext z.2.1 (funext fun i => z.2.2 _ i.2)))) _
  · rintro σ t _ ⟨y, p, hy, rfl⟩
    have v : ∀ z i, z.1.2 i = (L : ℝ) • (h z).1.2 i := fun z i => congrFun (hh z).2.2 i
    have v' : ∀ i, x.1.2 i = (L : ℝ) • x'.1.2 i := congrFun s.2.2
    let H : C(MovingPointFibre x u, MovingPointFibre x' u) := ⟨fun z => ⟨h z.1, (hh _).2.1.symm.trans (z.2.1.trans s.2.1),
      fun i n => smul_right_injective _ L0 (((v _ i).symm.trans (z.2.2 i n)).trans (v' i))⟩,
      by fun_prop⟩
    refine ⟨_, ⟨y, H y, p, (p.map H.continuous).cast (fb_ext (smul_right_injective _ L0
      ((v' u).symm.trans (v x u)))) rfl, fun a => hh _, ((e.cov.fib K _ _).2 ⟨_, _, _,
      (dk_one x' _ u σ t).2 ⟨(H y).2, smul_right_injective _ L0 ((v _ u).symm.trans ?_)⟩⟩).symm,
      rfl⟩, rfl⟩
    rw [hy, v']
    ext k; simp [rv]; ring

end PadicSections.GrothendieckTeichmullerTheory.R
