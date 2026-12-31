import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Variance

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren)
open PeriodBoundJetGap (Fld)
open HadamardCones (IsometryFamily co IsClosedConvex Perp cc_eq closedConvex_setOf_le_inner₂ sub_co cone_convexHull)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
variable {c : Rc A 𝕂 k ℛ 𝒞} {σ σ' σ'' : Type} [Fintype σ] [Fintype σ'] [Fintype σ'']
open Rc HullContext TE
namespace FE
variable {h : HullContext c V} {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {act : (ℕ → Ren) → Y → Y} {β : h.X → Y}
  {N : c.PartialDegreeName V σ} {N' : c.PartialDegreeName V σ'} {N'' : c.PartialDegreeName V σ''} {I : ℕ → Finset Name} {y : Y} {o : Bool} {d' : σ' → ℕ}
  (B : h.Br act β) (T : HullAuxiliaryLaws h) (P : h.Prd) {ξ : c.BoxesWithCopies σ'} {n : ℕ → ℤ} {r : NameMap₂ V σ σ'}
structure TwoSourcesPositivity (N : c.PartialDegreeName V σ) (I : ℕ → Finset Name) (y : Y) : Prop where
  m : y ∈ (B.kp I).Fix
  s : Sub c N.I I
  w : ∀ R, c.Fr N.I R → c.AlmostEverywhereEqual R 0 → act (N.add R) y = y
include B T
theorem pos_add' {R} (m : y ∈ (B.kp I).Fix) (p : 0 ≤ ip y (β (h.hp false d' N'.G))) (l : DepthCondition k d') (e : c.DisjointNames N'.I I) (f : N'.Fit R) :
    0 ≤ ip y (β (h.hp false d' (N'.G + R))) := by
  rw [← act_nameAdd_hullPoint B T l f, ← act_add_eq_of_disjoint B T f.1 e m, (B.iso _).cone_inner_map_map]; exact p
theorem twoSource_point_inherits_property (t : TwoSourcesPositivity B N I y) (e : ξ.Off I) : TwoSourcesPositivity B N I (Z B N r n y ξ) := ⟨Z_fix B T t.m t.s e, t.s, fun W p q =>
  (Z_mem B T t.m t.s e (K := {z | act (N.add W) z = z}) (cc_eq (B.iso _) Iso.id) fun i => (act_add_comm B T p (fr_x e t.s i) y).trans (congrArg _ (t.w W p q)) :)⟩
theorem Z_pos {d''} (t : TwoSourcesPositivity B N I y) (e : ξ.Off I) (l : DepthCondition k d'') (u : c.DisjointNames N''.I I) (p : 0 ≤ ip y (β (h.hp o d'' N''.G))) :
    0 ≤ ip (Z B N r n y ξ) (β (h.hp o d'' N''.G)) :=
  (Z_mem B T t.m t.s e (r := r) (n := n) (closedConvex_setOf_le_inner₂ (β (h.hp o d'' N''.G)) 0) fun i => by
    rw [Set.mem_setOf, ← act_add_hullPoint_of_disjoint B T l (fr_x (r := r) (n := n) e t.s i) (namesDisjoint_symm (namesDisjoint_mono u t.s)), (B.iso _).cone_inner_map_map]; exact p :)
include P
theorem pos' (m : y ∈ (B.kp I).Fix) (p : 0 ≤ ip y (β (h.hp false d' N'.G))) (l : DepthCondition k d') (e : c.DisjointNames N'.I I) : 0 ≤ ip y (β (h.hp true d' N'.G)) := by
  obtain ⟨ξ, u, a⟩ := exists_with_prescribed_size T.M σ' (c.Q · ^ (2 * k + 2)) ((c.Q_top.eventually_ge_atTop 2).mono fun j q => q.trans (Nat.le_self_pow (by omega) _)) N'.I
  have b := lo_x (V := V) (n := 1) (C := 2 * k + 2) (TE.big N') ξ ((c.Q_top.eventually_ge_atTop 1).mono fun j q => ⟨by rw [u], one_le_pow₀ (by exact_mod_cast q)⟩) 0
  rw [coneInner_comm]
  exact mean B T P l a b (.of_forall fun j => by rw [u]) (closedConvex_setOf_le_inner₂ y 0) fun i => (pos_add' B T m p l e (fit_of_off_of_low T.M a b i)).trans_eq (coneInner_comm _ _)
theorem mov' {R} (l : DepthCondition k d') (t : TwoSourcesPositivity B N I y) (p : 0 ≤ ip y (β (h.hp o d' N'.G))) (e : c.DisjointNames N'.I I) (a : B.IsHullArrow N y r o d' N') (f : N'.Fit R) (f' : c.Fr N.I R) :
    dist (act (N.add (r.ap R)) y) y ≤ 2 * dist (act (N'.add R) (β (h.hp o d' N'.G))) (β (h.hp o d' N'.G)) := by
  have e' := namesDisjoint_mono e t.s
  have := dist_act_le_two_mul_dist_act B T r e' f f' (fun W p q => by rw [(B.iso _).box, t.w W p q, act_add_hullPoint_of_disjoint B T l p (namesDisjoint_symm e')]) a
  rw [cancel B T P l t.m t.s e (fr_ap f' r) (fr_ap f.1 r) p, (B.iso _).box, act_add_eq_of_disjoint B T f.1 e t.m] at this
  linarith [dist_box_right y (act (N'.add R) (β (h.hp o d' N'.G))) (β (h.hp o d' N'.G))]
theorem col' (l : DepthCondition k d') (t : TwoSourcesPositivity B N I y) (p₀ : 0 ≤ ip y (β (h.hp false d' N'.G))) (e : c.DisjointNames N'.I I) (o : ξ.Off I) (o' : ξ.Off N'.I) (s : c.Lo N'.K (ξ.x V 1 0))
    (m : ∀ᶠ j in c.UU, c.Q j ^ (2 * k + 2) ≤ ξ.m j) (f : act (N.add (r.ap (ξ.x V 1 0))) y = y) (a : B.IsHullArrow N y r false d' N') : B.IsHullArrow N y r true d' N' := by
  have e' := namesDisjoint_mono e t.s
  have x := fit_of_off_of_low T.M o' s
  have p : Perp {y} (Set.range fun i => β (h.hp false d' (N'.G + ξ.x V 1 i))) := .of_le (B.kp I).cone_fixedSet (cone_convexHull _) (Set.singleton_subset_iff.2 t.m)
    (Set.subset_union_right.trans (sub_co _)) (by rintro _ rfl _ ⟨i, rfl⟩; exact pos_add' B T t.m p₀ l e (x i))
    fun x b z u => (coneInner_comm _ _).trans_le (P.fre _ _ _ B σ' N' ξ 1 d' I l e o o' s z u x b)
  refine (mean B T P l o' s m (p.cc (cc_eq (B.iso _) Iso.id)) fun i => ⟨sub_co _ ⟨i, rfl⟩, ?_⟩).2
  have f' := fr_of (dep_x (V := V) ξ 1 i) (namesDisjoint_mono (o i) t.s)
  obtain ⟨W, u, v, w⟩ := dec B T r e' (x i) f'
  have z := act_add_mem_fix B T (x i).1 sub_l ((dep_x ξ 1 i).mono sub_r) (fix_mono B (hb_mem B T (o := false) l) sub_l)
  have j := namesDisjoint_sup_right.2 ⟨namesDisjoint_symm e', namesDisjoint_symm (namesDisjoint_mono (o i) t.s)⟩
  have q := act_swap_act_add B T t.m t.s o (r := r) (n := 1) 0 i 0
  rw [f, (mem_fix_keeps_iff B).1 t.m _ (swap_keeps_of_off T.M o _ _), Equiv.swap_apply_left] at q
  have := w (y ⊞₂ β (h.hp false d' N'.G))
  rw [a, (B.iso _).box, act_add_eq_of_disjoint B T (x i).1 e t.m, (B.iso (N.add W)).box, t.w W u v, act_add_eq_of_disjoint B T u j z, (B.iso (N.add (r.ap (ξ.x V 1 i)))).box, ← q,
    act_add_eq_of_disjoint B T (fr_ap f' r) j z, act_nameAdd_hullPoint B T l (x i)] at this
  exact this.symm
theorem isHullArrow_twoSource_point {g d''} (t : TwoSourcesPositivity B N I y) (p₀ : 0 ≤ ip y (β (h.hp o d'' N''.G))) (e : ξ.Off I) (l : DepthCondition k d'') (u : c.DisjointNames N''.I I) (v : ξ.Off N''.I)
    (a : B.IsHullArrow N y g o d'' N'') : B.IsHullArrow N (Z B N r n y ξ) g o d'' N'' := by
  have u' := namesDisjoint_mono u t.s
  have f := fun i => act_add_hullPoint_of_disjoint B T (o := o) l (fr_x (r := r) (n := n) e t.s i) (namesDisjoint_symm u')
  have p := (free B T P (o := o) (N := N'') (I := I ⊔ fun j => all ξ j \ N''.I j) l (namesDisjoint_sup_right.2 ⟨u, .of_forall fun _ => Finset.disjoint_sdiff⟩)).perp
    (B := Set.range fun i => act (N.add (r.ap (ξ.x V n i))) y) (by
      rintro _ ⟨i, rfl⟩
      exact act_add_mem_fix B T (fr_x e t.s i) (Sub.trans t.s sub_l) (((dep_x ξ n i).comp fun j a => r j *ᵥ a).mono
        (Sub.trans (((sub_all ξ i).and (v i)).mono fun j a => Finset.subset_sdiff.2 a) sub_r)) (fix_mono B t.m sub_l)) (by
      rintro _ ⟨i, rfl⟩
      rw [← f i, (B.iso _).cone_inner_map_map, coneInner_comm]; exact p₀)
  rw [Br.IsHullArrow, box_comm]
  refine (Z_mem B T t.m t.s e (p.cc (cc_eq (B.iso _) Iso.id)) fun i => ⟨sub_co _ ⟨i, rfl⟩, ?_⟩).2
  rw [Set.mem_setOf, ← f i, ← (B.iso _).box, act_add_comm B T (fr_ap (fr_G T.M u') g) (fr_x e t.s i), box_comm, a]
omit B in
theorem two : h.Two := by
  rintro Y _ _ _ act β B σ σ' _ _ N M N' ξ I y g _ k₀ m w e eM o o' oM p pM a aM rfl
  have t : TwoSourcesPositivity B N I y := ⟨k₀, m.mono fun _ m => m.1, w⟩
  have l : ∀ τ : Type, DepthCondition k fun _ : τ => 2 * k := fun _ _ => le_rfl
  have m' : ∀ᶠ j in c.UU, ξ.m j ≤ c.Q j ^ (2 * k + 2) ∧ |(1 : ℕ → ℤ) j| ≤ c.Q j ^ (2 * k + 2) :=
    (m.and (c.Q_top.eventually_ge_atTop 1)).mono fun j q => ⟨q.1.2.le, one_le_pow₀ (by exact_mod_cast q.2)⟩
  obtain ⟨x, xm, u⟩ := exists_with_prescribed_size T.M σ' ξ.m ξ.ok (I ⊔ N'.I)
  have u₁ := fun i => (namesDisjoint_sup_right.1 (u i)).1
  have u₂ := fun i => (namesDisjoint_sup_right.1 (u i)).2
  have tz := twoSource_point_inherits_property B T (r := g) (n := 1) t o
  have pz := Z_pos B T (r := g) (n := 1) t o (l _) e p
  refine ⟨?_, fun R R' f f' s s' b b' => ?_⟩
  · have : dist _ y ≤ _ := Z_mem B T t.m t.s o (r := g) (n := 1) (HadamardCones.cc_ball y (4 * dist (β (h.hp false (fun _ => 2 * k) N'.G)) (β (h.hp true (fun _ => 2 * k) N'.G)))) fun i => by
      have f := fit_of_off_of_low T.M o' (lo_x (TE.big N') ξ m' 0) i
      have q := (B.iso (N'.add (ξ.x V 1 i))).dist_eq (β (h.hp false (fun _ => 2 * k) N'.G)) (β (h.hp true (fun _ => 2 * k) N'.G))
      rw [act_nameAdd_hullPoint B T (o := true) (l _) f, P.con N' _ _ (l _) f (.of_forall fun _ _ _ => MvPolynomial.totalDegree_C _)] at q
      exact (mov' B T P (l _) t p e a f (fr_of (dep_x ξ 1 i) (namesDisjoint_mono (o i) t.s))).trans (by
        linarith [dist_triangle_right (act (N'.add (ξ.x V 1 i)) (β (h.hp false (fun _ => 2 * k) N'.G))) (β (h.hp false (fun _ => 2 * k) N'.G)) (β (h.hp true (fun _ => 2 * k) N'.G))])
    have := pow_le_pow_left₀ dist_nonneg this 2
    have q := dist_pi B T (N := N') (l _)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at q
    push_cast at q
    rw [dist_comm]; linarith
  have a' := col' B T P (l _) tz pz e u₁ u₂ (lo_x (TE.big N') x (xm ▸ m') 0) (xm ▸ m.mono fun _ m => m.2.ge)
    (Z_add B T t.m t.s o xm (J := N.I ⊔ N'.I) sub_l (namesDisjoint_sup_right.2 ⟨namesDisjoint_mono (u₁ 0) t.s, u₂ 0⟩) fun b f => dist_le_zero.1 (by
      have q := selection_low_and_encard_range_le (V := V) (N' := N') m' f
      simpa [act_hullPoint_eq_self B T P (l _) m' (fr_mono f sub_r)] using mov' B T P (l _) t p e a ⟨fr_mono q.1 sub_r, q.2.1⟩ (fr_mono q.1 sub_l))) (isHullArrow_twoSource_point B T P t p o (l _) e o' a)
  have i := mov' B T P (l _) tz (pos' B T P tz.m pz (l _) e) e a' f' s'
  have i' := mov' B T P (l _) tz (Z_pos B T t o (l _) eM pM) eM (isHullArrow_twoSource_point B T P t pM o (l _) eM oM aM) f s
  rw [b', dist_self, mul_zero] at i
  rw [b, dist_self, mul_zero, one_ap] at i'
  exact (act_nameAdd_add B T s (fr_ap s' g) _).trans ((congrArg _ (dist_le_zero.1 i)).trans (dist_le_zero.1 i'))
end FE
theorem two_sources_holds : TwoObjectsStatement := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s => FE.two ⟨s.hul.1, s.hul.2.1, s.hul.2.2.1⟩ s.hul.2.2.2.1

end TranscendenceDegreeOne.E
