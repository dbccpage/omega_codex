import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.SmallPolynomials

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc pr variableMap₂ FunOf)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.LG (Low)
open MumfordTateTateForms.N (mx Tri)
open PeriodBoundJetGap (Fld)
open HadamardCones (IsometryFamily co)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
variable {c : Rc A 𝕂 k ℛ 𝒞} {σ σ' σ'' : Type} [Fintype σ] [Fintype σ'] [Fintype σ''] {Γ Γ' Γ'' : ℕ → Type}
open Rc HullContext JetTheory.FiniteVariables
namespace TE
structure HullAuxiliaryLaws (h : HullContext c V) : Prop where
  M : c.Nms V
  H : h.Hul
  X : h.HullReadingLaws
open HadamardCones (IsClosedConvex Perp cc_eq closedConvex_setOf_le_inner₂ sub_co cone_convexHull)
variable {h : HullContext c V} {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {act : (ℕ → Ren) → Y → Y} {β : h.X → Y}
  {N : c.PartialDegreeName V σ} {N' : c.PartialDegreeName V σ'} {N'' : c.PartialDegreeName V σ''} {I J : ℕ → Finset Name} {g g' : ℕ → Ren} {y z : Y} {R R' : Nam V σ} {o : Bool} {d : σ → ℕ} {d' : σ' → ℕ}
theorem dep_G (M : c.Nms V) (N : c.PartialDegreeName V σ) : Dep c N.I N.G := .of_forall (M.lo N).2
theorem fr_G (M : c.Nms V) (e : c.DisjointNames N.I I) : c.Fr I N.G := fr_of (dep_G M N) e
omit [Fintype V] [Fintype σ] in
theorem fr_add (f : c.Fr I R) (f' : c.Fr I R') : c.Fr I (R + R') := fr_two f f' fun _ => (· + ·)
theorem gd_G (M : c.Nms V) (N : c.PartialDegreeName V σ) : c.Gd N.G := by simpa using (M.gd N 0 (fit_zero N)).1
omit [Fintype V] [Fintype σ] in
theorem renameAction_add (j ω) : vm g (R + R') j ω = vm g R j ω + vm g R' j ω := rfl
omit [Fintype V] [Fintype σ] in
theorem local_shift₂ {s j} (p : Loc (R j)) : Loc (shiftName s R j) := p.comp fun G p => MvPolynomial.aeval (fun u => .X u + (s j u : PolynomialsIn V)) (G p)
theorem on_of_renaming (M : c.Nms V) (r : ∀ᶠ j in c.UU, Renaming (g j).1 (J j)) : c.RenamingOnNames J g := (M.conj J 1 g r (.of_forall fun _ _ _ _ => rfl)).2
theorem add_on (M : c.Nms V) (f : c.Fr N.I R) : c.RenamingOnNames N.I (N.add R) := (M.add N R R f f).1
theorem eventually_renaming_add (M : c.Nms V) (f : c.Fr N.I R) (e : Dep c J R) : ∀ᶠ j in c.UU, Renaming (N.add R j).1 ((N.I ⊔ J) j) :=
  ((M.add N R R f f).2.and e).mono fun _ a => a.1.2 _ a.2
theorem swap_keeps_of_off (M : c.Nms V) {ξ : c.BoxesWithCopies σ} (e : ξ.Off I) (i i') : c.KeepsNames I (ξ.sw i i') :=
  keeps_of_on_of_disjoint (on_of_renaming M (J := ξ.I i ⊔ ξ.I i') ((M.sw ξ i i').mono fun _ a => a.1)) (namesDisjoint_sup_left.2 ⟨e i, e i'⟩)
theorem fit_of_off_of_low (M : c.Nms V) {ξ : c.BoxesWithCopies σ'} {n} (e : ξ.Off N.I) (l : c.Lo N.K (ξ.x V n 0)) (i) : N.Fit (ξ.x V n i) := ⟨fr_of (dep_x ξ n i) (e i), fun C => by
  filter_upwards [l C, M.sw ξ 0 i] with j l a ω
  rw [← Equiv.swap_apply_left 0 i, ← a.2.1]; exact l _⟩
variable (B : h.Br act β)
include B
theorem congr (e : ∀ᶠ j in c.UU, g j = g' j) (y) : act g y = act g' y := by
  rw [← B.one (g⁻¹ * g') y (e.mono fun j e => by simp [e]), ← B.mul, ← B.mul, mul_inv_cancel_left, B.mul, B.one (g⁻¹ * g') y (e.mono fun j e => by simp [e])]
theorem mem_fix_keeps_iff : y ∈ (B.kp I).Fix ↔ ∀ g, c.KeepsNames I g → act g y = y := IsometryFamily.fix_of.trans Subtype.forall
theorem fix_mono (m : y ∈ (B.kp I).Fix) (l : Sub c I J) : y ∈ (B.kp J).Fix := (mem_fix_keeps_iff B).2 fun g a => (mem_fix_keeps_iff B).1 m g (keepsNames_mono a l)
theorem act_nameAdd_congr (e : ∀ᶠ j in c.UU, R j = R' j) (y) : act (N.add R) y = act (N.add R') y := congr B (e.mono fun j e => by simp only [PartialDegreeName.add, e]) y
variable (T : HullAuxiliaryLaws h)
include T
theorem act_nameAdd_add (f : c.Fr N.I R) (f' : c.Fr N.I R') (y) : act (N.add (R + R')) y = act (N.add R) (act (N.add R') y) :=
  (congr B ((T.M.add N R R' f f').2.mono fun _ a => a.1) y).trans (B.mul _ _ y)
theorem act_add_comm (f : c.Fr N.I R) (f' : c.Fr N.I R') (y) : act (N.add R) (act (N.add R') y) = act (N.add R') (act (N.add R) y) := by
  rw [← act_nameAdd_add B T f f', add_comm, act_nameAdd_add B T f' f]
theorem act_nameAdd_comm_renaming (f : c.Fr N.I R) (r : ∀ᶠ j in c.UU, Renaming (g j).1 (J j)) (e : c.DisjointNames J N.I) :
    c.Fr N.I (vm g R) ∧ ∀ y, act g (act (N.add R) y) = act (N.add (vm g R)) (act g y) :=
  have a := T.M.comm N R g f ((r.and e).mono fun _ a => ⟨_, a⟩); ⟨a.1, fun y => by rw [← B.mul, ← B.mul]; exact congr B a.2 y⟩
theorem act_add_eq_of_disjoint (f : c.Fr N.I R) (e : c.DisjointNames N.I I) (m : y ∈ (B.kp I).Fix) : act (N.add R) y = y := (mem_fix_keeps_iff B).1 m _ (keeps_of_on_of_disjoint (add_on T.M f) e)
theorem act_add_mem_fix (f : c.Fr N.I R) (l : Sub c N.I I) (e : Dep c I R) (m : y ∈ (B.kp I).Fix) : act (N.add R) y ∈ (B.kp I).Fix := (mem_fix_keeps_iff B).2 fun g a => by
  have := (mem_fix_keeps_iff B).1 m _ (T.M.conj I g _ (((eventually_renaming_add T.M f e).and l).mono fun j a => by simpa [Finset.union_eq_right.2 a.2] using a.1) a).1
  conv_rhs => rw [← this, ← B.mul, ← mul_assoc, mul_inv_cancel_left, B.mul]
theorem act_hullPoint_rename {G G' : Nam V σ} (l : DepthCondition k d) (a : c.Gd G) (a' : c.Gd G') (e : c.AlmostEverywhereEqual (vm g G) G') : act g (β (h.hp o d G)) = β (h.hp o d G') :=
  (B.ren g _ (T.H.ex o d G l a).1.2.1).symm.trans (congrArg β (T.H.ren o d G G' g l a a' e))
theorem act_nameAdd_hullPoint (l : DepthCondition k d) (f : N.Fit R) : act (N.add R) (β (h.hp o d N.G)) = β (h.hp o d (N.G + R)) :=
  act_hullPoint_rename B T l (gd_G T.M N) (T.M.gd N R f).1 (T.M.gd N R f).2
theorem hb_mem (l : DepthCondition k d) : β (h.hp o d N.G) ∈ (B.kp N.I).Fix := (mem_fix_keeps_iff B).2 fun _ a => act_hullPoint_rename B T l (gd_G T.M N) (gd_G T.M N)
  (ae_eq ((rename_eq_of_keeps a (dep_G T.M N)).mono fun j e => ⟨e ▸ ⟨_, (T.M.lo N).2 j⟩, e⟩))
theorem act_add_hullPoint_of_disjoint (l : DepthCondition k d') (f : c.Fr N.I R) (e : c.DisjointNames N.I N'.I) : act (N.add R) (β (h.hp o d' N'.G)) = β (h.hp o d' N'.G) := act_add_eq_of_disjoint B T f e (hb_mem B T l)
theorem cc_pre {K : Set Y} (a : IsClosedConvex K) (𝒯) : IsClosedConvex {x | x ∈ h.Eqv 𝒯 ∧ β x ∈ K} := by
  have k := T.X.cn 𝒯
  have v : Hadamard.IsClosedConvexNonempty (h.Eqv 𝒯) := ⟨k.2.1, k.1.geodesically_convex, 0, k.1.zero⟩
  have e := fun x (m : x ∈ h.Eqv 𝒯) => congrArg β (Hadamard.proj_eq_self v m)
  have := a.pre (r := fun x => β (Hadamard.proj (h.Eqv 𝒯) x)) (.of k.2.1 k.1) (.of_dist_le_mul fun x x' => ((B.eqv 𝒯).dist_eq (Hadamard.proj_mem v x)
    (Hadamard.proj_mem v x')).trans_le ((Hadamard.proj_lip v).dist_le_mul x x')) (fun x m x' m' => by rw [e x m, e x' m', (B.eqv 𝒯).dist_eq m m'])
  exact (Set.ext fun x => and_congr_right fun m => iff_of_eq (congrArg (· ∈ K) (e x m)) : {x | x ∈ h.Eqv 𝒯 ∧ _ ∈ K} = {x | x ∈ h.Eqv 𝒯 ∧ β x ∈ K}) ▸ this
omit B in
theorem eqv_x (N : c.PartialDegreeName V σ) : ∃ 𝒯, ∀ o d, DepthCondition k d → h.hp o d N.G ∈ h.Eqv 𝒯 ∧ ∀ (ξ : c.BoxesWithCopies σ) n i, N.Fit (ξ.x V n i) → h.hp o d (N.G + ξ.x V n i) ∈ h.Eqv 𝒯 :=
  let ⟨𝒯, a, r⟩ := T.M.tw N; ⟨𝒯, fun o d l => ⟨T.H.eqv o d _ 𝒯 l (gd_G T.M N) a, fun ξ n i f => T.H.eqv o d _ 𝒯 l (T.M.gd N _ f).1 fun s b => ae_of (a s b) (by
    filter_upwards [rename_eq_of_on_of_free (on_of_renaming T.M (g := fun j => 𝒯 j (s j)) (.of_forall fun j => r j _)) f.1, fr_loc f.1] with j e q
    have p : Loc ((N.G + ξ.x V n i) j) := JetTheory.Vars.loc₂ ⟨_, (T.M.lo N).2 j⟩ q (· + ·)
    refine ⟨p.variableMap₅ _, local_shift₂ p, fun ω z => ?_⟩
    rw [renameAction_add, z, e]; funext p; simp only [shiftName, BoxesWithCopies.x, Pi.add_apply, map_add, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq])⟩⟩
theorem dec (g : NameMap₂ V σ σ') {R : Nam V σ'} (e : c.DisjointNames N'.I N.I) (f : N'.Fit R) (f' : c.Fr N.I R) : ∃ W, c.Fr N.I W ∧ c.AlmostEverywhereEqual W 0 ∧ ∀ z,
    act (N'.add R) (act (N.add (g.ap N'.G)) z) = act (N.add (g.ap N'.G)) (act (N.add (g.ap R)) (act (N.add W) (act (N'.add R) z))) := by
  obtain ⟨J, a, b⟩ := fr_dep f'
  have p := fr_ap (fr_G T.M e) g
  have q := fr_ap f' g
  obtain ⟨r, s⟩ := act_nameAdd_comm_renaming B T p (eventually_renaming_add T.M f.1 a) (namesDisjoint_sup_left.2 ⟨e, b⟩)
  have w : c.Fr N.I (vm (N'.add R) (g.ap N'.G) - (g.ap N'.G + g.ap R)) := fr_two r (fr_add p q) fun _ => (· - ·)
  refine ⟨_, w, ae_of (T.M.gd N' R f).2 ((fr_loc w).mono fun j l => ⟨l, ⟨∅, fun _ _ _ => rfl⟩, fun ω z => ?_⟩), fun z => ?_⟩
  · change g j *ᵥ vm _ N'.G j ω - (g j *ᵥ _ + g j *ᵥ _) = 0
    rw [z, ← mulVec_add]; exact sub_self _
  · rw [s, ← act_nameAdd_add B T q w, ← act_nameAdd_add B T p (fr_add q w)]
    congr 2; abel
theorem dist_act_le_two_mul_dist_act (g : NameMap₂ V σ σ') {R : Nam V σ'} (e : c.DisjointNames N'.I N.I) (f : N'.Fit R) (f' : c.Fr N.I R) (w : ∀ R, c.Fr N.I R → c.AlmostEverywhereEqual R 0 → act (N.add R) z = z)
    (a : act (N.add (g.ap N'.G)) z = z) : dist (act (N.add (g.ap R)) z) z ≤ 2 * dist (act (N'.add R) z) z := by
  obtain ⟨W, p, q, r⟩ := dec B T g e f f'
  have := (((B.iso (N.add (g.ap N'.G))).comp (B.iso (N.add (g.ap R)))).comp (B.iso (N.add W))).dist_eq (act (N'.add R) z) z
  rw [← r, w W p q, act_add_comm B T (fr_ap (fr_G T.M e) g) (fr_ap f' g), a] at this
  linarith [dist_triangle_left (act (N.add (g.ap R)) z) z (act (N'.add R) z)]
variable (P : h.Prd)
include P
theorem free (l : DepthCondition k d) (e : c.DisjointNames N.I I) : (B.kp I).Free (β (h.hp o d N.G)) := by
  obtain ⟨ξ, m, a⟩ := exists_with_prescribed_size T.M σ 2 (.of_forall fun _ => le_rfl) (I ⊔ N.I)
  refine P.fre _ _ _ B σ N ξ 0 d I l e (fun i => (namesDisjoint_sup_right.1 (a i)).1) (fun i => (namesDisjoint_sup_right.1 (a i)).2) (lo_x (C := 1) (big N) ξ ?_ 0) _ (sub_co _ (by cases o <;> simp))
  exact (c.Q_top.eventually_ge_atTop 2).mono fun j q => by simpa [m] using q
theorem mean (l : DepthCondition k d) {ξ : c.BoxesWithCopies σ} (e : ξ.Off N.I) (a : c.Lo N.K (ξ.x V 1 0)) (m : ∀ᶠ j in c.UU, c.Q j ^ (2 * k + 2) ≤ ξ.m j) {K : Set Y} (b : IsClosedConvex K)
    (p : ∀ i, β (h.hp false d (N.G + ξ.x V 1 i)) ∈ K) : β (h.hp true d N.G) ∈ K := let ⟨𝒯, t⟩ := eqv_x T N
  (P.mean N ξ d l e a m _ (cc_pre B T b 𝒯) fun i => ⟨(t _ d l).2 ξ 1 i (fit_of_off_of_low T.M e a i), p i⟩).2
omit P in
theorem pos_add (p : B.Pos I y) (l : DepthCondition k d) (e : c.DisjointNames N.I I) (f : N.Fit R) : 0 ≤ ip y (β (h.hp false d (N.G + R))) := by
  rw [← act_nameAdd_hullPoint B T l f, ← act_add_eq_of_disjoint B T f.1 e p.1, (B.iso _).cone_inner_map_map]; exact p.2 σ N d l e
theorem pos (p : B.Pos I y) (l : DepthCondition k d) (e : c.DisjointNames N.I I) : 0 ≤ ip y (β (h.hp o d N.G)) := by
  cases o
  · exact p.2 σ N d l e
  obtain ⟨ξ, m, a⟩ := exists_with_prescribed_size T.M σ (c.Q · ^ (2 * k + 2)) ((c.Q_top.eventually_ge_atTop 2).mono fun j q => q.trans (Nat.le_self_pow (by omega) _)) N.I
  have b := lo_x (V := V) (n := 1) (C := 2 * k + 2) (big N) ξ ((c.Q_top.eventually_ge_atTop 1).mono fun j q => ⟨by rw [m], one_le_pow₀ (by exact_mod_cast q)⟩) 0
  rw [coneInner_comm]
  exact mean B T P l a b (.of_forall fun j => by rw [m]) (closedConvex_setOf_le_inner₂ y 0) fun i => (pos_add B T p l e (fit_of_off_of_low T.M a b i)).trans_eq (coneInner_comm _ _)
theorem tgt (l : DepthCondition k d) : B.Tgt N N.I (β (h.hp false d N.G)) := by
  refine ⟨⟨hb_mem B T l, fun σ' _ N' d' l' e => ?_⟩, .of_forall fun _ => le_rfl, fun R f a => act_hullPoint_rename B T l (gd_G T.M N) (gd_G T.M N) (ae_of a ?_)⟩
  · have m := (T.H.ex false d _ l (gd_G T.M N)).1.2.1
    have m' := (T.H.ex false d' _ l' (gd_G T.M N')).1.2.1
    have := P.two N N' d d' l l' (namesDisjoint_symm e)
    have s := B.sh _ _ m m'
    rw [ip] at this ⊢
    rw [s.2, (B.sh _ _ m' m).2]
    linarith [pow_le_pow_left₀ dist_nonneg s.1 2]
  · filter_upwards [T.M.wr N R f] with j a
    exact have p : Loc (N.G j) := ⟨_, (T.M.lo N).2 j⟩; ⟨p.variableMap₅ _, p, a⟩
theorem cancel (l : DepthCondition k d') (m : y ∈ (B.kp I).Fix) (s : Sub c N.I I) (e : c.DisjointNames N'.I I) (f : c.Fr N.I R) (f' : c.Fr N'.I R) (p : 0 ≤ ip y (β (h.hp o d' N'.G))) :
    dist (act (N.add R) (y ⊞₂ β (h.hp o d' N'.G))) (y ⊞₂ β (h.hp o d' N'.G)) = dist (act (N.add R) y) y :=
  let ⟨_, a, b⟩ := fr_dep f'; have m := fix_mono B m sub_l
  free_cancel (B.iso _) (act_add_hullPoint_of_disjoint B T l f (namesDisjoint_symm (namesDisjoint_mono e s))) p (free B T P l (namesDisjoint_sup_right.2 ⟨e, namesDisjoint_symm b⟩)) m (act_add_mem_fix B T f (s.trans sub_l) (a.mono sub_r) m)
theorem mov {g : NameMap₂ V σ σ'} {R} (l : DepthCondition k d') (t : B.Tgt N I y) (e : c.DisjointNames N'.I I) (a : B.IsHullArrow N y g o d' N') (f : N'.Fit R) (f' : c.Fr N.I R) :
    dist (act (N.add (g.ap R)) y) y ≤ 2 * dist (act (N'.add R) (β (h.hp o d' N'.G))) (β (h.hp o d' N'.G)) := by
  have e' := namesDisjoint_mono e t.2.1
  have := dist_act_le_two_mul_dist_act B T g e' f f' (fun W p q => by rw [(B.iso _).box, t.2.2 W p q, act_add_hullPoint_of_disjoint B T l p (namesDisjoint_symm e')]) a
  rw [cancel B T P l t.1.1 t.2.1 e (fr_ap f' g) (fr_ap f.1 g) (pos B T P t.1 l e), (B.iso _).box, act_add_eq_of_disjoint B T f.1 e t.1.1] at this
  linarith [dist_box_right y (act (N'.add R) (β (h.hp o d' N'.G))) (β (h.hp o d' N'.G))]
theorem via {g : NameMap₂ V σ σ'} {g' : NameMap₂ V σ' σ''} {d''} (l : DepthCondition k d') (l' : DepthCondition k d'') (t : B.Tgt N I y) (e : c.DisjointNames N'.I I) (e' : c.DisjointNames N''.I I) (e'' : c.DisjointNames N''.I N'.I)
    (s : c.Lo N'.K (g'.ap N''.G)) (a : B.IsHullArrow N y g false d' N') (a' : B.IsHullArrow N' (β (h.hp false d' N'.G)) g' false d'' N'') :
    B.IsHullArrow N y (fun j => g j * g' j) false d'' N'' := by
  have f : N'.Fit (g'.ap N''.G) := ⟨fr_ap (fr_G T.M e'') g', s⟩
  have n := namesDisjoint_mono e t.2.1
  have n' := namesDisjoint_mono e' t.2.1
  have f' := fr_ap (fr_G T.M n') g'
  have u : c.DisjointNames N'.I (I ⊔ N''.I) := namesDisjoint_sup_right.2 ⟨e, namesDisjoint_symm e''⟩
  have m := fix_mono B t.1.1 (sub_l (I' := N''.I))
  have m' := fix_mono B (hb_mem B T (o := false) (N := N'') l') (sub_r (I := I))
  have p := (free B T P (o := false) l u).perp (Set.pair_subset m m') (by
    rintro _ (rfl | rfl); exacts [(t.1.2 _ N' d' l e).trans_eq (coneInner_comm _ _), (tgt B T P l).1.2 _ N'' d'' l' e''])
  have q := p.assoc
  have q' := (Set.pair_comm y _ ▸ p).assoc.1
  have := dist_act_le_two_mul_dist_act B T g n f f' (z := β (h.hp false d' N'.G) ⊞₂ (y ⊞₂ β (h.hp false d'' N''.G))) (fun W p q => by
    rw [(B.iso _).box, (B.iso _).box, t.2.2 W p q, act_add_hullPoint_of_disjoint B T l p (namesDisjoint_symm n), act_add_hullPoint_of_disjoint B T l' p (namesDisjoint_symm n')]) (by
    rw [q.1, (B.iso _).box, box_comm _ y, a, act_add_hullPoint_of_disjoint B T l' (fr_ap (fr_G T.M n) g) (namesDisjoint_symm n')])
  conv_rhs at this => rw [box_comm y, q', (B.iso _).box, a', act_add_eq_of_disjoint B T f.1 e t.1.1, dist_self, mul_zero]
  rw [box_comm, cancel B T P l ((B.kp _).cone_fixedSet.box m m') (Sub.trans t.2.1 sub_l) u (fr_ap f' g) (fr_ap f.1 g) (q.2.1.ge.trans_eq (coneInner_comm _ _))] at this
  exact (act_nameAdd_congr B (.of_forall fun j => funext fun ω => (mulVec_mulVec _ _ _).symm) _).trans (dist_le_zero.1 this)
end TE

end TranscendenceDegreeOne.E
