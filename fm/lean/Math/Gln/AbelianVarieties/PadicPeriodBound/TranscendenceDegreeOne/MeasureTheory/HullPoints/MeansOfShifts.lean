import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsInReading
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.Cones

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
open HadamardCones (IsClosedConvex Perp cc_eq closedConvex_setOf_le_inner₂ sub_co cone_convexHull)
variable {h : HullContext c V} {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {act : (ℕ → Ren) → Y → Y} {β : h.X → Y}
  {N : c.PartialDegreeName V σ} {N' : c.PartialDegreeName V σ'} {N'' : c.PartialDegreeName V σ''} {I J : ℕ → Finset Name} {g g' : ℕ → Ren} {y z : Y} {R R' : Nam V σ} {o : Bool} {d : σ → ℕ} {d' : σ' → ℕ}
theorem average_eq_of_orbit_subset {E E' : IsometryFamily Y} {x : Y} {S : Set Y} (o : E.orb x ⊆ S) (o' : E'.orb x ⊆ S) (a : ∀ s ∈ E.S, ∃ s' ∈ E'.S, ∀ z ∈ S, s z = s' z)
    (a' : ∀ s' ∈ E'.S, ∃ s ∈ E.S, ∀ z ∈ S, s' z = s z) : E.av x = E'.av x := by
  have k : ∀ {E E' : IsometryFamily Y}, E'.orb x ⊆ S → (∀ s ∈ E.S, ∃ s' ∈ E'.S, ∀ z ∈ S, s z = s' z) → E'.av x ∈ E.Fix := fun {E E'} o a s m => let ⟨s', m', e⟩ := a s m
    (IsometryFamily.average_mem_of_closedConvex (cc_eq (E.iso s m) (E'.iso s' m')) fun z b => e z (o b)).trans (E'.average_mem_fix x s' m')
  exact IsometryFamily.mean_eq_of_norm_mean_le (k o' a) (E'.norm_mean_le_and_inner_mean_eq_sq x).2.ge (norm_le_of_norm_sq_le_inner ((E.norm_mean_le_and_inner_mean_eq_sq x).2.ge.trans ((IsometryFamily.inner_le_inner_average (k o a') x).trans_eq (coneInner_comm _ _))))
theorem swap_average_eq {s s' : ℕ → ℕ → Y → Y} (i) (h' : IsCopyExchange s') {x x' : ℕ → Y} (e : ∀ i k a, s i k (x a) = x (Equiv.swap i k a))
    (e' : ∀ i k a, s' i k (x' a) = x' (Equiv.swap i k a)) (f : ℕ ↪ ℕ) (q : ∀ i, x' (f i) = x i) :
    (IsometryFamily.of (fun p : ℕ × ℕ => s p.1 p.2) i).av (x 0) = (h'.on Set.univ).av (x' 0) := by
  have r : ∀ i k a, s' (f i) (f k) (x a) = s i k (x a) := fun i k a => by rw [← q, e', f.injective.swap_apply, q, q, e]
  rw [← exStmt Y s' h' x' e' _ (Set.infinite_range_of_injective f.injective) _ ⟨0, rfl⟩, q]
  refine average_eq_of_orbit_subset (S := Set.range x) (IsometryFamily.orb_le ⟨0, rfl⟩ ?_) (IsometryFamily.orb_le ⟨0, rfl⟩ ?_) ?_ ?_
  · rintro _ ⟨p, rfl⟩ _ ⟨a, rfl⟩; exact ⟨_, (e _ _ _).symm⟩
  · rintro _ ⟨⟨⟨_, i, rfl⟩, _, k, rfl⟩, rfl⟩ _ ⟨a, rfl⟩; exact ⟨_, ((r _ _ _).trans (e _ _ _)).symm⟩
  · rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨(⟨_, p.1, rfl⟩, ⟨_, p.2, rfl⟩), rfl⟩, by rintro _ ⟨a, rfl⟩; exact (r _ _ _).symm⟩
  · rintro _ ⟨⟨⟨_, i, rfl⟩, _, k, rfl⟩, rfl⟩; exact ⟨_, ⟨(i, k), rfl⟩, by rintro _ ⟨a, rfl⟩; exact r _ _ _⟩
def cr (V : Type) (m : ℕ → ℕ) (n : ℕ → ℤ) (b : ℕ → NameSampleSpace → σ → Prop) : Nam V σ := fun j ω p => .C (if b j ω p then n j * m j else 0)
theorem ex_sh {ξ ξ' : c.BoxesWithCopies σ} (m : ξ'.m = ξ.m) (e : c.DisjointNames (ξ.I 0) (ξ'.I 0)) (n) : ∃ (φ : ℕ → Ren) (b : ℕ → NameSampleSpace → σ → Prop), Dep c (ξ.I 0 ⊔ ξ'.I 0) b ∧ c.KeepsNames (ξ'.I 0) φ ∧
    ∀ᶠ j in c.UU, Renaming (φ j).1 ((ξ.I 0 ⊔ ξ'.I 0) j) ∧ ξ'.x V n 0 j + ξ.x V n 0 j = vm φ (ξ.x V n 0) j + cr V ξ.m n b j := by
  have D : ∀ (x : c.BoxesWithCopies σ) j, x.m = ξ.m → DependsOn (fun ω p => coord (ξ.m j) (x.e j (0, p)) ω) (x.I 0 j : Set Name) := fun x j m _ _ z => funext fun p =>
    JetTheory.Vars.dependsOn_coord _ _ fun a u => z a (Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, Finset.mem_univ _, by rw [m]; exact (Finset.mem_singleton.1 u).symm⟩))
  obtain ⟨φ, a⟩ := Eventually.choice (r := fun j (g : Ren) => Renaming g.1 ((ξ.I 0 ⊔ ξ'.I 0) j) ∧ (∀ ω p, variableMap₂ g (coord (ξ.m j) (ξ.e j (0, p))) ω =
      coord (ξ.m j) (ξ'.e j (0, p)) ω + coord (ξ.m j) (ξ.e j (0, p)) ω) ∧ variableMap₂ g (JetTheory.CoordinateRestriction₂ (ξ'.I 0 j)) = JetTheory.CoordinateRestriction₂ _) ((ξ.ok.and e).mono fun j q => by
    have : NeZero (ξ.m j) := ⟨by omega⟩
    obtain ⟨g, r, a, b⟩ := U.shear_on (I := ξ.I 0 j ∪ ξ'.I 0 j) (U.unif_coords (β := fun _ : σ => ξ.m j) (fun _ => q.1) fun _ _ z =>
      congrArg Prod.snd ((ξ.e j).injective (congrArg Prod.snd z))) (JetTheory.indep_of_disjoint (D ξ j rfl) (dependsOn_coordinateRestriction₃ _) q.2) ((D ξ j rfl).mono (by simp))
      ((dependsOn_coordinateRestriction₃ _).mono (by simp)) fun z => Equiv.addLeft fun p => coord (ξ.m j) (ξ'.e j (0, p)) (extend _ z)
    exact ⟨g, r, fun ω p => (congrFun₂ a ω p).trans (congrArg (· + _) (congrFun (apply_extend_coordinateRestriction (D ξ' j m) ω) p)), b⟩)
  refine ⟨φ, fun j ω p => ξ.m j ≤ (coord (ξ.m j) (ξ'.e j (0, p)) ω).val + (coord (ξ.m j) (ξ.e j (0, p)) ω).val, .of_forall fun j _ _ z => funext fun p => ?_,
    a.mono fun j a ω x u => ?_, (a.and ξ.ok).mono fun j a => ⟨a.1.1, funext₂ fun ω p => ?_⟩⟩
  · beta_reduce; rw [congrFun ((D ξ j rfl).mono (by simp) z) p, congrFun ((D ξ' j m).mono (by simp) z) p]
  · exact (congrFun₂ a.2.2 ((φ j).1 ω) ⟨x, u⟩).symm.trans (congrFun ((φ j).1.symm_apply_apply ω) x)
  · have : NeZero (ξ.m j) := ⟨by omega⟩
    change BoxesWithCopies.x _ _ _ _ _ _ _ + BoxesWithCopies.x _ _ _ _ _ _ _ = MvPolynomial.C (n j * (variableMap₂ (φ j) (coord (ξ.m j) (ξ.e j (0, p))) ω).val) + cr _ _ _ _ _ _ _
    simp only [BoxesWithCopies.x]; rw [m]
    simp only [cr, iv, a.1.2.1, ← map_add]
    congr 1
    split_ifs with l
    · rw [ZMod.val_add_of_le l, Nat.cast_sub l]; push_cast; ring
    · rw [ZMod.val_add_of_lt (not_le.1 l)]; push_cast; ring
variable (B : h.Br act β) (T : HullAuxiliaryLaws h) {ξ : c.BoxesWithCopies σ'} {n : ℕ → ℤ} {r : NameMap₂ V σ σ'}
abbrev Z (N : c.PartialDegreeName V σ) (r : NameMap₂ V σ σ') (n : ℕ → ℤ) (y : Y) (ξ : c.BoxesWithCopies σ') := (B.sw ξ).av (act (N.add (r.ap (ξ.x V n 0))) y)
omit [Fintype σ] in
theorem fr_x (e : ξ.Off I) (l : Sub c J I) (i) : c.Fr J (r.ap (ξ.x V n i)) := fr_ap (fr_of (dep_x ξ n i) (namesDisjoint_mono (e i) l)) r
include B T
theorem isSwapFamily_boxSwap (ξ : c.BoxesWithCopies σ') : IsCopyExchange fun i i' => act (ξ.sw i i') := ⟨fun _ _ => B.iso _, fun i i' a a' x => by
  rw [← B.mul, ← B.mul]; exact congr B ((T.M.sw ξ i i').mono fun _ q => q.2.2 a a') x⟩
theorem swap_comm_act_nameAdd (e : ξ.Off J) (e' : ξ.Off N.I) (f : c.Fr N.I R) (p : Dep c J R) : (B.sw ξ).Comm (act (N.add R)) := by
  rintro _ ⟨q, rfl⟩ x
  exact ((act_nameAdd_comm_renaming B T f (J := ξ.I q.1 ⊔ ξ.I q.2) ((T.M.sw ξ _ _).mono fun _ a => a.1) (namesDisjoint_sup_left.2 ⟨e' _, e' _⟩)).2 x |>.trans
    (act_nameAdd_congr B (rename_eq_of_keeps (swap_keeps_of_off T.M e _ _) p) _)).symm
theorem mem_swap_fix_of_keep_fix (m : y ∈ (B.kp I).Fix) (e : ξ.Off I) : y ∈ (B.sw ξ).Fix := IsometryFamily.fix_of.2 fun _ => (mem_fix_keeps_iff B).1 m _ (swap_keeps_of_off T.M e _ _)
section
variable (m : y ∈ (B.kp I).Fix) (s : Sub c N.I I) (e : ξ.Off I)
include m s e
theorem act_swap_act_add (i i' a) : act (ξ.sw i i') (act (N.add (r.ap (ξ.x V n a))) y) = act (N.add (r.ap (ξ.x V n (Equiv.swap i i' a)))) y := by
  rw [(act_nameAdd_comm_renaming B T (fr_x e s a) (J := ξ.I i ⊔ ξ.I i') ((T.M.sw ξ _ _).mono fun _ a => a.1) (namesDisjoint_mono (namesDisjoint_sup_left.2 ⟨e _, e _⟩) s)).2, (mem_fix_keeps_iff B).1 m _ (swap_keeps_of_off T.M e _ _)]
  exact act_nameAdd_congr B ((T.M.sw ξ i i').mono fun j q => funext fun ω => congrArg (r j *ᵥ ·) (congrFun (q.2.1 n a) ω)) y
theorem Z_mem {K : Set Y} (b : IsClosedConvex K) (p : ∀ i, act (N.add (r.ap (ξ.x V n i))) y ∈ K) : Z B N r n y ξ ∈ K :=
  IsometryFamily.average_mem_of_closedConvex b ((IsometryFamily.orb_le (A := Set.range fun i => act (N.add (r.ap (ξ.x V n i))) y) ⟨0, rfl⟩ (by
    rintro _ ⟨q, rfl⟩ _ ⟨a, rfl⟩; exact ⟨_, (act_swap_act_add B T m s e _ _ _).symm⟩)).trans (Set.range_subset_iff.2 p))
theorem tail (J) : ∃ ξ' : c.BoxesWithCopies σ', ξ'.m = ξ.m ∧ ξ'.Off I ∧ ξ'.Off J ∧ Z B N r n y ξ = Z B N r n y ξ' := by
  obtain ⟨x, a, p, q⟩ := (T.M.new σ' (I ⊔ J)).2 ξ
  have o : (sub x odd).Off I := fun i => (namesDisjoint_sup_right.1 (p i)).1
  have o' : x.Off I := fun i => by
    obtain ⟨i, rfl | rfl⟩ := i.even_or_odd'
    exacts [((e i).and (q i)).mono fun j q => by simpa only [BoxesWithCopies.I, a, q.2] using q.1, o i]
  exact ⟨sub x odd, a, o, fun i => (namesDisjoint_sup_right.1 (p i)).2, (swap_average_eq _ (isSwapFamily_boxSwap B T x) (act_swap_act_add B T m s e) (act_swap_act_add B T m s o') ⟨(2 * ·), mul_right_injective₀ two_ne_zero⟩ fun i =>
    act_nameAdd_congr B ((q i).mono fun j q => by funext ω; simp only [NameMap₂.ap]; congr 1; funext p; simp only [BoxesWithCopies.x]; rw [a, ← q]; rfl) y).trans
    (swap_average_eq _ (isSwapFamily_boxSwap B T x) (act_swap_act_add B T m s o) (act_swap_act_add B T m s o') odd fun _ => rfl).symm⟩
theorem Z_fix : Z B N r n y ξ ∈ (B.kp I).Fix := (mem_fix_keeps_iff B).2 fun g a => by
  choose J p using fun j => show IsRenaming (g j).1 from (g j).2
  obtain ⟨x, -, o, o', q⟩ := tail B T m s e (r := r) (n := n) J
  rw [q]
  refine Z_mem B T m s o (K := {z | act g z = z}) (cc_eq (B.iso g) Iso.id) fun i => (mem_fix_keeps_iff B).1 (act_add_mem_fix B T (I := I ⊔ x.I i) (fr_x o s i) (s.trans sub_l)
    (((dep_x x n i).comp fun j a => r j *ᵥ a).mono sub_r) (fix_mono B m sub_l)) g ?_
  exact (a.and (keeps_of_on_of_disjoint (on_of_renaming T.M (.of_forall p)) (namesDisjoint_symm (o' i)))).mono fun j a ω x u => (Finset.mem_union.1 u).elim (a.1 ω x) (a.2 ω x)
theorem Z_add {l : c.BoxesWithCopies σ'} (lm : l.m = ξ.m) (s' : Sub c N.I J) (o : c.DisjointNames (l.I 0) J) (w : ∀ b, c.Fr J b → act (N.add (r.ap (cr V ξ.m n b))) y = y) :
    act (N.add (r.ap (l.x V n 0))) (Z B N r n y ξ) = Z B N r n y ξ := by
  obtain ⟨x, a, p, p', q⟩ := tail B T m s e (r := r) (n := n) (J ⊔ l.I 0)
  have p₁ := fun i => (namesDisjoint_sup_right.1 (p' i)).1
  have p₂ := fun i => (namesDisjoint_sup_right.1 (p' i)).2
  obtain ⟨φ, b, u, v, t⟩ := ex_sh (V := V) (lm.trans a.symm) (p₂ 0) n
  have t := eventually_and.1 t
  have j := namesDisjoint_sup_left.2 ⟨p₁ 0, o⟩
  have f : c.Fr N.I (r.ap (l.x V n 0)) := fr_ap (fr_of (dep_x l n 0) (namesDisjoint_mono o s')) r
  have kφ : c.KeepsNames I φ := (v.and ((on_of_renaming T.M t.1).and (p 0))).mono fun j a ω x u => (_root_.em (x ∈ l.I 0 j)).elim (a.1 ω x) fun n =>
    a.2.1 ω x fun z => (Finset.mem_union.1 z).elim (Finset.disjoint_right.1 a.2.2 u) n
  obtain ⟨f', i⟩ := act_nameAdd_comm_renaming B T (fr_x (r := r) (n := n) p s 0) t.1 (namesDisjoint_mono j s')
  have fb := fr_of u j
  have key : act (N.add (r.ap (l.x V n 0))) (act (N.add (r.ap (x.x V n 0))) y) = act φ (act (N.add (r.ap (x.x V n 0))) y) := by
    rw [i, (mem_fix_keeps_iff B).1 m φ kφ, ← act_nameAdd_add B T f (fr_x p s 0)]
    conv_rhs => rw [← w b fb, ← act_nameAdd_add B T f' (fr_ap (R := cr V ξ.m n b) (fr_mono (fr_two fb fb fun j b _ => cr V ξ.m n (fun _ _ => b) j default) s') r)]
    exact act_nameAdd_congr B (t.2.mono fun j z => funext fun ω => (mulVec_add _ _ _).symm.trans ((congrArg (r j *ᵥ ·) (a ▸ congrFun z ω)).trans (mulVec_add _ _ _))) y
  have z := (mem_fix_keeps_iff B).1 (Z_fix B T m s p (r := r) (n := n)) φ kφ
  have k := parts_lemma67 (swap_comm_act_nameAdd B T p₂ (fun i => namesDisjoint_mono (p i) s) f ((dep_x l n 0).comp fun j a => r j *ᵥ a)) (B.iso _) (act (N.add (r.ap (x.x V n 0))) y)
  rw [q, k]
  refine IsometryFamily.mean_eq_of_norm_mean_le (IsometryFamily.average_mem_fix _ _) ?_ (by rw [← k, (B.iso _).nrm_eq])
  rw [key]; conv_rhs => rw [← z, (B.iso _).cone_inner_map_map, (IsometryFamily.norm_mean_le_and_inner_mean_eq_sq _ _).2]
end
variable (P : h.Prd)
include P
theorem col (l : DepthCondition k d') (t : B.Tgt N I y) (e : c.DisjointNames N'.I I) (o : ξ.Off I) (o' : ξ.Off N'.I) (s : c.Lo N'.K (ξ.x V 1 0))
    (m : ∀ᶠ j in c.UU, c.Q j ^ (2 * k + 2) ≤ ξ.m j) (f : act (N.add (r.ap (ξ.x V 1 0))) y = y) (a : B.IsHullArrow N y r false d' N') : B.IsHullArrow N y r true d' N' := by
  have e' := namesDisjoint_mono e t.2.1
  have x := fit_of_off_of_low T.M o' s
  have p : Perp {y} (Set.range fun i => β (h.hp false d' (N'.G + ξ.x V 1 i))) := .of_le (B.kp I).cone_fixedSet (cone_convexHull _) (Set.singleton_subset_iff.2 t.1.1)
    (Set.subset_union_right.trans (sub_co _)) (by rintro _ rfl _ ⟨i, rfl⟩; exact pos_add B T t.1 l e (x i))
    fun x b z u => (coneInner_comm _ _).trans_le (P.fre _ _ _ B σ' N' ξ 1 d' I l e o o' s z u x b)
  refine (mean B T P l o' s m (p.cc (cc_eq (B.iso _) Iso.id)) fun i => ⟨sub_co _ ⟨i, rfl⟩, ?_⟩).2
  have f' := fr_of (dep_x (V := V) ξ 1 i) (namesDisjoint_mono (o i) t.2.1)
  obtain ⟨W, u, v, w⟩ := dec B T r e' (x i) f'
  have z := act_add_mem_fix B T (x i).1 sub_l ((dep_x ξ 1 i).mono sub_r) (fix_mono B (hb_mem B T (o := false) l) sub_l)
  have j := namesDisjoint_sup_right.2 ⟨namesDisjoint_symm e', namesDisjoint_symm (namesDisjoint_mono (o i) t.2.1)⟩
  have q := act_swap_act_add B T t.1.1 t.2.1 o (r := r) (n := 1) 0 i 0
  rw [f, (mem_fix_keeps_iff B).1 t.1.1 _ (swap_keeps_of_off T.M o _ _), Equiv.swap_apply_left] at q
  have := w (y ⊞₂ β (h.hp false d' N'.G))
  rw [a, (B.iso _).box, act_add_eq_of_disjoint B T (x i).1 e t.1.1, (B.iso (N.add W)).box, t.2.2 W u v, act_add_eq_of_disjoint B T u j z, (B.iso (N.add (r.ap (ξ.x V 1 i)))).box, ← q,
    act_add_eq_of_disjoint B T (fr_ap f' r) j z, act_nameAdd_hullPoint B T l (x i)] at this
  exact this.symm
end TE

end TranscendenceDegreeOne.E
