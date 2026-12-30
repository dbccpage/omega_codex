import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.MeansOfShifts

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
theorem sum_dp (l : DepthCondition k d) : ∑ y : TaylorIndex₂ k V σ, dp false d y = ∑ y : TaylorIndex₂ k V σ, dp true d y + ∑ p, d p := by
  simp only [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases k.eq_zero_or_pos with rfl | q
  · simp [dp, Nat.le_zero.1 (l p)]
  have z : ∀ α : V → Fin (2 * k), ∑ u, (α u : ℕ) = 0 ↔ α = fun _ => ⟨0, by omega⟩ := fun α => by simp [funext_iff, Fin.ext_iff]
  rw [← Fintype.sum_ite_eq' (fun _ : V => (⟨0, by omega⟩ : Fin (2 * k))) fun _ => d p, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [dp, ← z]
  split_ifs <;> simp_all
theorem selection_low_and_encard_range_le {m : ℕ → ℕ} {n : ℕ → ℤ} {C : ℕ} {b : ℕ → NameSampleSpace → σ → Prop} (a : ∀ᶠ j in c.UU, m j ≤ c.Q j ^ C ∧ |n j| ≤ c.Q j ^ C) (f : c.Fr I b) :
    c.Fr I (cr V m n b) ∧ c.Lo N'.K (cr V m n b) ∧ ∀ᶠ j in c.UU, (Set.range (cr V m n b j)).encard ≤ (card (σ → Prop) : ℕ) :=
  ⟨fr_two f f fun j b _ => cr V m n (fun _ _ => b) j default, lo_C (big N') (C + C) (a.mono fun j a ω p => by
    split_ifs
    · rw [abs_mul, pow_add, Nat.abs_cast]; exact mul_le_mul a.2 (by exact_mod_cast a.1) (by positivity) (by positivity)
    · rw [abs_zero]; positivity), .of_forall fun j => (Set.encard_le_encard (Set.range_comp_subset_range (b j) fun b => cr V m n (fun _ _ => b) j default)).trans (by
      rw [← Set.image_univ]; exact (Set.encard_image_le _ _).trans_eq (by simp))⟩
variable (B : h.Br act β) (T : HullAuxiliaryLaws h) (P : h.Prd) {ξ : c.BoxesWithCopies σ'} {n : ℕ → ℤ} {r : NameMap₂ V σ σ'}
include B T
theorem dist_pi (l : DepthCondition k d) : dist (β (h.hp false d N.G)) (β (h.hp true d N.G)) ^ 2 ≤ (∑ p, d p : ℕ) * h.s2 := by
  have G := gd_G T.M N
  have e : ∀ y : TaylorIndex₂ k V σ, min (dp false d y) (dp true d y) = dp true d y := fun y => min_eq_right (by simp only [dp]; split_ifs <;> simp_all)
  refine (pow_le_pow_left₀ dist_nonneg (B.sh _ _ (T.H.ex _ d _ l G).1.2.1 (T.H.ex _ d _ l G).1.2.1).1 2).trans_eq ?_
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, T.H.gram _ _ d d _ l l G, T.H.gram _ _ d d _ l l G, T.H.gram _ _ d d _ l l G]
  simp only [min_self, e, sum_dp l]; push_cast; ring
theorem Z_tgt (t : B.Tgt N I y) (e : ξ.Off I) : B.Tgt N I (Z B N r n y ξ) := ⟨⟨Z_fix B T t.1.1 t.2.1 e, fun _ _ N' d l u =>
  (Z_mem B T t.1.1 t.2.1 e (r := r) (n := n) (closedConvex_setOf_le_inner₂ (β (h.hp false d N'.G)) 0) fun i => by
    rw [Set.mem_setOf, ← act_add_hullPoint_of_disjoint B T l (fr_x (r := r) (n := n) e t.2.1 i) (namesDisjoint_symm (namesDisjoint_mono u t.2.1)), (B.iso _).cone_inner_map_map]; exact t.1.2 _ N' d l u :)⟩, t.2.1, fun W p q =>
  (Z_mem B T t.1.1 t.2.1 e (K := {z | act (N.add W) z = z}) (cc_eq (B.iso _) Iso.id) fun i => (act_add_comm B T p (fr_x e t.2.1 i) y).trans (congrArg _ (t.2.2 W p q)) :)⟩
include P
theorem isHullArrow_transfer_of_disjoint {g d''} (t : B.Tgt N I y) (e : ξ.Off I) (l : DepthCondition k d'') (u : c.DisjointNames N''.I I) (v : ξ.Off N''.I) (a : B.IsHullArrow N y g o d'' N'') : B.IsHullArrow N (Z B N r n y ξ) g o d'' N'' := by
  have u' := namesDisjoint_mono u t.2.1
  have f := fun i => act_add_hullPoint_of_disjoint B T (o := o) l (fr_x (r := r) (n := n) e t.2.1 i) (namesDisjoint_symm u')
  have p := (free B T P (o := o) (N := N'') (I := I ⊔ fun j => all ξ j \ N''.I j) l (namesDisjoint_sup_right.2 ⟨u, .of_forall fun _ => Finset.disjoint_sdiff⟩)).perp
    (B := Set.range fun i => act (N.add (r.ap (ξ.x V n i))) y) (by
      rintro _ ⟨i, rfl⟩
      exact act_add_mem_fix B T (fr_x e t.2.1 i) (Sub.trans t.2.1 sub_l) (((dep_x ξ n i).comp fun j a => r j *ᵥ a).mono
        (Sub.trans (((sub_all ξ i).and (v i)).mono fun j a => Finset.subset_sdiff.2 a) sub_r)) (fix_mono B t.1.1 sub_l)) (by
      rintro _ ⟨i, rfl⟩
      rw [← f i, (B.iso _).cone_inner_map_map, coneInner_comm]; exact pos B T P t.1 l u)
  rw [Br.IsHullArrow, box_comm]
  refine (Z_mem B T t.1.1 t.2.1 e (p.cc (cc_eq (B.iso _) Iso.id)) fun i => ⟨sub_co _ ⟨i, rfl⟩, ?_⟩).2
  rw [Set.mem_setOf, ← f i, ← (B.iso _).box, act_add_comm B T (fr_ap (fr_G T.M u') g) (fr_x e t.2.1 i), box_comm, a]
theorem act_hullPoint_eq_self {m : ℕ → ℕ} {C : ℕ} {b : ℕ → NameSampleSpace → σ → Prop} (l : DepthCondition k d) (a : ∀ᶠ j in c.UU, m j ≤ c.Q j ^ C ∧ |n j| ≤ c.Q j ^ C) (f : c.Fr N.I b) :
    act (N.add (cr V m n b)) (β (h.hp o d N.G)) = β (h.hp o d N.G) := have q := selection_low_and_encard_range_le (N' := N) a f
  (act_nameAdd_hullPoint B T l ⟨q.1, q.2.1⟩).trans (congrArg β (P.car N o d _ _ l ⟨q.1, q.2.1⟩ q.2.2))
theorem fin : B.End where
  tgt _ _ := tgt B T P
  mov _ _ _ _ _ _ _ _ := mov B T P
  via _ _ _ _ _ _ _ _ _ := via B T P
  col _ _ _ _ _ _ _ := col B T P
  cut := by
    rintro σ σ' _ _ N N' ξ I y g d _ l t e o o' ⟨C, m⟩ a rfl
    have m' : ∀ᶠ j in c.UU, ξ.m j ≤ c.Q j ^ C ∧ |(1 : ℕ → ℤ) j| ≤ c.Q j ^ C :=
      (m.and (c.Q_top.eventually_ge_atTop 1)).mono fun j q => ⟨q.1.2, one_le_pow₀ (by exact_mod_cast q.2)⟩
    obtain ⟨x, xm, u⟩ := exists_with_prescribed_size T.M σ' ξ.m ξ.ok (I ⊔ N'.I)
    have u₁ := fun i => (namesDisjoint_sup_right.1 (u i)).1
    have u₂ := fun i => (namesDisjoint_sup_right.1 (u i)).2
    refine ⟨Z_tgt B T t o, ?_, col B T P l (Z_tgt B T t o) e u₁ u₂ (lo_x (big N') x (xm ▸ m') 0) (xm ▸ m.mono fun _ m => m.1)
      (Z_add B T t.1.1 t.2.1 o xm (J := N.I ⊔ N'.I) sub_l (namesDisjoint_sup_right.2 ⟨namesDisjoint_mono (u₁ 0) t.2.1, u₂ 0⟩) fun b f => dist_le_zero.1 ?_) (isHullArrow_transfer_of_disjoint B T P t o l e o' a),
      fun _ _ _ _ _ _ => isHullArrow_transfer_of_disjoint B T P t o⟩
    · have : dist _ y ≤ _ := Z_mem B T t.1.1 t.2.1 o (r := g) (n := 1) (HadamardCones.cc_ball y (4 * dist (β (h.hp false d N'.G)) (β (h.hp true d N'.G)))) fun i => by
        have f := fit_of_off_of_low T.M o' (lo_x (big N') ξ m' 0) i
        have q := (B.iso (N'.add (ξ.x V 1 i))).dist_eq (β (h.hp false d N'.G)) (β (h.hp true d N'.G))
        rw [act_nameAdd_hullPoint B T (o := true) l f, P.con N' d _ l f (.of_forall fun _ _ _ => MvPolynomial.totalDegree_C _)] at q
        exact (mov B T P l t e a f (fr_of (dep_x ξ 1 i) (namesDisjoint_mono (o i) t.2.1))).trans (by
          linarith [dist_triangle_right (act (N'.add (ξ.x V 1 i)) (β (h.hp false d N'.G))) (β (h.hp false d N'.G)) (β (h.hp true d N'.G))])
      have := pow_le_pow_left₀ dist_nonneg this 2
      rw [dist_comm]; linarith [dist_pi B T (N := N') l]
    · have q := selection_low_and_encard_range_le (V := V) (N' := N') m' f
      simpa [act_hullPoint_eq_self B T P l m' (fr_mono f sub_r)] using mov B T P l t e a ⟨fr_mono q.1 sub_r, q.2.1⟩ (fr_mono q.1 sub_l)
theorem isHullArrow_of_disjoint_names (l : DepthCondition k d) (l' : DepthCondition k d') (e : c.DisjointNames N.I N'.I) (s : c.Lo N.K (r.ap N'.G)) (z : ∀ᶠ j in c.UU, ∀ p p', d' p' < d p → r j p p' = 0) :
    B.IsHullArrow N (β (h.hp false d N.G)) r false d' N' := by
  obtain ⟨𝒯, a, b⟩ := T.M.tw N
  obtain ⟨𝒯', a', b'⟩ := T.M.tw N'
  have o := fun s : ℕ → V → ℕ => on_of_renaming T.M (g := fun j => 𝒯 j (s j)) (.of_forall fun j => b j _)
  have o' := fun s : ℕ → V → ℕ => on_of_renaming T.M (g := fun j => 𝒯' j (s j)) (.of_forall fun j => b' j _)
  have m := T.H.eqv false d _ (𝒯 * 𝒯') l (gd_G T.M N) fun s q ε p => ((a s q ε p).and (rename_eq_of_on_of_free (o' s) (fr_G T.M e))).mono fun j a => by
    rw [show vm (fun j => (𝒯 * 𝒯') j (s j)) N.G j = _ from congrArg (variableMap₂ (𝒯 j (s j))) a.2]; exact a.1
  have m' := T.H.eqv false d' _ (𝒯 * 𝒯') l' (gd_G T.M N') fun s q ε p => ((a' s q ε p).and (rename_eq_of_on_of_free (R := shiftName s N'.G) (o s) (fr_of ((dep_G T.M N').comp
      fun j G p => MvPolynomial.aeval (fun u => .X u + (s j u : PolynomialsIn V)) (G p)) (namesDisjoint_symm e)))).mono fun j a => ⟨a.1.1.variableMap₅ _, a.1.2.1, by
    rw [← a.2]; exact (U.parts_lemma122 _ a.1.1 a.1.2.1).trans_le a.1.2.2⟩
  rw [Br.IsHullArrow, ← (B.eqv _).box m m', ← B.ren _ _ ((T.X.cn _).1.box m m').2.1, P.arr N N' r d d' _ l l' e s z rfl]
omit B T P [Fintype V] in
theorem one_ap : NameMap₂.ap 1 R = R := funext₂ fun _ _ => one_mulVec _
omit P in
theorem Z_eq {ξ : c.BoxesWithCopies σ} (l : DepthCondition k d) (e : ξ.Off N.I) (s : c.Lo N.K (ξ.x V n 0)) :
    dist (β (h.hp false d (N.G + ξ.x V n 0))) (Z B N 1 n (β (h.hp false d N.G)) ξ) = dist (h.hp false d (N.G + ξ.x V n 0)) (Z T.X.id N 1 n (h.hp false d N.G) ξ) := by
  obtain ⟨𝒯, t⟩ := eqv_x T N
  have r : Sub c N.I N.I := .of_forall fun _ => le_rfl
  have x := fun i => (t false d l).2 ξ n i (fit_of_off_of_low T.M e s i)
  have k : ∀ {K : Set Y}, IsClosedConvex K → (∀ i, act (N.add (NameMap₂.ap 1 (ξ.x V n i))) (β (h.hp false d N.G)) ∈ K) → _ := fun a b =>
    Z_mem T.X.id T (r := 1) (n := n) (hb_mem T.X.id T (o := false) l) r e (cc_pre B T a 𝒯) fun i => by
      have := b i
      rw [one_ap, act_nameAdd_hullPoint B T l (fit_of_off_of_low T.M e s i)] at this
      rw [one_ap, act_nameAdd_hullPoint T.X.id T l (fit_of_off_of_low T.M e s i)]
      exact ⟨x i, this⟩
  have m : Z T.X.id N 1 n (h.hp false d N.G) ξ ∈ h.Eqv 𝒯 := (k (K := Set.univ) (.of isClosed_univ ⟨trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩) fun _ => trivial).1
  have q := ((T.X.id.sw ξ).norm_mean_le_and_inner_mean_eq_sq (c.K.S.ren (N.add (NameMap₂.ap 1 (ξ.x V n 0))) (h.hp false d N.G))).2
  refine Eq.trans ?_ ((B.eqv 𝒯).dist_eq (x 0) m)
  refine congrArg _ (IsometryFamily.mean_eq_of_inner_fixed_le (IsometryFamily.fix_of.2 fun p => (B.ren _ _ m.2.1).symm.trans (congrArg β (IsometryFamily.fix_of.1 (IsometryFamily.average_mem_fix _ _) p))) ?_ fun u v => (k (closedConvex_setOf_le_inner₂ u _) fun i => ?_).2)
  · rw [(B.eqv 𝒯).nrm_eq (T.X.cn 𝒯).1 m]
    refine q.ge.trans_eq ?_
    conv_lhs => enter [1]; rw [one_ap]; erw [act_nameAdd_hullPoint T.X.id T l (fit_of_off_of_low T.M e s 0)]
    conv_rhs => enter [1]; rw [one_ap, act_nameAdd_hullPoint B T l (fit_of_off_of_low T.M e s 0)]
    exact ((B.eqv 𝒯).cone_inner_map_map_of_mem (T.X.cn 𝒯).1 (x 0) m).symm
  · have := act_swap_act_add B T (hb_mem B T (o := false) l) r e (r := 1) (n := n) 0 i 0
    rw [Equiv.swap_apply_left] at this
    rw [Set.mem_setOf, ← this]
    conv_rhs => rw [← IsometryFamily.fix_of.1 v (0, i), (B.iso _).cone_inner_map_map]
theorem var (S : h.Sho) : B.Var := by
  intro σ _ N ξ F F' d n I y sb e o p lF lF' k4 nul z zf
  obtain ⟨C, m⟩ := sb.2
  have m' : ∀ᶠ j in c.UU, ξ.m j ≤ c.Q j ^ C ∧ |n j| ≤ c.Q j ^ C := m.mono fun _ m => ⟨m.2.1, m.2.2.1⟩
  have l : DepthCondition k fun _ : σ => d := fun _ => sb.1
  obtain ⟨α, αK, u⟩ := (T.M.new σ ((I ⊔ N.I) ⊔ all ξ)).1 (N.K ^ 4) (((big N).and k4).mono fun j a => ⟨a.1.1.trans (Nat.le_self_pow (by omega) _), a.2⟩)
  obtain ⟨⟨uI, uN⟩, uξ⟩ := (namesDisjoint_sup_right.1 u).imp_left namesDisjoint_sup_right.1
  have oα : ξ.Off α.I := fun i => namesDisjoint_symm (namesDisjoint_mono uξ (sub_all ξ i))
  have lx := lo_x (V := V) (big α) ξ m' 0
  have fx := fit_of_off_of_low T.M oα lx 0
  have fN : N.Fit (F.ap (ξ.x V n 0)) := ⟨fr_ap (fr_of (dep_x ξ n 0) (o 0)) F, lo_ap (big N) lF (lo_x (big N) ξ m' 0)⟩
  have up : ∀ i ≤ 4, ∀ᶠ j in c.UU, (N.K ^ i) j ≤ α.K j := fun i a => ((big N).ev 1).mono fun j b => αK ▸ Nat.pow_le_pow_right b.1 a
  have A₀ := isHullArrow_of_disjoint_names B T P l l uN (lo_ap (big α) (lo_mono lF' (by simpa using up 1 (by omega))) (lo_mono (T.M.lo N).1 (up 3 (by omega))))
    (.of_forall fun _ _ _ a => absurd a (lt_irrefl _))
  have ta := tgt B T P (N := α) l
  have f₀ := fr_ap (fr_G T.M (namesDisjoint_symm uN)) F'
  have uI' : c.DisjointNames α.I ((I ⊔ N.I) ⊔ ξ.I 0) := namesDisjoint_sup_right.2 ⟨(namesDisjoint_sup_right.1 u).1, namesDisjoint_symm (oα 0)⟩
  have x₁ := act_add_mem_fix B T (I := (I ⊔ N.I) ⊔ ξ.I 0) fN.1 (sub_r.trans sub_l) (((dep_x ξ n 0).comp fun j a => F j *ᵥ a).mono sub_r)
    (fix_mono B (hb_mem B T (o := false) l) (sub_r.trans sub_l))
  have y₁ := fix_mono B p.1 (J := (I ⊔ N.I) ⊔ ξ.I 0) (sub_l.trans sub_l)
  obtain ⟨W, w₁, w₂, w⟩ := dec B T F' (namesDisjoint_symm uN) fN (fr_ap fx.1 F)
  have w := w (β (h.hp false (fun _ => d) α.G) ⊞₂ β (h.hp false (fun _ => d) N.G))
  have f₁ := fr_ap fx.1 (F' * F - 1)
  rw [A₀, (B.iso _).box, act_add_hullPoint_of_disjoint B T l fN.1 (namesDisjoint_symm uN), (B.iso (α.add W)).box, ta.2.2 W w₁ w₂, act_add_eq_of_disjoint B T w₁ uI' x₁,
    show F'.ap (F.ap (ξ.x V n 0)) = ξ.x V n 0 + NameMap₂.ap (F' * F - 1) (ξ.x V n 0) from funext₂ fun j ω => by simp [NameMap₂.ap, sub_mulVec],
    act_nameAdd_add B T fx.1 f₁, (B.iso (α.add (NameMap₂.ap (F' * F - 1) _))).box, nul α αK _ fx (.of_forall fun _ _ _ => MvPolynomial.totalDegree_C _), act_add_eq_of_disjoint B T f₁ uI' x₁] at w
  rw [act_nameAdd_hullPoint B T l fN] at w x₁
  have p₁ := pos_add B T ta.1 l (namesDisjoint_symm uN) fN
  have p₂ := (p.2 σ α _ l uI).trans_eq (coneInner_comm _ _)
  have q := ((free B T P (o := false) l uI').perp (Set.pair_subset x₁ y₁) (by rintro _ (rfl | rfl); exacts [p₁, p₂])).assoc
  have xy := (B.kp _).cone_fixedSet.box x₁ y₁
  have r : Sub c α.I α.I := .of_forall fun _ => le_rfl
  have ρ := Z_add B T ta.1.1 r oα (r := 1) (n := n) rfl r (oα 0) fun b f => by rw [one_ap]; exact act_hullPoint_eq_self B T P l m' f
  have nz := ((B.sw ξ).norm_mean_le_and_inner_mean_eq_sq (act (α.add (NameMap₂.ap 1 (ξ.x V n 0))) (β (h.hp false (fun _ => d) α.G)))).2
  obtain ⟨x, xm, o₁, o₂, xe⟩ := tail B T ta.1.1 r oα (r := 1) (n := n) ((I ⊔ N.I) ⊔ ξ.I 0)
  have lx' := lo_x (V := V) (big α) x (xm ▸ m') 0
  have fr := P.fre _ _ _ B σ α x n _ _ l uI' o₂ o₁ lx'
  have := varStmt Y _ _ z _ (Z B α 1 n (β (h.hp false (fun _ => d) α.G)) ξ) (B.sw ξ) ((B.iso (α.add (F'.ap N.G))).comp (B.iso (α.add (NameMap₂.ap 1 (ξ.x V n 0)))))
    (by rw [box_comm, q.1, (B.iso _).box, (B.iso _).box, one_ap, ← w, act_add_eq_of_disjoint B T fx.1 uI p.1, act_add_eq_of_disjoint B T f₀ uI p.1])
    (.of_le (B.kp _).cone_fixedSet (cone_convexHull _) (Set.singleton_subset_iff.2 xy) (Set.pair_subset (sub_co _ (by simp)) (xe ▸ Z_mem B T ta.1.1 r o₁ (.of (HadamardCones.co_closed _) (cone_convexHull _))
      fun i => sub_co _ (.inr ⟨i, by rw [one_ap, act_nameAdd_hullPoint B T l (fit_of_off_of_low T.M o₁ lx' i)]⟩))) (by
        rintro _ rfl _ (rfl | rfl) <;> rw [coneInner_comm]
        · exact q.2.1.ge
        · exact Z_mem B T ta.1.1 r oα (closedConvex_setOf_le_inner₂ _ 0) fun i => by
            rw [Set.mem_setOf, ← act_add_eq_of_disjoint B T (fr_x (r := 1) (n := n) oα r i) uI' xy, (B.iso _).cone_inner_map_map, q.2.1])
      fun x b z u => (coneInner_comm _ _).trans_le (fr z u x b))
    (by rw [← nz, ← (B.iso (α.add (NameMap₂.ap 1 (ξ.x V n 0)))).cone_inner_map_map (β _), ρ])
    (by rw [ρ, parts_lemma67 (swap_comm_act_nameAdd B T o oα f₀ ((dep_G T.M N).comp fun j a => F' j *ᵥ a)) (B.iso _)]) zf (mem_swap_fix_of_keep_fix B T ta.1.1 oα)
  rw [← (B.iso (α.add (NameMap₂.ap 1 (ξ.x V n 0)))).dist_eq, ρ, one_ap, act_nameAdd_hullPoint B T l fx, Z_eq B T l oα lx, dist_comm, dist_comm _ z] at this
  exact (S σ α ξ d n _ sb oα fun i i' => IsometryFamily.fix_of.1 (IsometryFamily.average_mem_fix (T.X.id.sw ξ) _) (i, i')).trans (pow_le_pow_left₀ dist_nonneg this 2)
end TE
theorem hullConclusion_holds : HullConclusion := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M H X P _ _ _ _ _ _ B => TE.fin B ⟨M, H, X⟩ P
theorem hull_variance : HullPointThirdProperty := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M H X P S _ _ _ _ _ _ B _ => TE.var B ⟨M, H, X⟩ P S

end TranscendenceDegreeOne.E
