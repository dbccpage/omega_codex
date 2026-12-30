import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.MiddleApproximateMultiple

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Function Pair Set

variable {G G' Λ A B N : Type} {V : Values} [AddCommGroup N] [Module V.R N] {L : Layout G A B} {R : Rule A B} {m n : ℕ} {η : ℝ} {c C : NNReal}

theorem Rule.len_le_codim (R : Rule A B) {X Y : Ops A V} {f} (h : X.IsHom Y .univ f) : R.len Y ≤ R.len X + R.C * codim f := by
  have k : Y.Stable f.range := Submodule.map_top f ▸ Ops.Stable.top.map h
  rw [codim, ← k.len_quot]
  linarith [(R.len_exact h k.mkQ (LinearMap.exact_map_mkQ_range f) f.range.mkQ_surjective).2, (R.len_mem (X := k.quot)).2]

theorem codim_prodMap {P X P' X' : Ops G V} (f : P.M →ₗ[V.R] P'.M) (g : X.M →ₗ[V.R] X'.M) :
    codim (P := (P.prod X).space) (Q := (P'.prod X').space) (f.prodMap g) = codim f + codim g := by
  have this (U : Submodule V.R P'.M) (W) : (P'.prod X').space.dim (U.prod W) = P'.space.dim U + X'.space.dim W := by
    have a := Mod.dim_map (A := (P'.prod X').space) (B := P'.space) (.fst V.R P'.M X'.M) (U.prod W)
    have b := Mod.dim_map (A := X'.space) (B := (P'.prod X').space) (.inr V.R P'.M X'.M) W
    rw [show (U.prod W).map (.fst ..) = U by ext; simpa using fun _ => ⟨0, W.zero_mem⟩, show U.prod W ⊓ _ = W.map (.inr ..) by ext ⟨_, _⟩; aesop] at a
    rw [Submodule.ker_inr, inf_bot_eq, Mod.dim_bot] at b
    linarith
  simp only [codim, ← Mod.dim_top]
  rw [LinearMap.range_prodMap, ← Submodule.prod_top, this, this]; ring

abbrev moduleWithSpan (arr : A → G) (P : Ops Λ V) (X : Ops G V) (j : P.M →ₗ[V.R] X.M) : Ops (CopyOperator A (Λ ⊕ G)) V := ⟨⟨P.M × X.M, finite_prod P.space X.space, Int.castRingHom _⟩, fun
  | .arr a => .prodMap 0 (X.op (arr a))
  | .base x => (Sum.elim P.op 0 x).prodMap (Sum.elim 0 X.op x)
  | .low => .prodMap 1 0
  | .up => .inr .. ∘ₗ j ∘ₗ .fst ..⟩

set_option maxHeartbeats 800000 in
theorem Rule.SettlesInEveryEmbedding.lengthBoundedByImage_codim {P : Ops Λ V} {X : Ops G V} {j} (h : R.SettlesInEveryEmbedding L [m] 0 η c P X j) (v : L.Valid X) (bd : R.Bounded C) :
    R.LengthBoundedByImage (η + c * codim j) c (moduleWithSpan (L.arr m) P X j).type := fun _ δ Q o => by
  obtain ⟨I, W, h⟩ := h
  let Z := moduleWithSpan (L.arr m) P X j
  let M (i : Option (Bool ⊕ I)) := i.elim Z.space (Sum.elim (cond · X.space P.space) W)
  obtain ⟨U, F, F', f, hom, ker⟩ := exists_embed M (fun _ : Unit => Q.space) (i := none) (k := ()) Z.op Q.op (η := Z.space.len - Q.space.len + δ) fun p => by
    linarith! [p.subst_univ ▸ o p, Z.type_one, Q.type_one]
  let F₀ : Embed U (Sum.elim (cond · X.space P.space) W) := ⟨(F.obj <| some ·), fun i j => F.map (some i) (some j), (F.map_id <| some ·),
    F.map_comp (i := some _) (j := some _) (k := some _), F.exact (i := some _) (j := some _) (k := some _), F.rank (i := some _) (j := some _), (F.like <| some ·),
    F.onto (i := some _) (j := some _)⟩
  let P' := F₀.ops (.inl false) P.op; let X' := F₀.ops (.inl true) X.op; let Y := F'.ops () Q.op
  let ι : P'.M →ₗ[U.R] X'.M := F₀.map (.inl false) (.inl true) j
  let a : P'.M →ₗ[U.R] Y.M := f ∘ₗ F.map (some (.inl false)) none (.inl V.R P.M X.M)
  let b : X'.M →ₗ[U.R] Y.M := f ∘ₗ F.map (some (.inl true)) none (.inr V.R P.M X.M)
  have square (i k g) (p q x) (e : Z.op g ∘ₗ p = q ∘ₗ x) (z) : Y.op g (f (F.map (some (.inl i)) none p z)) = f (F.map (some (.inl k)) none q (F.map _ _ x z)) :=
    (hom g trivial _).symm.trans (congrArg f (LinearMap.congr_fun ((F.map_comp (j := none) (k := none) p (Z.op g)).symm.trans ((congrArg _ e).trans (F.map_comp (j := some (.inl k)) (k := none) x q))) z))
  have left (g x y) (e : Z.op g = .prodMap x y) (z) : Y.op g (a z) = a (F₀.map (.inl false) (.inl false) x z) :=
    square false false g _ _ x (by rw [e]; exact LinearMap.ext fun _ => Prod.ext rfl y.map_zero) z
  have right (g x) (e : Z.op g = .prodMap 0 (X.op x)) (z) : Y.op g (b z) = b (X'.op x z) := square true true g _ _ (X.op x) (by rw [e]; rfl) z
  have k := X'.stable_span (a.ker.map ι)
  have key := (abs_le.1 ((h F₀ 0 (.inl rfl)).len (U := a.ker) fun g z (e : a z = 0) => (left (.base (.inl g)) (P.op g) _ rfl z).symm.trans (by rw [e, map_zero]))).2
  have le : X'.span (a.ker.map ι) ≤ b.ker := Ops.Stable.span_le (fun g z (e : b z = 0) => (right (.base (.inr g)) g rfl z).symm.trans (by rw [e, map_zero])) <|
    Submodule.map_le_iff_le_comap.2 fun z (e : a z = 0) => (square false true .up (.inl V.R P.M X.M) _ j rfl z).symm.trans ((congrArg _ e).trans (map_zero _))
  let O : Ops A U := ⟨P'.space, 0⟩
  let g : (O.prod (k.quot.comap (L.arr m))).M →ₗ[U.R] Y.M := a.coprod (Submodule.liftQ _ b le)
  have first := R.len_le_codim (X := O.prod (k.quot.comap (L.arr m))) (Y := Y.comap .arr) (f := g) fun i _ => Prod.forall.2 fun x => (Submodule.mkQ_surjective _).forall.2 fun z =>
    .symm (((Y.op _).map_add (a x) (b z)).trans (congrArg₂ _ ((left (.arr i) 0 _ rfl x).trans (congrArg a (LinearMap.congr_fun (AddMonoidHom.map_zero _) x))) (right (.arr i) _ rfl z)))
  have second := (R.len_exact (X := k.quot.comap (L.arr m)) (Y := O.prod (k.quot.comap (L.arr m))) (Z := O) (f := .inr U.R P'.M k.quot.M) (g := .fst U.R P'.M k.quot.M)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) .inr_fst Prod.fst_surjective).2
  have onto : Y.space.dim f.range ≤ Y.space.dim g.range := Y.space.dim_mono <| Set.range_subset_iff.2 fun z =>
    ⟨(F.map none (some (.inl false)) (.fst V.R P.M X.M) z, Submodule.mkQ _ (F.map none (some (.inl true)) (.snd V.R P.M X.M) z)), (f.map_add ..).symm.trans <| congrArg f <|
      LinearMap.congr_fun ((congrArg₂ (· + ·) (F.map_comp (i := none) (j := some (.inl false)) (k := none) (.fst V.R P.M X.M) (.inl V.R P.M X.M))
        (F.map_comp (i := none) (j := some (.inl true)) (k := none) (.snd V.R P.M X.M) (.inr V.R P.M X.M))).symm.trans ((map_add ..).symm.trans
        ((congrArg _ (LinearMap.coprod_inl_inr (R := V.R) (M := P.M) (M₂ := X.M))).trans (F.map_id none)))) z⟩
  have low : Y.space.dim a.range ≤ Y.type (.image (.of .low)) := by
    rw [Y.type_image, Y.act_of]
    exact Y.space.dim_mono (Set.range_subset_iff.2 fun z => ⟨a z, (left .low 1 _ rfl z).trans (congrArg a (LinearMap.congr_fun (F₀.map_id _) z))⟩)
  have y : Y.Like 1 Q := F'.like () Q.op
  have small : codim (P := (O.prod (k.quot.comap (L.arr m))).space) g ≤ δ := by
    have z : (F.obj none).len = 1 * Z.space.len := (F.like none Z.op).len
    have := codim_eq f; unfold codim at *; linarith! [y.len]
  have size : k.quot.space.len ≤ Q.type (.image (.of .low)) + codim j := by
    have rk : X'.space.dim ι.range = X.space.dim j.range := F₀.rank (i := .inl false) (j := .inl true) j
    have x : X'.space.len = 1 * X.space.len := (F₀.like (.inl true) X.op).len
    have := And.intro (codim_eq a) (codim_eq ι)
    rw [y.type, one_smul] at low; unfold codim at *
    linarith [k.len_quot, X'.space.dim_mono (X'.le_span (U := a.ker.map ι)), le_dim_map ι a.ker]
  rw [R.gauge_zero ((v.like (F₀.like (.inl true) X.op)).quot k), R.type_single] at key
  rw [R.len_congr (Y := Q.comap .arr) one_pos (funext fun _ => by simp [Ops.type_comap, y.type])] at first
  linarith [bd.zero O fun _ _ => rfl, mul_le_mul_of_nonneg_left small R.C.coe_nonneg, mul_le_mul_of_nonneg_left size c.coe_nonneg]

variable (R n η c C) in
def Cube.Drops (X : Cube Λ N V L) : Prop := ∀ s ⊆ Finset.range n, ∀ m ∈ s, ∀ ⦃R' : Rule A B⦄ ⦃l V'⦄ ⦃W : Ops _ V'⦄, R'.C ≤ C → L.levels.Valid W → (∀ i ∈ l, i < m) →
  W.type = R'.type L.levels l (X.word s) → Onto (L.levels.passive m) ((C + 1) ^ l.length * η) ((c : ℝ) • R'.type L.levels l (X.word (s.erase m))) (R.type L.levels [m] W)

theorem Layout.within_erase {g s} (h : L.tag m g = 1) : L.Within (.erase s m) g ↔ L.Within s g := by simp only [Within]; grind

open Classical in
theorem Cube.onto_passive_type_word {I : Type} (X : Cube Λ N V L) {P Q : Pair N V} {l : P ≤ Q} {β : I → _} {γ : G' → _} {name s δ}
    (tops : R.LengthBoundedByImage η c (moduleWithSpan name (P.ops β) (Q.ops γ) (incl l)).type) (lo : P ≤ X.pair (.erase s m)) (hi : Q ≤ X.pair s) (arr : ∀ a, X.op s (.op (L.arr m a)) = γ (name a))
    (down : ∀ x, β x ∈ P.ring ∧ β x ∈ (X.pair (s.erase m)).ring ∧ ∀ g ∈ L.levels.passive m, Commute (β x) (X.op (s.erase m) g))
    (up : ∀ x, γ x ∈ Q.ring ∧ γ x ∈ (X.pair s).ring ∧ ∀ g ∈ L.levels.passive m, Commute (γ x) (X.op s g)) (small : η + R.C * (codim (incl lo) + codim (incl hi)) ≤ δ)
    ⦃R' : Rule A B⦄ ⦃k V'⦄ ⦃W : Ops _ V'⦄ (bound : R'.C ≤ C) (valid : L.levels.Valid W) : (∀ i ∈ k, i < m) → W.type = R'.type L.levels k (X.word s) →
      Onto (L.levels.passive m) ((C + 1) ^ k.length * δ) ((c : ℝ) • R'.type L.levels k (X.word (s.erase m))) (R.type L.levels [m] W) := by
  have le := X.pair.mono (s.erase_subset m)
  refine Rule.LengthBoundedByImage.onto (P := X.word (s.erase m)) (X := X.word s) (j := incl le) (Λ := I ⊕ G') (β := Sum.elim (fun y => Pair.act _ (β y)) 0) (γ := Sum.elim 0 fun g => Pair.act _ (γ g))
    (tops.trans ((Ops.IsHom.onto (f := (incl lo).prodMap (incl hi)) ?_).weaken
      (codim_prodMap (P := P.ops (0 : Empty → _)) (X := Q.ops 0) (P' := (X.pair _).ops 0) (X' := (X.pair _).ops 0) (incl lo) (incl hi)).le) small)
    c.2 (X.valid_word (s.erase m)) (X.valid_word s) (fun g i => ?_) ?_ ((NNReal.coe_mono bound).trans (by simp)) (by positivity) valid
  · have same {g} {f : Module.End V.R ((X.word (s.erase m)).M × (X.word s).M)} {v u} (e : v = f u) : v = (if m = m then f else g) u := by rwa [ite_eq_left rfl]
    rintro (a | (y | g) | _ | _) - v
    · exact Prod.ext ((incl lo).map_zero.trans (by simp [Layout.own, Cube.op])) ((incl_act hi (up _).1 (up _).2.1 v.2).trans (congrArg ((X.pair s).act · _) (arr a).symm))
    exacts [same (Prod.ext (incl_act lo (down y).1 (down y).2.1 v.1) (incl hi).map_zero), same (Prod.ext (incl lo).map_zero (incl_act hi (up g).1 (up g).2.1 v.2)),
      Prod.ext rfl (incl hi).map_zero, same (Prod.ext (incl lo).map_zero ((incl_incl l hi v.1).trans (incl_incl lo le v.1).symm))]
  · have e : X.op (s.erase m) g = X.op s g := by obtain g | _ | _ | _ := g; exacts [if_congr (L.within_erase (m := m) (g := g) (s := s) i) rfl rfl, rfl, rfl, rfl]
    exact fun v => (incl_act le (X.op_mem ..) (e ▸ X.op_mem ..) v).trans (congrArg ((X.pair s).act · _) e)
  rintro (y | y) g i
  exacts [⟨Pair.commute ((down y).2.2 g i), .zero_left _⟩, ⟨.zero_left _, Pair.commute ((up y).2.2 g i)⟩]

variable (G A B) in
def Layout.erasingLayout : Layout ((ℕ × A) ⊕ G) A B := ⟨fun m a => .inl (m, a), fun m => Sum.elim (fun z => if z.1 = m then 0 else 1) 0, fun _ _ _ => rfl⟩

namespace Setup
variable {K Φ : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {Λ : Degrees K Φ} {σ : Setup Λ L} {P : Lat Λ} {w : G → Module.End P.V.R P.N} {S : Set Site}

omit [Serves K Φ] in
theorem _root_.FormsAsCovers.Summit.Far.Words.Lat.Between.len_sum {Y} (y : P.Between Y) : y.sub.base.space.len + y.quot.base.space.len = P.base.space.len := by
  have := codim_eq (incl (show P.base ≤ y.quot.base from ⟨le_rfl, y.lo⟩))
  rw [codim_incl, dim_ker, inf_eq_right.2 y.hi, Gauge.real, Gauge.eq_zero _ le_sup_left, ENNReal.toReal_zero] at this
  rw [y.sub.base.len_eq, show y.sub.base.hi = Y from y.iSup_eq]; linarith

variable (σ) in
def every : (ℕ × A) ⊕ σ.frame → Φ := Sum.elim (fun z => if z.1 = 0 then σ.arrow z.2 else 0) Subtype.val

omit [Serves K Φ] in
theorem acts_every : ∀ g, Acts Λ σ.frame (σ.every g) := by rintro (⟨_ | _, a⟩ | g); exacts [σ.acts a, .inl (zero_mem _), .inl g.2]

theorem lengthBoundedByImage_of_simple (Q : Lat Λ) (ring : Λ.IsRing S σ.frame) (b : R.Bounded C) (z : 0 ≤ η)
    (q : ∀ (E : Ext Q.N Q.V) ⦃Z⦄ (z : E.lat.Between Z), σ.Simple R η c C n z.quot ∧ ∀ ⦃Y⦄ (y : z.quot.Between Y), σ.Simple R η c C n y.sub) :
    letI j := incl (Q.pair_mono isRing_bot.tame ring.tame bot_le); R.LengthBoundedByImage ((3 + 2 * c) * η + c * codim j) c
      (moduleWithSpan ((Layout.erasingLayout σ.frame A B).arr 0) ((Q.pair isRing_bot.tame).ops fun y : Σ k, Λ.sec k => Q.φ y.2) (Q.ops ring.tame σ.every) j).type := by
  have pos := mul_nonneg c.coe_nonneg z
  let x := σ.every
  have comm (k g) (ne : (Layout.erasingLayout σ.frame A B).tag k g ≠ 0) (a) : Commute (x g) (x (.inl (k, a))) := by
    obtain ⟨_ | _, _⟩ | _ := g <;> cases k <;> simp [x, every, Layout.erasingLayout] at ne ⊢
  exact (Q.alwaysSettles (L := .erasingLayout σ.frame A B) (R := R) (η := (3 + 2 * c) * η) (c := c) (l := [0]) (y := 0) (Q := ∅) ring σ.acts_every comm (by simpa using sites_large)
    (disjoint_empty _) (fun a i _ => ⟨.inr ⟨a, i⟩, rfl⟩) (b := fun y : Σ k, Λ.sec k => Q.φ y.2) (fun k y i => ⟨⟨k, y, i⟩, rfl⟩) fun E =>
      ⟨(q E (Lat.between_lo _)).1.frame.weaken (by linarith), fun Z z y i => by
        obtain rfl : y = 0 := i.elim id fun h => h
        have e (P : Lat Λ) : R.gauge (.erasingLayout σ.frame A B) [0] 0 (P.ops ring.tame σ.every) = R.len (P.ops σ.tame σ.arrow) :=
          (R.gauge_zero (Pair.valid _ fun k g ne a => (comm k g ne a).map P.φ)).trans (R.type_single ..)
        obtain ⟨a, k⟩ := q E z
        refine ⟨fun Y y => ?_, abs_le.2 ?_⟩ <;> simp only [e]
        · linarith [(k y).le, (show σ.Simple R η c C n y.quot from (q E ⟨z.lo.trans y.lo, y.hi, y.stable⟩).1).le, a.lower, congrArg ((c : ℝ) * ·) y.len_sum]
        have l := abs_le.1 (a.frame.close σ.tame).len
        constructor <;> linarith [a.le, a.lower, mul_le_mul_of_nonneg_left l.1 c.coe_nonneg, mul_le_mul_of_nonneg_left l.2 c.coe_nonneg]⟩).lengthBoundedByImage_codim
    (Pair.valid _ fun k g ne a => (comm k g ne a).map Q.φ) b

theorem Wild.drops (h : σ.Wild P w) (ring : Λ.IsRing S σ.frame) (b : R.Bounded C) (p : σ.Simple R η c C n P)
    (q : ∀ m < n, σ.Simple R η c C n (P.move (σ.J m)) ∧ ∀ (E : Ext (P.move (σ.J m)).N (P.move (σ.J m)).V) ⦃Z⦄ (z : E.lat.Between Z),
      σ.Simple R η c C n z.quot ∧ ∀ ⦃Y⦄ (y : z.quot.Between Y), σ.Simple R η c C n y.sub) : h.cube.Drops R n ((3 + 4 * c + 4 * C) * η) c C := fun s sub m mem => by
  obtain ⟨first, q⟩ := q m (Finset.mem_range.1 (sub mem))
  have z := p.frame.nonneg
  let Q := P.move (σ.J m)
  have lo : Q.pair isRing_bot.tame ≤ h.cube.pair (s.erase m) := by
    have this (Z) : Q.span ⊥ Z ≤ P.span ((s.erase m).sup σ.ring) Z :=
      Gauge.closure_mono _ ((times_le.2 fun _ m => bot_le (a := subspaceStabilizer₂ Q.φ Z) m).trans (le_times (one_mem _)))
    exact ⟨this _, this _⟩
  have moved {y} (i : y ∈ σ.frame) := s.le_sup (f := σ.ring) mem (σ.moved m y i)
  have hi : Q.pair σ.tame ≤ h.cube.pair s := by
    have this (Z) : Q.span σ.frame Z ≤ P.span (s.sup σ.ring) Z := Gauge.closure_mono _ (times_le.2 fun y i _ => mem_times (φ := P.φ) (x := move _ y) (moved i))
    exact ⟨this _, this _⟩
  have close {s} (l) := (p.tight s l).close (σ.rings s).tame
  have tight {A} (t : Λ.IsTame (A : Subring Φ)) (k : Q.Tight A η) : P.Close η (Q.pair t) := let ⟨a, b, c, d⟩ := k.close t; ⟨a, b, c, d⟩
  have bot := tight isRing_bot.tame (first.tight ∅ (by simp))
  have apart (y) (t g) (i : g ∈ L.levels.passive m) : Commute (Q.φ y) (h.cube.op t g) := by
    obtain g | _ | _ | _ := g <;> simp only [Cube.op, Wild.cube, Commute.zero_right]
    split_ifs <;> try exact .zero_right _
    all_goals refine (((lies_range (σ.J m) y).apart (σ.off i) disjoint_compl_right).commute.map P.φ).add_right ?_
    exacts [(h.commute g (lies_range ..) (σ.aside m)).symm, .zero_right _]
  have arr (a) : h.cube.op s (.op (L.arr m a)) = Q.φ (σ.arrow a) := by simp only [Cube.op, L.within_arr_iff_mem, mem, cube, ite_eq_right (L.not_wild m a), add_zero, σ.arr]; rfl
  refine h.cube.onto_passive_type_word (β := fun y : Σ k, Λ.sec k => Q.φ y.2) (γ := (Q.φ <| σ.every ·)) (σ.lengthBoundedByImage_of_simple Q ring b z q) lo hi arr (fun y => ⟨?_, ?_, apart _ _⟩)
    (fun g => ⟨Q.mem_ring σ.tame (σ.acts_every g), ?_, apart _ _⟩) ?_
  · exact Q.mem_ring isRing_bot.tame (.inr ⟨⟨_, y.2.2⟩, fun _ i => let ⟨n, e⟩ := Subring.mem_bot.1 i; e ▸ Int.commute_cast _ n⟩)
  · exact σ.local_mem (P := P) (Λ.copy _ y.2.2) (lies_range ..) fun j k => σ.apart (Finset.ne_of_mem_erase k)
  · obtain ⟨_ | _, a⟩ | g := g; exacts [(arr a ▸ h.cube.op_mem .. :), Q.φ.map_zero ▸ zero_mem _, P.mem_ring (σ.rings s).tame (.inl (moved g.2))]
  have this {x y u : ℝ} (p : x ≤ 2 * η) (q : y ≤ 2 * η) (r : u ≤ 2 * η) : (3 + 2 * c) * η + c * x + R.C * (y + u) ≤ (3 + 4 * c + 4 * C) * η := by grw [p, q, r, b.le]; linarith
  exact this (bot.near (tight σ.tame first.frame) _).2 (bot.near (close ((s.erase_subset m).trans sub)) lo).2 ((tight σ.tame first.frame).near (close sub) hi).2

end Setup
end FormsAsCovers.Summit.Far.Words
