import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.LiftCorank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.RuleProjections

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Wild

open CategoryTheory Limits RamanujanBound Filter Topology GenericFibreTheory.Rational Hall Far.Lift Far.Lift.Worlds
open FormsAsCovers.Bound.Flat (Values)
open Words (Layout System)
open scoped NNReal

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A B G α : Type} [Fintype α] {V : Values} {C : ℝ≥0} {u z : FreeRing A} {w : α → FreeRing A} {S : Set (FreeRing A)} {f g g' f₀ : Family A C}

abbrev dvdSystem (u : FreeRing A) (w : α → FreeRing A) : System A := ⟨Option.elim' 1 0, fun _ : Unit => Option.elim' (-u) w⟩

def excess (t : System A → ℝ) (u : FreeRing A) (w : α → FreeRing A) : ℝ := t (.image 1) - t (dvdSystem u w)

theorem solved_dvd (X : Words.Ops A V) : X.solved (dvdSystem u w) = (⨆ i, (X.act (w i)).range).comap (X.act u) := Submodule.ext fun v => X.mem_solved.trans <| by
  simp only [Fintype.sum_option, Option.elim'_none, Option.elim'_some, map_neg, map_one, Pi.zero_apply, map_zero, LinearMap.zero_apply, Finset.sum_const_zero, add_zero,
    Module.End.one_apply, LinearMap.neg_apply, neg_add_eq_zero, forall_const, Submodule.mem_comap]
  refine ⟨fun ⟨x, e, k⟩ => k ▸ e ▸ Submodule.sum_mem_iSup fun _ => ⟨_, rfl⟩, fun m => ?_⟩
  obtain ⟨f, m, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp ..).1 m
  choose y h using m
  exact ⟨(·.elim v y), by simp [h, ← e, Finsupp.sum_fintype], rfl⟩

theorem excess_one (X : Words.Ops A V) : excess X.type 1 (fun _ : Unit => u) = X.type (.image 1) - X.type (.image u) := by
  simp [excess, Words.Ops.type, solved_dvd, Module.End.one_eq_id]

theorem divides_of_excess {X : Words.Ops A V} (l : excess X.type u w ≤ 0) (W : LimitModel) : Divides u w ((W.ops V 1).obj X.spaces) := fun _ k z => by
  have m y : act (poly ((W.ops V 1).obj X.spaces).e) y = (W.J V 1).map (spaceMap (X.act y)) := by rw [← act_spaces]; exact congr($(poly_map (W.J V 1) X.spaces.e) y)
  let s := (Words.Ops.stable_int (Words.power X.space (Option α)) (LinearMap.eqLocus (X.act u ∘ₗ .proj none) (∑ i, X.act (w i) ∘ₗ .proj (some i)))).sub
  let p j : s.M →ₗ[V.R] X.M := LinearMap.proj (φ := fun _ : Option α => X.M) j ∘ₗ Submodule.subtype _
  have : Epi (spaceMap (p none)) := (epi_iff_rank _).2 <| (rank_le_tgt _).antisymm <| by
    rw [rank_spaceMap, len_toSpace, ← X.type_one]
    refine (sub_nonpos.1 l).trans (X.space.dim_mono fun v m => ?_)
    obtain ⟨x, e, rfl⟩ := X.mem_solved.1 m
    exact ⟨⟨x, by simpa [neg_add_eq_zero] using e ()⟩, by simp [p]; rfl⟩
  refine zero_of_epi_comp ((W.J V 1).map (spaceMap (p none))) ?_
  rw [m, ← Functor.map_comp_assoc, ← spaceMap_comp, show X.act u ∘ₗ p none = ∑ i, X.act (w i) ∘ₗ p (some i) from LinearMap.ext fun v => v.2.trans (by simp [p]; rfl),
    show spaceMap _ = _ from map_sum (AddMonoidHom.mk' _ spaceMap_add) ..]
  simp [spaceMap_comp, Preadditive.sum_comp, ← m, z]

theorem AreClose.coarse (h : AreClose f f₀ S u z w) (central : ∀ a, z * .of a - .of a * z ∈ S) : ∃ b ≥ 0, ∀ m : ℕ, ∃ c ≥ (0 : ℝ), ∀ (k : ℕ) ⦃V : Values⦄
    ⦃T : Ops A (Spaces V.R)⦄, (∀ p ∈ S, act (poly T.e) p = 0) → act (poly T.e) ((u ^ k * z ^ k) ^ m) = 0 → Divides (u ^ k * (z ^ k) ^ m) (w · ^ k) T →
      f.c V T ≤ f₀.c V T + b * len (cokernel (act (poly T.e) (u ^ k))) + c * len (cokernel (act (poly T.e) (z ^ k))) := by
  obtain ⟨b, b0, M, h⟩ := h
  refine ⟨b, b0, fun m => (h m).elim fun c ⟨c0, h⟩ => ⟨C + c * M, by positivity, fun k V T rel zero dvd => ?_⟩⟩
  let ζ : T ⟶ T := ⟨act (poly T.e) (z ^ k), fun a => by
    have : Commute (poly T.e z) (poly T.e (.of a)) := sub_eq_zero.1 (by simpa only [map_sub, map_mul] using show poly T.e _ = 0 from rel _ (central a))
    rw [← poly_of (ω := T.e), act_comp, act_comp]; exact show poly T.e _ = poly T.e _ by simpa using (this.pow_left k).eq⟩
  let π := Abelian.coimage.π ζ
  have onto ⦃W⦄ (k : _ ⟶ W) (z : Unit → π.f ≫ k = 0) : k = 0 := zero_of_epi_comp π.f (z ())
  have kill {p} (z : act (poly T.e) p = 0) : act (poly (Abelian.coimage ζ).e) p = 0 := onto _ fun _ => by rw [← poly_comm π.comm, z, zero_comp]
  let r (j : ℕ) := rank (act (poly T.e) (z ^ j))
  have shift j : rank (act (poly (Abelian.coimage ζ).e) (z ^ j)) = r (k + j) := by
    rw [← rank_epi_comp π.f, ← poly_comm π.comm, ← rank_comp_mono _ (Abelian.factorThruCoimage ζ).f, Category.assoc,
      show π.f ≫ _ = Hall.act (poly T.e) (z ^ k) from congr($(Abelian.coimage.fac ζ).f), act_comp, ← pow_add]
  have anti : Antitone fun j => r j - r (j + 1) := antitone_nat_of_succ_le fun j => by
    have := rank_frobenius (act (poly T.e) z) (act (poly T.e) (z ^ j)) (act (poly T.e) z)
    simp only [act_comp, ← pow_succ, ← pow_succ'] at this; linarith
  have first := (Finset.card_nsmul_le_sum (.range k) _ _ fun j i => anti (Finset.mem_range.1 i).le).trans_eq (Finset.sum_range_sub' r k)
  have last := (Finset.sum_range_sub' (r <| k + ·) M).ge.trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => anti (k.le_add_right j))
  have main := h k (fun p m => kill (rel p m)) (kill zero) (dvd.map (e := fun _ : Unit => π) onto)
  have top := shift 0; have one : r 0 = len T.obj := by simp [r]
  grw [coker_le_card (e := fun _ : Unit => π) onto, (f₀.sylvester V).mono π inferInstance, len_cokernel (Hall.act _ (z ^ M)), shift] at main
  grw [(f.sylvester V).le_add (kernel.ι ζ), main, f.le, ← Ops.len_eq, len_kernel, Ops.len_eq, Ops.rank_eq, len_cokernel (Hall.act _ (z ^ k))]
  simp only [Finset.card_range, nsmul_eq_mul, pow_zero, act_one, rank_id, Fintype.card_unit, Nat.cast_one, one_mul, add_zero] at first last top ⊢
  rw [top, ← one]
  linarith [mul_le_mul_of_nonneg_left first (show 0 ≤ c * M by positivity), mul_le_mul_of_nonneg_left last (show 0 ≤ c * k by positivity)]

variable (L : Layout G A B) (R : Words.Rule A B) (l : List ℕ) (m : ℕ) (n : B → ℤ) (y : FreeRing G) {X : Words.Ops G V}

irreducible_def copyCorank (R' : Words.Rule A B) ⦃V⦄ (X : Words.Ops G V) : ℝ := R'.step L [m] (R.type L l X) (.image 1) - R'.step L [m] (R.type L l X) (.image y)

abbrev partGauge (f : Family A C) := copyCorank L R l m y (rule (fun _ : Unit => f) fun _ => n)

variable {L R l m n y}

theorem copyCorank_eq {V'} {Y : Words.Ops G V'} (v : L.Valid Y) (e : Y.type = R.type L l X) (R') : copyCorank L R l m y R' X = R'.gauge L [m] y Y := by
  rw [copyCorank_def, ← e, R'.step_type v]; rfl

theorem gauge_rule {K : Type} [Fintype K] (f : K → Family A C) (n : K → B → ℤ) (Y : Words.Ops G V) :
    (rule f n).gauge L [m] y Y = ∑ k, (f k).limit.c V (cokernel (act (poly (tagged L m (n k) Y)) y)) := by
  rw [Words.Rule.gauge, rule_type, wordType_one]; simp only [wordType, Finset.sum_apply, lifted_image, ← Finset.sum_sub_distrib, sub_sub_cancel]

theorem copyCorank_sum {K : Type} [Fintype K] (f : K → Family A C) (n : K → B → ℤ) (v : L.Valid X) : copyCorank L R l m y (rule f n) X = ∑ k, partGauge L R l m (n k) y (f k) X := by
  obtain ⟨_, Y, v, e⟩ := R.exists_word v l
  simp only [copyCorank_eq v e, gauge_rule, Fintype.sum_unique]

theorem partGauge_mean (le : ∀ V T, 2 * f.c V T ≤ g.c V T + g'.c V T) (v : L.Valid X) :
    2 * partGauge L R l m n y f X ≤ partGauge L R l m n y g X + partGauge L R l m n y g' X := by
  obtain ⟨_, Y, v, e⟩ := R.exists_word v l
  simp only [copyCorank_eq v e, gauge_rule, Fintype.sum_unique]
  exact le_of_tendsto_of_tendsto' ((f.tendsto_one ..).const_mul 2) ((g.tendsto_one ..).add (g'.tendsto_one ..)) fun _ => le ..

theorem copyCorank_mem (R' : Words.Rule A B) (v : L.Valid X) : copyCorank L R l m y R' X ∈ Set.Icc 0 (R'.C * R.C ^ l.length * X.space.len) := by
  obtain ⟨_, Y, w, e⟩ := R.exists_word v l
  rw [copyCorank_eq w e]
  exact (R'.gauge_mem w [m] y).imp_right (le_trans · (by grw [← Y.type_one, e, R.type_le]; simp [mul_assoc]))

theorem isCount_copyCorank (R' : Words.Rule A B) : IsCount L (copyCorank L R l m y R') := by
  refine ⟨⟨R'.C * R.C ^ l.length, fun _ _ => copyCorank_mem R'⟩, fun V X Y Z f g x v z a b e o => ?_⟩
  have all : ∀ i, L.Valid (![X, Y, Z] i) := by simp [Fin.forall_fin_succ, *]
  obtain ⟨s, r⟩ := R.exists_runs l ![X, Y, Z] all
  have k i := r.word i (all i) fun _ _ => rfl
  rw [copyCorank_eq (X := X) (k 0).1 (k 0).2, copyCorank_eq (X := Y) (k 1).1 (k 1).2, copyCorank_eq (X := Z) (k 2).1 (k 2).2]
  exact R'.gauge_exact (k 0).1 (k 1).1 (k 2).1 (r.isHom (all 0) (all 1) a) (r.isHom (all 1) (all 2) b) (s.exact (i := 0) (j := 1) (k := 2) (fun g _ => a g trivial) (fun g _ => b g trivial) e o)
    (s.onto (i := 1) (j := 2) (fun g _ => b g trivial) o) ..

theorem excess_le {V'} {Y : Words.Ops G V'} (v : L.Valid X) (e : Y.type = R.type L l X) (late : m ∉ l) (u) (w : α → FreeRing A) :
    excess (Y.comap (L.arr m)).type u w ≤ R.C ^ l.length * excess (X.comap (L.arr m)).type u w := by
  have := R.onto_multiple (S := .range (L.arr m)) (l := l) v (by rintro _ ⟨a, rfl⟩ j i; rw [L.tag_arrow]; grind) le_rfl ((dvdSystem u w).subst (FreeRing.map (L.arr m)))
  have k p : Words.keep (.range (L.arr m)) (FreeRing.map (L.arr m) p) = FreeRing.map (L.arr m) p :=
    RingHom.congr_fun (f := (Words.keep _).comp _) (FreeRing.hom_ext (by simp [Words.keep])) p
  have eq : ((dvdSystem u w).subst (FreeRing.map (L.arr m))).subst (Words.keep (.range (L.arr m))) = (dvdSystem u w).subst (FreeRing.map (L.arr m)) :=
    congrArg (dvdSystem u w).subst (RingHom.ext (f := (Words.keep _).comp _) k)
  rw [excess, excess, funext (Y.type_comap (L.arr m)), funext (X.type_comap (L.arr m))]; beta_reduce
  rw [System.image_subst, map_one, e, mul_sub, ← eq]
  exact this.trans (add_zero _).le

theorem AreClose.exists_le (h : AreClose f f₀ S u z w) (central : ∀ a, z * .of a - .of a * z ∈ S) (late : m ∉ l) : ∃ b ≥ 0, ∀ j : ℕ, ∃ c ≥ (0 : ℝ), ∀ (k : ℕ) ⦃V⦄ ⦃X : Words.Ops G V⦄,
    letI Z := X.comap (L.arr m); L.Valid X → (∀ p ∈ insert ((u ^ k * z ^ k) ^ j) S, excess Z.type p Empty.elim ≤ 0) → excess Z.type (u ^ k * (z ^ k) ^ j) (w · ^ k) ≤ 0 →
      partGauge L R l m n y f X ≤ partGauge L R l m n y f₀ X + b * excess Z.type 1 (fun _ : Unit => u ^ k) + c * excess Z.type 1 fun _ : Unit => z ^ k := by
  obtain ⟨b, b0, h⟩ := h.coarse central
  refine ⟨b * R.C ^ l.length, by positivity, fun j => (h j).elim fun c ⟨c0, h⟩ => ⟨c * R.C ^ l.length, by positivity, fun k _ X v rel dvd => ?_⟩⟩
  obtain ⟨V, Y, valid, e⟩ := R.exists_word v l
  have pass {α} [Fintype α] {u} {w : α → FreeRing A} (h : excess (X.comap (L.arr m)).type u w ≤ 0) :=
    divides_of_excess ((excess_le v e late u w).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
  grw [mul_assoc, mul_assoc, ← excess_le v e late, ← excess_le v e late]
  simp only [copyCorank_eq valid e, gauge_rule, Fintype.sum_unique, excess_one]
  refine le_of_tendsto_of_tendsto (f.tendsto_one V _) (((f₀.tendsto_one V _).add_const _).add_const _) ((eventually_unit V 1).mono fun W unit => ?_)
  let π := (W.ops V 1).map (cokernel.π (act (poly (tagged L m n Y)) y))
  have onto ⦃T⦄ (k : _ ⟶ T) (z : Unit → π.f ≫ k = 0) : k = 0 := zero_of_epi_comp π.f (z ())
  have kill p m := (Category.comp_id _).symm.trans ((pass (rel p m) W).map (e := fun _ : Unit => π) onto (𝟙 _) nofun)
  have le p : len (cokernel (act (poly ((W.ops V 1).obj (Y.comap (L.arr m)).spaces).e) p)) = (Y.comap (L.arr m)).type (.image 1) - (Y.comap (L.arr m)).type (.image p) := by
    rw [len_cokernel, ← typeOf_image, ← typeOf_one ((W.ops V 1).obj (Y.comap (L.arr m)).spaces).e, Carry.typeOf_J, typeOf_spaces, unit]; simp
  refine (h k (fun p m => kill p (.inr m)) (kill _ (.inl rfl)) ((pass dvd W).map (e := fun _ : Unit => π) onto)).trans ?_
  grw [coker_le_card (e := fun _ : Unit => π) onto, coker_le_card (e := fun _ : Unit => π) onto, le, le]; simp

omit [Fintype α] in
theorem AreClose.mono {S'} (h : AreClose f f₀ S u z w) (sub : S ⊆ S') : AreClose f f₀ S' u z w :=
  h.imp fun _ => .imp_right <| .imp fun _ h m => (h m).imp fun _ => .imp_right fun h k _ _ rel => h k (rel · <| sub ·)

variable (S f₀) in
inductive Faint (Q : ∀ ⦃α : Type⦄, FreeRing A → FreeRing A → (α → FreeRing A) → Prop) : Family A C → Prop
  | refl : Faint Q f₀
  | mean {f g g' : Family A C} : Faint Q g → Faint Q g' → (∀ V T, 2 * f.c V T ≤ g.c V T + g'.c V T) → Faint Q f
  | close {f : Family A C} {α : Type} [Fintype α] {u z : FreeRing A} {w : α → FreeRing A} : AreClose f f₀ S u z w → Q u z w → Faint Q f

theorem Faint.mono {S'} {Q Q' : ∀ ⦃α : Type⦄, FreeRing A → FreeRing A → (α → FreeRing A) → Prop} (h : Faint S f₀ Q f) (sub : S ⊆ S') (le : ∀ ⦃α u z⦄ ⦃w : α → _⦄, Q u z w → Q' u z w) : Faint S' f₀ Q' f :=
  h.rec .refl (fun _ _ l a b => a.mean b l) fun a b => .close (a.mono sub) (le b)

end FormsAsCovers.Summit.Far.Wild
