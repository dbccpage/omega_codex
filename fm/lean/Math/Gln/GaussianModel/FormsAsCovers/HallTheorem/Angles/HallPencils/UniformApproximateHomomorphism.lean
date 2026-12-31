import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.HallOnePencil
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.Basic
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.LengthCategoryMeans

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall.Angles

open CategoryTheory Limits RamanujanBound Filter Topology Asymptotics
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField Lies exists_lies lin toOp)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {F : Type} [OpField F] {ι κ : Type} [Fintype ι] [Fintype κ] {J : Type 1} {V : J → Type 1} [∀ j, Category.{0} (V j)] [∀ j, Abelian (V j)]
  [∀ j, SemiLength (V j)] [acts : ∀ j, Acts F (V j)] {g g' : ∀ j, Pencil ι (V j) → ℝ} {δ η : ℝ}

theorem exists_inverses (x : ι → F) : ∃ w : ι → F, ∀ l, ∑ i, x l * w i * x i = x l := by
  classical
  have this (s : Finset ι) : ∃ p ∈ Ideal.span (.range x), ∀ l ∈ s, x l * (1 - p) = 0 := by
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert i s _ h =>
      obtain ⟨p, m, h⟩ := h
      obtain ⟨v, e⟩ := OpField.regular (x i * (1 - p))
      refine ⟨p + (1 - p) * v * (x i - x i * p), add_mem m (Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span ⟨i, rfl⟩) (Ideal.mul_mem_left _ _ m))),
        Finset.forall_mem_insert .. |>.2 ⟨by linear_combination (norm := noncomm_ring) -e, fun l m => ?_⟩⟩
      linear_combination (norm := noncomm_ring) h l m * (1 - v * (x i - x i * p))
  obtain ⟨p, m, h⟩ := this .univ
  obtain ⟨w, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  exact ⟨w, fun l => .symm (by simpa [mul_sub, sub_eq_zero, Finset.mul_sum, mul_assoc] using h l)⟩

variable (F) in
theorem exists_hard_ultrapower [IsHard (lin F)] : ∃ (K : Type) (_ : OpField K) (_ : IsHard (lin K)) (π : (ℕ → F) →+* K), Function.Surjective π ∧
    (∀ (g : GaussianFoundations.Laurent.Sym) x, π (g • x) = g • π x) ∧ ∀ x, Tendsto (‖x ·‖) (hyperfilter ℕ) (𝓝 ‖π x‖) := by
  have : Maass.IsRich (lin F) := ⟨GaussianFoundations.Laurent.Products.out.rich⟩
  obtain ⟨K, _, _, _, emb, π, onto, smul, lim⟩ := exists_ultrapower (lin F)
  obtain ⟨φ, all⟩ : ∃ φ : GaussianFoundations.Laurent.OpHom F (GaussianFoundations.Laurent.Op (lin F)), Function.Surjective φ := ⟨toOp F, fun x => ⟨GaussianFoundations.Laurent.ofOp F x, by simp⟩⟩
  have : IsHard K := .map emb
  refine ⟨GaussianFoundations.Laurent.Op K, inferInstance, .map (toOp (GaussianFoundations.Laurent.Op K)).toSitedFieldEmbedding.toEmb, π.comp (φ.toRingHom.compLeft ℕ), onto.comp all.comp_left, fun g x => ?_, fun x => ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, ← smul]; exact congrArg π (funext fun n => φ.map_smul' g (x n))
  · exact (lim (φ <| x ·)).congr fun n => φ.rank_map (x n)

namespace Mean

variable {l : Filter J} {w : J → ℝ} (Λ : Mean l w) (n : J → ℕ)

variable (F V) in
def sequences : Action (ℕ → F) (Λ.functor fun j => (acts j).T) :=
  ⟨fun X => Mean.action ((Λ.functor fun j => (acts j).T).obj X) fun j => ((acts j).ρ (X.obj j)).comp (Pi.evalRingHom (fun _ => F) (n j)), fun _ _ => hom_ext fun j => (acts j).natural ..⟩

variable {Λ n} {X Y Z : Λ.Family V}

theorem mat_hom (y : ι → ℕ → F) (f : ι → (X ⟶ Y)) (j) : ((Λ.sequences F V n).mat y f).hom j = (Angles.action F (V j)).mat (y · (n j)) (f · |>.hom j) :=
  (Λ.eval _ j).map_sum ..

omit acts in
theorem rankMod_hom {C : J → Type*} [∀ j, Category (C j)] [∀ j, Abelian (C j)] [∀ j, SemiLength (C j)] {X Y Z : Λ.Family C} (m : X ⟶ Z) (h : Y ⟶ Z) (j) :
    RamanujanBound.rank ((h ≫ cokernel.π m).hom j) = rankMod (m.hom j) (h.hom j) := (rankMod_map (Λ.eval C j) m (h.hom j)).symm

theorem through {K : Type} [OpField K] {π : (ℕ → F) →+* K} (onto : Function.Surjective π) (smul : ∀ (g : GaussianFoundations.Laurent.Sym) x, π (g • x) = g • π x)
    (lim : ∀ x, Tendsto (fun j => ‖x (n j)‖) l (𝓝 ‖π x‖)) {S : Set Site} (c : S.Countable) : (Λ.sequences F V n).Through π S := by
  refine ⟨onto, smul, fun {x} X z => le_antisymm ((rank_eq _).trans_le (Λ.nonpos (rank_isBigO _) X.2 fun ε p =>
    ((lim x).eventually_le_const (u := ε) (by simpa [z])).mono fun j h => (rank_tens (𝟙 (X.obj j)) (x (n j))).trans_le (by rw [rank_id]; gcongr; simp))) (rank_nonneg _), fun {X} α _ f => ?_⟩
  choose σ comm same fraction using fun j => (acts j).spectators (f · |>.hom j) c
  refine ⟨Mean.action ((Λ.functor fun j => (acts j).T).obj X) fun j => (σ j).comp (Pi.evalRingHom (fun _ => F) (n j)), fun _ _ => hom_ext fun j => comm j .., fun x o => hom_ext fun j => same j _ (o.apply _), fun x o => ?_⟩
  choose Y p q iso e using fun j => fraction j _ (o.apply (n j))
  exact ⟨⟨Y, IsBigO.congr_left X.2 fun j => by simpa [len_obj (acts j).T.toFunctor] using len_congr (asIso ((acts j).T.map (p j))).symm⟩,
    ObjectProperty.homMk p, ObjectProperty.homMk q, ⟨fun _ _ e => hom_ext fun j => (cancel_epi ((acts j).T.map (p j))).1 congr(($e).hom j)⟩, hom_ext e⟩

abbrev term (A : Pencil ι (Λ.Family V)) (j : J) : Pencil ι (V j) := ⟨A.src.obj j, A.tgt.obj j, (A.map · |>.hom j)⟩

abbrev termHom {A B : Pencil ι (Λ.Family V)} (u : A.Hom B) (j : J) : (term A j).Hom (term B j) := ⟨u.src.hom j, u.tgt.hom j, fun i => congr($(u.comm i).hom j)⟩

theorem exists_near [IsHard (lin F)] (Λ : Mean l w) (late : Tendsto n l (hyperfilter ℕ)) {y x : ℕ → Model F ι} (ny : ∀ n, IsNormal (y n).1 (y n).2)
    (nx : ∀ n, IsNormal (x n).1 (x n).2) {A A' : ∀ j, Pencil ι (V j)} (size : ∀ j, (A j).size + (A' j).size = w j) (s : ∀ j, κ → (A j).Hom (A' j)) {G : J → ℝ}
    (bdd : G =O[⊤] w) (h : ∀ ε > 0, ∀ᶠ j in l, ∀ t : Pencil.Cut (s j) 1, (Angles.action F _).gain (x (n j)).1 (x (n j)).2 t.B'.map (t.u' 0).tgt -
      (Angles.action F _).gain (y (n j)).1 (y (n j)).2 t.B.map (t.u 0).tgt - G j ≤ ε * (t.B.size + t.B'.size)) (pos : 0 < δ) :
    ∃ ψ ψ' : κ → ℕ → F, (∀ᶠ n in hyperfilter ℕ, ∀ k i, ‖ψ k n * (y n).2 i - (x n).2 i * ψ' k n‖ ≤ δ) ∧
      Λ.lim (fun j => Model.corank ((x (n j)).1, Sum.elim (x (n j)).2 ((x (n j)).1 * ψ · (n j) * (y (n j)).1)) ((A' j).join (s j · |>.tgt))) < Λ.lim G + δ := by
  obtain ⟨K, _, _, π, onto, smul, lim⟩ := exists_hard_ultrapower F
  choose v inv using fun n => exists_inverses (x n).2
  obtain ⟨S, c, lies⟩ := exists_lies (fun n => (y n).1, fun n => (x n).1, fun i n => (y n).2 i, fun i n => (x n).2 i, fun i n => v n i)
  obtain ⟨u, inj, -⟩ := Site.exists_new ℕ c
  replace c := c.union (Set.countable_range u)
  have t := through (Λ := Λ) (V := V) (n := n) onto smul (fun x => (lim x).comp late) c
  have b (X : ∀ j, V j) (h : ∀ j, len (X j) ≤ (A j).size + (A' j).size) : Λ.isBdd V X := isBigO_of_between (isBigO_refl ..) (by simp) (by simpa [size] using h)
  have all (j) := And.intro (And.intro (len_nonneg (A j).src) (len_nonneg (A j).tgt)) (And.intro (len_nonneg (A' j).src) (len_nonneg (A' j).tgt))
  obtain ⟨b₁, b₂, b₃, b₄⟩ : Λ.isBdd V (A · |>.src) ∧ Λ.isBdd V (A · |>.tgt) ∧ Λ.isBdd V (A' · |>.src) ∧ Λ.isBdd V (A' · |>.tgt) := by
    and_intros <;> exact b _ fun j => by obtain ⟨⟨_, _⟩, _, _⟩ := all j; unfold Pencil.size; linarith
  let B : Pencil ι (Λ.Family V) := ⟨⟨_, b₁⟩, ⟨_, b₂⟩, fun i => ObjectProperty.homMk fun j => (A j).map i⟩
  let B' : Pencil ι (Λ.Family V) := ⟨⟨_, b₃⟩, ⟨_, b₄⟩, fun i => ObjectProperty.homMk fun j => (A' j).map i⟩
  let r (k) : B.Hom B' := ⟨ObjectProperty.homMk fun j => (s j k).src, ObjectProperty.homMk fun j => (s j k).tgt, fun i => hom_ext fun j => (s j k).comm i⟩
  obtain ⟨ψ, ψ', near, le⟩ := t.exists_near (s := r) (c := Λ.lim G) c ((Set.infinite_range_of_injective inj).mono Set.subset_union_right) (lies.mono Set.subset_union_left)
    (funext (ny · |>.1)) (fun i => funext (ny · |>.2 i)) (funext (nx · |>.1)) (fun i => funext (nx · |>.2 i)) (fun i => funext fun n => by simpa using inv n i) (fun t => by
      rw [← sub_nonpos, Action.gain, Action.gain, rankMod, rankMod, rank_eq, rank_eq, ← map_sub, ← map_sub]
      refine Λ.nonpos (((rank_isBigO _).sub (rank_isBigO _)).sub bdd) ((IsBigO.add t.B.src.2 t.B.tgt.2).add (IsBigO.add t.B'.src.2 t.B'.tgt.2)) fun ε p =>
        (h ε p).mono fun j h => ?_
      simp only [Pi.sub_apply, rankMod_hom, mat_hom]
      exact h ⟨term t.B j, term t.B' j, fun k => termHom (t.t k) j, fun l => termHom (t.u l) j, fun l => termHom (t.u' l) j,
        fun k l => (Λ.eval V j).congr_map (t.comm k l)⟩) (half_pos pos)
  refine ⟨ψ, ψ', eventually_all.2 fun k => eventually_all.2 fun i => (lim _).eventually_le_const ((near k i).trans_lt (half_lt_self pos)), lt_of_le_of_lt (le_of_eq_of_le ?_ le) (by linarith)⟩
  rw [rank_biprod_desc, rankMod, rank_eq, rank_eq, rank_eq, ← map_add, ← map_sub]
  refine congrArg _ (funext fun j => ?_)
  simp only [Pi.sub_apply, Pi.add_apply, rankMod_hom, mat_hom, Model.corank_join, rank_biprod_desc, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, (nx _).1, (nx _).2]
  exact congrArg (· - _) (.symm ((rank_tens (𝟙 (A' j).tgt) (x (n j)).1).trans (by rw [rank_id])))

end Mean

theorem Pencil.size_nonneg {C : Type*} [Category C] [Abelian C] [SemiLength C] (A : Pencil ι C) : 0 ≤ A.size := add_nonneg (len_nonneg _) (len_nonneg _)

namespace ExplicitWith

variable (h : ExplicitWith F 1 g)
include h

theorem exists_gain (pos : 0 < δ) : ∃ y : Model F ι, IsNormal y.1 y.2 ∧ ∀ j (B : Pencil ι (V j)) {X} (u : Fin 1 → (X ⟶ B.tgt)),
    |(action F _).gain y.1 y.2 B.map (u 0) - B.gain (g j) (biproduct.desc u)| ≤ δ * B.size := by
  obtain ⟨z, near⟩ := h.2 _ (half_pos pos)
  obtain ⟨y, n, same⟩ := z.exists_normal V
  refine ⟨y, n, fun j B X u => ?_⟩
  have := (n.gain_desc B u).symm
  have l : (B.quot (biproduct.desc u)).size ≤ B.size := add_le_add le_rfl (len_le_of_epi (cokernel.π _))
  simp only [this, Pencil.gain, one_mul, same, abs_le] at near ⊢
  constructor <;> nlinarith [near j B, near j (B.quot (biproduct.desc u))]

theorem gain_mem (j) (B : Pencil ι (V j)) {X} (u : Fin 1 → (X ⟶ B.tgt)) : 0 ≤ B.gain (g j) (biproduct.desc u) ∧ B.gain (g j) (biproduct.desc u) ≤ len X := by
  constructor <;> refine le_of_forall_pos_lt_add fun η pos => ?_ <;> obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt pos B.size <;> obtain ⟨y, -, near⟩ := h.exists_gain pos
  · linarith [abs_le.1 (near j B u), show 0 ≤ (action F _).gain y.1 y.2 B.map (u 0) from rank_nonneg _]
  · linarith [abs_le.1 (near j B u), show (action F _).gain y.1 y.2 B.map (u 0) ≤ _ from (rank_le_src _).trans_eq (len_obj (acts j).T.toFunctor X)]

theorem exists_generic [IsHard (lin F)] (h' : ExplicitWith F 1 g') (pos : 0 < η) : ∃ z : Model F (ι ⊕ κ), ∀ j (A A' : Pencil ι (V j)) (s : κ → A.Hom A'),
    (∃ e : Pencil.Cut s 1, z.corank (A'.join (s · |>.tgt)) ≤ e.value (g j) (g' j) + η * (A.size + A'.size)) ∧
    ∀ e : Pencil.Cut s 1, e.value (g j) (g' j) ≤ z.corank (A'.join (s · |>.tgt)) + η * (e.B.size + e.B'.size) := by
  by_contra bad
  let Lower (z : Model F (ι ⊕ κ)) := ∀ j (A A' : Pencil ι (V j)) (s : κ → A.Hom A') (e : Pencil.Cut s 1),
    e.value (g j) (g' j) ≤ z.corank (A'.join (s · |>.tgt)) + η * (e.B.size + e.B'.size)
  have ne {j} {A A' : Pencil ι (V j)} (s : κ → A.Hom A') : Nonempty (Pencil.Cut s 1) := ⟨A, A', s, fun _ => ⟨𝟙 _, 𝟙 _, by simp⟩, fun _ => ⟨𝟙 _, 𝟙 _, by simp⟩, by simp⟩
  have bound {j} {A A' : Pencil ι (V j)} {s : κ → A.Hom A'} (e : Pencil.Cut s 1) : -(A.size + A'.size) ≤ e.value (g j) (g' j) ∧ e.value (g j) (g' j) ≤ len A'.tgt := by
    have := A'.size_nonneg; unfold Pencil.Cut.value Pencil.size at *
    constructor <;> linarith [h.gain_mem j e.B (e.u · |>.tgt), h'.gain_mem j e.B' (e.u' · |>.tgt), len_nonneg A.src]
  have tgt {j} (A A' : Pencil ι (V j)) : len A'.tgt ≤ A.size + A'.size := le_add_of_nonneg_of_le A.size_nonneg (le_add_of_nonneg_left (len_nonneg _))
  obtain ⟨I, n, j, A, A', s, large, all⟩ : ∃ (I : Type 1) (n : I → ℕ) (j : I → J) (A A' : ∀ i, Pencil ι (V (j i))) (s : ∀ i, κ → (A i).Hom (A' i)),
      (∀ i, 0 < (A i).size + (A' i).size) ∧ ∀ (P : ∀ j (A A' : Pencil ι (V j)), (κ → A.Hom A') → Prop) m,
        (∀ i, n i = m → P _ _ _ (s i)) → ∀ j (A A' : Pencil ι (V j)) s, 0 < A.size + A'.size → P j A A' s :=
    ⟨ℕ × Σ j, Σ A A' : Pencil ι (V j), {_s : κ → A.Hom A' // 0 < A.size + A'.size}, (·.1), (·.2.1), (·.2.2.1), (·.2.2.2.1), (·.2.2.2.2.1), (·.2.2.2.2.2),
      fun _ m h j A A' s p => h ⟨m, j, A, A', s, p⟩ rfl⟩
  let w (i) := (A i).size + (A' i).size
  let G (i) := ⨆ e : Pencil.Cut (s i) 1, e.value (g _) (g' _)
  let cor (z : ℕ → Model F (ι ⊕ κ)) (i) := (z (n i)).corank ((A' i).join (s i · |>.tgt))
  have le (i) (e : Pencil.Cut (s i) 1) : e.value (g _) (g' _) ≤ G i := le_ciSup (f := fun e : Pencil.Cut (s i) 1 => e.value _ _) ⟨_, Set.forall_mem_range.2 (bound · |>.2)⟩ e
  have bdd : G =O[⊤] w := .of_norm_le fun i => abs_le.2 ⟨(bound _).1.trans (le i (ne _).some), ciSup_le fun e => (bound e).2.trans (tgt ..)⟩
  obtain ⟨Λ, fails⟩ := exists_mean (w := w) (l := comap n (hyperfilter ℕ)) large (H := (fun z => cor z - G - (η / 2) • w) '' {z | ∀ᶠ m in hyperfilter ℕ, Lower (z m)})
    (by
      rintro _ ⟨y, p, rfl⟩ _ ⟨x, q, rfl⟩ a b a0 b0 sum
      obtain rfl := eq_sub_of_add_eq' sum
      choose z mix using fun m => (y m).exists_mix V (x m) a0 (by linarith)
      exact ⟨z, (p.and q).mono fun m h j A A' s e => by rw [mix]; linear_combination a * h.1 j A A' s e + (1 - a) * h.2 j A A' s e, by ext; simp [cor, mix]; ring⟩)
    ⟨_, fun _ => (1, 0), .of_forall fun _ j A A' s e => le_add_of_le_of_nonneg (by simpa [Model.corank] using (bound e).2)
      (mul_nonneg pos.le (add_nonneg e.B.size_nonneg e.B'.size_nonneg)), rfl⟩
    (Set.forall_mem_image.2 fun z _ => ((IsBigO.of_norm_le (f := cor z) fun i => (Model.abs_corank_le ..).trans (tgt (A i) (A' i))).sub bdd).sub (isBigO_const_mul_self ..))
    (Set.forall_mem_image.2 fun z low good => by
      obtain ⟨m, low, good⟩ := (Eventually.and low (eventually_comap.1 good)).exists
      refine bad ⟨z m, fun k B B' t => ⟨?_, low k B B' t⟩⟩
      obtain zero | p := (add_nonneg B.size_nonneg B'.size_nonneg).eq_or_lt
      · obtain ⟨e⟩ := ne t
        exact ⟨e, by rw [← zero]; linarith [bound e, tgt B B', abs_le.1 ((z m).abs_corank_le (B'.join (t · |>.tgt)))]⟩
      revert k; refine all _ m fun i e => ?_
      refine (exists_lt_of_lt_ciSup (sub_lt_self (G i) (mul_pos (half_pos pos) (large i)))).imp fun _ lt => ?_
      have := good i e
      simp [cor, e, w] at this; linarith)
  have δ0 (m : ℕ) : (0 : ℝ) < 1 / (m + 1) := by positivity
  have small {ε : ℝ} (p : 0 < ε) : ∀ᶠ m : ℕ in hyperfilter ℕ, 1 / (m + 1) ≤ ε := Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p)
  choose y ny hy using fun m => h.exists_gain (δ0 m)
  choose x nx hx using fun m => h'.exists_gain (δ0 m)
  have value {ε : ℝ} (p : 0 < ε) : ∀ᶠ m in hyperfilter ℕ, ∀ j (A A' : Pencil ι (V j)) (s : κ → A.Hom A') (e : Pencil.Cut s 1),
      |(action F _).gain (x m).1 (x m).2 e.B'.map (e.u' 0).tgt - (action F _).gain (y m).1 (y m).2 e.B.map (e.u 0).tgt - e.value (g j) (g' j)| ≤
        ε * (e.B.size + e.B'.size) := (small p).mono fun m l j A A' s e => by
    rw [abs_le, Pencil.Cut.value]
    constructor <;> linarith [abs_le.1 (hy m j e.B (e.u · |>.tgt)), abs_le.1 (hx m j e.B' (e.u' · |>.tgt)), mul_le_mul_of_nonneg_right l (add_nonneg e.B.size_nonneg e.B'.size_nonneg)]
  obtain ⟨δ, δ0, few⟩ := exists_pos_mul_lt (half_pos pos) (Fintype.card κ * Fintype.card ι)
  obtain ⟨ψ, ψ', near, good⟩ := Λ.exists_near (V := fun i => V (j i)) tendsto_comap ny nx (fun _ => rfl) s bdd
    (fun ε p => (tendsto_comap.eventually (value p)).mono fun i h e => by linarith [abs_le.1 (h _ _ _ _ e), le i e]) (lt_min δ0 (mul_pos (half_pos pos) Λ.pos))
  have := fails _ ⟨fun m => ((x m).1, Sum.elim (x m).2 ((x m).1 * ψ · m * (y m).1)), (near.and (value (half_pos pos))).mono fun m ⟨near, value⟩ j A A' s e => by
    have easy := (action F (V j)).gain_le (e := (y m).1) (y := (y m).2) (f := ((x m).1 * ψ · m * (y m).1)) (ψ' · m) (nx m).2 (by simp [← mul_assoc, (nx m).1])
      (by simp [mul_assoc, (ny m).1]) e
    have b0 := add_nonneg e.B.size_nonneg e.B'.size_nonneg
    replace easy := easy.trans (add_le_add le_rfl (Finset.sum_le_sum fun k _ => Finset.sum_le_sum (g := fun _ => δ * (e.B.size + e.B'.size)) fun i _ => by
      rw [rank_tens]
      refine mul_le_mul (le_trans (le_of_eq ?_) ((GaussianFoundations.Laurent.rank_mul_le_right (x m).1 _).trans (le_min_iff.1 (near k i)).1)) ?_ (rank_nonneg _) δ0.le
      · rw [mul_sub, ← mul_assoc _ ((x m).2 i), (nx m).2]; simp [mul_assoc, (ny m).2]
      · exact (rank_le_src _).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (len_nonneg _)) e.B'.size_nonneg)))
    simp only [Model.corank_join, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, (nx m).1, (nx m).2]
    simp at easy; linarith [abs_le.1 (value j A A' s e), mul_le_mul_of_nonneg_right few.le b0], rfl⟩
  simp only [map_sub, map_smul, smul_eq_mul, cor] at this
  linarith [min_le_right δ (η / 2 * Λ.lim w)]

end ExplicitWith

end FormsAsCovers.Hall.Angles
