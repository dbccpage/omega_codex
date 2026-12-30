import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GraphAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Skoda

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Bridge
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (irreg)
open scoped Grand.GradedComplexes ModuleCat.Algebra

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {β : Bridge A} {F Y : 𝔸.Mod R} {T : 𝔸.Mod R → ℝ} {w e γ : ℝ}
  {V V' : Big.{1}} {Θ : (β.far.cls R).prop.FullSubcategory ⥤ V.V} {X X' : Ops (Sym A) (Spaces R)}

variable {b b' : β.ApproximatingLocalClass T w} {U W : Spaces R} {p : U ⟶ X.obj} {p' : U ⟶ X'.obj}

namespace ApproximatingLocalClass.End
variable (E : b.End e X)

instance (n) : IsIso (β.cross b.D.h n E.F.1) := isIso_cross E.F.2.inv b.eq n

theorem far : (β.far.rule R).Regular E.F.1 e :=
  Support.regular E.F.2.2 ⟨(angles E.F.2.inv b.eq _).2.2 E.narrow.1, (angles E.F.2.inv b.eq _).1.2 E.narrow.2⟩ fun n m => by
    simpa only [irreg_eq, side, homologyLength_far_eq E.F.2.inv b.eq] using E.near.reg n m

theorem le_rank (k : U ⟶ X.obj) : len ((β.far.rule R).A.obj E.F.1) - rank (k ≫ E.fst) ≤ len X.obj - rank k + e := by
  rw [← Category.assoc, rank_comp_mono]
  linarith [E.near.fst_le, rank_sylvester k E.near.fst, len_congr (asIso (β.cross b.D.h (r + 1) E.F.1))]

theorem rank_le (E' : b'.End e X') {Z} (m : U ⟶ Z) {k l : W ⟶ U} (u : k ≫ p ≫ X.e .row = l ≫ p) (v : k ≫ p' ≫ X'.e .row = l ≫ p') (q : Z ⟶ _)
    (fac : m ≫ q = p ≫ E.snd) (le : ∀ {W} (k : W ⟶ U), k ≫ p ≫ E.snd = 0 → rank (k ≫ m) ≤ rank (k ≫ p' ≫ E'.snd)) :
    rank m + rank k ≤ len ((β.far.rule R).B.obj E.F.1) + len U + isoError p + e := by
  obtain ⟨_, i, z, a⟩ : ∃ (K : _) (i : K ⟶ W), i ≫ k ≫ p ≫ E.snd = 0 ∧ rank ((k ≫ m) ≫ q) = rank (k ≫ m) - rank (i ≫ k ≫ m) :=
    ⟨_, _, by rw [← fac, ← Category.assoc k]; exact kernel.condition _, rank_comp_eq ..⟩
  replace le := le (i ≫ k) (by simpa using z)
  have f := rank_frobenius (i ≫ k ≫ p) (X.e .row) E.snd
  simp only [Category.assoc, reassoc_of% E.near.row, z] at f
  rw [u, rank_comp_mono E.near.snd, RamanujanBound.rank_zero, ← Category.assoc] at f
  rw [show (i ≫ k) ≫ p' ≫ E'.snd = (i ≫ l) ≫ p' ≫ E'.snd by simp [← reassoc_of% v, reassoc_of% E'.near.row], Category.assoc] at le
  linarith [rank_comp_le_left (i ≫ l) (p' ≫ E'.snd), rank_sylvester (i ≫ l) p, rank_sylvester k m, rank_le_tgt ((k ≫ m) ≫ q), isoError_eq p, rank_le_tgt p, E.near.inj]

variable (h : IsHeart T w Θ) {O : (β.far.cls R).prop.FullSubcategory} (f : O ⟶ b.toFar.obj E.F) {v : U ⟶ (β.far.rule R).A.obj O.1}
  (fac : v ≫ (β.far.rule R).A.map f.hom = p ≫ E.fst)
include h fac

theorem len_coker_le : len (cokernel (Θ.map f)) ≤ graphActionConstant r * (len X.obj - rank p + 2 * e) := (h.coker f).trans_le <| Class.corank_le E.F.2.far fun Q z => by
  have := (β.far.rule R).pos
  refine (E.far.quot_le h.1 Q (v := p ≫ E.fst) (by simp [← fac, ← GrMod.comp_app, ← cohMap_comp, z])).trans ?_
  grw [E.le_rank, ← (le_rule_const_mul (R := R) β.far (by linarith [rank_le_tgt p, E.near.nonneg])).2.1]; linarith

theorem isoError_le (spans : (β.far.cls R).Spans _ v) (onto : len X.obj - rank p ≤ 3 * e)
    (width : reach (v ≫ (β.far.rule R).act O.1 ·) - len ((β.far.rule R).B.obj E.F.1) ≤ 5 * e) : isoError (Θ.map f) ≤ 20 * graphActionConstant r * e := by
  have := (β.far.rule R).pos; have : 0 ≤ graphActionConstant r := sq_nonneg _
  have c := E.len_coker_le h f fac
  have l := (h.len_eq O).trans_le (Class.corank_le O.2 fun Q _ => E.far.ν_quot_le h.1 f.hom O.2 spans Q)
  grw [fac, E.le_rank, onto, width] at l; grw [onto, len_cokernel] at c
  obtain ⟨-, t₂, t₃⟩ := le_rule_const_mul (R := R) β.far E.near.nonneg
  linarith only [isoError_eq (Θ.map f), c, l, t₂, t₃, show (β.far.rule R).ν (β.low T w) E.F.1 ≤ _ from h.le_len (b.toFar.obj E.F)]

end ApproximatingLocalClass.End

variable (β) in
theorem exists_length : ∃ n, ∀ x : B, ∃ (ι : Type) (_ : Fintype ι) (i : ι → Arrows β.charts), (∀ k, (i k).1.2.length ≤ n) ∧
    ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {T : 𝔸.Mod R → ℝ} {w} {b : β.ApproximatingLocalClass T w} {e X} (E : b.End e X),
      E.fst ≫ (coh 0 E.F.1).act _ _ x = (∑ k, wordOp X.e (i k).1) ≫ E.snd := by
  by_cases nef : β.h ∈ A.nef
  swap; exact ⟨0, fun _ => ⟨Empty, inferInstance, nofun, nofun, fun {_ _ _ _ _ _ b} => (nef (b.eq ▸ b.D.ample.nef)).elim⟩⟩
  obtain ⟨n, key⟩ := exists_arrows β.charts ((r + 1) • β.h) ((numbers r).b • β.h) (fun c m g k => by
    rw [add_comm c.u.g, ← add_assoc]
    have d := (((β.small c m).smul c.n.cast_nonneg).congr (b := c.n • c.u.g)).of_le nef ((mul_inv_le_iff₀ huge_pos).2 ((β.few c m).trans (one_mul _).ge))
    exact fun _ => c.skoda (by convert add_mem (add_mem (nef_sub nef (show r + 2 ≤ (numbers r).b by have := (numbers r).wide; omega)) k) d.2 using 1; module))
    (pow_mem β.mem (numbers r).b)
  refine ⟨n, fun x => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, DirectSum.decompose 𝒜 x ((numbers r).b • β.far.h - (r + 1) • β.far.h) = y := ⟨_, rfl⟩
  obtain ⟨ι, _, i, le, eq⟩ := key (y * (β.y ^ (r + 1)).x) (by convert SetLike.mul_mem_graded y.2 (β.y ^ (r + 1)).mem using 2; simp only [β.eq, Grand.GradedComplexes.pow_g]; module)
  refine ⟨ι, inferInstance, i, le, fun {R _ _ _ _ _ b _ X} E => ?_⟩
  replace eq := eq R E.F.1 E.F.2.inv
  rw [Grand.GradedComplexes.pow_g, ← smul_add, ← β.eq, ← b.eq] at eq
  rw [← GrMod.act_decompose, hy, Category.assoc, cross, GrMod.act_comp _ (by simpa [β.eq, b.eq] using (β.y ^ (r + 1)).mem), eq]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun k _ => (E.near.word_assoc ⟨_, fun f m => .inr ((i k).2 f m)⟩ _).symm

variable (β) in
def length : ℕ := β.exists_length.choose

theorem exists_roof_isoError_le (h : IsHeart T w Θ) (E : b.End e X) (E' : b'.End e X') (pos : 0 < e) (tie : Tied β.charts β.length X.e X'.e p p' e) :
    ∃ (W : _) (k : W ⟶ U) (O : _) (v : _) (f : O ⟶ b.toFar.obj E.F) (f' : O ⟶ b'.toFar.obj E'.F), len U ≤ rank k + 2 * e ∧
      v ≫ (β.far.rule R).A.map f.hom = (k ≫ p) ≫ E.fst ∧ v ≫ (β.far.rule R).A.map f'.hom = (k ≫ p') ≫ E'.fst ∧
      isoError (Θ.map f) ≤ 20 * graphActionConstant r * e ∧ isoError (Θ.map f') ≤ 20 * graphActionConstant r * e := by
  obtain ⟨m, hm⟩ : ∃ m, m = biprod.lift (p ≫ E.snd) (p' ≫ E'.snd) := ⟨_, rfl⟩
  obtain ⟨c, ⟨big, small⟩, kill⟩ := Wild.exists_corner (η := e) (.mk' (fun x : B => biprod.lift (p ≫ E.fst ≫ (coh 0 E.F.1).act _ _ x)
    (p' ≫ E'.fst ≫ (coh 0 E'.F.1).act _ _ x) ≫ cokernel.π m) fun _ _ => by rw [← Preadditive.add_comp]; congr 1; apply biprod.hom_ext <;> simp) (fun x => by
      obtain ⟨ι, _, i, le, eq⟩ := β.exists_length.choose_spec x
      obtain ⟨W, k, l, u, v, big⟩ := exists_keep p p' (∑ k, wordOp X.e (i k).1) (∑ k, wordOp X'.e (i k).1)
      rw [AddMonoidHom.mk'_apply, eq E, eq E']
      refine (le_sub_iff_add_le'.2 (rank_add_rank_le (f := k) ?_)).trans (by linarith only [big, tie.arrows i le])
      rw [← Category.assoc, show k ≫ _ = l ≫ m by apply biprod.hom_ext <;> simp [hm, reassoc_of% u, reassoc_of% v]]; simp) pos
  have := c.mono; have := c.epi
  obtain ⟨Q, v, spans, e₁, e₂, width⟩ := Scene.exists_graph (s := (β.far.rule R).toScene) ((c.k ≫ p) ≫ E.fst) ((c.k ≫ p') ≫ E'.fst) E.F.2.far E'.F.2.far
  replace width : reach (v ≫ (β.far.rule R).act _ ·) ≤ rank m + 2 * e := width.trans_le <| by
    refine (le_sub_iff_add_le.2 (reach_add_rank (cokernel.π m ≫ c.q) ?_)).trans (by rw [rank_of_epi (_ ≫ c.q)]; linarith only [small, len_cokernel m])
    rintro ⟨⟨x, _ | ⟨f, l⟩⟩, mem⟩
    exacts [by simpa [biprod.lift_eq, arrowOp, fracs] using kill x, (β.none ▸ mem f (by simp) : f.1 ∈ (∅ : Set _)).elim]
  obtain ⟨W, k, l, u, u', keep⟩ := exists_keep p p' (X.e .row) (X'.e .row)
  rw [← rank_of_mono c.k] at big
  have onto {Z} (q : U ⟶ Z) (l : isoError q ≤ e) : len Z - rank (c.k ≫ q) ≤ 3 * e := by linarith only [l, big, rank_sylvester c.k q, isoError_eq q, rank_le_src q]
  have r₁ := E.rank_le E' m u u' biprod.fst (by simp [hm]) fun k z =>
    (congrArg rank (show _ = _ ≫ biprod.inr by apply biprod.hom_ext <;> simp [hm, z])).trans_le (rank_comp_le_left (k ≫ p' ≫ E'.snd) _)
  have r₂ := E'.rank_le E m u' u biprod.snd (by simp [hm]) fun k z =>
    (congrArg rank (show _ = _ ≫ biprod.inl by apply biprod.hom_ext <;> simp [hm, z])).trans_le (rank_comp_le_left (k ≫ p ≫ E.snd) _)
  exact ⟨_, c.k, ⟨_, Q.sub⟩, v, ObjectProperty.homMk (Q.i ≫ biprod.fst), ObjectProperty.homMk (Q.i ≫ biprod.snd), by linarith only [big], e₁, e₂,
    E.isoError_le h _ e₁ spans (onto p tie.1) (by linarith only [width, r₁, keep, tie.1, tie.row]),
    E'.isoError_le h _ e₂ spans (onto p' tie.2) (by linarith only [width, r₂, keep, tie.2, tie.row])⟩

theorem exists_ends (h : IsHeart T w Θ) (o : b.Over Θ) (o' : b'.Over Θ) (E : b.End e X) (E' : b'.End e X') (pos : 0 < e)
    (tie : Tied β.charts β.length X.e X'.e p p' e) : ∃ (Z : V.V) (q : Z ⟶ _) (q' : Z ⟶ _), isoError q ≤ 40 * graphActionConstant r * e ∧ isoError q' ≤ 40 * graphActionConstant r * e ∧
      ∀ {P P'} (x y : P ⟶ X) (x' y' : P' ⟶ X'), isoError x.f ≤ e → isoError x'.f ≤ e → Keeps p p' x.f y.f x'.f y'.f e → Keeps q q' (o.H.map ((pencil _).map x))
        (o.H.map ((pencil _).map y)) (o'.H.map ((pencil _).map x')) (o'.H.map ((pencil _).map y')) (144 * graphActionConstant r * e) := by
  obtain ⟨⟨W, k, O, v, f, f', big, e₁, e₂, l₁, l₂⟩, ⟨α, l₃, c⟩, α', l₄, c'⟩ := And.intro (exists_roof_isoError_le h E E' pos tie) (And.intro (E.exists_map h o) (E'.exists_map h o'))
  have t0 : 0 ≤ graphActionConstant r := sq_nonneg _
  have more : 15 * graphActionConstant r * e ≤ 20 * graphActionConstant r * e := by gcongr; norm_num
  obtain ⟨Z, q, q', m₁, m₂, last⟩ := exists_chain l₁ l₂ (l₃.trans more) (l₄.trans more)
  refine ⟨Z, q, q', by linarith only [m₁], by linarith only [m₂], fun x z x' z' i i' ⟨U₀, k₀, n₀, m, m', a₁, a₂, a₃, a₄, big₀⟩ => ?_⟩
  obtain ⟨U₁, k₁, n₁, u₁, big₁⟩ := exists_pull k₀ k
  obtain ⟨U₂, k₂, n₂, u₂, big₂⟩ := exists_pull (k₁ ≫ n₀) k
  obtain ⟨Q, y, spans, y₁, y₂, -⟩ := Scene.exists_graph (s := (β.far.rule R).toScene) (k₂ ≫ n₁ ≫ v) (n₂ ≫ v) O.2 O.2
  let g : ⟨_, Q.sub⟩ ⟶ O := ObjectProperty.homMk (Q.i ≫ biprod.fst); let g' : ⟨_, Q.sub⟩ ⟶ O := ObjectProperty.homMk (Q.i ≫ biprod.snd)
  have fac {F Z} {f : O ⟶ F} {p : U ⟶ Z} {φ} (e : v ≫ (β.far.rule R).A.map f.hom = (k ≫ p) ≫ φ) :
      y ≫ (β.far.rule R).A.map (g.hom ≫ f.hom) = (k₂ ≫ k₁ ≫ k₀ ≫ p) ≫ φ ∧ y ≫ (β.far.rule R).A.map (g'.hom ≫ f.hom) = (k₂ ≫ k₁ ≫ n₀ ≫ p) ≫ φ := by
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc y, ← Category.assoc y]
    exact ⟨(y₁ =≫ _).trans (by simp only [Category.assoc, e, reassoc_of% u₁]), (y₂ =≫ _).trans (by simp only [Category.assoc, e, reassoc_of% u₂])⟩
  replace c := c x z (k₂ ≫ k₁ ≫ m) (g ≫ f) (g' ≫ f) i spans ((fac e₁).1.trans (by simp only [a₁, Category.assoc])) ((fac e₁).2.trans (by simp only [a₂, Category.assoc]))
  replace c' := c' x' z' (k₂ ≫ k₁ ≫ m') (g ≫ f') (g' ≫ f') i' spans ((fac e₂).1.trans (by simp only [a₃, Category.assoc]))
    ((fac e₂).2.trans (by simp only [a₄, Category.assoc]))
  have onto := E.len_coker_le h (g ≫ f) (fac e₁).1
  simp only [Θ.map_comp] at c c'
  refine (last c c').mono ?_
  rw [len_cokernel, Θ.map_comp] at onto; rw [len_cokernel]
  grw [rank_le_tgt (_ ≫ _), len_cokernel] at big₁ big₂
  have l : len X.obj - rank (k₂ ≫ k₁ ≫ k₀ ≫ p) ≤ 6 * e := by
    linarith only [big, big₀, big₁, big₂, rank_sylvester k₀ p, rank_sylvester k₁ (k₀ ≫ p), rank_sylvester k₂ (k₁ ≫ k₀ ≫ p), isoError_eq p, rank_le_src p, tie.1]
  linarith only [onto, mul_le_mul_of_nonneg_left l t0]

theorem exists_related_lifts (test : β.far.IsTest T) (small : w ∈ Set.Icc 0 (huge r)⁻¹) (pos : 0 < γ) (x : b.Holds X.e γ) (x' : b'.Holds X'.e γ)
    (tie : Tied β.charts β.length X.e X'.e p p' γ) : ∃ (V : Big.{1}) (H H' : Ops (Sym A) (Spaces R) ⥤ V.V), Lifts H (b.D.length b.t) ∧ Lifts H' (b'.D.length b'.t) ∧
      ∃ (Z : V.V) (q : Z ⟶ H.obj X) (q' : Z ⟶ H'.obj X'), isoError q ≤ huge r * γ ∧ isoError q' ≤ huge r * γ ∧
        ∀ {P P'} (f g : P ⟶ X) (f' g' : P' ⟶ X'), isoError f.f ≤ γ → isoError f'.f ≤ γ → Keeps p p' f.f g.f f'.f g'.f γ →
          Keeps q q' (H.map f) (H.map g) (H'.map f') (H'.map g') (huge r * γ) := by
  obtain ⟨V, Θ, add, coker⟩ := (isTest_low test small).exists_heart
  have h : IsHeart T w Θ := ⟨isTest_low test small, small.1, add, coker⟩
  obtain ⟨V₁, J₁, ⟨o⟩⟩ := b.exists_over h
  obtain ⟨V₂, J₂, ⟨o'⟩⟩ := b'.exists_over (h.map J₁)
  have c0 := C_pos (r := r); have one := (β.far.window R).one_le
  have l : γ ≤ 3 * (numbers r).C ^ 3 * γ := le_mul_of_one_le_left pos.le (by linarith [one_le_pow₀ (n := 3) one])
  obtain ⟨Z, q, q', l₁, l₂, l₃⟩ := exists_ends ((h.map J₁).map J₂) (o.map J₂) o' (x.nonempty small.1).some (x'.nonempty small.1).some (by positivity)
    ⟨tie.1.trans l, tie.2.trans l, tie.3.trans l, fun i k => (tie.4 i k).trans l⟩
  have big : 432 * graphActionConstant r * (numbers r).C ^ 3 ≤ huge r := by
    grw [← le_huge (n := 6), graphActionConstant]; linarith only [mul_le_mul_of_nonneg_right (numbers r).big.1 (pow_pos c0 5).le, pow_pos c0 5]
  have t0 : 0 ≤ graphActionConstant r := sq_nonneg _
  have u := mul_le_mul_of_nonneg_right big pos.le; have v : 0 ≤ graphActionConstant r * (numbers r).C ^ 3 * γ := by positivity
  refine ⟨V₂, _, _, (Rule.isSylvester (s := b.D.rule R) b.test.cls).lifts_comp (o.map J₂).lifts (pencil _),
    (Rule.isSylvester (s := b'.D.rule R) b'.test.cls).lifts_comp o'.lifts (pencil _), Z, q, q', l₁.trans (by linarith only [u, v]), l₂.trans (by linarith only [u, v]),
    fun f g f' g' i i' k => (l₃ f g f' g' (i.trans l) (i'.trans l) (k.mono l)).mono (by linarith only [u])⟩

end FormsAsCovers.Summit.Far.Lift.Bridge
