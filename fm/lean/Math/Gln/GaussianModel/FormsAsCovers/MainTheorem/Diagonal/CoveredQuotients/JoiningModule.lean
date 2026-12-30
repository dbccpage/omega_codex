import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.EnlargedValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.WideModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankEnvelope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Rounding

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal.SheafComparison

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Grand.Limit Matrix Finset Tests.Filtration
open Robustness.Values hiding sp
open Weak (Rows ample)
open RamanujanBound (GrMod)
open Products (GradedSubmodules)
open Products.Rough (ex dm Finite' HasLengths ex_map ex_eq ex_of_le ex_mono ex_map_le ex_triangle)
open GenericFibreTheory.Rational (Spaces)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)
open Summit.Near.Second (WildTensorProduct)
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Submodule (span subset_span)

variable {P S K L : Type} [Divisors P] [Ring S] [OpField K] [OpField L] {d k : ℕ} {H : (convex P).Convex} {h : Deg H} {η : ℝ}

section
variable {F : Tests.Filtration (convex P) d S} {M N : GrMod (F.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} [HasLengths M] [HasLengths N]

variable (M) in
abbrev sp : GrMod (F.deg H) (Spaces Lᵐᵒᵖ) := Rate.Fast.toSpaces.obj ⟨M, fun _ => Rk.ne_top _ _⟩

theorem len_eq (a) : RamanujanBound.len ((sp M).obj a) = dm (⊤ : Submodule Lᵐᵒᵖ (M.obj a)) := Rate.Fast.len_toSpaces ..

theorem rank_eq (a b x) : RamanujanBound.rank ((sp M).act a b x) = dm (M.act a b x).hom.range :=
  (Language.Thick.rank_eq_erank _ (M.act a b x) (.refl _)).trans (congrArg _ (Robustness.Sub.erank_eq _))

theorem close_of_hom (f : M ⟶ N) (z : 0 ≤ η) (l : ∀ n ∈ Icc 1 k, dm (⊤ : Submodule Lᵐᵒᵖ (M.obj (n • h))) ≤ dm (⊤ : Submodule Lᵐᵒᵖ (N.obj (n • h))) + η ∧
    ex ⊤ (f.app (n • h)).hom.range ≤ η) : Close h k (3 * η) (sp M) (sp N) := .hom (Rate.Fast.toSpaces.map ⟨f⟩) (by positivity) fun n m => by
  have := l n m
  rw [ex_of_le (le_top (a := (f.app (n • h)).hom.range))] at this
  rw [RamanujanBound.isoError_eq, len_eq, len_eq, show RamanujanBound.rank _ = dm (f.app (n • h)).hom.range from (Rate.Fast.rank_toSpaces ..).trans (congrArg _ (Robustness.Sub.erank_eq _))]
  linarith

theorem close_of_sub (T : GradedSubmodules M) (f : M ⟶ N) (z : 0 ≤ η) (l : ∀ n ∈ Icc 1 k, dm (T.1 (n • h)) ≤ dm (⊤ : Submodule Lᵐᵒᵖ (N.obj (n • h))) + η ∧
    ex ⊤ ((T.1 (n • h)).map (f.app (n • h)).hom) ≤ η) : have : HasLengths (GradedSubmodules.mod T) := fun a => inferInstanceAs (Finite' L (T.1 a))
      Close h k (3 * η) (sp (GradedSubmodules.mod T)) (sp N) := by
  intro _
  refine close_of_hom (GradedSubmodules.incl T ≫ f) z fun n m => ?_
  have := l n m
  rw [← (T.1 (n • h)).range_subtype, ← LinearMap.range_comp, LinearMap.range_eq_map (T.1 (n • h)).subtype, Products.Rough.length_map_of_injective Subtype.val_injective] at this
  exact this

theorem close_of_rel [F.IsWhole] {M N : GrMod (F.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} (_ : HasLengths M) (_ : HasLengths N) (ρ : ∀ a, Submodule Lᵐᵒᵖ (M.obj a × N.obj a)) (z : 0 ≤ η)
    (am : ∀ {n : ℕ}, 0 < n → ample H (n • h))
    (mem : ∀ ⦃a b : Deg H⦄ ⦃s⦄, ample H a → ample H b → s ∈ F.sec ↑(b - a) → ρ a ≤ (ρ b).comap ((pair M N).act a b (F.of (b - a) s)).hom)
    (l : ∀ n ∈ Icc 1 k, letI a := n • h; (dm (ρ a) ≤ dm (⊤ : Submodule Lᵐᵒᵖ (M.obj a)) + η ∧ ex ⊤ ((ρ a).map (.fst ..)) ≤ η) ∧
      dm (ρ a) ≤ dm (⊤ : Submodule Lᵐᵒᵖ (N.obj a)) + η ∧ ex ⊤ ((ρ a).map (.snd ..)) ≤ η) : Close h k (3 * η + 3 * η) (sp M) (sp N) := by
  let T : GradedSubmodules (pair M N) := ⟨fun a => ⨅ (b) (_ : ample H b) (x), (ρ b).comap ((pair M N).act a b x).hom, fun a b x v m => by
    obtain ⟨s, -, e⟩ := Model.exists_part a b x
    simp only [Submodule.mem_comap, Submodule.mem_iInf, e (pair M N)] at m ⊢
    exact fun c g y => (Robustness.Hodge.act_act (M := pair M N) (of_mem ..) (add_sub_cancel a b) v).symm ▸ m c g _⟩
  have eq {a} (g : ample H a) : T.1 a = ρ a := le_antisymm (iInf₂_le_of_le a g (iInf_le_of_le 1 (by rw [GrMod.act_one]; rfl)))
    (le_iInf₂ fun b q => le_iInf fun x => let ⟨_, m, e⟩ := Model.exists_part a b x; e (pair M N) ▸ mem g q m)
  refine .trans (.symm (close_of_sub T first z fun n m => ?_)) (close_of_sub T second z fun n m => ?_) <;> rw [eq (am (mem_Icc.1 m).1)]
  exacts [(l n m).1, (l n m).2]

end

variable {X : Model P d}

theorem ex_image {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [Finite' K V] [AddCommGroup W] [Module Lᵐᵒᵖ W] {φ : K →+* L} (f : V →ₛₗ[φ.op] W) (U : Submodule Kᵐᵒᵖ V) {U' Z Z'}
    (top : Z ≤ span Lᵐᵒᵖ (f '' U)) (bot : U' ≤ Submodule.comap f Z') : ex Z Z' ≤ ex U U' :=
  ENNReal.toReal_mono (Rk.ne_top _ _) ((Rk.mono_left top).trans ((Rk_image_le φ f.toAddMonoidHom (fun _ => f.map_smulₛₗ _) U bot).trans_eq (by rw [U.span_eq])))

theorem rel_image {V W V' W' : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [Finite' K V] [AddCommGroup W] [Module Kᵐᵒᵖ W] [Finite' K W] [AddCommGroup V'] [Module Lᵐᵒᵖ V'] [AddCommGroup W']
    [Module Lᵐᵒᵖ W'] {φ : K →+* L} (u : V →ₛₗ[φ.op] V') (w : W →ₛₗ[φ.op] W') (Z : Submodule Kᵐᵒᵖ (V × W)) (T : Submodule Kᵐᵒᵖ W) (ker : ∀ x ∈ fwd Z ⊥, w x = 0)
    (left : ⊤ ≤ span Lᵐᵒᵖ (u '' (⊤ : Submodule Kᵐᵒᵖ V))) (right : ⊤ ≤ span Lᵐᵒᵖ (w '' T)) : letI ρ := span Lᵐᵒᵖ (Prod.map u w '' Z)
      dm ρ ≤ dm (⊤ : Submodule Kᵐᵒᵖ V) ∧ ex ⊤ (ρ.map (.fst ..)) ≤ dm (⊤ : Submodule Kᵐᵒᵖ V) - ex (fwd Z ⊤) (fwd Z ⊥) ∧ ex ⊤ (ρ.map (.snd ..)) ≤ ex T (fwd Z ⊤) := by
  let f : V × W →ₛₗ[φ.op] V' × W' := ⟨.prodMap u.toAddHom w.toAddHom, fun _ _ => Prod.ext (u.map_smulₛₗ ..) (w.map_smulₛₗ ..)⟩
  refine ⟨(ex_image f Z (U' := Z ⊓ (LinearMap.fst ..).ker) le_rfl ?_).trans ?_, (ex_image u ⊤ (U' := bwd Z ⊤) left ?_).trans ?_, ex_image w T right ?_⟩
  · exact fun ⟨v, x⟩ ⟨r, (e : v = 0)⟩ => Prod.ext ((congrArg u e).trans u.map_zero) (ker x (mem_fwd.2 ⟨v, e, r⟩))
  · rw [ex_of_le inf_le_left, ← Products.Rough.dim_map_eq_sub_dim_inf_ker]; exact ex_mono le_top le_rfl
  · exact fun v m => let ⟨_, _, r⟩ := mem_relationPreimage_iff.1 m; ⟨_, subset_span ⟨_, r, rfl⟩, rfl⟩
  · rw [ex_of_le le_top]
    exact sub_le_sub_left ((ex_mono (U' := fwd Z (bwd Z ⊤)) (fun x m => mem_fwd.2 ((mem_fwd.1 m).imp fun _ r => ⟨mem_relationPreimage_iff.2 ⟨x, trivial, r.2⟩, r.2⟩)) le_rfl).trans ex_fwd_le) _
  exact fun v m => let ⟨_, _, r⟩ := mem_fwd.1 m; ⟨_, subset_span ⟨_, r, rfl⟩, rfl⟩

abbrev carrier (φ : K →+* L) : Grand.Lift.Carrier K Lᵐᵒᵖ := ⟨L, (Module.toModuleEnd Lᵐᵒᵖ L).comp φ, Rk.ne_top _ _⟩

theorem mlen_carrier_eq_one (φ : K →+* L) : RamanujanBound.moduleLength Lᵐᵒᵖ (carrier φ).V = 1 := show Rk (⊤ : Submodule Lᵐᵒᵖ L) ⊥ = 1 by simp

def toTensorProduct (φ : K →+* L) (V : Type) [AddCommGroup V] [Module Kᵐᵒᵖ V] : V →ₛₗ[φ.op] WildTensorProduct V (carrier φ).φ :=
  ⟨⟨(WildTensorProduct.tm _ · 1), by simp⟩, fun c v => (WildTensorProduct.op_smul_wildTmul _ c.unop ..).trans (.trans (by simp) (map_smul ..))⟩

theorem span_toTensorProduct (φ : K →+* L) (V : Type) [AddCommGroup V] [Module Kᵐᵒᵖ V] : ⊤ ≤ span Lᵐᵒᵖ (toTensorProduct φ V '' (⊤ : Submodule Kᵐᵒᵖ V)) := fun x _ =>
  WildTensorProduct.induction x (fun v c => Set.mem_of_eq_of_mem (.trans (by simp) ((WildTensorProduct.tm (carrier φ).φ v).map_smul (.op c) 1))
    (Submodule.smul_mem _ _ (subset_span ⟨v, trivial, rfl⟩))) fun _ _ => add_mem

abbrev moveMap (X : Model P d) (H) (J : Site ↪ Site) : X.self.all.Map X.self.all H H := ⟨.id _, (moveHom J).compLeft ℕ, fun {_ s} m =>
  let ⟨g, e⟩ := exists_move_on J (Set.countable_range s); Set.mem_of_eq_of_mem (funext fun n => e _ ⟨n, rfl⟩) (X.self.hasSwaps.copy g m)⟩

theorem isProper_move (J) : (moveMap X H J).IsProper := by
  have fixed (x : Subring.center X.self.Ring) : (moveHom J).compLeft ℕ x.1 = x :=
    funext fun n => by
      obtain ⟨g, e⟩ := exists_move_eq J (x.1 n)
      obtain ⟨θ, u, -, k⟩ := OpField.swaps g ∅ (fun _ => x.1 n) Set.countable_empty nofun
      exact e.trans (u.mul_left_injective ((k 0).symm.trans (congrFun (Subring.mem_center_iff.1 x.2 fun _ => θ) n)))
  have k (s : X.self.Ring) : X.self.again.ring s = s := funext fun n => congr($(UltraPower.map_id (F := X.F)) (s n))
  exact ⟨fun x => Set.mem_of_eq_of_mem (fixed x) x.2, by simpa only [k, fixed] using! (X.self.again.isProper (H := H) (H' := H) ((convex P).polar H).2).spans⟩

theorem exists_moves {T : Set Site} (c : T.Countable) : ∃ J ψ : Site ↪ Site, (∀ t, ψ (even (J t)) = even t) ∧ ∀ t ∈ T ∪ .range odd, ψ t = odd t := by
  obtain ⟨g, e⟩ := Site.exists_extend (c.preimage even.injective) odd.injective.injOn
  let J := even.trans g.symm.toEmbedding
  have on := (J.trans even).injective.extend_apply even odd
  have off := Function.extend_apply' (f := J.trans even) even odd
  refine ⟨J, ⟨Function.extend (J.trans even) even odd, fun s t => ?_⟩, on, fun t m => off t ?_⟩
  · obtain ⟨s, rfl⟩ | u := em (∃ a, J.trans even a = s) <;> obtain ⟨t, rfl⟩ | v := em (∃ a, J.trans even a = t) <;> simp (disch := assumption) only [on, off] <;> simp
  rintro ⟨t, rfl⟩
  simpa [J] using e _ (m.resolve_right (by simp))

variable [Fact (X.IsBig H)] {𝕋 : EvenSiteBaseChange X.self} {A : Space H 𝕋}

theorem exists_values (U : A.Fam) (h : Deg H) : ∃ (J : _) (φ : 𝕋.base.C →+* 𝕋.base.flat.C), (∀ n : ℕ, A.plus U (n • h) ≤ (A.cl U (n • h)).comap (push φ)) ∧
    ∀ ⦃a b : Deg H⦄ ⦃s⦄, s ∈ X.self.all.sec ↑(b - a) → A.wide.act a b (X.self.steady s) = (A.R.act a b ((moveMap X H J).ring s)).map φ := by
  choose W eq using fun n : ℕ => Mx.exists_eq_img (Space.fg_plus (U := U) (a := n • h))
  choose T c l using fun n i j => exists_lies (W n i j)
  obtain ⟨J, ψ, on, off⟩ := exists_moves (Set.countable_iUnion fun n => Set.countable_iUnion fun i => Set.countable_iUnion (c n i))
  refine ⟨J, (regroupRingHom.comp (steady 𝕋)).comp (moveHom ψ), fun n => (gc_grow _ _ _).1 (le_of_eq ?_), fun a b s m => ?_⟩
  · rw [Space.cl, eq, grow_img, grow_img]
    exact congrArg _ (Matrix.ext fun i j => congrArg (regroupRingHom.comp (steady 𝕋)) (by
      simpa using! move_smul_eq (g := 1) (l n i j) fun t m => off t (.inl (Set.mem_iUnion_of_mem n (Set.mem_iUnion₂_of_mem j m)))))
  obtain ⟨T, c, l⟩ := exists_lies s
  obtain ⟨γ, e⟩ := Site.exists_extend c J.injective.injOn
  rw [show (moveMap X H J).ring s = γ • s from funext fun n => (map_move J (fun s : X.self.Ring => s n) (fun _ _ => rfl) s).symm.trans (congrFun (move_eq J l e) n), A.smul γ m]
  refine (congrArg (Matrix.map · regroupRingHom) (A.ready.wideMat_seq _ (β := fun _ => s) (.of_forall fun _ => m))).trans
    (Matrix.ext fun i j => congrArg (regroupRingHom.comp (steady 𝕋)) (move_smul_eq (A.lies m l i j) ?_).symm)
  rintro _ (⟨t, rfl⟩ | ⟨t, m, rfl⟩)
  exacts [by simpa using off (odd t) (by simp), by simpa [e t m] using on t]

variable {M : GrMod (X.self.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)} {F : 𝕋.base.flat.Mod H} {S : GradedSubmodules F} {Z : Robustness.Values.Rel ((rowModuleFunctor _ _).obj M) A.R} {R : Robustness.Values.Rel F A.rows}
  {W : GrMod (X.self.wide.deg H) (ModuleCat.{0} 𝕋.base.flat.Cᵐᵒᵖ)} [fin : HasLengths W] {π : ∀ a, (Fin (A.n a) → 𝕋.base.flat.C) →ₗ[𝕋.base.flat.Cᵐᵒᵖ] W.obj a}

theorem wide_one (a) : A.wide.act a a 1 = A.rows.act a a 1 := congrArg (Matrix.map · regroupRingHom) ((A.ready.wideMat_one _).trans (A.ready.action_one _ le_rfl).symm)

theorem cl_top (k : Z.IsMap) {a} (g : ample H a) : A.cl (Z.image ⊤) a = Mx.img (A.wide.act a a 1) := by rw [wide_one, Space.cl, k.plus_top g, Space.grow_whole]

namespace Presents
variable (w : Presents A.wide (A.cl (Z.image ⊥)) W π) (map : Z.IsMap) (am : Transport.IsAmple (X.self.all.rich H) h) (z : 0 ≤ η)
  (tie : ∀ n ∈ Set.Icc 1 k, RowwiseApproximation h k η ((rowModuleFunctor _ _).obj M) S Z R n (n • h))
include w map am z tie

set_option maxHeartbeats 800000 in
theorem exists_close_constantSectionMap_res : ∃ J φ, Close h k (3 * η + 3 * η) (((moveMap X H J).res M).map (Prime.Lift.onSpaces (carrier φ))) (@sp _ _ _ _ _ _ _ _ _ ((X.self.constantSectionMap H).res W) fin) := by
  obtain ⟨J, φ, ker, act⟩ := exists_values (Z.image ⊥) h
  let u (a) := toTensorProduct φ (((rowModuleFunctor _ _).obj M).obj a)
  have len (a) := (WildTensorProduct.length_wildTensorProduct (E := ((rowModuleFunctor _ _).obj M).obj a) (carrier φ)).trans ((congrArg (· * _) (mlen_carrier_eq_one φ)).trans (one_mul _))
  refine ⟨J, φ, close_of_rel (M := ((rowModuleFunctor _ _).obj ((moveMap X H J).res M)).map (WildTensorProduct.functor (carrier φ).φ)) (N := (X.self.constantSectionMap H).res W)
    (fun a => ⟨(len a).trans_ne (Rk.ne_top _ _)⟩) fin (fun a => span _ (Prod.map (u a) ((π a).comp (push φ)) '' Z.row a)) z (ample_nsmul am) (fun a b s p q m => Submodule.span_le.2 ?_) fun n m => ?_⟩
  · rintro _ ⟨⟨v, x⟩, r, rfl⟩
    refine subset_span ⟨_, Z.mem p q ((moveMap X H J).mem m) r, Prod.ext (.trans ?_ (WildTensorProduct.map_wildTmul ..).symm) ?_⟩
    · exact congr(u b ((((GenericFibreTheory.Rational.isFinite _).ι ⋙ Transport.Frame.points _).map $((moveMap X H J).res_act M m)).hom v)).symm
    · exact .symm (congr($((X.self.constantSectionMap H).res_act W m) _).trans ((w.comm _ q ((X.self.constantSectionMap H).mem m)).trans (congrArg _ (act m ▸ (push_mulVec ..).symm))))
  obtain ⟨old, new, -⟩ := tie n (mem_Icc.1 m)
  have g := ample_nsmul am (mem_Icc.1 m).1
  replace ker := (Space.le_plus (Z.keeps ⊥) (Weak.isConvex_of_ample g)).trans (ker n)
  generalize n • h = a at old new g ker
  rw [cl_top map g, ← w.dim_top_eq_of_presents g] at new
  obtain ⟨short, left, right⟩ := rel_image (u a) ((π a).comp (push φ)) (Z.row a) (A.whole a)
    (fun _ m => (w.ker g ((Space.keeps_cl (Z.keeps ⊥)).2.one (Weak.isConvex_of_ample g) (ker m))).2 (ker m)) (span_toTensorProduct φ _) (by
      rw [← w.onto g, ← X.self.steady.map_one, act (A.R.one a), RingHom.map_one, ← grow_img, grow, Submodule.map_span, Set.image_image]; rfl)
  exact ⟨⟨le_add_of_le_of_nonneg (short.trans (congrArg ENNReal.toReal (len a)).ge) z, left.trans (sub_le_iff_le_add'.2 old)⟩,
    short.trans (sub_le_iff_le_add'.1 (abs_sub_le_iff.1 new).2), right.trans ((congrArg ENNReal.toReal (map g).1).trans_le z)⟩

set_option maxHeartbeats 800000 in
theorem close_term [lengths : HasLengths F] : Close h k (3 * η + 3 * η) (@sp _ _ _ _ _ _ _ _ _ ((PartialClassEmbedding.groundMap 𝕋.base.flat H).res (GradedSubmodules.quot S)) (hasLengths_quot (S := S)))
    (@sp _ _ _ _ _ _ _ _ _ ((moveMap X H even).res ((PartialClassEmbedding.termMap X H).res W)) fin) := by
  refine close_of_rel _ _ (fun a => (R.row a).map (.prodMap (S.1 a).mkQ (π a))) z (ample_nsmul am) (fun a b s p q m => ?_) fun n m => ?_
  · rintro _ ⟨⟨v, x⟩, r, rfl⟩
    have k := (moveMap X H even).mem m
    refine ⟨_, R.mem p q (PartialClassEmbedding.ground_mem _ m) r, Prod.ext congr($((PartialClassEmbedding.groundMap 𝕋.base.flat H).res_act (GradedSubmodules.quot S) m) ((S.1 a).mkQ v)).symm (.symm ?_)⟩
    refine congr($(((moveMap X H even).res_act _ m).trans ((PartialClassEmbedding.termMap X H).res_act W k)) _).trans ((w.comm _ q ((PartialClassEmbedding.termMap X H).mem k)).trans ?_)
    exact congr(π b (Matrix.map $((action_ground A.ready Fact.out m).trans (congrArg _ ((map_ev (termwise X) _).symm.trans (congrArg _ (ev_mk s))))) regroupRingHom *ᵥ x)).symm
  obtain ⟨-, -, top, bot, single, onto, -⟩ := tie n (mem_Icc.1 m)
  have g := ample_nsmul am (mem_Icc.1 m).1
  generalize n • h = a at top bot single onto g
  have same {v x} (r : (v, x) ∈ R.row a) : (S.1 a).mkQ v = 0 ↔ π a x = 0 := by
    rw [w.ker g (wide_one (A := A) a ▸ R.one r), Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← bot, mem_relationPreimage_iff]
    exact ⟨fun ⟨y, m, k⟩ => sub_add_cancel x y ▸ add_mem (single (mem_fwd.2 ⟨_, sub_self v, sub_mem r k⟩)) m, (⟨x, ·, r⟩)⟩
  have short {V : Type} [AddCommGroup V] [Module 𝕋.base.flat.Cᵐᵒᵖ V] [Finite' 𝕋.base.flat.C V] (f : (F.obj a ⧸ S.1 a) × W.obj a →ₗ[𝕋.base.flat.Cᵐᵒᵖ] V) {ρ}
      (e : ρ ⊓ f.ker ≤ ⊥) : dm ρ ≤ dm (⊤ : Submodule 𝕋.base.flat.Cᵐᵒᵖ V) + η :=
    le_add_of_le_of_nonneg ((ex_mono le_rfl e).trans ((ex_of_le inf_le_left).trans_le ((Products.Rough.dim_map_eq_sub_dim_inf_ker ..).ge.trans (ex_mono le_top le_rfl)))) z
  refine ⟨⟨short (.fst ..) ?_, (congrArg ENNReal.toReal (Rk.eq_zero ((S.1 a).mkQ_surjective.forall.2 fun v _ => ?_))).trans_le z⟩, short (.snd ..) ?_, ?_⟩
  · rintro _ ⟨⟨_, r, rfl⟩, e⟩; exact Prod.ext e ((same r).1 e)
  · exact let ⟨_, _, r⟩ := mem_relationPreimage_iff.1 (top.ge (Submodule.mem_top (x := v))); ⟨_, ⟨_, r, rfl⟩, rfl⟩
  · rintro _ ⟨⟨_, r, rfl⟩, e⟩; exact Prod.ext ((same r).2 e) e
  rw [cl_top map g] at onto
  exact (ex_mono (V := W.obj a) (w.onto g).ge (Submodule.map_le_iff_le_comap.2 fun _ m => let ⟨_, _, r⟩ := mem_fwd.1 m; ⟨_, ⟨_, r, rfl⟩, rfl⟩)).trans ((ex_map_le (π a) ..).trans onto)

end Presents

end FormsAsCovers.Summit.Diagonal.SheafComparison
