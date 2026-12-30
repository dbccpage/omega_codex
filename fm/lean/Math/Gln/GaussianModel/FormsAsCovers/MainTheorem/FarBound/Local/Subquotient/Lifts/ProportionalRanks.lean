import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.AllValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.RelationCodes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset GenericFibreTheory.Rational FormsAsCovers.Summit.Far.Line Lift.Worlds
open Grand.Limit (Divisors)
open FormsAsCovers.Bound.Flat (Values)
open Words (Pair length)

variable {P A A' : Type} [Divisors P] {d : ℕ} (X : Summit.Model P d) (H : (Summit.convex P).Convex) {𝒱 : Values} [AddCommGroup A] [Module 𝒱.R A] [AddCommGroup A'] [Module 𝒱.R A']

structure Row (X : Summit.Model P d) (H : (Summit.convex P).Convex) where deg : Deg H

instance : Category (Row X H) where
  Hom a b := sectionsOfDegree X H (b.deg - a.deg)
  id a := ⟨1, Diagonal.one_mem_secs_of_nonneg (by simp)⟩
  comp s t := ⟨t.1 * s.1, by simpa [sectionsOfDegree] using Diagonal.mul_mem_sections₂ t.2 s.2⟩
  assoc _ _ _ := Subtype.ext (mul_assoc ..).symm

instance : Preadditive (Row X H) where
  homGroup a b := inferInstanceAs (AddCommGroup (sectionsOfDegree X H (b.deg - a.deg)))
  add_comp _ _ _ _ _ _ := Subtype.ext (mul_add ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (add_mul ..)

variable (𝒱 A) in
structure Sheet where
  u : X.self.Fn → Module.End 𝒱.R A
  action : Diagonal.PartialClassEmbedding.IsAction (Diagonal.secs X) u
  row : Deg H → Pair A 𝒱
  sends {a b : Deg H} {s} : s ∈ sectionsOfDegree X H (b - a) → Sends (row a) (row b) (u s)

def piPair {ι : Type} [Fintype ι] (p : ι → Pair A 𝒱) : Pair (ι → A) 𝒱 :=
  ⟨.pi .univ (p · |>.hi), .pi .univ (p · |>.lo), by classical exact ((length 𝒱).pi ..).trans_ne (ENNReal.sum_ne_top.2 fun i _ => (p i).finite)⟩

theorem sends_proj {ι : Type} [Fintype ι] (p : ι → Pair A 𝒱) (i) : Sends (piPair p) (p i) (.proj i) := ⟨fun _ m => m i trivial, fun _ m => m i trivial⟩

theorem sends_single {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Pair A 𝒱) (i) : Sends (p i) (piPair p) (.single 𝒱.R (fun _ => A) i) :=
  ⟨Submodule.le_comap_single_pi (p · |>.hi), Submodule.le_comap_single_pi (p · |>.lo)⟩

namespace Sheet
variable {X H} (M : Sheet A X H 𝒱) {x y : Mat_ (Row X H)}

abbrev mod : SecMod 𝒱.R X H where
  obj a := spaceOf (M.row a)
  act _ _ s := onPairs _ _ (M.u s)
  one a := onPairs_id (M.sends (Subtype.prop (𝟙 (Row.mk a : Row X H)))) (by simp [M.action.one])
  add s t := (congrArg _ (M.action.add s t)).trans ((M.sends s).add_eq (M.sends t))
  mul s t := (congrArg _ (M.action.mul t s)).trans ((M.sends s).comp_eq (M.sends t)).symm

def hom {a b : Row X H} : (a ⟶ b) →+ Module.End 𝒱.R A := .mk' (M.u ·.1) fun s t => M.action.add s.2 t.2

def lin (f : x ⟶ y) : (x.ι → A) →ₗ[𝒱.R] y.ι → A := .pi fun j => ∑ i, M.hom (f i j) ∘ₗ .proj i

theorem lin_apply (f : x ⟶ y) (v j) : M.lin f v j = ∑ i, M.hom (f i j) (v i) := by simp [lin]

abbrev rows (x : Mat_ (Row X H)) := piPair fun i => M.row (x.X i).deg

theorem sends_lin (f : x ⟶ y) : Sends (M.rows x) (M.rows y) (M.lin f) :=
  ⟨fun v m j _ => M.lin_apply f v j ▸ Submodule.sum_mem _ fun i _ => (M.sends (f i j).2).hi (m i trivial),
    fun v m j _ => M.lin_apply f v j ▸ Submodule.sum_mem _ fun i _ => (M.sends (f i j).2).lo (m i trivial)⟩

def rank (f : x ⟶ y) : ℝ := (length 𝒱).real ((M.rows x).hi.map (M.lin f)) (M.rows y).lo

abbrev functor : Mat_ (Row X H) ⥤ Spaces 𝒱.R where
  obj x := spaceOf (M.rows x)
  map f := onPairs _ _ (M.lin f)
  map_id x := onPairs_id (M.sends_lin _) fun v _ j _ => by
    rw [Pi.sub_apply, lin_apply, Fintype.sum_eq_single j fun i n => by simp [n], Mat_.id_apply_self, show M.hom (𝟙 _) = 1 from M.action.one]; simp
  map_comp f g := .trans (congrArg _ (LinearMap.ext fun v => funext fun j => by
    have mul {a b c : Row X H} (s : a ⟶ b) (t : b ⟶ c) : M.hom (s ≫ t) = M.hom t * M.hom s := M.action.mul t.2 s.2
    simpa [lin_apply, mul] using sum_comm)) ((M.sends_lin f).comp_eq (M.sends_lin g)).symm

instance : M.functor.Additive := ⟨fun {_ _ f g} => .trans (congrArg (onPairs _ _) (LinearMap.ext fun v => funext fun j => by simp [lin_apply, sum_add_distrib]))
  ((M.sends_lin f).add_eq (M.sends_lin g))⟩

variable {P' ι : Type} [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d' : ℕ} {X' : Summit.Model P' d'} {f : Product ι X X'} {H' : (Summit.convex P').Convex}
  (k : f.lines.Fits H H') (T : ℕ+)

theorem exists_retracts {J : Type} [Fintype J] (c : J → Deg H') : ∃ (x : Mat_ (Row X H)) (m : J → J → _ → (x ⟶ x)), ∀ {A} [AddCommGroup A] [Module 𝒱.R A] (M : Sheet A X H 𝒱),
    ∃ r : ∀ j, Retract ((M.mod.free k T).obj (c j)) (M.functor.obj x), ∀ a b s, (r a).r ≫ (M.mod.free k T).act _ _ s ≫ (r b).i = M.functor.map (m a b s) := by
  classical
  refine ⟨⟨J, fun j => ⟨k.mid (c j)⟩⟩, fun a b s i j => if i = a then if j = b then ⟨_, step_mem (k := k) (T := T) (c i) (c j) s⟩ else 0 else 0, fun M => ?_⟩
  have up := sends_single (M.row <| k.mid <| c ·); have down := sends_proj (M.row <| k.mid <| c ·)
  refine ⟨fun j => ⟨(M.mod.corner k T).incl.app _ ≫ onPairs _ _ (.single 𝒱.R (fun _ : J => _) j), onPairs _ (M.row (k.mid (c j))) (.proj j) ≫ (M.mod.corner k T).proj _, ?_⟩, fun a b s => ?_⟩
  · rw [Category.assoc, (up j).comp_eq_assoc (down j), onPairs_id ((up j).comp (down j)) (by simp), Category.id_comp]; exact Corner.incl_proj ..
  have mem := (DirectSum.decompose (X'.self.all.deg H') s (c b - c a)).2
  have step := M.sends (step_mem (k := k) (T := T) (c a) (c b) s)
  have eq : (M.mod.corner k T).proj (c a) ≫ (M.mod.free k T).act _ _ s ≫ (M.mod.corner k T).incl.app (c b) = M.mod.act _ _ (Subquotient₃.step f T (c a) (c b) s) := by
    rw [← GrMod.act_decompose, GrMod.Hom.comm, ← Category.assoc, Corner.proj_incl, Subquotient₃.step, M.mod.mul (cellOf_mem f T _ _) (low_mem k mem), ← M.mod.lowered_act k mem]; rfl
  simp only [Category.assoc]; rw [reassoc_of% eq]
  refine (_ ≫= step.comp_eq (up b)).trans (((down a).comp_eq (step.comp (up b))).trans (congrArg (onPairs _ _) (LinearMap.ext fun v => funext fun j => ?_)))
  rw [lin_apply, Fintype.sum_eq_single a fun i n => by simp [n]]
  by_cases e : j = b
  · subst e; simp; rfl
  simp [e]

theorem eventually_partial {M} {M' : Sheet A' X H 𝒱} {κ : NNReal} (same : ∀ ⦃x y⦄ (f : x ⟶ y), M'.rank f = κ * rank (A := A) (𝒱 := 𝒱) M f) {U : Values}
    (J : Spaces 𝒱.R ⥤ Spaces U.R) [J.Additive] (keeps : ∀ {U V} (f : U ⟶ V), RamanujanBound.rank (J.map f) = RamanujanBound.rank f) (h K) {𝒰 : Set (Lift.Chart (X'.self.all.rich H'))} (fin : 𝒰.Finite) :
    ∀ᶠ W : LimitModel in valueSystemUltrafilter, Nonempty (Partial h 𝒰 K 0 ((M'.mod.free k T).map (W.J 𝒱 1)) (((M.mod.free k T).map J).map (W.J U κ))) := by
  have := @Fintype.ofFinite _ (finite_used (h := h) (K := K) fin)
  obtain ⟨x, m, all⟩ := exists_retracts (𝒱 := 𝒱) k T (Subtype.val (p := IsUsed h 𝒰 K))
  obtain ⟨⟨u, a⟩, v, b⟩ := And.intro (all M') (all M)
  filter_upwards [eventually_twin (s := 1) (s' := κ) M'.functor (M.functor ⋙ J) inferInstance inferInstance x fun g => by
    rw [Functor.comp_map, keeps, NNReal.coe_one, one_mul]; exact (M'.sends_lin g).rank_eq.trans ((same g).trans (congrArg _ (M.sends_lin g).rank_eq.symm))] with W ⟨i, conj⟩
  refine Partial.of_conj (fun c => (u c).map (W.J 𝒱 1)) (fun c => ((v c).map J).map (W.J U κ)) i fun p q s => ?_
  simpa only [Functor.map_comp] using! ((W.J 𝒱 1).congr_map (a p q s) =≫ _).trans ((conj _).trans (_ ≫= (W.J U κ).congr_map (J.congr_map (b p q s).symm)))

end Sheet
end FormsAsCovers.Summit.Far.Subquotient₃
