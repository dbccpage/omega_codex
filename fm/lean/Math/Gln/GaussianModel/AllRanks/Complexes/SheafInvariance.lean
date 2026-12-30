import Gln.GaussianModel.AllRanks.Complexes.NullityRules
import Gln.GaussianModel.Ramanujan.Module.Symmetric.Coinduction

noncomputable section
namespace Grand
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Function

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {r : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r} {φ : Hom 𝔸' 𝔸} {R : Type} [Ring R]

theorem GradedComplexes.act_act (N : GrMod 𝒜 (ModuleCat.{0} R)) {a b : G} {x : B} (h : x ∈ 𝒜 (b - a)) (c y m) : N.act b c y (N.act a b x m) = N.act a c (y * x) m :=
  congr($(N.act_comp h c y) m)

open GradedComplexes

theorem GradedComplexes.isIso_of_push [BigLength R] (φ : Hom 𝔸' 𝔸) {E F : 𝔸.Large R} {f : E ⟶ F} (h : IsIso ((φ.push R).map f)) : IsIso f := by
  obtain ⟨C, _, t⟩ := IsTri.cone f
  rwa [(t.map _).isIso_left, ← esize_eq_zero, Hom.esize_push R φ C, esize_eq_zero, ← t.isIso_left] at h

namespace SameSheaf
variable (h : SameSheaf φ)
include h

theorem isIso_counit {N : GrMod 𝒜' (ModuleCat.{0} R)} {i} (inv : Inverts 𝔸'.h (𝔸'.x i) N) : IsIso (φ.coindCounit N) := by
  suffices ∀ n, Bijective ((φ.coindCounit N).app n) from
    (GrMod.isoMk (fun n => @asIso _ _ _ _ _ ((ConcreteCategory.isIso_iff_bijective _).2 (this n))) (φ.coindCounit N).comm).isIso_hom
  intro n
  have inj {g x y} (a : x ∈ 𝒜' g) (b : y ∈ 𝒜' g) (e : φ.ring x = φ.ring y) : x = y := sub_eq_zero.1 (h.inj g _ (sub_mem a b) (by simp [e]))
  have mul {a b c x y} (p : x ∈ 𝒜' (c - b)) (q : y ∈ 𝒜' (b - a)) : x * y ∈ 𝒜' (c - a) := sub_add_sub_cancel c b a ▸ SetLike.mul_mem_graded p q
  have ex (k : G') : ∃ (g : G') (x : B'), x ∈ 𝒜' g ∧ (∀ y, Commute x y) ∧ Inverts g x N ∧ ∀ t : 𝒜 (φ.deg k - φ.deg n), ∃ s ∈ 𝒜' (g + k - n), φ.ring s = φ.ring x * t := by
    obtain ⟨j, o⟩ := h.onto (k - n)
    have m := SetLike.pow_mem_graded j (𝔸'.mem i)
    rw [← add_sub_assoc] at o
    exact ⟨_, _, m, fun y => (𝔸'.central i y).pow_left j, (inverts_iff m).2 (inv.bijective (𝔸'.mem i) j),
      fun t => o _ (by simpa [add_sub_assoc] using SetLike.mul_mem_graded (φ.mem _ _ m) t.2)⟩
  choose g x mem comm iso s ms es using ex
  replace mem k a : x k ∈ 𝒜' (g k + a - a) := by simpa using mem k
  have bij k a : Bijective (N.act a (g k + a) (x k)) := (ConcreteCategory.isIso_iff_bijective _).1 (iso k _ _ rfl)
  refine ⟨fun u v e => Subtype.ext <| funext fun k => AddMonoidHom.ext fun t => (bij k k).1 ?_, fun v => ?_⟩
  · have w (u : φ.coindPart N (φ.deg n)) : N.act k (g k + k) (x k) (u.1 k t) = N.act n _ (s k t) ((φ.coindCounit N).app n u) :=
      (u.2 _ _ _ (mem k k) t ⟨_, map_sub φ.deg .. ▸ φ.mem _ _ (ms k t)⟩ (es k t)).symm.trans (u.2 _ _ _ (ms k t) _ _ (mul_one _).symm)
    exact (w u).trans ((congrArg _ e).trans (w v).symm)
  choose u e using fun k t => (bij k k).2 (N.act n _ (s k t) v)
  have rel {k m y y'} (t : 𝒜 (φ.deg k - φ.deg n)) (a : y ∈ 𝒜' (m - k)) (b : y' ∈ 𝒜' (m - n)) (w : φ.ring y' = φ.ring y * t) :
      N.act k m y (u k t) = N.act n m y' v := (bij k m).1 <| by
    rw [act_act N a, comm, ← act_act N (mem k k), e, act_act N (ms k t), act_act N b,
      inj (mul (c := g k + m) (by simpa using a) (ms k t)) (mul (mem k m) b) (by
        rw [map_mul, map_mul, es, w, ← mul_assoc, ← mul_assoc, ((comm k y).map φ.ring).eq])]
  refine ⟨⟨fun k => .mk' (u k) fun t t' => (bij k k).1 ?_, fun k m y a t t' w => (bij m m).1 ?_⟩, ?_⟩
  · rw [rel _ (mem k k) (add_mem (ms k t) (ms k t')) (by simp [es, mul_add])]; simp [e]
  · exact (e m t').trans ((rel t (mul (mem m m) a) (ms m t') (by rw [es, w, map_mul, mul_assoc])).symm.trans (act_act N a ..).symm)
  · have o : 1 ∈ 𝒜' (n - n) := sub_self n ▸ SetLike.one_mem_graded 𝒜'
    exact congr($(N.act_one n) _).symm.trans ((rel _ o o (mul_one _).symm).trans congr($(N.act_one n) v))

theorem isIso_cech (K : GradedComplex 𝒜' R) : IsIso (((φ.coindAdj R).counit.mapHomologicalComplex _).app ((𝔸'.cech R).obj K)) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => ?_
  obtain ⟨ι, _, N, p, s, e, i⟩ := 𝔸'.exists_charts K n
  have key {C : Type 1} [Category.{0} C] [Preadditive C] (T : C ⥤ C) [T.Additive] (ε : ∀ X, T.obj X ⟶ X) (nat : ∀ {X Y} (f : X ⟶ Y), T.map f ≫ ε Y = ε X ≫ f)
      {X : C} {N : ι → C} (p : ∀ k, X ⟶ N k) (s : ∀ k, N k ⟶ X) (e : ∑ k, p k ≫ s k = 𝟙 X) (i : ∀ k, IsIso (ε (N k))) : IsIso (ε X) :=
    ⟨∑ k, p k ≫ inv (ε _) ≫ T.map (s k), by simpa [Preadditive.comp_sum, ← reassoc_of% nat (p _)] using T.congr_map e, by simp [Preadditive.sum_comp, nat, e]⟩
  exact key (φ.coind R ⋙ φ.res R) (φ.coindAdj R).counit.app (fun f => (φ.coindAdj R).counit.naturality f) p s e fun k => h.isIso_counit (i k).choose_spec

variable (R) [BigLength R]

theorem full : (φ.push R).Full := ⟨fun {E F} f => by
  obtain ⟨K, rfl⟩ := E.exists_Q
  obtain ⟨L, rfl⟩ := F.exists_Q
  let U := (φ.res R).mapHomologicalComplex (.up ℤ)
  obtain ⟨i, nat⟩ : ∃ i : ∀ K, (φ.push R).obj ((𝔸.Q R).obj K) ≅ (𝔸'.Q R).obj (U.obj K),
      ∀ {K L} (u : K ⟶ L), (φ.push R).map ((𝔸.Q R).map u) = (i K).hom ≫ (𝔸'.Q R).map (U.map u) ≫ (i L).inv :=
    ⟨(φ.localisationCompPushIso R).app, fun u => (NatIso.naturality_2 (φ.localisationCompPushIso R) u).symm⟩
  obtain ⟨P, u, s, _, e, -⟩ := exists_left_fraction ((i K).inv ≫ f ≫ (i L).hom)
  obtain ⟨M, ε, _, lift⟩ : ∃ (M : GradedComplex 𝒜 R) (ε : U.obj M ⟶ (𝔸'.cech R).obj P), IsIso ε ∧ ∀ K (u : U.obj K ⟶ _), ∃ v, U.map v ≫ ε = u :=
    ⟨((φ.coind R).mapHomologicalComplex _).obj ((𝔸'.cech R).obj P), _, h.isIso_cech P, fun K u =>
      ⟨((φ.coindAdj R).unit.mapHomologicalComplex _).app K ≫ ((φ.coind R).mapHomologicalComplex _).map u,
        HomologicalComplex.hom_ext _ _ fun n => ((φ.coindAdj R).homEquiv _ _).symm_apply_apply (u.f n)⟩⟩
  obtain ⟨c, _⟩ : ∃ c : P ⟶ (𝔸'.cech R).obj P, IsIso ((𝔸'.Q R).map c) := ⟨(𝔸'.toCech R).app P, inferInstanceAs (IsIso ((𝔸'.Q R).map ((𝔸'.toCech R).app P)))⟩
  obtain ⟨u', a⟩ := lift K (u ≫ c)
  obtain ⟨s', b⟩ := lift L (s ≫ c)
  rw [← IsIso.eq_comp_inv] at a b
  have : IsIso ((𝔸.Q R).map s') := isIso_of_push φ (by simp only [nat, b, Functor.map_comp]; infer_instance)
  refine ⟨(𝔸.Q R).map u' ≫ inv ((𝔸.Q R).map s'), ?_⟩
  rw [Functor.map_comp, Functor.map_inv, IsIso.comp_inv_eq]
  simp only [nat, a, b, Functor.map_comp, ← e, Category.assoc, Iso.hom_inv_id_assoc]⟩

theorem isEquivalence : (φ.push R).IsEquivalence where
  full := h.full R
  faithful := ⟨fun {E F f g} e => by
    have := h.full R
    obtain ⟨C, p, t⟩ := IsTri.cone (f - g)
    obtain ⟨s, w⟩ := (t.map (φ.push R)).desc (𝟙 _) (by simp [e])
    obtain ⟨s, rfl⟩ := (φ.push R).map_surjective s
    have : IsIso (p ≫ s) := isIso_of_push φ (by rw [Functor.map_comp, w]; infer_instance)
    exact sub_eq_zero.1 (zero_of_comp_mono (p ≫ s) (by rw [t.zero_assoc, zero_comp]))⟩
  essSurj := ⟨fun E => ⟨(𝔸.Q R).obj (((φ.coind R).mapHomologicalComplex _).obj ((𝔸'.cech R).obj E.cx)),
    ⟨(φ.localisationCompPushIso R).app _ ≪≫ (𝔸'.Q R).mapIso (@asIso _ _ _ _ _ (h.isIso_cech E.cx)) ≪≫ (E.complexIso ≪≫ asIso ((𝔸'.Q R).map ((𝔸'.toCech R).app E.cx))).symm⟩⟩⟩

end SameSheaf
end Grand
