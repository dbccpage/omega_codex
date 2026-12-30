import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.ShearCocycle
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.MappingCylinder
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
variable {Γ G E T G' E' T' : Type} [Group Γ] [Group G] [TopologicalSpace T] {D : Dat n K R G E T} [Group G'] [TopologicalSpace T'] {D' : Dat n K R G' E' T'}
  {act : Γ → SubspaceFlagVertex K n × SubspaceFlagVertex K 1 → SubspaceFlagVertex K n × SubspaceFlagVertex K 1}
attribute [-simp] Subgroup.coe_subtype

def mapBorelCoordinate (f : SubspaceFlagVertex K n → SubspaceFlagVertex K n) (x : FlagBorelPoint n K E) : FlagBorelPoint n K E := ((x.1.1, f x.1.2), x.2)

namespace Dat

theorem sub_map_mapBorelCoordinate (f r) : (D.cov X S).sub (List.map (mapBorelCoordinate f) r) = (D.cov X S).sub r := by ext; simp only [Sys.res_sub, mem_sub, List.map_map]; rfl

theorem isMap_mapBorelCoordinate (f) : (D.cov X S).IsMap (D.cov X S) id (mapBorelCoordinate f) id :=
  ⟨fun g x => by simp [sys, move, mapBorelCoordinate, show (D.q g).2 = 1 from g.2], fun _ _ => ⟨by simp, by simp⟩, by simp, fun _ _ _ m => by rwa [sub_map_mapBorelCoordinate],
    fun _ _ _ _ m => by simp only [Sys.res_null, sys, List.map_map]; exact m⟩

theorem map_mapBorelCoordinate_of (f r x) : (D.cov X S).map (D.cov X S) (mapBorelCoordinate f) id (Sys.of _ r x) = Sys.of _ (r.map (mapBorelCoordinate f)) x := by
  by_cases m : x ∈ (D.cov X S).sub r
  · exact (isMap_mapBorelCoordinate f).map_of m
  · rw [Sys.of_eq_zero (.inr (.inl m)), map_zero, Sys.of_eq_zero (.inr (.inl (by rwa [sub_map_mapBorelCoordinate])))]

theorem normal : D.ker.subtype.range.Normal := by rw [Subgroup.range_subtype]; exact MonoidHom.normal_ker _

variable (o : D.Ok X)

include o in
theorem Ok.deck_of (γ r x) : (D.sys X S).deck D.ker.subtype γ ((D.cov X S).of r x) = Sys.of _ (r.map ((D.sys X S).act γ)) ((D.sys X S).ρ γ x) :=
  o.valid.deck_of _ normal ..

variable (S) in
def Ok.loc (φ : Γ →* G) (e : ∀ γ j, (act γ j).1 = (D.q (φ γ)).2 • j.1) : Loc R (D.cov X S).Ch act where
  τ := ⟨⟨fun γ => (D.sys X S).deck D.ker.subtype (φ γ), Sys.hom_ext fun r _ x _ => by simp only [o.deck_of, map_one, o.valid.list_one, o.valid.ρ_one, Module.End.one_apply]⟩,
    fun _ _ => Sys.hom_ext fun r _ x _ => by simp only [o.deck_of, map_mul, o.valid.list_mul, o.valid.ρ_mul, Module.End.mul_apply]⟩
  car s := D.above X S {v | v.fl ∈ s.map (·.1.fl)}
  ret s := Sys.map _ _ (mapBorelCoordinate fun v => if v.fl ∈ s.map (·.1.fl) then v else s.headI.1) id
  isDifferentialGraded₄ := o.valid_cov.isDifferentialGraded₂
  hom γ := ((o.valid (S := S)).isMap_deck _ normal (φ γ)).elim fun _ h => h.isHom o.valid_cov o.valid_cov
  mono t s l := Submodule.span_mono fun _ ⟨r, x, m, e⟩ => ⟨r, x, fun i k => List.map_subset _ l (m i k), e⟩
  eqv γ s := by
    change D.above X S _ ≤ (D.above X S _).comap ((D.sys X S).deck D.ker.subtype (φ γ))
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, x, l, rfl⟩
    refine Submodule.subset_span ⟨_, _, List.forall_mem_map.2 fun i m => ?_, (o.deck_of ..).symm⟩
    obtain ⟨j, m, k⟩ := List.mem_map.1 (l i m)
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem m, by rw [e]; exact congrArg (Set.image _) k⟩
  ret_hom s := (isMap_mapBorelCoordinate _).isHom o.valid_cov o.valid_cov
  ret_mem s ne x := by
    induction x using Sys.Ch.ind with
    | add x y a b => rw [map_add]; exact add_mem a b
    | of r x =>
      refine Submodule.subset_span ⟨_, _, List.forall_mem_map.2 fun i _ => ?_, (map_mapBorelCoordinate_of ..).symm⟩
      simp only [mapBorelCoordinate, Set.mem_setOf_eq]
      split_ifs with k
      exacts [k, by cases s; exacts [(ne rfl).elim, List.mem_cons_self]]
  ret_fix s x m := by
    refine LinearMap.eqOn_span (g := .id) ?_ m
    rintro _ ⟨r, x, l, rfl⟩
    rw [map_mapBorelCoordinate_of, (List.map_congr_left (g := id) fun i m => _).trans (List.map_id r)]
    exacts [rfl, fun i m => Prod.ext (Prod.ext rfl (if_pos (l i m))) rfl]

theorem isCocycle_cov {q π g c} (h : (D.sys X S).IsCocycle (D'.sys X S) q π g c) (e : ∀ γ ∈ D.ker, q γ ∈ D'.ker) :
    (D.cov X S).IsCocycle (D'.cov X S) (fun γ => ⟨q γ, e _ γ.2⟩) π g c := ⟨⟨fun γ => h.act γ.1, h.lin, fun γ => h.eqv γ.1, h.sub, h.null⟩, h.closed⟩

theorem Ok.isMor (o' : D'.Ok X) {q : G →* G'} {π g c} (h : (D.sys X S).IsCocycle (D'.sys X S) q π g c) (k : ∀ γ ∈ D.ker, q γ ∈ D'.ker)
    (hπ : ∀ f x, π (mapBorelCoordinate f x) = mapBorelCoordinate f (π x)) (hc : ∀ f r, c (List.map (mapBorelCoordinate f) r) = c r) (φ : Γ →* G) (e e') :
    (o.loc (act := act) S φ e).IsMor (o'.loc S (q.comp φ) e') (-g) (Sys.cap _ _ π g c) := by
  have C := isCocycle_cov h k
  have of {r x} (m : x ∈ (D.cov X S).sub r) := C.cap_of o.valid_cov o'.valid_cov m
  refine ⟨C.isHom o.valid_cov o'.valid_cov, fun γ x => ?_, fun s x => ?_⟩ <;>
    refine Sys.Ch.ind (fun r x m => ?_) (fun x y a b => by simp only [map_add, a, b]) x
  · simp only [loc, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply]
    rw [o.deck_of, of m, of (o.valid.sub_act _ r x m), o'.deck_of, List.length_map, ← List.map_take, ← List.map_drop]
    obtain z | ⟨-, l⟩ := CapAux.faces g r
    · simp only [z, List.map_nil, Sys.of_nil]
    rw [h.list_act, h.eqv _ _ l x (o.valid.sub_anti (List.ne_nil_of_length_eq_add_one l) (List.drop_subset ..) m)]
  · dsimp only [loc]
    rw [map_mapBorelCoordinate_of, of m, of (by rwa [sub_map_mapBorelCoordinate]), map_mapBorelCoordinate_of, List.length_map, ← List.map_take, ← List.map_drop, hc]
    simp only [List.map_map, Function.comp_def, hπ]

end Dat

variable (φ : Γ →* AmalgamFibre.Aff n K × GeneralLinearOver K n) (e : ∀ γ j, (act γ j).1 = (φ γ).2 • j.1)

theorem isMor_incl : (isValidActionData_small.loc S φ e).IsMor (big_system_ok.loc S (Grp.ofSmall.comp φ) e) 0 (incl n R X S) := by
  rw [incl, ← Sys.cap_eq_map]
  exact isValidActionData_small.isMor big_system_ok isMap_up.isCocycle (fun _ m => m) (fun _ _ => rfl) (fun _ _ => rfl) φ e e

theorem isMor_rowCapMap [NeZero n] (κ : X.KroneckerData R) : (isValidActionData_small.loc S φ e).IsMor (flat_system_ok.loc S ((small n R X).q.comp φ) e) (-(deg K * n : ℕ)) (rowCapMap n S κ) :=
  isValidActionData_small.isMor flat_system_ok (isCocycle_rowCap κ) (fun _ m => m) (fun _ _ => rfl) (fun _ _ => by unfold rowCap; rw [List.map_map, List.map_map]; rfl) φ e e

end ArtinAllFields.Zeta.DualThetaLift
