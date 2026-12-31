import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Support
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ReferenceFunction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.UniversalEdge
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.EF.MC.ExplicitLocalUnit
open scoped Classical Matrix PowerSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing Iwasawa
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open Gal (wildLev)
open scoped An Det
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : L.Base p} {F : Fld E} [B.Over F.G] {t : Bool} {X S T : F.Lev} {R W G H : Type} [CommRing R] [IsCNL R] [PComplete p R]
  [CommRing W] [IsCNL W] [PComplete p W] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
open Companions₂ (Retr)
variable [Fact (7 ≤ p)] {u : B.PrimesAboveP F.K} {𝒯 : Companions₂.Torus u.K} {j : CompletedUnramifiedIntegers p u.K →+* R} [Algebra (Z2 p) R] {𝔈 : Curve p} {M : L.Loc.Model 𝔈 u.K}

theorem map_update {Λ O D A A' : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing O] [CommRing D] [CommRing A] [CommRing A'] (J : A →+* A') (ρ : MatRep F.G Unit Λ) (a : Conds B F Unit O)
    (c : Half u × Unit → Form u.K.fixingSubgroup Unit D) {f : Λ →+* A} {g : O →+* A} {h : D →+* A} (f' : Λ →+* A') (g' : O →+* A') (h' : D →+* A') (ef : ∀ x, J (f x) = f' x)
    (eg : ∀ x, J (g x) = g' x) (eh : ∀ x, J (h x) = h' x) :
    J (xi f ρ T (Function.update (a.map g) u fun i => (c i).map h)) = xi f' ρ T (Function.update (a.map g') u fun i => (c i).map h') := by
  rw [map_xi, show J.comp f = f' from RingHom.ext ef]
  congr 1; ext v i x
  obtain rfl | ne := eq_or_ne v u <;> simp [Conds.map, Form.map, *]

theorem exists_ext {φ : GL (Fin 1) u.K → R} (z : 𝒯.an.Ext M t φ 0) (r : Retr 𝒯 X T) (x : MatRep F.G Unit R) {τ : 𝕀 R 𝒯.G →+* 𝕀 R 𝒯.G} {τ' : 𝔸 R 𝒯.G →+* 𝔸 R 𝒯.G}
    (sq : τ'.comp (inc R _) = (inc R _).comp τ) (al : ∀ a, τ' (algebraMap (𝕆 R) _ a) = algebraMap (𝕆 R) _ a) {a y} (ha : IsUnit a) (hy : IsUnit y) (β : 𝒯.E₀.𝔸 R)
    (c : Half u × Unit → Form u.K.fixingSubgroup Unit (𝒯.E₀.𝔸 R)) {Θ} (eq : Θ = z.u * (inc R 𝒯.G a * algebraMap (𝕆 R) _ y * (z.m.mc (z.m.here β) *
      xi ((inc R 𝒯.G).comp ((An.Two.Aux.tw R 𝒯.d).comp τ)) (r.rep x) T (Function.update ((Companions₂.away t j x).map (algebraMap (𝕆 R) _)) u fun i => (c i).map (z.m.mc.comp z.m.here))))) :
    ∃ (e : 𝒯.an.Ext M t φ Θ) (a : (𝔸 R 𝒯.G)ˣ), (Edge.map 𝒯.hom (.id _) (e.m.edge e.θ) : 𝒯.E.𝔸 (𝕆 R)) =
      a • (Edge.map 𝒯.hom (algebraMap R (𝕆 R)) β * r.xi t j x ((algebraMap _ _).comp τ') fun i => (c i).map (Edge.map 𝒯.hom (algebraMap R (𝕆 R)))) := by
  have su := (An.Two.Aux.tw_bij R 𝒯.d).2
  obtain ⟨a, rfl⟩ := su a
  replace ha := (IsLocalHom.of_surjective _ su).1 a ha
  have hd := 𝒯.an.d_eq
  refine ⟨⟨z.m, An.Two.of 𝒯.E₀ R a * z.m.away y * (z.m.here β * xi ((An.Two.of 𝒯.E₀ R).comp τ) (r.rep x) T (Function.update ((Companions₂.away t j x).map z.m.away) u fun i => (c i).map z.m.here)),
    z.u, z.unit, z.supp, z.vec, ?_⟩, ((ha.map (inc R _)).mul (hy.map (algebraMap (𝕆 R) _))).unit, ?_⟩
  · have o (a) : z.m.mc (An.Two.of 𝒯.E₀ R a) = inc R _ (An.Two.Aux.tw R 𝒯.d a) := z.m.mc_of a
    rw [z.m.mc.map_mul, z.m.mc.map_mul, z.m.mc.map_mul, o, z.m.mc_away hd, map_update z.m.mc _ _ c (f := (An.Two.of 𝒯.E₀ R).comp τ) (h := z.m.here)
      ((inc R 𝒯.G).comp ((An.Two.Aux.tw R 𝒯.d).comp τ)) _ (z.m.mc.comp z.m.here) (fun _ => o _) (z.m.mc_away hd) fun _ => rfl]
    exact eq
  dsimp only
  obtain ⟨J, hJ⟩ : ∃ J : An.Two 𝒯.E₀ R →+* 𝒯.E.𝔸 (𝕆 R), ∀ a, Edge.map 𝒯.hom (.id _) (z.m.edge a) = J a := ⟨.comp _ _, fun _ => (RingHom.comp_apply ..).symm⟩
  have o (a) : J (An.Two.of 𝒯.E₀ R a) = algebraMap (𝔸 R 𝒯.G) _ (inc R _ a) := by rw [← hJ, z.m.edge_of, Edge.map_algebraMap, mapCoeff_id, push_id, inc]
  have w (a) : J (z.m.away a) = algebraMap (𝔸 R 𝒯.G) _ (algebraMap (𝕆 R) _ a) := by
    rw [← hJ, z.m.edge_away hd, IsScalarTower.algebraMap_apply (𝕆 R) (𝔸 R 𝒯.G) (𝒯.E₀.𝔸 (𝕆 R)), Edge.map_algebraMap, mapCoeff_id, push_id]
  have h (a) : J (z.m.here a) = Edge.map 𝒯.hom (algebraMap R (𝕆 R)) a := by
    rw [← hJ, z.m.edge_here hd]; exact Edge.map_map (algebraMap R (𝕆 R)) 𝒯.E₀.isHom_id 𝒯.hom (.id _) 𝒯.hom a
  rw [hJ, J.map_mul, J.map_mul, J.map_mul, o, w, h, ← RingHom.map_mul, Units.smul_def, IsUnit.unit_spec, Algebra.smul_def, Retr.xi]
  refine congrArg _ (congrArg _ (map_update J _ _ c _ _ _ (fun a => ?_) (fun a => ?_) h))
  · rw [RingHom.comp_assoc, sq]; exact o _
  · rw [w, RingHom.comp_apply, RingHom.comp_apply, al]

theorem pair_map {E₁ : Edge p G} {E₂ : Edge p H} {φ} (k : E₁.IsHom E₂ φ) {S₁ : Vec.Site u.K E₁} {S₂ : Vec.Site u.K E₂} (e : ∀ z : u.Kˣ, ‖(z : u.K)‖ = 1 → φ (S₁.π z) = S₂.π z)
    {Fr : Blk.Frame u.K} {D : Blk.Bd Fr} {κ} {V : Vec.Vectors M .one} {b} (h : CharacterCase.IsPair D κ V S₁ b) : CharacterCase.IsPair D κ V S₂ fun t => Edge.map k (.id _) (b t) := by
  have has t := CharacterCase.Has.map (CharacterCase.CharacterBoundary.pt u.K) k (.id _) (CharacterCase.has_val (CompletedUnramifiedIntegers p u.K).subtype (h.isOver t))
  refine ⟨fun t => (has t).1, ?_, fun t => ?_⟩
  · obtain ⟨a, un, eq⟩ := h.unit
    rw [← map_mul, eq, Edge.map_algebraMap]
    exact ⟨_, (un.map _).map _, rfl⟩
  filter_upwards [CharacterCase.CharacterBoundary.far_pull k e (h.value t), S₂.of_near (has t).2] with y h v
  rw [v]; exact h y.1.χ fun _ _ => rfl

end ArtinAllFields.EF.MC.ExplicitLocalUnit
