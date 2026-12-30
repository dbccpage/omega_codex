import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.SymbolAction
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.Levels

noncomputable section

namespace RamanujanBound.Variety.Covering

open CategoryTheory GrMod Theta Filter Topology LeafTransversalData TensorProduct

variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K] {X Y : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {Ω : Type}
  [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {f : Map Y X} {D : LenCat K} {p : ℕ} [Fact p.Prime] [CharP k p] {𝔽 : Fld p}

namespace Laminates

variable (L : C.Laminates 𝒞 𝔽) (hD : D.Over 𝔽) (n : ℕ) (c : C.ColChart 𝒞 f D) [IsNoetherianRing Y.A] [X.Projective] {M N : Y.Sheaf D} (𝔄 : C.Atlas 𝒞 f M)
  {𝔅 : C.Atlas 𝒞 f N} [X.Integral] (F : X.Frames p C.I)

def levels : Levels f L.letters.U (L.c.deg - L.letters.deg) p fun n => L.cats hD n :=
  ArthurParameters.Nef.levels F (L.scale hD) (fun n => (L.exists_ops hD n 𝔄).choose) 𝔄.saturated

omit [X.Integral] in
theorem hold : L.letters.Hold ((L.exists_ops hD n 𝔄).choose.level (F.level n) (saturated_mod 𝔄.saturated _ _)) := by
  refine ArthurParameters.Nef.hold_level L.letters _ _ _ fun v z φ x => 𝔄.inj _ _ fun i => ?_
  refine (((L.exists_ops hD n 𝔄).choose_spec _ _ (.chart i)).word (L.sym hD n).τ_mem (F.level n) (saturated_mod 𝔄.saturated _ _) v φ x).trans ?_
  rw [(L.sym hD n).lift_τ, z, map_zero, smul_zero, ← map_zero C.toGerms]
  exact (RootAction.value_toGerms _ (IsSum.linear (Subtype.prop _)) (L.chart hD n _).carries 0).trans (map_zero _)

theorem obeyed : L.LevelsSatisfyRelations (L.levels hD 𝔄 F) :=
  have hold (n : ℕ) : L.letters.Hold ((L.levels hD 𝔄 F).level n) := L.hold hD n 𝔄 F
  ⟨1, one_ne, fun n _ h => hold n _ (L.letters.rel.smul_of_tower_mem _ h)⟩

def action : (L.alg L.c p).Action f ((F.theta f (L.scale hD)).obj M) := L.act (L.levels hD 𝔄 F) (L.obeyed hD 𝔄 F)

variable {𝔄} in
theorem commutes {u : M ⟶ N} (h : 𝔄.IsHom 𝔅 u) : ArthurParameters.Nef.Commutes (L.action hD 𝔄 F) (L.action hD 𝔅 F) ((F.theta f (L.scale hD)).map u) := by
  refine L.act_map (L.levels hD 𝔄 F) (L.obeyed hD 𝔄 F) (L.obeyed hD 𝔅 F) (φ := F.termMap f (L.scale hD) u 0) fun n => ?_
  refine RootOps.isHom _ _ _ _ _ _ fun v φ => roots_ext fun z => sub_eq_zero.1 (𝔅.inj _ _ fun i => ?_)
  have := (L.exists_ops hD n 𝔄).choose_spec _ _ (h i) v φ z
  rw [Functor.map_comp, Hom.el, modMap_comp] at this
  rw [map_sub, sub_eq_zero]
  refine this.trans (.trans ?_ ((L.exists_ops hD n 𝔅).choose_spec _ _ (.chart i) v _ z).symm)
  congr 1; ext x; exact congr($(modMap_comp ..) _)

variable {𝔄} in
theorem action_map {u : M ⟶ N} (h : 𝔄.IsHom 𝔅 u) (x m) :
    ((F.theta f (L.scale hD)).map u).el ((L.action hD 𝔄 F).ρ x m) = (L.action hD 𝔅 F).ρ x (((F.theta f (L.scale hD)).map u).el m) := L.commutes hD F h x m

theorem word_colour {B : 𝒞} {t : X.A} {v} (h : t • L.e B - C.toGerms (L.letters.q v) ∈ C.vanish _ c.P.T (c.P.J.map (X.frobenius p n).ring))
    (φ : roots f (p ^ n) (c.M.map (L.scale hD n).toFunctor)) :
    ((L.levels hD c.atlas F).level n).word v φ = root (L.c.val * t) (push ((mapCoefficientsFunctor _ (L.scale hD n).toFunctor).map (c.e B)) φ) := by
  refine roots_ext fun x => .trans ?_ (L.value_colour hD n c h (IsSum.linear φ.2) x)
  have O := (L.exists_ops hD n c.atlas).choose_spec c (𝟙 _) (.chart (𝔄 := c.atlas) ())
  rw [CategoryTheory.Functor.map_id] at O
  have E := O.word (L.sym hD n).τ_mem (F.level n) (saturated_mod c.atlas.saturated _ _) v φ x
  rwa [Hom.el, modMap_id, show push (𝟙 _) φ = φ from roots_ext (by simp)] at E

end Laminates

end RamanujanBound.Variety.Covering
