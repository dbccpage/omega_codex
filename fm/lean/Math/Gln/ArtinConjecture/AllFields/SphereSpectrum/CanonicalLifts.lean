import Gln.ArtinConjecture.AllFields.SphereSpectrum.ChainDiagram
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.CanonicalLift
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open CategoryTheory Ch ArtinAllFields.Cx Filter
variable {p N : ℕ} [Fact p.Prime] {K R G J : Type} [Field K] [NumberField K] [CommRing R] [Group G] [MulSemiringAction G K] [SmallCategory J]
  {X : Side p K} {S : Set (Pl K)}

theorem meanClosed_coef {W : Type} [AddCommGroup W] [Module R W] [Mean p W] {π : Submodule R (GA K N → W)} (h : MeanClosed p (π : Set (GA K N → W))) (S U) :
    MeanClosed p (coef S U π : Set (GA K N → W)) := by
  refine ⟨fun v m => ⟨fun x => h.mem _ fun k => (m k).1 x, fun u hu a => congrArg mean (funext fun k => (m k).2.1 u hu a),
    (eventually_all.2 fun k => (m k).2.2.1).mono fun x e a => congrArg mean (funext fun k => e k a), ?_⟩⟩
  obtain ⟨C, c, z⟩ := (m 0).2.2.2
  exact ⟨C, c, fun a n => mean_eq_zero 0 (z a n)⟩

namespace Vals
variable {W : J → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)] [∀ j, Mean p (W j)] (V : Vals N K R G W)

variable (p) in
structure HasMeans : Prop where
  closed : ∀ j, MeanClosed p (V.π j : Set (GA K N → W j))
  isMean : ∀ {i j} (φ : i ⟶ j), IsMean p (V.map φ)

abbrev scalars {B : Type} [Monoid B] (β : B →* R) : Vals N K R G fun j : J × SingleObj B => W j.1 where
  π j := V.π j.1
  σ φ := V.σ φ.1
  map φ := β φ.2 • V.map φ.1
  σ_comp _ _ := V.σ_comp _ _
  map_id j w := show β 1 • V.map (𝟙 _) w = w by rw [map_one, one_smul, V.map_id]
  map_comp φ ψ w := by
    have h (a b : B) : β (a * b) • V.map (φ.1 ≫ ψ.1) w = β a • V.map ψ.1 (β b • V.map φ.1 w) := by rw [map_mul, mul_smul, V.map_comp, map_smul]
    exact h ψ.2 φ.2
  mem φ f h := (V.π _).smul_mem (β φ.2) (V.mem φ.1 f h)

namespace HasMeans
variable {V} (me : V.HasMeans p)

omit [Fact p.Prime] in
include me in
theorem scalars {B : Type} [Monoid B] {β : B →* R} (h : ∀ j b, IsMean p fun w : W j => β b • w) : (V.scalars β).HasMeans p :=
  ⟨fun _ => me.closed _, fun φ => (h _ φ.2).comp (me.isMean φ.1)⟩

abbrev functionMeanDiagram : MeanDiagram p fun j => GA K N → W j :=
  ⟨⟨fun φ => .mk' (V.fn φ) fun _ _ => funext fun _ => map_add (V.map φ) _ _, V.fn_id, V.fn_comp⟩, fun φ _ => funext fun _ => me.isMean φ _⟩

variable (V) in
abbrev _root_.ArtinAllFields.SphereSpectrum.Vals.galoisDiagramAction : GAct J (GeneralLinearOver K N) :=
  ⟨fun φ => generalLinearEmbeddingMap (gal K (V.σ φ)), fun _ _ => by rw [σ_id, gal_one]; rfl, fun _ _ _ => by rw [σ_comp, gal_mul]; rfl⟩

variable [NeZero N] (h : IsGalLev G X S)

omit [NeZero N] [Fact p.Prime] in
include h in
theorem _root_.ArtinAllFields.SphereSpectrum.IsGalLev.adelicGeneralLinearMap_inv_emb (σ : G) (γ : GeneralLinearOver K N) : adelicGeneralLinearMap (gal K σ⁻¹) (X.emb (generalLinearEmbeddingMap (gal K σ) γ)) = X.emb γ := by
  rw [← adelicGeneralLinearMap_emb (h.side σ), ← adelicGeneralLinearMap_comp, ← gal_mul, inv_mul_cancel, gal_one, adelicGeneralLinearMap_id]

abbrev layerChainDiagram (A : Set (Pos K)) (hA : A = ∅ ∨ A = .univ := by simp) : SystemDiagram p fun j => X.sys (coef S (cong p K N) (V.π j)) A where
  toGAct := V.galoisDiagramAction
  toMeanDiagram := me.functionMeanDiagram
  act φ := vertexEmbeddingMap (gal K (V.σ φ))
  act_id := by simp
  act_comp := by simp [σ_comp, gal_mul, vertexEmbeddingMap_comp]
  valid j := ⟨X.valid_sys, fun _ _ => rfl, fun s _ => .vanish (meanClosed_coef (me.closed j) _ _) (X.alive A s) fun _ _ => .rfl⟩
  isMap φ := h.isMap_sys (V.mem φ) hA
  eqv φ γ f := funext fun a => congrArg (V.map φ ∘ f) (by rw [map_mul, map_inv, h.adelicGeneralLinearMap_inv_emb])

abbrev sourceSystemDiagram : SystemDiagram p fun j => srcSys G X (coef S (cong p K N) (V.π j)) where
  toGAct := V.galoisDiagramAction
  toMeanDiagram := me.functionMeanDiagram
  act φ := galoisActVertex (V.σ φ)
  act_id := by simp [galoisActVertex]
  act_comp := by simp [galoisActVertex, σ_comp, gal_mul, vertexEmbeddingMap_comp, mul_assoc]
  valid j := ⟨valid_src X.valid_sys, fun _ _ => rfl, fun _ _ => .bot (meanClosed_coef (me.closed j) _ _) fun _ _ => .rfl⟩
  isMap φ := h.isMap_src (V.mem φ)
  eqv := (me.layerChainDiagram h ∅).eqv

variable [Algebra (ZMod p) R] [∀ j, Module (ZMod p) (W j)] [StableData p] [Stable p]

theorem sph_fst : Sph (𝟭 J) ((me.sourceSystemDiagram h).lift 1) ((me.layerChainDiagram h .univ).lift 1) 0 fun j =>
    (srcSys G X (coef S (cong p K N) (V.π j))).map (X.sys (coef S (cong p K N) (V.π j)) .univ) Prod.fst id := by
  have := (me.layerChainDiagram h .univ).sph_map 1 (me.sourceSystemDiagram h) (𝟭 J) (r := .id _) (π := Prod.fst) (f := fun _ => id)
    (fun j => ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id, by
      rintro _ _ _ _ rfl; exact zero_mem _⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ => sub_self _
  rwa [map_one] at this

theorem sph_res : Sph (𝟭 J) ((me.layerChainDiagram h .univ).lift 1) ((me.layerChainDiagram h ∅).lift 1) 0 fun j =>
    (X.sys (coef S (cong p K N) (V.π j)) .univ).map (X.sys (coef S (cong p K N) (V.π j)) ∅) id id := by
  have := (me.layerChainDiagram h ∅).sph_map 1 (me.layerChainDiagram h .univ) (𝟭 J) (r := .id _) (π := id) (f := fun _ => id)
    (fun j => ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id,
      fun _ _ _ _ z a _ => z a fun _ _ => .inr (.inr trivial)⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ => sub_self _
  rwa [map_one] at this

end ArtinAllFields.SphereSpectrum.Vals.HasMeans
