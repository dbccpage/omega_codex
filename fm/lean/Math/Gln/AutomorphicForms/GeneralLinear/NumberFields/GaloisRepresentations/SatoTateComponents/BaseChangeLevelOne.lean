import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.MinkowskiLevelOne

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed Rep Corresponds)
open Subgroup (connectedComponentOfOne)
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ Irr)

namespace scene

theorem component_le {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.FiniteIndex] (c : IsClosed (H : Set G)) :
    connectedComponentOfOne G ≤ H :=
  IsClopen.connectedComponent_subset ⟨c, H.isOpen_of_isClosed_of_finiteIndex c⟩ H.one_mem

theorem mem_range {E : Type} [Field E] [NumberField E] (e : E →+* Qbar) (q : Qbar) (h : ∀ s : GalQ, (∀ x, s (e x) = e x) → s q = q) : q ∈ Set.range e := by
  have : q ∈ e.toRatAlgHom.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup e.toRatAlgHom.fieldRange]
    exact fun s => h s.1 fun x => s.2 ⟨_, x, rfl⟩
  exact this

theorem range_normal {K M : Type} [Field K] [Field M] [Algebra K M] [_root_.Normal K M] (j e : M →+* Qbar) (h : j.comp (algebraMap K M) = e.comp (algebraMap K M)) (m : M) :
    j m ∈ Set.range e := by
  let _ := (e.comp (algebraMap K M)).toAlgebra
  let _ := e.toAlgebra
  have : IsScalarTower K M Qbar := .of_algebraMap_eq fun _ => rfl
  exact ⟨_, AlgHom.restrictNormal_commutes (⟨j, fun x => congr($h x)⟩ : M →ₐ[K] Qbar) M m⟩

variable {K : Type} [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  {Λ : LanglandsGroupTheory.Labels N K} {J : Type} [Fintype J] {n : J → ℕ} {α : J → Sys K} {σ : ∀ i, Rep Λ.group (n i)} {D : Data n α}

theorem base {gal ε} (r : Rich Λ gal ε) (h : ∀ i, ST.NoFlow Λ (σ i) ∧ Corresponds Λ (σ i) (α i)) {φ : Λ.group →ₜ* D.G} (onto : Function.Surjective φ) (val : ∀ w i, (φ w).1 i = σ i w)
    {j : D.M →+* Qbar} (hj : ∀ w m, j (D.κ (φ w) m) = gal w (j m)) (E : Type) [Field E] [NumberField E] [Algebra K E] :
    ∃ (Λ' : LanglandsGroupTheory.Labels N E) (c : Λ'.group →ₜ* Λ.group) (e : E →+* Qbar), Res Λ Λ' c ∧ e.comp (algebraMap K E) = ε ∧ connectedComponentOfOne D.G ≤ (φ.comp c).1.range ∧
      (∀ x, x ∈ (φ.comp c).1.range ↔ ∀ m, j m ∈ Set.range e → D.κ x m = m) ∧ ST.LawIn n (fun i => SatakeSystemBackground.res E (α i)) ((φ.comp c).1.range.map D.G.subtype) := by
  obtain ⟨Λ', c, y, e, hc, he, hs, res⟩ := r.res E
  obtain ⟨G, law, mem⟩ := ST.st_law Λ' J n (fun i => (σ i).comp c) (fun i => SatakeSystemBackground.res E (α i)) fun i =>
    ⟨fun u t k => (h i).1 (c u) t (by rw [hc, k, mul_assoc, Z.real_comm, inv_mul_cancel_left]), res _ _ _ (h i).2⟩
  obtain rfl : G = (φ.comp c).1.range.map D.G.subtype := Subgroup.ext fun g => (mem g).trans
    ⟨fun ⟨u, k⟩ => ⟨_, ⟨u, rfl⟩, k ▸ funext (val _)⟩, fun ⟨_, ⟨u, rfl⟩, k⟩ => ⟨u, k ▸ funext (val _)⟩⟩
  have : Λ'.group.FiniteIndex := ⟨Λ'.index ▸ Module.finrank_pos.ne'⟩
  have : (Λ'.group.comap ((MulAut.conj y).toMonoidHom.comp Λ.group.subtype)).FiniteIndex := ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have : ((φ.comp c).1.range.comap φ.1).FiniteIndex := Subgroup.finiteIndex_of_le (H := Λ'.group.comap ((MulAut.conj y).toMonoidHom.comp Λ.group.subtype))
    fun w m => ⟨⟨_, m⟩, congrArg φ (Subtype.ext ((hc _).trans (by simp [mul_assoc])))⟩
  have : (φ.comp c).1.range.FiniteIndex := ⟨Subgroup.index_comap_of_surjective _ (f := φ.1) onto ▸ this.1⟩
  have le := component_le (φ.comp c).1.range <| by
    rw [← Subgroup.comap_map_eq_self_of_injective D.G.subtype_injective (φ.comp c).1.range]
    exact (isCompact_iff_compactSpace.2 law.1).isClosed.preimage continuous_subtype_val
  refine ⟨Λ', c, e, res, he, le, fun x => ⟨?_, fun k => ?_⟩, law⟩
  · rintro ⟨u, rfl⟩ m ⟨x, k⟩
    exact j.injective ((hj _ _).trans (k ▸ (hs _).1 ⟨u, rfl⟩ x))
  · have : D.κ x ∈ (D.κ.comp (φ.comp c)).1.range := by
      rw [← IntermediateField.fixingSubgroup_fixedField (D.κ.comp (φ.comp c)).1.range]
      refine fun m => k m (mem_range e _ fun s f => ?_)
      obtain ⟨u, rfl⟩ := (hs s).2 f
      exact (hj _ _).symm.trans (congrArg j (m.2 ⟨_, u, rfl⟩))
    obtain ⟨u, k⟩ := this
    have := mul_mem (show φ (c u) ∈ (φ.comp c).1.range from ⟨u, rfl⟩) (le ((D.ker ((φ (c u))⁻¹ * x)).1 (by rw [map_mul, map_inv, ← k]; exact inv_mul_cancel _)))
    rwa [mul_inv_cancel_left] at this

end scene

theorem s_scene (r : SatoTateAuxiliaryProperty) (d : ForLabels fun Λ _ => St_data Λ) (h : ForLabels fun Λ ι => St_hodge Λ ι) : SettingExists := fun t K _ _ => by
  obtain ⟨L, _, _, Θ, Z, N, Λ, gal, ε, hE, hA, R⟩ := r t K
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  obtain ⟨_, _, P⟩ := MainTheorems₃.parametric t (MainTheorems₃.potential t)
  obtain ⟨g, g₁, g₂⟩ := h K hE hA hι Λ ((P.covers K).2.2.1 hE hA hι Λ).1
  choose j γ hj us eq using R.galois
  refine ⟨L, _, ‹_›, Θ, Z, N, Λ, hE, hA, fun J _ n α σ k => ?_⟩
  obtain ⟨D, φ, law, onto, val, κ⟩ := d K hE hA hι Λ (fun M _ _ _ _ => ⟨γ M, us M⟩) J n α σ k
  have eq' (w m) : j D.M (D.κ (φ w) m) = gal w (j D.M m) := by rw [κ]; exact eq ..
  have b := scene.base R k onto val eq'
  refine ⟨D, φ, law, ⟨fun i => (k i).2, onto, val, fun E _ _ _ => ?_, ?_⟩, fun m => ⟨fun v a s => ?_, fun E _ _ _ => ?_, fun l s => ?_, m.1, m.2⟩⟩
  · obtain ⟨Λ', c, e, p, -, le, -⟩ := b E
    exact ⟨Λ', c, p, le⟩
  · obtain ⟨Λ', c, e, p, he, le, q, -⟩ := b D.M
    exact ⟨Λ', c, p, le_antisymm (fun x m => (D.ker x).1 (AlgEquiv.ext fun z => (q x).1 m z (scene.range_normal _ _ ((hj _).trans he.symm) z))) le⟩
  · obtain ⟨I, w, p, q⟩ := R.place v
    have p i := (s i).elim fun Y y => p _ (σ i) _ Y _ (k i).2 y.1 y.2
    refine ⟨q D.M _ (hj _) fun x m z => ?_, _, (φ w).2, funext fun i => by rw [spec, val, (p i).2]⟩
    rw [← eq', show φ x = 1 from Subtype.ext (funext fun i => (val x i).trans ((p i).1 x m)), map_one]; rfl
  · obtain ⟨Λ', c, e, -, he, -, q⟩ := b E
    exact ⟨_, e, _, (hj _).trans he.symm, q⟩
  · exact ⟨fun τ => φ.comp (g τ), fun τ ζ i => (congrArg (·.1.charpoly.roots) (val _ i)).trans (g₁ _ _ _ _ (k i).2 (s i) τ ζ), g₂ D.G φ onto⟩

theorem levelOne : LevelOne := fun J _ n α D ex h => by
  choose Y a hY using h
  refine GaussianFoundations.Lie.component_eq_top.1 (top_unique fun x _ => (D.ker x).1 (@ST.MinkowskiRankTwo.eq_one _ _ _ D.alg D.gal (fun Q _ g k => ?_) _))
  let P : Pl D.M := ⟨Q, inferInstance, Ideal.IsMaximal.ne_bot_of_isIntegral_int ‹_›⟩
  exact (ex.unram _ (a _) fun i => ⟨_, hY _ i⟩).1 P g rfl k

end GeneralLinearForms.Link.SatoTateComponents
