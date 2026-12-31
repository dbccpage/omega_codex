import Gln.AnabelianGeometry.CoveringTowers.Crowell.Transition
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Stage
import Gln.AnabelianGeometry.CoveringTowers.Surface.AlexanderMap

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Lifts

variable {p : ℕ} [Fact p.Prime] {E Y T : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [Group Y] [TopologicalSpace Y] [CommGroup T] [TopologicalSpace T]

theorem exists_layerHom {N : Subgroup E} [N.Normal] (hN : IsClosed (N : Set E))
    (π : Y →ₜ* E ⧸ derived N 1) :
    ∃ τ : above π N →ₜ* Layer N, ∀ x (u : N), τ x = Layer.mk N u ↔ π x = u.1 := by
  have := isClosed_derived_succ N 0
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
  let ι := layerToQuotient N
  have hι (u : N) : ι (Layer.mk N u) = u.1 := layerToQuotient_mk N u
  have inj : Function.Injective ι := layerToQuotient_injective N
  have (x : above π N) : ∃ t, ι t = π x := by
    obtain ⟨e, he, h⟩ := mem_above.1 x.2
    exact ⟨_, (hι ⟨e, he⟩).trans h⟩
  choose τ hτ using this
  refine ⟨⟨.mk' τ fun x y => inj (by simp [hτ]), ?_⟩, fun x u => ?_⟩
  · exact ((map_continuous ι).isClosedEmbedding inj).continuous_iff.2
      (((map_continuous π).comp continuous_subtype_val).congr fun x => (hτ x).symm)
  · rw [← hτ, ← hι]
    exact inj.eq_iff.symm

theorem exists_linearEquiv {W : Subgroup E} {K K' : Crowell p T} {τ : W →ₜ* T}
    {q : derived W 1 →ₜ* Multiplicative K'.module} (hq : K'.IsAlexanderMap τ q) (c : E → K.module)
    (cont : ContinuousOn c (derived W 1))
    (mul : ∀ x ∈ derived W 1, ∀ y ∈ derived W 1, c (x * y) = c x + c y)
    (conj : ∀ w : W, ∀ x ∈ derived W 1, c (w * x * w.1⁻¹) = Iwasawa.of p (τ w) • c x)
    (B : Submodule ℤ_[p] K.module) [Module.Finite ℤ_[p] (K.module ⧸ B)]
    (hB : ∀ v ∈ B, ∃ x ∈ derived W 1, c x = v) :
    ∃ l : K'.module ≃ₗ[Iwasawa p T] K.module, ∀ x, l (q x).toAdd = c x := by
  have := K.isFree
  have := IsFree.isTopologicalGroup p T
  have := IsFree.compactSpace p T
  have : T2Space (Multiplicative K.module) := inferInstanceAs (T2Space K.module)
  have : T2Space (Multiplicative K'.module) := inferInstanceAs (T2Space K'.module)
  have : CompactSpace (derived W 1) :=
    isCompact_iff_compactSpace.1 (isClosed_derived_succ W 0).isCompact
  let c' : derived W 1 →ₜ* Multiplicative K.module :=
    ⟨.mk' (fun x => .ofAdd (c x)) fun x y => mul x x.2 y y.2,
      cont.comp_continuous continuous_subtype_val Subtype.property⟩
  have hker (x) (hx : q x = 1) : c' x = 1 := Layer.apply_eq_one c' ((hq.eq_one_iff x).1 hx)
  let l' := Profinite.descend q hq.surjective c' hker
  let l (v : K'.module) : K.module := (l' (.ofAdd v)).toAdd
  have hl (x) : l (q x).toAdd = c x := Profinite.descend_apply q hq.surjective c' hker x
  have hadd (v w) : l (v + w) = l v + l w := map_mul l' (.ofAdd v) (.ofAdd w)
  have hcont : Continuous l := map_continuous l'
  have hsmul (a : Iwasawa p T) (v) : l (a • v) = a • l v := by
    induction a using Iwasawa.induction_on with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | of t =>
      obtain ⟨w, rfl⟩ := hq.scalar_surjective t
      obtain ⟨x, rfl⟩ := (Multiplicative.toAdd.surjective.comp hq.surjective) v
      have hx := (normalizer_le_normalizer_derived W 1 (Subgroup.le_normalizer w.2) x).1 x.2
      rw [Function.comp_apply, ← hq.conj w x ⟨_, hx⟩ rfl, hl, hl, conj w x x.2]
    | add a b ha hb => rw [add_smul, hadd, ha, hb, add_smul]
  let L : K'.module →ₗ[Iwasawa p T] K.module := ⟨⟨l, hadd⟩, hsmul⟩
  have hle : B ≤ LinearMap.range (L.restrictScalars ℤ_[p]) := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := hB v hv
    exact ⟨_, hl ⟨x, hx⟩⟩
  let f : K'.Transition K (.id T) := ⟨L.restrictScalars ℤ_[p],
    (Crowell.isSemilinear_linearMap L).map_smul, .of_surjective _ (Submodule.factor_surjective hle)⟩
  exact ⟨.ofBijective L (f.bijective Function.bijective_id), hl⟩

end Lifts

end MainClauses.AnabelianReciprocity.Tower
