import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Classes
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.Homology

variable {K k : Type} [Field K] [Field k] [Algebra K k] {X : Extension K} (M : X.Model k)

def geometricMap : M.C.geometric →* X.Δ :=
  (M.f.comp M.C.geometric.subtype).codRestrict _ fun s => M.map.le ⟨s, s.2, rfl⟩

theorem continuous_geometricMap : Continuous (geometricMap M) :=
  (M.continuous.comp continuous_subtype_val).subtype_mk _

theorem geometricMap_surjective : Function.Surjective (geometricMap M) := fun x =>
  let ⟨s, hs, h⟩ := M.map.ge x.2
  ⟨⟨s, hs⟩, Subtype.ext h⟩

theorem cuspidal_or_eq_one {W} (hW : W ∈ M.C.places) {s} (hs : s ∈ M.C.inertia W) :
    M.f s ∈ X.cuspidal ∨ M.f s = 1 := by
  by_cases h : W.comap (algebraMap M.C.F M.C.Ω) ∈ M.C.cusps
  · exact .inl ⟨(M.C.inertiaGroup W).map M.f, M.cuspGroups.ge ⟨W, hW, h, rfl⟩, s, hs, rfl⟩
  · exact .inr (M.ker.ge (Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨W, hW, h, hs⟩))).1

theorem exists_descent [CharZero k] {A : Type} [Group A] [TopologicalSpace A] [T1Space A]
    (l : M.C.geometric →* A) (hc : Continuous l)
    (h0 : ∀ W ∈ M.C.places, ∀ s : M.C.geometric, s.1 ∈ M.C.inertia W → l s = 1) :
    ∃ g : X.Δ →* A, Continuous g ∧ (∀ s, g (geometricMap M s) = l s) ∧
      ∀ x : X.Δ, x.1 ∈ X.cuspidal → g x = 1 := by
  have hker : M.C.kernel ≤ l.ker.map M.C.geometric.subtype := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      (M.C.isClosed_geometric.isClosedMap_subtype_val _ (isClosed_singleton.preimage hc))
    rintro s ⟨W, hW, -, hs⟩
    exact ⟨⟨s, M.C.inertia_subset_geometric hW hs⟩, h0 W hW _ hs, rfl⟩
  have hle : (geometricMap M).ker ≤ l.ker := fun s hs => by
    obtain ⟨t, ht, hts⟩ := hker (M.ker.le ⟨congrArg Subtype.val hs, s.2⟩)
    exact (Subtype.ext hts : t = s) ▸ ht
  obtain ⟨g, hg⟩ : ∃ g : X.Δ →* A, ∀ s, g (geometricMap M s) = l s :=
    ⟨(geometricMap M).liftOfSurjective (geometricMap_surjective M) ⟨l, hle⟩,
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  refine ⟨g, ?_, hg, ?_⟩
  · have : CompactSpace M.C.geometric :=
      isCompact_iff_compactSpace.1 M.C.isClosed_geometric.isCompact
    exact ((continuous_geometricMap M).isClosedMap.isQuotientMap (continuous_geometricMap M)
      (geometricMap_surjective M)).continuous_iff.2 (hc.congr fun s => (hg s).symm)
  · rintro x ⟨I, hI, hx⟩
    obtain ⟨W, hW, -, hIW⟩ := M.cuspGroups.le hI
    obtain ⟨s, hs, hsx⟩ := hIW.le hx
    obtain rfl : geometricMap M ⟨s, M.C.inertia_subset_geometric hW hs⟩ = x := Subtype.ext hsx
    exact (hg _).trans (h0 W hW _ hs)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.Homology

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
open NumberField Matrix Layers.Classes Layers.Homology

section homology
variable {K k : Type} [Field K] [Field k] {X : Extension K} {Y : X.Level}
  [Algebra Y.L k] {ℓ : ℕ} [Fact ℓ.Prime]

theorem Level.Layer.cohomology_model (V : Y.Layer ℓ) (M : Y.toExtension.Model k) :
    LinearIndependent ℚ_[ℓ] (fun i (s : M.C.geometric) => V.cls (Y.inclusion (M.f s)) i) ∧
    ∀ l : M.C.geometric → ℚ_[ℓ], (∃ c, ∀ s, l s = c ⬝ᵥ V.cls (Y.inclusion (M.f s))) ↔
      Continuous l ∧ (∀ s t, l (s * t) = l s + l t) ∧
        ∀ W ∈ M.C.places, ∀ s : M.C.geometric, s.1 ∈ M.C.inertia W → l s = 0 := by
  have hm (s : M.C.geometric) : Y.inclusion (M.f s) ∈ Y.geom :=
    ⟨(M.f s).2, (Y.mem_ker_proj _).1 (geometricMap M s).2⟩
  refine ⟨?_, fun l => ⟨?_, ?_⟩⟩
  · rw [← span_flip_eq_top_iff_linearIndependent, eq_top_iff, ← V.span_cls]
    refine Submodule.span_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs⟩ := geometricMap_surjective M ⟨⟨x, hx.1⟩, (Y.mem_ker_proj _).2 hx.2⟩
    exact ⟨s, congrArg (fun y : Y.toExtension.Δ => V.cls (Y.inclusion y)) hs⟩
  · rintro ⟨c, hc⟩
    refine ⟨?_, fun s t => ?_, fun W hW s hs => ?_⟩
    · have hi : Continuous Y.inclusion := continuous_subtype_val
      rw [funext hc]
      exact continuous_const.dotProduct (V.continuousOn_cls.comp_continuous
        (hi.comp (M.continuous.comp continuous_subtype_val)) hm)
    · rw [hc, hc, hc, Subgroup.coe_mul, map_mul, map_mul, V.cls_mul (hm s) (hm t), dotProduct_add]
    · obtain ⟨_, ⟨I, hI, rfl⟩, h⟩ | h := cuspidal_or_eq_one M hW hs
      · rw [hc, V.cls_of_cuspidal (x := Y.inclusion (M.f s)) ⟨I, hI, h⟩, dotProduct_zero]
      · rw [hc, h, map_one, cls_one V, dotProduct_zero]
  · rintro ⟨hc, ha, h0⟩
    have : CharZero k := charZero_of_injective_algebraMap (algebraMap Y.L k).injective
    have : T1Space (Multiplicative ℚ_[ℓ]) := inferInstanceAs (T1Space ℚ_[ℓ])
    obtain ⟨g, hgc, hg, hg0⟩ :=
      exists_descent M (MonoidHom.mk' (fun s => Multiplicative.ofAdd (l s)) ha) hc h0
    let f : Y.H1 ℓ := ⟨fun x => (g x).toAdd, hgc, g.map_mul,
      fun x ⟨I, hI, hx⟩ => hg0 x ⟨_, ⟨I, hI, rfl⟩, hx⟩⟩
    exact ⟨V.basis.repr f, fun s => (congrArg Multiplicative.toAdd (hg s)).symm.trans
      (apply_eq_dotProduct_cls V f (geometricMap M s))⟩

end homology

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
