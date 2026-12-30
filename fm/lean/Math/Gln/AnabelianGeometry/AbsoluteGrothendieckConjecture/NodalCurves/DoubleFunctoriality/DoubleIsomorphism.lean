import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleExtensionMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ExtensionFunctoriality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.ActionExtension

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

section
variable {p : ℕ} [Fact p.Prime]
  {F D F' D' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] [CompactSpace D'] [T2Space D']
  [TotallyDisconnectedSpace D']
  {n G G' : ℕ} {x : Fin n → F} {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F}
  {t : Fin n → D} {c0 : Fin n}
  {x' : Fin n → F'} {A' B' : Fin G' → (⊤ : Subgroup D')} {j j' : F' →* D'} {r' : D' →* F'}
  {t' : Fin n → D'} {c0' : Fin n}

theorem exists_mulEquiv_doubles_extending (hD : Dbl p x A B i i' r t c0) (hD' : Dbl p x' A' B' j j' r' t' c0') (φ : F ≃* F')
    (hφ : Continuous φ) (u : ℤ_[p]ˣ) (hmk : MkBy p x x' φ u) :
    ∃ Φ : D ≃* D', Continuous Φ ∧ (∀ z, Φ (i z) = j (φ z)) ∧ ∃ s : D', ∀ z, Φ (i' z) = s * j' (φ z) * s⁻¹ := by
  have hφs : Continuous φ.symm := as_symm_cont φ hφ
  have hmk' := as_mk_symm hφ hmk
  choose f hf using hmk
  choose f' hf' using hmk'
  obtain ⟨h, h', s, hc, hc', hhh, hi, hi'⟩ := exists_hom_doubles_with_leftInverse hD hD' φ hφ u f hf
  obtain ⟨k, k', s2, kc, kc', kkk, ki, ki'⟩ := exists_hom_doubles_with_leftInverse hD' hD φ.symm hφs u⁻¹ f' hf'
  have hs1 : Function.Surjective h' := fun z => ⟨h z, hhh z⟩
  have hs2 : Function.Surjective k' := fun z => ⟨k z, kkk z⟩
  have hinj : Function.Injective (h'.comp k') :=
    ProPTreeDecomposition.DoubleActionExtension.surfaceGroup_hopfian p hD.1 hD.2.1 (h'.comp k') (hc'.comp kc') (hs1.comp hs2)
  refine ⟨MulEquiv.ofBijective k' ⟨Function.Injective.of_comp (f := ⇑h') hinj, hs2⟩, kc', fun z => ?_, (k' s2)⁻¹, fun z => ?_⟩
  · have e : i z = k (j (φ z)) := by rw [ki, MulEquiv.symm_apply_apply]
    show k' (i z) = _
    rw [e, kkk]
  · have e : i' z = s2⁻¹ * k (j' (φ z)) * s2 := by rw [ki', MulEquiv.symm_apply_apply]; group
    show k' (i' z) = _
    rw [e, map_mul, map_mul, map_inv, kkk, inv_inv]
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
