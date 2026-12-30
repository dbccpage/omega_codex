import Mathlib

namespace PadicSections
namespace G
namespace GaloisConjugationEndomorphism

variable {K F : Type} [Field K] [Field F] [Algebra K F]

def beta (ph : F ≃+* F) (hph : ∀ a : K, ∃ b : K, ph (algebraMap K F a) = algebraMap K F b) :
    (F ≃ₐ[K] F) →* (F ≃ₐ[K] F) where
  toFun g := AlgEquiv.ofRingEquiv (f := ph.trans (g.toRingEquiv.trans ph.symm)) (fun a => by
      obtain ⟨b, hb⟩ := hph a
      show ph.symm (g (ph (algebraMap K F a))) = algebraMap K F a
      rw [hb, AlgEquiv.commutes, ← hb, RingEquiv.symm_apply_apply])
  map_one' := by
    ext y
    show ph.symm (ph y) = y
    exact RingEquiv.symm_apply_apply _ _
  map_mul' g h := by
    ext y
    show ph.symm (g (h (ph y))) = ph.symm (g (ph (ph.symm (h (ph y)))))
    rw [RingEquiv.apply_symm_apply]

theorem beta_apply (ph : F ≃+* F) (hph : ∀ a : K, ∃ b : K, ph (algebraMap K F a) = algebraMap K F b)
    (g : F ≃ₐ[K] F) (y : F) : beta ph hph g y = ph.symm (g (ph y)) := rfl

theorem beta_conj (ph : F ≃+* F) (hph : ∀ a : K, ∃ b : K, ph (algebraMap K F a) = algebraMap K F b)
    (g g' : F ≃ₐ[K] F) (h : ∀ y, g' y = ph (g (ph.symm y))) : beta ph hph g' = g := by
  ext y
  rw [beta_apply, h, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

theorem beta_continuous (ph : F ≃+* F)
    (hph : ∀ a : K, ∃ b : K, ph (algebraMap K F a) = algebraMap K F b)
    (hint : ∀ y : F, IsIntegral K y) : Continuous (beta ph hph) := by
  apply continuous_of_continuousAt_one (beta ph hph)
  rw [ContinuousAt, map_one]
  intro s hs
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  rw [krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, hE, hEs⟩ := hs
  let b := Module.finBasis K E
  let t : Set F := Set.range (fun i => ((b i : E) : F))
  have hEt : ∀ x ∈ E, x ∈ Algebra.adjoin K t := by
    intro x hx
    have h := congrArg (fun z : E => (z : F)) (b.sum_repr ⟨x, hx⟩)
    simp only at h
    rw [← h, AddSubmonoidClass.coe_finsetSum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [IntermediateField.coe_smul]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (show ((b i : E) : F) ∈ t from ⟨i, rfl⟩)) _
  have : Finite (ph '' t) := ((Set.finite_range _).image _).to_subtype
  have hfd : FiniteDimensional K (IntermediateField.adjoin K (ph '' t)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => hint x)
  refine ⟨IntermediateField.adjoin K (ph '' t), hfd, fun g' hg' => hEs ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have heq : ∀ y ∈ t, beta ph hph g' y = y := by
    intro y hy
    have : g' (ph y) = ph y := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg' _
      (IntermediateField.subset_adjoin _ _ ⟨y, hy, rfl⟩)
    rw [beta_apply, this, RingEquiv.symm_apply_apply]
  have hle : Algebra.adjoin K t ≤
      AlgHom.equalizer ((beta ph hph g' : F ≃ₐ[K] F) : F →ₐ[K] F) (AlgHom.id K F) :=
    Algebra.adjoin_le (fun y hy => heq y hy)
  exact hle (hEt x hx)

end GaloisConjugationEndomorphism
end G
end PadicSections
