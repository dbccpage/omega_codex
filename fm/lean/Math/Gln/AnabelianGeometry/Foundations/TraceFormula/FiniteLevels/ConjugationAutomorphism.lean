import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Statements

noncomputable section

namespace PadicSections
namespace G
namespace GaloisConjugationBicontinuous

open scoped Topology

variable {L T : Type} [Field L] [Field T] [Algebra L T]

def conjAlgEquivByRingEquiv (ps : T ≃+* T) (h2 : ∀ x : L, ∃ y : L, ps.symm (algebraMap L T x) = algebraMap L T y)
    (g : T ≃ₐ[L] T) : T ≃ₐ[L] T :=
  AlgEquiv.ofRingEquiv (f := (ps.symm.trans g.toRingEquiv).trans ps) (by
    intro x
    obtain ⟨y, hy⟩ := h2 x
    simp only [RingEquiv.trans_apply, hy, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    rw [← hy, RingEquiv.apply_symm_apply])

theorem conjAlgEquivByRingEquiv_apply (ps : T ≃+* T)
    (h2 : ∀ x : L, ∃ y : L, ps.symm (algebraMap L T x) = algebraMap L T y)
    (g : T ≃ₐ[L] T) (x : T) : conjAlgEquivByRingEquiv ps h2 g x = ps (g (ps.symm x)) := rfl

def conjMulEquivByRingEquiv (ps : T ≃+* T) (h1 : ∀ x : L, ∃ y : L, ps (algebraMap L T x) = algebraMap L T y)
    (h2 : ∀ x : L, ∃ y : L, ps.symm (algebraMap L T x) = algebraMap L T y) :
    (T ≃ₐ[L] T) ≃* (T ≃ₐ[L] T) where
  toFun := conjAlgEquivByRingEquiv ps h2
  invFun := conjAlgEquivByRingEquiv ps.symm (by simpa using h1)
  left_inv g := by ext x; simp [conjAlgEquivByRingEquiv_apply]
  right_inv g := by ext x; simp [conjAlgEquivByRingEquiv_apply]
  map_mul' g h := by ext x; simp [conjAlgEquivByRingEquiv_apply]

def preF (ps : T ≃+* T) (h1 : ∀ x : L, ∃ y : L, ps (algebraMap L T x) = algebraMap L T y)
    (E : IntermediateField L T) : IntermediateField L T where
  carrier := {y | ps y ∈ E}
  mul_mem' {a b} ha hb := by
    show ps (a * b) ∈ E
    rw [map_mul]; exact E.mul_mem ha hb
  one_mem' := by show ps 1 ∈ E; rw [map_one]; exact E.one_mem
  add_mem' {a b} ha hb := by
    show ps (a + b) ∈ E
    rw [map_add]; exact E.add_mem ha hb
  zero_mem' := by show ps 0 ∈ E; rw [map_zero]; exact E.zero_mem
  algebraMap_mem' r := by
    show ps (algebraMap L T r) ∈ E
    obtain ⟨y, hy⟩ := h1 r
    rw [hy]; exact E.algebraMap_mem y
  inv_mem' a ha := by
    show ps a⁻¹ ∈ E
    rw [map_inv₀]; exact E.inv_mem ha

theorem finiteDimensional_preimageField (ps : T ≃+* T) (h1 : ∀ x : L, ∃ y : L, ps (algebraMap L T x) = algebraMap L T y)
    (h2 : ∀ x : L, ∃ y : L, ps.symm (algebraMap L T x) = algebraMap L T y)
    (E : IntermediateField L T) (hE : FiniteDimensional L E) :
    FiniteDimensional L (preF ps h1 E) := by
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule L E).FG)
  let V : Submodule L T := Submodule.span L ((fun z : E => ps.symm (z : T)) '' (t : Set E))
  have hV : FiniteDimensional L V :=
    FiniteDimensional.span_of_finite L (Set.Finite.image _ t.finite_toSet)
  have key : ∀ z : E, z ∈ Submodule.span L (t : Set E) → ps.symm (z : T) ∈ V := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · intro x hx
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    · simp
    · intro x y _ _ hx hy
      simpa using V.add_mem hx hy
    · intro c x _ hx
      obtain ⟨c', hc'⟩ := h2 c
      have : ps.symm ((c • x : E) : T) = c' • ps.symm (x : T) := by
        rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, hc', ← Algebra.smul_def]
      rw [this]
      exact V.smul_mem c' hx
  have hle : (preF ps h1 E).toSubalgebra.toSubmodule ≤ V := by
    intro y hy
    have hy' : ps y ∈ E := hy
    have := key ⟨ps y, hy'⟩ (by rw [ht]; exact Submodule.mem_top)
    simpa using this
  have := Submodule.finiteDimensional_of_le hle
  exact this

theorem continuous_conjAlgEquivByRingEquiv (ps : T ≃+* T) (h1 : ∀ x : L, ∃ y : L, ps (algebraMap L T x) = algebraMap L T y)
    (h2 : ∀ x : L, ∃ y : L, ps.symm (algebraMap L T x) = algebraMap L T y) :
    Continuous (conjAlgEquivByRingEquiv ps h2) := by
  let f : (T ≃ₐ[L] T) →* (T ≃ₐ[L] T) := (conjMulEquivByRingEquiv ps h1 h2).toMonoidHom
  have hf : ContinuousAt f 1 := by
    rw [ContinuousAt, map_one]
    intro s hs
    rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
    rw [krullTopology_mem_nhds_one_iff] at hs
    obtain ⟨E, hE, hEs⟩ := hs
    refine ⟨preF ps h1 E, finiteDimensional_preimageField ps h1 h2 E hE, fun g hg => hEs ?_⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    intro x hx
    show ps (g (ps.symm x)) = x
    have hm : ps.symm x ∈ preF ps h1 E := by
      show ps (ps.symm x) ∈ E
      rw [RingEquiv.apply_symm_apply]; exact hx
    rw [hg _ hm, RingEquiv.apply_symm_apply]
  exact continuous_of_continuousAt_one f hf

end GaloisConjugationBicontinuous

open GaloisConjugationBicontinuous in
theorem twistedFrobeniusConjBicontinuous_holds : PadicSections.G.TraceFormulaFiniteLevelParts.TwistedFrobeniusConjBicontinuous := by
  intro k L A _ _ _ _ _ l S Q ph hph
  refine ⟨conjMulEquivByRingEquiv ph hph.2.1 hph.2.2.1, continuous_conjAlgEquivByRingEquiv ph hph.2.1 hph.2.2.1,
    continuous_conjAlgEquivByRingEquiv ph.symm (by simpa using hph.2.2.1) (by simpa using hph.2.1), fun g x => rfl⟩

end G
end PadicSections
