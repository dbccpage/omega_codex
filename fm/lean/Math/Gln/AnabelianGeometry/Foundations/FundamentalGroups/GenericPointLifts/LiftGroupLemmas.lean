import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def ContinuousConjAut {l : ℕ} (D : SdDatum l) (e : D.E) : D.E ≃ₜ* D.E where
  toMulEquiv := MulAut.conj e
  continuous_toFun := by
    show Continuous (fun x : D.E => e * x * e⁻¹)
    fun_prop
  continuous_invFun := by
    show Continuous (fun x : D.E => (MulAut.conj e).symm x)
    simp only [MulAut.conj_symm_apply]
    fun_prop

theorem continuousConjAut_apply {l : ℕ} (D : SdDatum l) (e x : D.E) :
    ContinuousConjAut D e x = e * x * e⁻¹ := rfl

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
  {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))} {D : SdDatum l}
  {Φ : D.E ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}

theorem inducedLiftAutomorphisms_comp {si si' : A ≃ₐ[L] A} {h h' : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}
    {α α' : D.E ≃ₜ* D.E} (ha : α ∈ InducedLiftAutomorphisms io D Φ si h) (ha' : α' ∈ InducedLiftAutomorphisms io D Φ si' h') :
    α'.trans α ∈ InducedLiftAutomorphisms io D Φ (si * si') (h * h') := by
  obtain ⟨τ, h1, h2, h3⟩ := ha
  obtain ⟨τ', h1', h2', h3'⟩ := ha'
  refine ⟨τ'.trans τ, fun y => ?_, fun b => ?_, fun x m => ?_⟩
  · simp only [RingEquiv.trans_apply, h1', h1]; rfl
  · simp only [RingEquiv.trans_apply, h2', h2]; rfl
  · show Φ (α (α' x)) m = τ (τ' (Φ x (τ'.symm (τ.symm m))))
    rw [h3 (α' x) m, h3' x (τ.symm m)]

theorem inducedLiftAutomorphisms_symm {si : A ≃ₐ[L] A} {h : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}
    {α : D.E ≃ₜ* D.E} (ha : α ∈ InducedLiftAutomorphisms io D Φ si h) :
    α.symm ∈ InducedLiftAutomorphisms io D Φ si⁻¹ h⁻¹ := by
  obtain ⟨τ, h1, h2, h3⟩ := ha
  refine ⟨τ.symm, fun y => ?_, fun b => ?_, fun x m => ?_⟩
  · apply τ.injective
    rw [RingEquiv.apply_symm_apply, h1]
    congr 1
    exact (AlgEquiv.apply_symm_apply h y).symm
  · apply τ.injective
    rw [RingEquiv.apply_symm_apply, h2]
    congr 2
    exact (AlgEquiv.apply_symm_apply si b).symm
  · have := h3 (α.symm x) (τ m)
    rw [ContinuousMulEquiv.apply_symm_apply, RingEquiv.symm_apply_apply] at this
    show Φ (α.symm x) m = τ.symm (Φ x (τ.symm.symm m))
    rw [RingEquiv.symm_symm, this, RingEquiv.symm_apply_apply]

theorem conjAut_mem_inducedLiftAutomorphisms {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}
    (hRes : ∀ (x' : D.E) (y : twT k L A l (∅ : Set (HPlace k L))), Φ x' (io y) = io (eb (sdPi D x') y)) (e : D.E) :
    ContinuousConjAut D e ∈ InducedLiftAutomorphisms io D Φ 1 (eb (sdPi D e)) := by
  refine ⟨(Φ e).toRingEquiv, fun y => hRes e y, fun b => ?_, fun x m => ?_⟩
  · exact (Φ e).commutes _
  · show Φ (e * x * e⁻¹) m = Φ e (Φ x ((Φ e).toRingEquiv.symm m))
    rw [map_mul, map_mul, map_inv]
    rfl

theorem inducedLiftAutomorphisms_J {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}
    (hRes : ∀ (x' : D.E) (y : twT k L A l (∅ : Set (HPlace k L))), Φ x' (io y) = io (eb (sdPi D x') y))
    (x' : D.E) (hx : ∀ y, Φ x' (io y) = io y) : x' ∈ sdJ D := by
  have h1 : eb (sdPi D x') = 1 := by
    ext y
    have := hx y
    rw [hRes] at this
    exact congrArg Subtype.val (io.injective this)
  have h2 : sdPi D x' = 1 := by
    rw [← map_one eb] at h1
    exact eb.injective h1
  exact (QuotientGroup.eq_one_iff x').mp h2
theorem inducedLiftAutomorphisms_fib {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}
    (hRes : ∀ (x' : D.E) (y : twT k L A l (∅ : Set (HPlace k L))), Φ x' (io y) = io (eb (sdPi D x') y))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (hFix : ∀ τ : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))),
      (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F b)) →
      (∀ a : L, τ (algebraMap F _ (algebraMap L F a)) = algebraMap F _ (algebraMap L F a)) →
      ∀ f : F, τ (algebraMap F _ f) = algebraMap F _ f)
    {si : A ≃ₐ[L] A} {h : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))} {α α' : D.E ≃ₜ* D.E}
    (ha : α ∈ InducedLiftAutomorphisms io D Φ si h) (ha' : α' ∈ InducedLiftAutomorphisms io D Φ si h) :
    ∃ j ∈ sdJ D, ∀ x, α' x = j * α x * j⁻¹ := by
  obtain ⟨τ, h1, h2, h3⟩ := ha
  obtain ⟨τ', h1', h2', h3'⟩ := ha'
  have hio' : ∀ y, (τ.symm.trans τ') (io y) = io y := by
    intro y
    have : τ.symm (io y) = io (h.symm y) := by
      apply τ.injective
      rw [RingEquiv.apply_symm_apply, h1, AlgEquiv.apply_symm_apply]
    rw [RingEquiv.trans_apply, this, h1', AlgEquiv.apply_symm_apply]
  have hA : ∀ b : A, (τ.symm.trans τ') (algebraMap F _ (algebraMap A F b)) =
      algebraMap F _ (algebraMap A F b) := by
    intro b
    have : τ.symm (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si.symm b)) := by
      apply τ.injective
      rw [RingEquiv.apply_symm_apply, h2, AlgEquiv.apply_symm_apply]
    rw [RingEquiv.trans_apply, this, h2', AlgEquiv.apply_symm_apply]
  have hL : ∀ a : L, (τ.symm.trans τ') (algebraMap F _ (algebraMap L F a)) =
      algebraMap F _ (algebraMap L F a) := by
    intro a
    rw [← hio a]
    exact hio' _
  let σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) :=
    AlgEquiv.ofRingEquiv (f := τ.symm.trans τ') (hFix _ hA hL)
  refine ⟨Φ.symm σ, inducedLiftAutomorphisms_J hRes _ (fun y => ?_), fun x => ?_⟩
  · rw [ContinuousMulEquiv.apply_symm_apply]
    exact hio' y
  · apply Φ.injective
    rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
    refine AlgEquiv.ext fun m => ?_
    rw [h3' x m, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    change _ = τ' (τ.symm (Φ (α x) (τ (τ'.symm m))))
    rw [h3 x]
    simp only [RingEquiv.symm_apply_apply]

theorem inducedLiftAutomorphisms_fac {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}
    (hRes : ∀ (x' : D.E) (y : twT k L A l (∅ : Set (HPlace k L))), Φ x' (io y) = io (eb (sdPi D x') y))
    (hFac : TrivialLiftActsInner) (hB : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA)
    (hAlg : Algebra.IsAlgebraic F AA) (hl : l.Prime) (hlk : (l : k) ≠ 0) (hCI : PadicSections.V.IsAlgebraicOverFiniteField k)
    (hS : twHypS (∅ : Set (HPlace k L)))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {si : A ≃ₐ[L] A} (hsi : ∀ y : twT k L A l (∅ : Set (HPlace k L)), si (y : A) = (y : A)) {α : D.E ≃ₜ* D.E}
    (ha : α ∈ InducedLiftAutomorphisms io D Φ si 1) : ∃ j ∈ sdJ D, ∀ x, α x = j * x * j⁻¹ := by
  obtain ⟨τ, h1, h2, h3⟩ := ha
  obtain ⟨j, hj1, hj2⟩ := hFac k L A F AA l hB hAA hAlg hl hlk hCI ∅ hS io hio si hsi τ
    (fun y => h1 y) h2
  refine ⟨Φ.symm j, inducedLiftAutomorphisms_J hRes _ (fun y => ?_), fun x => ?_⟩
  · rw [ContinuousMulEquiv.apply_symm_apply]
    exact hj1 y
  · apply Φ.injective
    rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
    exact hj2 _ _ (h3 x)
end

end G
end PadicSections

end
