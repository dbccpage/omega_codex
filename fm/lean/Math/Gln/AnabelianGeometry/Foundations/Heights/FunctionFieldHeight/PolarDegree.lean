import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.PeriodInvariance
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.PolarDegreeIndependence

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω]

def IsPolarDegree (F : IntermediateField k Ω) (T : ThetaVarietyData K Ω) (y : T.M) {N : ℕ} (ψ : Fin N → T.M → Ω)
    (d : ℤ) : Prop :=
  ∃ (c : Ω) (a : Fin N → F) (D : HDiv k F), (∀ j, ψ j y = c * a j) ∧ IsPolarDivisorOfFamily F a D ∧ D.deg = d

theorem polarDivisor_comp_equiv (E : IntermediateField k Ω) {ι ι' : Type} (e : ι' ≃ ι) (a : ι → E)
    (D : HDiv k E) (h : IsPolarDivisorOfFamily E a D) : IsPolarDivisorOfFamily E (a ∘ e) D := by
  intro V t ht
  obtain ⟨h1, j, hj⟩ := h V t ht
  exact ⟨fun j => h1 (e j), e.symm j, by simp [hj]⟩

theorem exists_isPolarDegree (hC0 : C0) (hS0a : S0a) (hPj : PolarDivisorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (F : IntermediateField k Ω) (hF : IsFunField k F) (y : T.M)
    (hfl : ∀ a ∈ T.fl y, a ∈ F) {n N : ℕ} {A : T.M} {ψ : Fin N → T.M → Ω} (hψ : IsBasePointFreeFamily k T n A ψ) :
    ∃ d, IsPolarDegree F T y ψ d := by
  obtain ⟨c, a, ha, ha0⟩ := exists_family_value_eq_mul_of_fieldOfDefinition_le hC0 hS0a hp hU T hT hψ y F hfl
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  obtain ⟨D, ⟨hD, -⟩, -⟩ := hPj k Ω F F le_rfl (Fin N) a hF hF ha0
  exact ⟨D.deg, c, a, D, ha, hD, rfl⟩

theorem isPolarDegree_eq_of_basePointFree (hC0 : C0) (hS0b : S0b) (hSp0 : RingHomExtendsToSpecialization) (hPj : PolarDivisorStatement) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (F : IntermediateField k Ω)
    (hF : IsFunField k F) (y : T.M) (hfl : ∀ a ∈ T.fl y, a ∈ F) {n N N' : ℕ} {A : T.M}
    {ψ : Fin N → T.M → Ω} {φ : Fin N' → T.M → Ω} (hψ : IsBasePointFreeFamily k T n A ψ) (hφ : IsBasePointFreeFamily k T n A φ)
    {d d' : ℤ} (hd : IsPolarDegree F T y ψ d) (hd' : IsPolarDegree F T y φ d') : d = d' := by
  obtain ⟨c, a, D, ha, hD, rfl⟩ := hd
  obtain ⟨c', b, D', hb, hD', rfl⟩ := hd'
  exact deg_eq_of_isPolarDivisorOfFamily hC0 hS0b hSp0 hPj hp hU T hT F hF y hfl hψ hφ c c' a b D D' ha hb hD hD'

def ProductFamily {M Ω : Type} [Field Ω] {N N' : ℕ} (ψ : Fin N → M → Ω) (φ : Fin N' → M → Ω) :
    Fin (N * N') → M → Ω :=
  fun m X => ψ (finProdFinEquiv.symm m).1 X * φ (finProdFinEquiv.symm m).2 X

theorem isPolarDegree_productFamily (hC0 : C0) (hS0a : S0a) (hPj : PolarDivisorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (F : IntermediateField k Ω) (hF : IsFunField k F) (y : T.M)
    {n n' N N' : ℕ} {A A' : T.M} {ψ : Fin N → T.M → Ω} {φ : Fin N' → T.M → Ω}
    (hψ : IsBasePointFreeFamily k T n A ψ) (hφ : IsBasePointFreeFamily k T n' A' φ) {d d' : ℤ}
    (hd : IsPolarDegree F T y ψ d) (hd' : IsPolarDegree F T y φ d') :
    IsBasePointFreeFamily k T (n + n') (A + A') (ProductFamily ψ φ) ∧ IsPolarDegree F T y (ProductFamily ψ φ) (d + d') := by
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  have hS := hS0a p K k Ω hp hU h T hT (k0 K k Ω) hCl
  refine ⟨⟨by have := hψ.1; omega, fun σ hσ => by rw [smul_add, hψ.2.1 σ hσ, hφ.2.1 σ hσ], ?_, ?_⟩, ?_⟩
  · intro m
    exact hS.2.1 n n' A A' _ _ hψ.1 hφ.1 hψ.2.1 hφ.2.1 (hψ.2.2.1 _) (hφ.2.2.1 _)
  · intro X
    obtain ⟨i, hi⟩ := hψ.2.2.2 X
    obtain ⟨j, hj⟩ := hφ.2.2.2 X
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    simp only [ProductFamily, Equiv.symm_apply_apply]
    exact mul_ne_zero hi hj
  · obtain ⟨c, a, D, ha, hD, rfl⟩ := hd
    obtain ⟨c', b, D', hb, hD', rfl⟩ := hd'
    have hk : IsAlgClosed k := hU.2.1.isAlgClosed
    have ha0 : a ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ := hψ.2.2.2 y
      exact hi (by rw [ha, h0]; simp)
    obtain ⟨Da, ⟨hDa, hu⟩, -, -, -, hpr, -⟩ := hPj k Ω F F le_rfl (Fin N) a hF hF ha0
    have hDD : Da = D := (hu D hD).symm
    have h1 := hpr (Fin N') b D' hD'
    rw [hDD] at h1
    refine ⟨c * c', (fun x : Fin N × Fin N' => a x.1 * b x.2) ∘ finProdFinEquiv.symm, D + D', ?_,
      polarDivisor_comp_equiv F finProdFinEquiv.symm _ _ h1, ?_⟩
    · intro m
      simp only [ProductFamily, Function.comp_apply, ha, hb, IntermediateField.coe_mul]
      ring
    · simp [HDiv.deg, Finsupp.sum_add_index', add_mul]

end PadicSections.G.ZarhinThetaJacobians
