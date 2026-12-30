import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.LastMarkedElement

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Nf0SL2A

variable {G : Type} [Group G]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

def kernelConjEquiv (π : E →* G) (e : E) : π.ker ≃ₜ* π.ker where
  toFun x := ⟨e * x * e⁻¹, by simp [MonoidHom.mem_ker, (MonoidHom.mem_ker).1 x.2]⟩
  invFun x := ⟨e⁻¹ * x * e, by simp [MonoidHom.mem_ker, (MonoidHom.mem_ker).1 x.2]⟩
  left_inv x := by ext; simp [mul_assoc]
  right_inv x := by ext; simp [mul_assoc]
  map_mul' x y := by ext; simp [mul_assoc]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const

@[simp] theorem kerConj_apply (π : E →* G) (e : E) (x : π.ker) : (kernelConjEquiv π e x : E) = e * x * e⁻¹ := rfl

theorem kerConj_mul (π : E →* G) (e f : E) : kernelConjEquiv π (e * f) = (kernelConjEquiv π f).trans (kernelConjEquiv π e) := by
  ext x; simp [mul_assoc]

theorem kerConj_one (π : E →* G) : kernelConjEquiv π 1 = ContinuousMulEquiv.refl _ := by
  ext x; simp

def krSubgroup (π : E →* G) (π' : E' →* G) : Subgroup G where
  carrier := GenusZeroNumberField.CentralisingLiftSet π π'
  one_mem' := ⟨1, 1, by simp, by simp, by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨e, e', h1, h2, h3, h4⟩ ⟨f, f', k1, k2, k3, k4⟩
    refine ⟨e * f, e' * f', by simp [h1, k1], by simp [h2, k2], ?_, ?_⟩
    · intro x hx
      have := k3 x hx
      calc e * f * x * (e * f)⁻¹ = e * (f * x * f⁻¹) * e⁻¹ := by group
        _ = x := by rw [this, h3 x hx]
    · intro x hx
      have := k4 x hx
      calc e' * f' * x * (e' * f')⁻¹ = e' * (f' * x * f'⁻¹) * e'⁻¹ := by group
        _ = x := by rw [this, h4 x hx]
  inv_mem' := by
    rintro a ⟨e, e', h1, h2, h3, h4⟩
    refine ⟨e⁻¹, e'⁻¹, by simp [h1], by simp [h2], ?_, ?_⟩
    · intro x hx
      have hy : e⁻¹ * x * e ∈ π.ker := by
        simp [MonoidHom.mem_ker, (MonoidHom.mem_ker).1 hx]
      have := h3 _ hy
      calc e⁻¹ * x * e⁻¹⁻¹ = e⁻¹ * x * e := by group
        _ = x := by
          calc e⁻¹ * x * e = e * (e⁻¹ * x * e) * e⁻¹ := by rw [this]
            _ = x := by group
    · intro x hx
      have hy : e'⁻¹ * x * e' ∈ π'.ker := by
        simp [MonoidHom.mem_ker, (MonoidHom.mem_ker).1 hx]
      have := h4 _ hy
      calc e'⁻¹ * x * e'⁻¹⁻¹ = e'⁻¹ * x * e' := by group
        _ = x := by
          calc e'⁻¹ * x * e' = e' * (e'⁻¹ * x * e') * e'⁻¹ := by rw [this]
            _ = x := by group

theorem mem_krSubgroup {π : E →* G} {π' : E' →* G} {g : G} : g ∈ krSubgroup π π' ↔ g ∈ GenusZeroNumberField.CentralisingLiftSet π π' := Iff.rfl

theorem krSubgroup_normal {π : E →* G} {π' : E' →* G} (h1 : Function.Surjective π)
    (h2 : Function.Surjective π') : (krSubgroup π π').Normal := by
  constructor
  rintro g ⟨e, e', he, he', k, k'⟩ a
  obtain ⟨b, hb⟩ := h1 a
  obtain ⟨b', hb'⟩ := h2 a
  refine ⟨b * e * b⁻¹, b' * e' * b'⁻¹, by simp [he, hb], by simp [he', hb'], ?_, ?_⟩
  · intro x hx
    have hy : b⁻¹ * x * b ∈ π.ker := by
      simp [MonoidHom.mem_ker, (MonoidHom.mem_ker).1 hx]
    have := k _ hy
    calc b * e * b⁻¹ * x * (b * e * b⁻¹)⁻¹ = b * (e * (b⁻¹ * x * b) * e⁻¹) * b⁻¹ := by group
      _ = x := by rw [this]; group
  · intro x hx
    have hy : b'⁻¹ * x * b' ∈ π'.ker := by
      simp [MonoidHom.mem_ker, (MonoidHom.mem_ker).1 hx]
    have := k' _ hy
    calc b' * e' * b'⁻¹ * x * (b' * e' * b'⁻¹)⁻¹ = b' * (e' * (b'⁻¹ * x * b') * e'⁻¹) * b'⁻¹ := by
          group
      _ = x := by rw [this]; group

section Pw
variable {D : Type} [Group D] {D' : Type} [Group D']

theorem mem_conj_smul {f x : D} {Z : Subgroup D} : x ∈ MulAut.conj f • Z ↔ f⁻¹ * x * f ∈ Z := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def, MulAut.conj_apply, ← map_inv]

theorem map_conj_smul (φ : D →* D') (f : D) (Z : Subgroup D) :
    (MulAut.conj f • Z).map φ = MulAut.conj (φ f) • Z.map φ := by
  ext y
  simp only [Subgroup.mem_map, mem_conj_smul]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f⁻¹ * x * f, hx, by simp⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨f * x * f⁻¹, by simpa [mul_assoc] using hx, ?_⟩
    rw [map_mul, map_mul, hxy, map_inv]; group

theorem conj_smul_conj_smul (f g : D) (Z : Subgroup D) :
    MulAut.conj f • (MulAut.conj g • Z) = MulAut.conj (f * g) • Z := by
  rw [map_mul, mul_smul]

end Pw
