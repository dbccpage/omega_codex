import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.KernelConjugation

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Nf0SL2B

open Nf0SL2A

section Cr
variable {D : Type} [Group D] {D' : Type} [Group D'] {D'' : Type} [Group D'']

def CarriesOntoConjugate (φ : D ≃* D') (Z : Subgroup D) (Z' : Subgroup D') : Prop :=
  ∃ f : D', Z.map φ.toMonoidHom = MulAut.conj f • Z'

theorem carriesToConj_trans {φ : D ≃* D'} {ψ : D' ≃* D''} {Z : Subgroup D} {Z' : Subgroup D'}
    {Z'' : Subgroup D''} (h1 : CarriesOntoConjugate φ Z Z') (h2 : CarriesOntoConjugate ψ Z' Z'') : CarriesOntoConjugate (φ.trans ψ) Z Z'' := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨ψ f * g, ?_⟩
  have : (φ.trans ψ).toMonoidHom = ψ.toMonoidHom.comp φ.toMonoidHom := rfl
  rw [this, ← Subgroup.map_map, hf, map_conj_smul, hg, conj_smul_conj_smul]
  rfl

theorem carriesToConj_symm {φ : D ≃* D'} {Z : Subgroup D} {Z' : Subgroup D'} (h : CarriesOntoConjugate φ Z Z') :
    CarriesOntoConjugate φ.symm Z' Z := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(φ.symm f)⁻¹, ?_⟩
  have h2 : (Z.map φ.toMonoidHom).map φ.symm.toMonoidHom = Z := by
    rw [Subgroup.map_map]
    have : φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id D := by ext; simp
    rw [this, Subgroup.map_id]
  rw [hf, map_conj_smul] at h2
  rw [← h2, conj_smul_conj_smul]
  simp

theorem carriesToConj_refl (Z : Subgroup D) : CarriesOntoConjugate (MulEquiv.refl D) Z Z := ⟨1, by
  rw [map_one, one_smul]; ext; simp⟩

end Cr

variable {G : Type} [Group G]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

theorem carriesOntoConjugate_cjk_of_keeps {n : ℕ} {π : E →* G} {c : Fin n → π.ker} (hk : GenusZeroNumberField.Keeps π c) (e : E)
    (i : Fin n) : CarriesOntoConjugate (kernelConjEquiv π e).toMulEquiv (GenusZeroNumberField.KernelMarkedClosure π.ker c i) (GenusZeroNumberField.KernelMarkedClosure π.ker c i) := by
  obtain ⟨f, hf⟩ := hk e i
  refine ⟨f, ?_⟩
  ext y
  rw [Subgroup.mem_map, mem_conj_smul]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hm : (e * (x : E) * e⁻¹) ∈ (fun x : π.ker => (f : E) * (x : E) * (f : E)⁻¹) ''
        (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) := hf ▸ Set.mem_image_of_mem _ hx
    obtain ⟨z, hz, hze⟩ := hm
    have : (kernelConjEquiv π e).toMulEquiv.toMonoidHom x = f * z * f⁻¹ := by
      ext; show e * (x : E) * e⁻¹ = (f : E) * z * (f : E)⁻¹; exact hze.symm
    rw [this]; simpa [mul_assoc] using hz
  · intro hy
    have hm : ((f : E) * ((f⁻¹ * y * f : π.ker) : E) * (f : E)⁻¹) ∈
        (fun x : π.ker => e * (x : E) * e⁻¹) '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) :=
      hf.symm ▸ Set.mem_image_of_mem (fun x : π.ker => (f : E) * (x : E) * (f : E)⁻¹) hy
    obtain ⟨x, hx, hxe⟩ := hm
    refine ⟨x, hx, ?_⟩
    ext; show e * (x : E) * e⁻¹ = y; simp only at hxe; rw [hxe]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group

def fib (π : E →* G) (π' : E' →* G) (K : Subgroup G) : Subgroup (E × E') where
  carrier := {p | π p.1 = π' p.2 ∧ π p.1 ∈ K}
  one_mem' := by simp [K.one_mem]
  mul_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨k1, k2⟩
    exact ⟨by simp [h1, k1], by simpa using K.mul_mem h2 k2⟩
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    exact ⟨by simp [h1], by simpa using K.inv_mem h2⟩

theorem mem_fib {π : E →* G} {π' : E' →* G} {K : Subgroup G} {p : E × E'} :
    p ∈ fib π π' K ↔ π p.1 = π' p.2 ∧ π p.1 ∈ K := Iff.rfl

theorem fib_closed [TopologicalSpace G] [T2Space G] {π : E →* G} {π' : E' →* G} (hc : Continuous π)
    (hc' : Continuous π') {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    IsClosed (fib π π' K : Set (E × E')) := by
  have : (fib π π' K : Set (E × E')) = {p | π p.1 = π' p.2} ∩ (fun p : E × E' => π p.1) ⁻¹' K := rfl
  rw [this]
  exact (isClosed_eq (hc.comp continuous_fst) (hc'.comp continuous_snd)).inter
    (hK.preimage (hc.comp continuous_fst))

def rr {π : E →* G} {π' : E' →* G} (be0 : π.ker ≃ₜ* π'.ker) (K : Subgroup G) (h : fib π π' K) :
    π'.ker ≃ₜ* π'.ker :=
  be0.symm.trans ((kernelConjEquiv π (h : E × E').1).trans be0)

def rr' {π : E →* G} (π' : E' →* G) (K : Subgroup G) (h : fib π π' K) : π'.ker ≃ₜ* π'.ker :=
  kernelConjEquiv π' (h : E × E').2

theorem transportedKernelAction_apply {π : E →* G} {π' : E' →* G} (be0 : π.ker ≃ₜ* π'.ker) (K : Subgroup G)
    (h : fib π π' K) (y : π'.ker) : rr be0 K h y = be0 (kernelConjEquiv π (h : E × E').1 (be0.symm y)) := rfl

theorem actOK_rr_of_keeps {n : ℕ} {I : Type} (σ : I → Fin n) {π : E →* G} {π' : E' →* G} {c : Fin n → π.ker}
    {c' : Fin n → π'.ker} (be0 : π.ker ≃ₜ* π'.ker)
    (hbe : ∀ i, CarriesOntoConjugate be0.toMulEquiv (GenusZeroNumberField.KernelMarkedClosure π.ker c i) (GenusZeroNumberField.KernelMarkedClosure π'.ker c' i)) (hk : GenusZeroNumberField.Keeps π c)
    (K : Subgroup G) : GenusZeroNumberField.IsMarkedContinuousAction (fun i => c' (σ i)) (rr be0 K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h h' y
    rw [transportedKernelAction_apply, transportedKernelAction_apply, transportedKernelAction_apply]
    have : ((h * h' : fib π π' K) : E × E').1 = (h : E × E').1 * (h' : E × E').1 := rfl
    rw [this, kerConj_mul]; simp
  · intro y
    rw [transportedKernelAction_apply]
    have : ((1 : fib π π' K) : E × E').1 = 1 := rfl
    rw [this, kerConj_one]; simp
  · have : (fun p : fib π π' K × π'.ker => rr be0 K p.1 p.2) =
        fun p => be0 (kernelConjEquiv π (p.1 : E × E').1 (be0.symm p.2)) := rfl
    rw [this]
    refine be0.continuous.comp ?_
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun p : fib π π' K × π'.ker => (p.1 : E × E').1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous (fun p : fib π π' K × π'.ker => ((be0.symm p.2 : π.ker) : E)) :=
      continuous_subtype_val.comp (be0.symm.continuous.comp continuous_snd)
    exact (h1.mul h2).mul h1.inv
  · intro h i
    exact carriesToConj_trans (carriesToConj_symm (hbe (σ i))) (carriesToConj_trans (carriesOntoConjugate_cjk_of_keeps hk _ (σ i)) (hbe (σ i)))

theorem act_rr' {n : ℕ} {I : Type} (σ : I → Fin n) {π : E →* G} {π' : E' →* G}
    {c' : Fin n → π'.ker} (hk : GenusZeroNumberField.Keeps π' c') (K : Subgroup G) :
    GenusZeroNumberField.IsMarkedContinuousAction (fun i => c' (σ i)) (rr' (π := π) π' K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h h' y
    show kernelConjEquiv π' ((h : E × E').2 * (h' : E × E').2) y = _
    rw [kerConj_mul]; rfl
  · intro y
    show kernelConjEquiv π' 1 y = y
    rw [kerConj_one]; rfl
  · refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun p : fib π π' K × π'.ker => (p.1 : E × E').2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    exact (h1.mul (continuous_subtype_val.comp continuous_snd)).mul h1.inv
  · intro h i
    exact carriesOntoConjugate_cjk_of_keeps hk _ (σ i)
