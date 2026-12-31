import Gln.ForMathlib.RepresentationTheory.Reductivity.Proof.Defs
import Gln.ForMathlib.RepresentationTheory.Reductivity.Proof.FiniteValues

open Module LieAlgebra

namespace Science.ChevalleyTensorSemisimple

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k G V T : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup T] [Module k T] [FiniteDimensional k V] [FiniteDimensional k T]
  {π : Representation k G V} {ρ : Representation k G T}

theorem eq_zero_of_sq {A : Type*} [AddCommGroup A] [Module k A] (D : End k A) (h : ⨆ μ, D.eigenspace μ = ⊤) (a : A)
    (ha : D (D a) = 0) : D a = 0 := by
  have hr : D a ∈ ⨆ μ ≠ (0 : k), D.eigenspace μ := by
    have : a ∈ ⨆ μ, D.eigenspace μ := h ▸ Submodule.mem_top
    clear ha
    induction this using Submodule.iSup_induction' with
    | mem μ a ha =>
      rw [End.mem_eigenspace_iff.1 ha]
      by_cases e : μ = 0
      · simp [e]
      · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem e ha))
    | zero => simp
    | add a b _ _ p q => rw [map_add]; exact add_mem p q
  exact (Submodule.disjoint_def.1 (D.eigenspaces_iSupIndep 0)) _ (End.mem_eigenspace_iff.2 (by simpa using ha)) hr

theorem iSup_eigenspace_eq_top (D : invariantDerivations π)
    (h1 : ⨆ μ, (differential (hasCoeffsIn_self π) D).eigenspace μ = ⊤)
    (h2 : ⨆ μ, (differential (hasCoeffsIn_dual_self π) D).eigenspace μ = ⊤) :
    ⨆ μ, End.eigenspace (D.1.toLinearMap : End k (coeffAlgebra π)) μ = ⊤ := by
  refine eq_top_iff.2 fun a ha => ?_
  clear ha
  induction a using coeffAlgebra_induction with
  | h1 v ξ =>
    have : v ∈ ⨆ μ, (differential (hasCoeffsIn_self π) D).eigenspace μ := h1 ▸ Submodule.mem_top
    induction this using Submodule.iSup_induction' with
    | mem μ v hv =>
      refine Submodule.mem_iSup_of_mem μ (End.mem_eigenspace_iff.2 ?_)
      simp [apply_coefficient, End.mem_eigenspace_iff.1 hv]
    | zero => simp
    | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | h2 v ξ =>
    have : v ∈ ⨆ μ, (differential (hasCoeffsIn_dual_self π) D).eigenspace μ := h2 ▸ Submodule.mem_top
    induction this using Submodule.iSup_induction' with
    | mem μ v hv =>
      refine Submodule.mem_iSup_of_mem μ (End.mem_eigenspace_iff.2 ?_)
      simp [apply_coefficient, End.mem_eigenspace_iff.1 hv]
    | zero => simp
    | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | h3 c => exact Submodule.mem_iSup_of_mem 0 (End.mem_eigenspace_iff.2 (by simp))
  | h4 a b p q => exact add_mem p q
  | h5 a b p q =>
    induction p using Submodule.iSup_induction' with
    | zero => simp
    | add a c _ _ p r => rw [add_mul]; exact add_mem p r
    | mem μ a ha =>
      induction q using Submodule.iSup_induction' with
      | zero => simp
      | add b c _ _ p r => rw [mul_add]; exact add_mem p r
      | mem ν b hb =>
        refine Submodule.mem_iSup_of_mem (μ + ν) (End.mem_eigenspace_iff.2 ?_)
        have p : D.1 a = μ • a := End.mem_eigenspace_iff.1 ha
        have q : D.1 b = ν • b := End.mem_eigenspace_iff.1 hb
        change D.1 (a * b) = _
        rw [Derivation.leibniz, p, q, add_smul, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm, mul_comm b,
          add_comm]

theorem finite_orbit [CharZero k] (hρ : HasCoeffsIn ρ (coeffAlgebra π)) {t : T} (ht : ∀ D, differential hρ D t = 0) :
    (Set.range fun g => ρ g t).Finite := by
  have := finiteType_coeffAlgebra (π := π)
  have h (ξ : Dual k T) : (Set.range fun g => ξ (ρ g t)).Finite :=
    finite_range_of_derivations (evalAt π) (coefficient hρ t ξ) fun x δ hδ => by
      obtain ⟨D, hD⟩ := exists_invariantDerivation x δ hδ
      rw [← hD, apply_coefficient, ht]; simp
  let b := finBasis k T
  refine Set.Finite.of_finite_image (f := b.equivFun) ?_ b.equivFun.injective.injOn
  refine (Set.Finite.pi' fun i => h (b.coord i)).subset ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩ i
  exact ⟨g, rfl⟩

omit [FiniteDimensional k V] in
theorem comp_inv_mem {f : G → k} (hf : f ∈ coeffAlgebra π) : (fun g => f g⁻¹) ∈ coeffAlgebra π := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨ξ, v, rfl | rfl⟩ := hf
    · exact Algebra.subset_adjoin ⟨ξ, v, Or.inr rfl⟩
    · exact Algebra.subset_adjoin ⟨ξ, v, Or.inl (by simp)⟩
  | algebraMap c => exact algebraMap_mem _ c
  | add a b ha hb p q => exact add_mem p q
  | mul a b ha hb p q => exact mul_mem p q

private theorem hasCoeffsIn_of_separating {A : Subalgebra k (G → k)} (s : Set (Dual k T)) (hs : ∀ t ≠ 0, ∃ ξ ∈ s, ξ t ≠ 0)
    (h : ∀ ξ ∈ s, ∀ t, (fun g => ξ (ρ g t)) ∈ A) : HasCoeffsIn ρ A := fun ξ t => by
  have : ξ ∈ Submodule.span k s := Submodule.span_eq_top_of_ne_zero hs ▸ Submodule.mem_top
  induction this using Submodule.span_induction with
  | mem ξ hξ => exact h ξ hξ t
  | zero => exact zero_mem A
  | add a b _ _ p q => exact add_mem p q
  | smul c a _ p => exact A.smul_mem p c

omit [FiniteDimensional k V] in
theorem hasCoeffsIn_linHom (hρ : HasCoeffsIn ρ (coeffAlgebra π)) : HasCoeffsIn (ρ.linHom ρ) (coeffAlgebra π) := by
  refine hasCoeffsIn_of_separating {η | ∃ (ξ : Dual k T) (t : T), η = ξ ∘ₗ LinearMap.applyₗ t} (fun φ hφ => ?_) ?_
  · obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 hφ
    obtain ⟨ξ, hξ⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff k (φ t)).1 ht)
    exact ⟨_, ⟨ξ, t, rfl⟩, hξ⟩
  · rintro _ ⟨ξ, t, rfl⟩ φ
    let b := finBasis k T
    convert sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (comp_inv_mem (hρ (b.coord i) t)) (hρ ξ (φ (b i))) using 1
    ext g
    change ξ (ρ g (φ (ρ g⁻¹ t))) = _
    conv_lhs => rw [← b.sum_repr (ρ g⁻¹ t)]
    simp [-Basis.sum_repr]

variable {m : Type*} [Fintype m] [DecidableEq m]

@[simp] theorem ofMatrix_apply (σ : G →* Matrix m m k) (g : G) (v : m → k) : ofMatrix σ g v = (σ g).mulVec v := rfl

theorem hasCoeffsIn_ofMatrix {A : Subalgebra k (G → k)} {σ : G →* Matrix m m k}
    (h : ∀ i j, (fun g => σ g i j) ∈ A) : HasCoeffsIn (ofMatrix σ) A := by
  refine hasCoeffsIn_of_separating (Set.range LinearMap.proj) (fun t ht => ?_) ?_
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  · rintro _ ⟨i, rfl⟩ t
    convert sum_mem fun j (_ : j ∈ Finset.univ) => A.smul_mem (h i j) (t j) using 1
    ext g
    simp [Matrix.mulVec, dotProduct, mul_comm]

theorem entry_mem (σ : G →* Matrix m m k) (i j : m) : (fun g => σ g i j) ∈ coeffAlgebra (ofMatrix σ) := by
  simpa using hasCoeffsIn_self (ofMatrix σ) (LinearMap.proj i) (Pi.single j 1)

theorem kronPow_mem {A : Subalgebra k (G → k)} {σ : G →* Matrix m m k} (h : ∀ i j, (fun g => σ g i j) ∈ A) (r : ℕ)
    (i j : Fin r → m) : (fun g => kronPow σ r g i j) ∈ A := by
  convert prod_mem fun a (_ : a ∈ Finset.univ) => h (i a) (j a) using 1
  ext g
  simp [kronPow, QuantumEntropy.piKronecker]

end Science.ChevalleyTensorSemisimple
