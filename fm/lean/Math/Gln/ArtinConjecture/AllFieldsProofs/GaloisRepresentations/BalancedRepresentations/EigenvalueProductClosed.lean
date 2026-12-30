import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.FieldTheory.IsAlgClosed.Basic
set_option autoImplicit false
open Finset MvPolynomial
noncomputable section
namespace ArtinAllFieldsLemmas.ChebotarevEigenvalueProducts

def res (N a : ℕ) : MvPolynomial (Fin N) (Polynomial ℤ) :=
  ∏ S ∈ (univ : Finset (Fin N)).powersetCard a, (C Polynomial.X - ∏ i ∈ S, X i)

lemma res_symm (N a : ℕ) : (res N a).IsSymmetric := by
  intro e
  simp only [res, map_prod, map_sub, rename_C, rename_X]
  conv_rhs => rw [← map_univ_equiv e, powersetCard_map, prod_map]
  simp [Finset.prod_map]

variable {K : Type*} [Field K]

omit [Field K] in
lemma exists_enum (s : Multiset K) {N : ℕ} (h : Multiset.card s = N) :
    ∃ α : Fin N → K, (univ : Finset (Fin N)).val.map α = s := by
  subst h
  refine ⟨fun i => s.toList.get (i.cast (Multiset.length_toList s).symm), ?_⟩
  rw [Fin.univ_val_map, ← List.ofFn_congr (Multiset.length_toList s), List.ofFn_get, Multiset.coe_toList]

lemma exists_Q (N a : ℕ) : ∃ Q : MvPolynomial (Fin N) (Polynomial ℤ), ∀ (x : K) (s : Multiset K),
    Multiset.card s = N →
    (eval₂Hom (Polynomial.aeval x : Polynomial ℤ →ₐ[ℤ] K).toRingHom (fun i : Fin N => s.esymm (i + 1)) Q = 0 ↔
      ∃ B ≤ s, Multiset.card B = a ∧ B.prod = x) := by
  obtain ⟨Q, hQ⟩ := (esymmAlgHom_fin_bijective (Polynomial ℤ) N).2 ⟨res N a, res_symm N a⟩
  refine ⟨Q, fun x s hs => ?_⟩
  obtain ⟨α, rfl⟩ := exists_enum s hs
  let φ : Polynomial ℤ →+* K := (Polynomial.aeval x : Polynomial ℤ →ₐ[ℤ] K).toRingHom
  have h : ((eval₂Hom φ α).comp ((symmetricSubalgebra _ _).val.comp (esymmAlgHom (Fin N) _ N)).toRingHom)
      = eval₂Hom φ (fun i : Fin N => ((univ : Finset (Fin N)).val.map α).esymm (i + 1)) := by
    refine ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [esymmAlgHom]
    · simp [esymmAlgHom, esymm]
      rw [← Fin.univ_val_map, Finset.esymm_map_val]
  have h2 := RingHom.congr_fun h Q
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
    Subalgebra.coe_val, hQ] at h2
  rw [← h2, res, map_prod, prod_eq_zero_iff]
  simp only [map_sub, map_prod, eval₂Hom_C, eval₂Hom_X', sub_eq_zero, φ, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Polynomial.aeval_X]
  constructor
  · rintro ⟨S, hS, e⟩
    refine ⟨S.val.map α, Multiset.map_le_map (val_le_iff.2 (subset_univ _)), ?_, e.symm⟩
    simpa using (mem_powersetCard.1 hS).2
  · rintro ⟨B, hB, hc, e⟩
    have hm : B ∈ Multiset.powersetCard a ((univ : Finset (Fin N)).val.map α) :=
      Multiset.mem_powersetCard.2 ⟨hB, hc⟩
    rw [Multiset.powersetCard_map, Multiset.mem_map] at hm
    obtain ⟨T, hT, rfl⟩ := hm
    obtain ⟨hT1, hT2⟩ := Multiset.mem_powersetCard.1 hT
    exact ⟨⟨T, Multiset.nodup_of_le hT1 univ.nodup⟩, mem_powersetCard.2 ⟨subset_univ _, hT2⟩, e.symm⟩

lemma esymm_eq [IsAlgClosed K] {N : ℕ} (M : Matrix (Fin N) (Fin N) K) {j : ℕ} (hj : j ≤ N) :
    M.charpoly.roots.esymm j = (-1) ^ j * M.charpoly.coeff (N - j) := by
  have hd : M.charpoly.natDegree = N := by simp
  have hc : Multiset.card M.charpoly.roots = M.charpoly.natDegree :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  rw [Polynomial.coeff_eq_esymm_roots_of_card hc (by omega), hd, M.charpoly_monic.leadingCoeff,
    Nat.sub_sub_self hj, one_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

variable [TopologicalSpace K] [IsTopologicalRing K]

lemma continuous_coeff {Y : Type*} [TopologicalSpace Y] {N : ℕ} {M : Y → Matrix (Fin N) (Fin N) K}
    (hM : Continuous M) (k : ℕ) : Continuous fun y => (M y).charpoly.coeff k := by
  have e : ∀ y, (M y).charpoly.coeff k =
      MvPolynomial.eval (fun ij => M y ij.1 ij.2) ((Matrix.charpoly.univ K (Fin N)).coeff k) := fun y =>
    (Matrix.charpoly.univ_coeff_eval₂Hom (Fin N) (RingHom.id K) (fun ij => M y ij.1 ij.2) k).symm
  simp only [e]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun ij => hM.matrix_elem ij.1 ij.2)

lemma isClosed_eigProd [IsAlgClosed K] [T1Space K] {Y : Type*} [TopologicalSpace Y] {N : ℕ}
    {M : Y → Matrix (Fin N) (Fin N) K} (hM : Continuous M) {f : Y → K} (hf : Continuous f) (a : ℕ) :
    IsClosed {y | ∃ B ≤ (M y).charpoly.roots, Multiset.card B = a ∧ B.prod = f y} := by
  obtain ⟨Q, hQ⟩ := exists_Q (K := K) N a
  have hcard : ∀ y, Multiset.card (M y).charpoly.roots = N := fun y => by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots]; simp
  have hs : ∀ i : Fin N, Continuous fun y => (M y).charpoly.roots.esymm (i + 1) := fun i => by
    simp only [fun y => esymm_eq (M y) (show (i : ℕ) + 1 ≤ N from i.2)]
    exact continuous_const.mul (continuous_coeff hM _)
  have hc : ∀ P : MvPolynomial (Fin N) (Polynomial ℤ), Continuous fun y =>
      eval₂Hom (Polynomial.aeval (f y) : Polynomial ℤ →ₐ[ℤ] K).toRingHom
        (fun i : Fin N => (M y).charpoly.roots.esymm (i + 1)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simpa [Polynomial.aeval_def, Function.comp_def] using (Polynomial.continuous_eval₂ r (algebraMap ℤ K)).comp hf
    | add p q hp hq => simpa only [map_add] using! hp.add hq
    | mul_X p i hp => simpa only [map_mul, eval₂Hom_X'] using! hp.mul (hs i)
  convert (isClosed_singleton (x := (0 : K))).preimage (hc Q) using 1
  ext y
  exact (hQ (f y) _ (hcard y)).symm

end ArtinAllFieldsLemmas.ChebotarevEigenvalueProducts
