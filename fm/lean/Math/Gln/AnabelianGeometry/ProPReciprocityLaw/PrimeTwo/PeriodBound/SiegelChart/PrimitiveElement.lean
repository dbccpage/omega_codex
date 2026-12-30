import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Chart.Presentation

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Chart

open Polynomial

variable {S k : Type} [CommRing S] [Field k] {π : S →+* k}

section Free

variable {T : Type} [CommRing T] [Algebra S T] {m : ℕ} (b : Module.Basis (Fin m) S T)
  {φ : Fin m → T →+* k} (hφ : ∀ i, (φ i).comp (algebraMap S T) = π) {q : T}
  (hq : Function.Injective (φ · q))

include b hφ hq

theorem exists_monic_separable : ∃ B : S[X], B.Monic ∧ (B.map π).Separable ∧ aeval q B = 0 := by
  have := π.domain_nontrivial
  let B := (Algebra.leftMulMatrix b q).charpoly
  have monic : B.Monic := Matrix.charpoly_monic _
  have root : aeval q B = 0 := Algebra.leftMulMatrix_injective b
    (by rw [← aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero])
  have degree : (B.map π).degree = (Finset.univ : Finset (Fin m)).card :=
    (monic.degree_map π).trans (Matrix.charpoly_degree_eq_dim _)
  have e : B.map π = Lagrange.nodal Finset.univ (φ · q) := by
    refine eq_of_degree_le_of_eval_index_eq Finset.univ hq.injOn degree.le
      (by rw [degree, Lagrange.degree_nodal]) (Eq.trans (monic.map π) Lagrange.nodal_monic.symm)
      fun i hi => ?_
    rw [Lagrange.eval_nodal_at_node (v := (φ · q)) hi, eval_map, ← hφ i, ← hom_eval₂, ← aeval_def, root,
      map_zero]
  exact ⟨B, monic, e ▸ separable_prod_X_sub_C_iff.2 hq, root⟩

theorem exists_smul_eq_aeval : ∃ e, π e ≠ 0 ∧ ∀ x : T, ∃ G : S[X], e • x = aeval q G := by
  let V := b.toMatrix fun j : Fin m => q ^ (j : ℕ)
  have e : Matrix.vandermonde (φ · q) = Matrix.of (fun i j => φ i (b j)) * π.mapMatrix V := by
    ext i j
    rw [Matrix.vandermonde_apply, ← map_pow, ← b.sum_repr (q ^ (j : ℕ)), map_sum, Matrix.mul_apply, ← hφ i]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Algebra.smul_def, map_mul, mul_comm]
    rfl
  have h := Matrix.det_vandermonde_ne_zero_iff.2 hq
  rw [e, Matrix.det_mul, ← π.map_det] at h
  refine ⟨V.det, right_ne_zero_of_mul h, fun x =>
    ⟨∑ j, V.cramer (b.repr x) j • X ^ (j : ℕ), b.ext_elem fun i => ?_⟩⟩
  simpa [Matrix.mulVec, dotProduct, V, Module.Basis.toMatrix_apply, mul_comm] using
    (congrFun (V.mulVec_cramer (b.repr x)) i).symm

end Free

theorem exists_presentation [IsAlgClosed k] {A Q : S[X]} (hA : A.Monic) (sep : (A.map π).Separable)
    (hQ : Set.InjOn (Q.eval₂ π ·) {x | A.eval₂ π x = 0}) :
    ∃ (e : S) (B : S[X]), π e ≠ 0 ∧ B.Monic ∧ (∃ u w, u * B + w * B.derivative = C e) ∧ A ∣ B.comp Q ∧
      ∀ F, ∃ G : S[X], A ∣ C e * F - G.comp Q := by
  classical
  let r : Fin A.natDegree ≃ (A.map π).roots.toFinset := (Finset.equivFinOfCardEq (by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots sep), IsAlgClosed.card_roots_eq_natDegree,
      hA.natDegree_map])).symm
  have root (i) : A.eval₂ π (r i) = 0 :=
    (eval_map _ _).symm.trans (isRoot_of_mem_roots (Multiset.mem_toFinset.1 (r i).2))
  have fibre (i) : (AdjoinRoot.lift π _ (root i)).comp (algebraMap S _) = π := AdjoinRoot.lift_comp_of _
  have inj : Function.Injective fun i => AdjoinRoot.lift π _ (root i) (AdjoinRoot.mk A Q) :=
    fun i j h => r.injective (Subtype.ext (hQ (root i) (root j) h))
  have comp (G : S[X]) : AdjoinRoot.mk A (G.comp Q) = aeval (AdjoinRoot.mk A Q) G := by
    rw [← AdjoinRoot.aeval_eq, aeval_comp, AdjoinRoot.aeval_eq]
  obtain ⟨B, monic, sepB, hB⟩ := exists_monic_separable (AdjoinRoot.powerBasisAux' hA) fibre inj
  obtain ⟨e, he, generates⟩ := exists_smul_eq_aeval (AdjoinRoot.powerBasisAux' hA) fibre inj
  obtain ⟨d, hd, u, w, bezout⟩ := Family.Charts.exists_eq_C_of_separable monic sepB
  refine ⟨e * d, B, by simp [he, hd], monic, ⟨C e * u, C e * w, by rw [C_mul, ← bezout]; ring⟩,
    AdjoinRoot.mk_eq_zero.1 ((comp B).trans hB), fun F => ?_⟩
  obtain ⟨G, hG⟩ := generates (AdjoinRoot.mk A (C d * F))
  refine ⟨G, AdjoinRoot.mk_eq_mk.1 ?_⟩
  rw [comp, ← hG, AdjoinRoot.smul_mk, smul_eq_C_mul, C_mul, mul_assoc]

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Chart
