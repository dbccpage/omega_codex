import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SemisimpleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CorrectedOperator.GeneralizedEigenspaceProjection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.FibreEigenvectors

namespace AbsoluteGrothendieck.UniformWeights.CorrectedOperator
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine MvPowerSeries Finsupp
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)

def lb_D : (Fin R → PS m CC) →ₗ[PS m CC] PS m CC where
  toFun v := ∑ r, v r * L.d r
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem lb_D_apply (v : Fin R → PS m CC) : lb_D L v = ∑ r, v r * L.d r := rfl

theorem lb_D_smul (c : CC) (v : Fin R → PS m CC) : lb_D L (c • v) = c • lb_D L v := by
  simp only [lb_D_apply, Pi.smul_apply, Finset.smul_sum, smul_mul_assoc]

theorem lb_D_A (hC : IsLeafEigenComplex L) (v : Fin R → PS m CC) : lb_D L (k1_A L v) = WeightedEulerOperator L.w (lb_D L v) := by
  simp only [lb_D_apply, k1_A_apply, seriesEuler_sum, seriesEuler_mul, add_mul, Finset.sum_add_distrib, ← hC.1,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring

theorem lb_D_ρ (hC : IsLeafEigenComplex L) (q : Fin f → PS m CC) : lb_D L (∑ k, q k • L.ρ k) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_smul, lb_D_apply, hC.2.1 k, smul_zero]

theorem lb_D_J {j : ℕ} {x : Fin R → PS m CC} (hx : ∀ r, x r ∈ k1_J m CC j) : lb_D L x ∈ k1_J m CC j := by
  rw [lb_D_apply]
  exact sum_mem fun r _ => Ideal.mul_mem_right _ _ (hx r)

theorem lb_St (hC : IsLeafEigenComplex L) : k1_St L := fun k => by
  obtain ⟨μ, hμ⟩ := hC.2.2.1 k
  exact ⟨μ, funext fun r => hμ r⟩

def lb_Z : Submodule CC (Fin R → PS m CC) := (LinearMap.ker (lb_D L)).restrictScalars CC

theorem lb_Z_mem {v : Fin R → PS m CC} : v ∈ lb_Z L ↔ lb_D L v = 0 := Iff.rfl

theorem lb_Z_A (hC : IsLeafEigenComplex L) : ∀ x ∈ lb_Z L, k1_A L x ∈ lb_Z L := fun x hx => by
  rw [lb_Z_mem] at hx ⊢
  rw [lb_D_A L hC, hx, seriesEuler_zero]

theorem operator_corrected_eq_sub_boundary_smul (u v : Fin R → PS m CC) : k1_A (md L u) v = k1_A L v - lb_D L v • u := by
  funext r
  simp only [k1_A_apply, md, lb_D_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_mul]
  rw [add_sub_assoc]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by ring

theorem stable_corrected_of_isLeafEigenComplex (hC : IsLeafEigenComplex L) (u : Fin R → PS m CC) : k1_St (md L u) := fun k => by
  obtain ⟨μ, hμ⟩ := lb_St L hC k
  refine ⟨μ, ?_⟩
  show k1_A (md L u) (L.ρ k) = μ • L.ρ k
  rw [operator_corrected_eq_sub_boundary_smul, hμ, lb_D_apply, hC.2.1 k, zero_smul, sub_zero]

theorem exists_aeval_mem_of_isSemisimpleOnCycleJets (hZ : IsSemisimpleOnCycleJets L) (j : ℕ) : ∃ s : Finset ℤ, ∀ v ∈ lb_Z L,
    Polynomial.aeval (k1_A L) (integerRootPolynomial CC s) v ∈ k1_S L j := by
  obtain ⟨l, hl, h⟩ := hZ j
  exact ⟨l.toFinset, fun v hv => by rw [aeval_integerRootPolynomial_toFinset _ l hl]; exact h v hv⟩

theorem lb_fold (hC : IsLeafEigenComplex L) (u : Fin R → PS m CC) {v : Fin R → PS m CC} (hv : v ∈ lb_Z L) (l : List ℤ) :
    l.foldr (fun (a : ℤ) x => k1_A (md L u) x - (a : CC) • x) v =
      l.foldr (fun (a : ℤ) x => k1_A L x - (a : CC) • x) v ∧
    l.foldr (fun (a : ℤ) x => k1_A L x - (a : CC) • x) v ∈ lb_Z L := by
  induction l with
  | nil => exact ⟨rfl, hv⟩
  | cons a l ih =>
    simp only [List.foldr_cons]
    refine ⟨?_, sub_mem (lb_Z_A L hC _ ih.2) (Submodule.smul_mem _ _ ih.2)⟩
    rw [ih.1, operator_corrected_eq_sub_boundary_smul, (lb_Z_mem L).mp ih.2, zero_smul, sub_zero]

theorem lb_Kl_smul (hρ : k1_St L) (j : ℕ) {e : Fin R → PS m CC}
    (he : e ∈ k1_Kl (k1_A L) (k1_S L j) (k1_A_S L hρ j)) (g : PS m CC) :
    g • e ∈ k1_Kl (k1_A L) (k1_S L j) (k1_A_S L hρ j) := by
  have hm : ∀ I : Fin (m + 1) →₀ ℕ, (monomial I (1 : CC) : PS m CC) • e ∈
      k1_Kl (k1_A L) (k1_S L j) (k1_A_S L hρ j) := fun I =>
    k1_Kl_shift (k1_A L) _ _ ((LinearMap.lsmul (PS m CC) _ (monomial I (1 : CC))).restrictScalars CC)
      (∑ i, L.w i * (I i : ℤ)) (fun x hx => k1_S_smul L _ hx) (fun x => by
        show k1_A L ((monomial I (1 : CC) : PS m CC) • x) = (monomial I (1 : CC) : PS m CC) • k1_A L x +
          ((∑ i, L.w i * (I i : ℤ) : ℤ) : CC) • (monomial I (1 : CC) : PS m CC) • x
        rw [k1_A_smul, seriesEuler_monomial, smul_assoc, add_comm]) he
  rw [← sub_add_cancel g (∑ I ∈ (finite_of_degree_lt (σ := Fin (m + 1)) j).toFinset,
    coeff I g • (monomial I (1 : CC) : PS m CC)), add_smul]
  refine add_mem ⟨∅, ?_⟩ ?_
  · simp only [integerRootPolynomial, Finset.prod_empty, map_one, Module.End.one_apply]
    exact k1_S_J L fun i => Ideal.mul_mem_right _ _ (k1_J_trunc j g)
  · rw [Finset.sum_smul]
    exact sum_mem fun I _ => by rw [smul_assoc]; exact Submodule.smul_mem _ _ (hm I)

theorem lb_uni (hρ : k1_St L) (hK : ∀ j v, v ∈ k1_Kl (k1_A L) (k1_S L j) (k1_A_S L hρ j)) : IsSemisimpleOnAllJets L := by
  classical
  intro j
  have hK' : ∀ v, ∃ s : Finset ℤ, Polynomial.aeval (k1_A L) (integerRootPolynomial CC s) v ∈ k1_S L j := hK j
  choose s hs using hK'
  let F := (finite_of_degree_lt (σ := Fin (m + 1)) j).toFinset
  let t : Finset ℤ := Finset.univ.biUnion fun r : Fin R => F.biUnion fun I =>
    s ((monomial I (1 : CC) : PS m CC) • (Pi.single r 1 : Fin R → PS m CC))
  refine ⟨t.toList, t.nodup_toList, fun y => ?_⟩
  rw [← aeval_integerRootPolynomial_toFinset _ _ t.nodup_toList, Finset.toList_toFinset]
  have h2 : y = ∑ r, y r • (Pi.single r 1 : Fin R → PS m CC) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h2, map_sum]
  refine sum_mem fun r _ => ?_
  rw [← sub_add_cancel (y r) (∑ I ∈ F, coeff I (y r) • (monomial I (1 : CC) : PS m CC)), add_smul, map_add]
  refine add_mem (k1_aeval_mem _ _ (k1_A_S L hρ j) _
    (k1_S_J L fun i => Ideal.mul_mem_right _ _ (k1_J_trunc j (y r)))) ?_
  rw [Finset.sum_smul, map_sum]
  refine sum_mem fun I hI => ?_
  rw [smul_assoc, map_smul]
  refine Submodule.smul_mem _ _ (aeval_integerRootPolynomial_mem_mono _ _ (k1_A_S L hρ j) (fun a ha => ?_) (hs _))
  exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_biUnion.mpr ⟨I, hI, ha⟩⟩

theorem lb_fin (hC : IsLeafEigenComplex L) (hZ : IsSemisimpleOnCycleJets L) (u : Fin R → PS m CC) {ι : Type} [Fintype ι]
    (e : ι → Fin R → PS m CC) (w : ι → ℤ)
    (he : ∀ i j, k1_A (md L u) (e i) - (w i : CC) • e i ∈ k1_S (md L u) j)
    (hv : ∀ v : Fin R → PS m CC, ∃ g : ι → PS m CC, lb_D L (v - ∑ i, g i • e i) = 0) : IsSemisimpleOnAllJets (md L u) := by
  refine lb_uni _ (stable_corrected_of_isLeafEigenComplex L hC u) fun j v => ?_
  obtain ⟨g, hg⟩ := hv v
  rw [← sub_add_cancel v (∑ i, g i • e i)]
  refine add_mem ?_ (sum_mem fun i _ => lb_Kl_smul _ (stable_corrected_of_isLeafEigenComplex L hC u) j ⟨{w i}, ?_⟩ _)
  · obtain ⟨l, hl, h⟩ := hZ j
    refine ⟨l.toFinset, ?_⟩
    rw [aeval_integerRootPolynomial_toFinset _ l hl, (lb_fold L hC u hg l).1]
    exact h _ hg
  · rw [integerRootPolynomial, Finset.prod_singleton]
    have := lb_B_apply (k1_A (md L u)) (w i) (e i)
    rw [lb_B] at this
    rw [this]
    exact he i j

end
end AbsoluteGrothendieck.UniformWeights.CorrectedOperator
