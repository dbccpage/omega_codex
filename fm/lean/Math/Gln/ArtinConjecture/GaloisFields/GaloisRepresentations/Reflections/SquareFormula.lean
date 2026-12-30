import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.VanishingOnSquares
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ReflectionFixedIndex
open scoped Classical
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

def IsRelOpenDense (S : Set AbsGaloisRat) (P : AbsGaloisRat → Prop) : Prop :=
  (∀ h ∈ S, P h → ∃ W : Set AbsGaloisRat, IsOpen W ∧ h ∈ W ∧ ∀ h' ∈ W ∩ S, P h') ∧
  (∀ O : Set AbsGaloisRat, IsOpen O → (O ∩ S).Nonempty → ∃ h ∈ O ∩ S, P h)

theorem isRelOpenDense_true (S : Set AbsGaloisRat) : IsRelOpenDense S fun _ => True :=
  ⟨fun _ _ _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => trivial⟩,
    fun _ _ ⟨h, hh⟩ => ⟨h, hh, trivial⟩⟩

theorem isRelOpenDense_and {S : Set AbsGaloisRat} {P Q : AbsGaloisRat → Prop} (hP : IsRelOpenDense S P) (hQ : IsRelOpenDense S Q) : IsRelOpenDense S fun h => P h ∧ Q h := by
  refine ⟨fun h hS hPQ => ?_, fun O hO hne => ?_⟩
  · obtain ⟨W1, o1, m1, f1⟩ := hP.1 h hS hPQ.1
    obtain ⟨W2, o2, m2, f2⟩ := hQ.1 h hS hPQ.2
    exact ⟨W1 ∩ W2, o1.inter o2, ⟨m1, m2⟩, fun h' hh' => ⟨f1 h' ⟨hh'.1.1, hh'.2⟩, f2 h' ⟨hh'.1.2, hh'.2⟩⟩⟩
  · obtain ⟨h1, hh1, p1⟩ := hP.2 O hO hne
    obtain ⟨W1, o1, m1, f1⟩ := hP.1 h1 hh1.2 p1
    obtain ⟨h2, hh2, q2⟩ := hQ.2 (O ∩ W1) (hO.inter o1) ⟨h1, ⟨hh1.1, m1⟩, hh1.2⟩
    exact ⟨h2, ⟨hh2.1.1, hh2.2⟩, f1 h2 ⟨hh2.1.2, hh2.2⟩, q2⟩

theorem isRelOpenDense_forall_fin {S : Set AbsGaloisRat} {n : ℕ} {P : Fin n → AbsGaloisRat → Prop} (hP : ∀ i, IsRelOpenDense S (P i)) :
    IsRelOpenDense S fun h => ∀ i, P i h := by
  have key : ∀ s : Finset (Fin n), IsRelOpenDense S fun h => ∀ i ∈ s, P i h := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun h _ _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ i hi => absurd hi (Finset.notMem_empty i)⟩,
        fun O _ ⟨h, hh⟩ => ⟨h, hh, fun i hi => absurd hi (Finset.notMem_empty i)⟩⟩
    | insert j s hj ih =>
      have := isRelOpenDense_and (hP j) ih
      refine ⟨fun h hS hh => ?_, fun O hO hne => ?_⟩
      · obtain ⟨W, o, m, f⟩ := this.1 h hS ⟨hh j (Finset.mem_insert_self j s), fun i hi => hh i (Finset.mem_insert_of_mem hi)⟩
        refine ⟨W, o, m, fun h' hh' i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact (f h' hh').1
        · exact (f h' hh').2 i hi
      · obtain ⟨h, hh, q⟩ := this.2 O hO hne
        refine ⟨h, hh, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact q.1
        · exact q.2 i hi
  obtain ⟨k1, k2⟩ := key Finset.univ
  exact ⟨fun h hS hh => by
      obtain ⟨W, o, m, f⟩ := k1 h hS fun i _ => hh i
      exact ⟨W, o, m, fun h' hh' i => f h' hh' i (Finset.mem_univ i)⟩,
    fun O hO hne => by
      obtain ⟨h, hh, q⟩ := k2 O hO hne
      exact ⟨h, hh, fun i => q i (Finset.mem_univ i)⟩⟩

theorem open_ne {X : Type} [TopologicalSpace X] [T1Space X] {S : Set AbsGaloisRat} {f : AbsGaloisRat → X} (hf : ContinuousOn f S)
    (y : X) : ∀ h ∈ S, f h ≠ y → ∃ W : Set AbsGaloisRat, IsOpen W ∧ h ∈ W ∧ ∀ h' ∈ W ∩ S, f h' ≠ y := by
  intro h hS hne
  have hm : f ⁻¹' {z | z ≠ y} ∈ nhdsWithin h S := hf h hS (isOpen_ne.mem_nhds hne)
  obtain ⟨u, hu, hhu, hsub⟩ := mem_nhdsWithin.mp hm
  exact ⟨u, hu, hhu, fun h' hh' => hsub hh'⟩

theorem nbhd_basis {O : Set AbsGaloisRat} (hO : IsOpen O) {h0 : AbsGaloisRat} (hh0 : h0 ∈ O) :
    ∃ E : Fld, FiniteDimensional ℚ E ∧ ∀ u ∈ Gal E, h0 * u ∈ O := by
  have hm : (fun u => h0 * u) ⁻¹' O ∈ nhds (1 : AbsGaloisRat) := by
    have hc : ContinuousAt (fun u : AbsGaloisRat => h0 * u) 1 := (continuous_const_mul h0).continuousAt
    refine hc.preimage_mem_nhds ?_
    rw [mul_one]; exact hO.mem_nhds hh0
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).mp hm
  exact ⟨E, hE, fun u hu => hsub hu⟩

theorem sq_split (h0 u g : AbsGaloisRat) : (h0 * u * g) * (h0 * u * g) =
    (h0 * u * h0⁻¹) * ((h0 * g) * (h0 * u * h0⁻¹) * (h0 * g)⁻¹) * ((h0 * g) * (h0 * g)) := by group

theorem v_conj_self (d9 : I9 d8) {t h0 u : AbsGaloisRat} (ht : t ∈ Gal (d2.k ⊔ d9.F)) (hh0 : h0 ∈ Gal (d9.K ⊔ d6.Mt))
    (hu : u ∈ Gal (d9.K ⊔ d6.Mt)) : ArtinGaloisProofs.HodgeTateWeightRelation.v d8 t (h0 * u * h0⁻¹) = ArtinGaloisProofs.HodgeTateWeightRelation.v d8 t u := by
  have hmul : ∀ a ∈ Gal d7.frakKCompositumM, ∀ b ∈ Gal d7.frakKCompositumM,
      (d8.ψ (a * b)).val 0 0 = (d8.ψ a).val 0 0 * (d8.ψ b).val 0 0 := fun a ha b hb => ArtinGaloisProofs.InducedMonomialMatrix.psi_mul ha hb
  have hne : ∀ a ∈ Gal d7.frakKCompositumM, (d8.ψ a).val 0 0 ≠ 0 := fun a _ => ArtinGaloisProofs.InducedMonomialMatrix.psi_ne a
  have hm := ArtinGaloisProofs.HodgeTateWeightRelation.inv_conj_mem_gal_kM d9 ht (inv_mem hh0)
  have hcj := ArtinGaloisProofs.InducedMonomialMatrix.chi_conj (χ := fun u => (d8.ψ u).val 0 0) hmul hne hm (ArtinGaloisProofs.HodgeTateWeightRelation.inv_conj_mem_gal_kM d9 ht hu)
  unfold ArtinGaloisProofs.HodgeTateWeightRelation.v
  rw [show t⁻¹ * (h0 * u * h0⁻¹) * t = (t⁻¹ * h0⁻¹ * t)⁻¹ * (t⁻¹ * u * t) * (t⁻¹ * h0⁻¹ * t) by group]
  exact hcj

theorem aw_conj_mul_three (d9 : I9 d8) {Gv : Fld} {c : AbsGaloisRat} {Pv : Ideal Zb} {dW : ℕ} {aw : AbsGaloisRat → Fin dW → ℤ_[p]}
    (hW : IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) Gv c Pv dW aw) {t y1 y2 y3 : AbsGaloisRat} (ht : t ∈ Gal (d2.k ⊔ d9.F))
    (h1 : y1 ∈ Gal (d9.K ⊔ d6.Mt)) (h2 : y2 ∈ Gal (d9.K ⊔ d6.Mt)) (h3 : y3 ∈ Gal (d9.K ⊔ d6.Mt)) :
    aw (t⁻¹ * (y1 * y2 * y3) * t) = aw (t⁻¹ * y1 * t) + aw (t⁻¹ * y2 * t) + aw (t⁻¹ * y3 * t) := by
  rw [show t⁻¹ * (y1 * y2 * y3) * t = (t⁻¹ * y1 * t) * (t⁻¹ * y2 * t) * (t⁻¹ * y3 * t) by group,
    hW.hom _ (mul_mem (inv_conj_mem_gal_k_sup_F_sup_M d9 ht h1) (inv_conj_mem_gal_k_sup_F_sup_M d9 ht h2)) _ (inv_conj_mem_gal_k_sup_F_sup_M d9 ht h3),
    hW.hom _ (inv_conj_mem_gal_k_sup_F_sup_M d9 ht h1) _ (inv_conj_mem_gal_k_sup_F_sup_M d9 ht h2)]

theorem aw_conj_invariant (d9 : I9 d8) {Gv : Fld} {c : AbsGaloisRat} {Pv : Ideal Zb} {dW : ℕ} {aw : AbsGaloisRat → Fin dW → ℤ_[p]}
    (hW : IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) Gv c Pv dW aw) {t h0 u : AbsGaloisRat} (ht : t ∈ Gal (d2.k ⊔ d9.F))
    (hh0 : h0 ∈ Gal (d9.K ⊔ d6.Mt)) (hu : u ∈ Gal (d9.K ⊔ d6.Mt)) :
    aw (t⁻¹ * (h0 * u * h0⁻¹) * t) = aw (t⁻¹ * u * t) := by
  rw [show t⁻¹ * (h0 * u * h0⁻¹) * t = (t⁻¹ * h0 * t) * (t⁻¹ * u * t) * (t⁻¹ * h0 * t)⁻¹ by group]
  exact ArtinGaloisProofs.ReflectionExistence.additive_on_gal_conj hW.hom (inv_conj_mem_gal_k_sup_F_sup_M d9 ht hh0) (inv_conj_mem_gal_k_sup_F_sup_M d9 ht hu)

end ArtinGaloisProofs.ReflectionFixedIndex
