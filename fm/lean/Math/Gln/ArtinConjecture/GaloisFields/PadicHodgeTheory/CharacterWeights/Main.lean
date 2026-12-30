import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.WeightZero

set_option autoImplicit false
open DworkFamily.St
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace Over IsAbelianProPQuotient₂)
open ArtinGalois.Fam.CharacterHodgeTateWeights (eX EtaSmall ComplexConjInvertsXi RotationMovesCorrectedWeights)
open scoped Classical Pointwise
noncomputable section

namespace ArtinGaloisProofs.CharacterHodgeTateWeights
section data
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

theorem one_comp (σ : Qb →+* Ql B.p) : ((1 : Γ B.p) : Ql B.p →+* Ql B.p).comp σ = σ :=
  RingHom.ext fun _ => rfl

theorem eX_deRham (hES : EtaSmall) (hI : AutomorphicInputs) (hC : ComplexConjInvertsXi) (hA : A.Ari η) {P : Ideal Zb} (hP : Over B.p P)
    {j : Qb →+* Ql B.p} (hj : Ind j P) : IsDeRhamLocalRep (localGaloisSubgroup j (D.kF ⊔ A.M) P) (pullbackToLocalGalois j (eX A η)) := by
  obtain ⟨j0, χ, hJ, hμ⟩ := hA.2
  have small : ∀ {Q : Ideal Zb}, Over B.p Q → ∀ {j' : Qb →+* Ql B.p}, Ind j' Q →
      ¬ LieOverSamePlace A.Gv Q (A.c0 • A.Pv) → IsDeRhamLocalRep (localGaloisSubgroup j' (D.kF ⊔ A.M) Q) (pullbackToLocalGalois j' (eX A η)) := by
    intro Q hQ j' hj' hc
    by_cases hs : LieOverSamePlace A.Gv Q A.Pv
    · exact (hES hI B D A η hA j0 χ hJ hμ Q hQ hs j' hj').1
    · exact (eX_unr A η hA hQ hs hc hj').1
  by_cases hc : LieOverSamePlace A.Gv P (A.c0 • A.Pv)
  · have hcc := cc_inv A.hc0
    have hj' := ind_comp hj A.c0
    have hQc : ¬ LieOverSamePlace A.Gv (A.c0⁻¹ • P) (A.c0 • A.Pv) := by
      rw [hcc]; exact conj_small_not A hP hc
    have d := small (over_of_ind hj') hj' hQc
    have di := (deRham_hodgeTate_inv_character (τ := pullbackToLocalGalois (j.comp (A.c0 : Qb →+* Qb)) (fun g => (eX A η g)⁻¹)) (fun _ _ => rfl) d).1
    have hG : ∀ g ∈ Gal (D.kF ⊔ A.M), A.c0⁻¹ * g * A.c0 ∈ Gal (D.kF ⊔ A.M) := fun g hg => by
      have := (hC B D A A.c0 A.hc0 g hg).1
      rw [hcc] at this ⊢
      exact this
    have hρ : ∀ g ∈ Gal (D.kF ⊔ A.M), eX A η g = (fun g => (eX A η g)⁻¹) (A.c0⁻¹ * g * A.c0) := fun g hg => by
      have := eX_conj A η hC A.hc0 hg
      rw [hcc] at this
      show eX A η g = (eX A η (A.c0⁻¹ * g * A.c0))⁻¹
      rw [hcc, this, inv_inv]
    exact (mv (ArtinGaloisProofs.InertiaFiniteIndex.fd_G A) hj hG hρ di).1
  · exact small hP hj hc

theorem psiEta_deRham (hES : EtaSmall) (hI : AutomorphicInputs) (hC : ComplexConjInvertsXi) (hA : A.Ari η) {P : Ideal Zb} (hP : Over B.p P)
    {j : Qb →+* Ql B.p} (hj : Ind j P) : IsDeRhamLocalRep (localGaloisSubgroup j (D.kF ⊔ A.M) P) (pullbackToLocalGalois j (A.psiEta η)) :=
  (deRham_hodgeTate_mul_character (ρ := pullbackToLocalGalois j A.ψ) (ρ' := pullbackToLocalGalois j (eX A η)) (fun g _ => psiEta_val A η (res j g))
    ((PadicHodge.local_admissibility_laws B.p).cris_dR _ _ _ (A.crys P hP j hj)) (eX_deRham A η hES hI hC hA hP hj)).1

theorem part2 (hES : EtaSmall) (hI : AutomorphicInputs) (hC : ComplexConjInvertsXi) (hA : A.Ari η) (σ : Qb →+* Ql B.p) {c : AbsGaloisRat}
    (hc : RegularReciprocity.St.IsComplexConjugationElement c) :
    kOf (D.kF ⊔ A.M) (A.psiEta η) σ + kOf (D.kF ⊔ A.M) (A.psiEta η) (σ.comp (c : Qb →+* Qb)) = 0 := by
  obtain ⟨P, m, q, hσ⟩ := (PadicHodge.trans B.p).ind σ
  have hP : Over B.p P := ⟨m, q⟩
  have hcc := cc_inv hc
  have hj' := ind_comp hσ c
  have d' := psiEta_deRham A η hES hI hC hA (over_of_ind hj') hj'
  obtain ⟨a, ha⟩ := ht_one d' 1
  have k1 : kOf (D.kF ⊔ A.M) (A.psiEta η) (σ.comp (c : Qb →+* Qb)) = -a :=
    kOf_spec hj' (by rw [neg_neg]; exact ha)
  have hG : ∀ g ∈ Gal (D.kF ⊔ A.M), c⁻¹ * g * c ∈ Gal (D.kF ⊔ A.M) := fun g hg => by
    have := (hC B D A c hc g hg).1
    rw [hcc] at this ⊢
    exact this
  have hρ : ∀ g ∈ Gal (D.kF ⊔ A.M), (fun g => (A.psiEta η g)⁻¹) g = A.psiEta η (c⁻¹ * g * c) := fun g hg => by
    have := psiEta_conj A η hC hc hg
    rw [hcc] at this
    show (A.psiEta η g)⁻¹ = A.psiEta η (c⁻¹ * g * c)
    rw [hcc, this]
  have t1 := (mv (ArtinGaloisProofs.InertiaFiniteIndex.fd_G A) hσ hG hρ d').2 _ ha
  have d := psiEta_deRham A η hES hI hC hA hP hσ
  obtain ⟨b, hb⟩ := ht_one d 1
  have k2 : kOf (D.kF ⊔ A.M) (A.psiEta η) σ = -b := kOf_spec hσ (by rw [neg_neg]; exact hb)
  have t2 := (deRham_hodgeTate_inv_character (τ := pullbackToLocalGalois σ (fun g => (A.psiEta η g)⁻¹)) (fun _ _ => rfl) d).2 1 b hb
  have e := ht_unique t1 t2
  rw [Multiset.singleton_inj] at e
  rw [k1, k2, e]
  ring

theorem part4 (hES : EtaSmall) (hI : AutomorphicInputs) (hA : A.Ari η) (j0 : WeightGroup D →* A.Wax) (χ : Arith D) (hJ : A.IsWeightToAxisArtinMap j0)
    (hμ : χ.μ = η.comp j0) (σ : Qb →+* Ql B.p) (hσ : ∀ x ∈ B.E, σ x = B.jp x) :
    kOf (D.kF ⊔ A.M) (A.psiEta η) σ = A.w σ - if ∃ P, Ind σ P ∧ LieOverSamePlace A.Gv P A.Pv
      then (χ.m (σ.comp (algebraMap D.F Qb)) : ℤ) else 0 := by
  obtain ⟨P, m, q, hP⟩ := (PadicHodge.trans B.p).ind σ
  have hO : Over B.p P := ⟨m, q⟩
  apply kOf_spec hP
  have dψ := (PadicHodge.local_admissibility_laws B.p).cris_dR _ _ _ (A.crys P hO σ hP)
  have hψ : HasHodgeTateWeightMultiset (localGaloisSubgroup σ (D.kF ⊔ A.M) P) (pullbackToLocalGalois σ A.ψ) 1 {-(A.w σ)} := by
    have := A.ht P hO σ hP hσ 1
    rw [one_comp] at this
    exact this
  split_ifs with hs
  · obtain ⟨P', hP', hs'⟩ := hs
    obtain rfl := ind_uniq hP' hP
    have e := hES hI B D A η hA j0 χ hJ hμ P' hO hs' σ hP'
    have e2 := e.2 1
    rw [one_comp] at e2
    have := (deRham_hodgeTate_mul_character (fun g _ => psiEta_val A η (res σ g)) dψ e.1).2 1 _ _ hψ e2
    rw [show -(A.w σ - (χ.m (σ.comp (algebraMap D.F Qb)) : ℤ)) =
      -(A.w σ) + (χ.m (σ.comp (algebraMap D.F Qb)) : ℤ) by ring]
    exact this
  · have hs' : ¬ LieOverSamePlace A.Gv P A.Pv := fun h => hs ⟨P, hP, h⟩
    have e := eX_unr A η hA hO hs' (above_p_not_conj A hP hσ) hP
    have := (deRham_hodgeTate_mul_character (fun g _ => psiEta_val A η (res σ g)) dψ e.1).2 1 _ _ hψ (e.2 1)
    rw [sub_zero, ← add_zero (-(A.w σ))]
    exact this

end data
end ArtinGaloisProofs.CharacterHodgeTateWeights

open ArtinGaloisProofs.CharacterHodgeTateWeights in
theorem ArtinGalois.Fam.CharacterHodgeTateWeights.n_join_holds : ArtinGalois.Fam.CharacterHodgeTateWeights.N_join := by
  unfold ArtinGalois.Fam.CharacterHodgeTateWeights.N_join
  intro hES hC hR
  unfold ArtinGalois.Fam.DescentsExistUnique.N_wt ArtinGalois.Fam.DescentsExistUnique.WtPsi
  intro _ hI _ B D A η hA
  refine ⟨kOf (D.kF ⊔ A.M) (A.psiEta η), ?_, ?_, ?_, ?_⟩
  · intro P hP j hj
    have d := psiEta_deRham A η hES hI hC hA hP hj
    exact ⟨d, fun γ => part1 (ArtinGaloisProofs.InertiaFiniteIndex.fd_G A) hj d γ⟩
  · intro σ c hc _
    exact part2 A η hES hI hC hA σ hc
  · intro g hg hω hcc
    obtain ⟨j0, χ, hJ, hμ⟩ := hA.2
    obtain ⟨τ, hτ, hne⟩ := hR B D A χ.m g hg hω hcc
    refine ⟨τ, ?_⟩
    have hEk : B.E ≤ D.kF := by unfold Datum.kF; exact le_sup_left
    have hτg : ∀ x ∈ B.E, (τ.comp (g : Qb →+* Qb)) x = B.jp x := fun x hx => by
      show τ (g x) = B.jp x
      rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (hEk hx), hτ x hx]
    rw [part4 A η hES hI hA j0 χ hJ hμ _ hτg, part4 A η hES hI hA j0 χ hJ hμ τ hτ]
    exact hne
  · intro j χ hJ hμ σ hσ
    exact part4 A η hES hI hA j χ hJ hμ σ hσ
