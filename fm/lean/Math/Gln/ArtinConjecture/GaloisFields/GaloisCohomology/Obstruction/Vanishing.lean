import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Obstruction.FiniteIdealSeparation
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.ObstructionVanishingLift
variable {n : ℕ} {A : Type} [CommRing A]

theorem le_jac {J : Ideal A} (hJ : J * J = ⊥) : J ≤ Ring.jacobson A := fun x hx => by
  refine nilradical_le_jacobson A ⟨2, ?_⟩
  have h : x * x ∈ J * J := Ideal.mul_mem_mul hx hx
  rw [hJ] at h
  simpa [pow_two] using h

theorem cong_lift {J : Ideal A} (hJ : J ≤ Ring.jacobson A) (u : ℤˣ) (X : Matrix (Fin n) (Fin n) A)
    (h : Cong (Ring.jacobson (A ⧸ J)) (X.map (Ideal.Quotient.mk J)) (sg n (A ⧸ J) u)) :
    Cong (Ring.jacobson A) X (sg n A u) := by
  intro i j
  have e : Ideal.Quotient.mk J (X i j - sg n A u i j) =
      X.map (Ideal.Quotient.mk J) i j - sg n (A ⧸ J) u i j := by
    simp only [map_sub, Matrix.map_apply, sg, Matrix.diagonal_apply]
    split_ifs <;> simp
  have h' := h i j
  rw [← e, Ring.jacobson_quotient_of_le hJ] at h'
  obtain ⟨b, hb, hb'⟩ := Submodule.mem_map.mp h'
  have hm : X i j - sg n A u i j - b ∈ J := Ideal.Quotient.eq.mp hb'.symm
  simpa using Ideal.add_mem _ (hJ hm) hb

theorem cont_twist {J : Ideal A} (hJ : J * J = ⊥) {H : Subgroup G} {σ σ' : Rep n A}
    (hσ : Cont H (Ring.jacobson A) σ) {z : G → Matrix (Fin n) (Fin n) J} (hz : IsLocallyConstantOnSubgroup H z) (z1 : z 1 = 0)
    (h : ∀ g ∈ H, σ' g = opU hJ (z g) * σ g) : Cont H (Ring.jacobson A) σ' := by
  obtain ⟨E, hE, hf⟩ := hz
  intro N
  obtain ⟨U, hU, hN⟩ := hσ N
  refine ⟨U ∩ (E.fixingSubgroup : Set G), Filter.inter_mem hU
    ((IntermediateField.fixingSubgroup_isOpen E).mem_nhds (one_mem _)), fun g hg gH i j => ?_⟩
  have hz0 : z g = 0 := by
    have := hf 1 H.one_mem g ⟨gH, hg.2⟩
    rwa [one_mul, z1] at this
  rw [h g gH, hz0, oneAddUnit_zero₂, one_mul]
  exact hN g hg.1 gH i j

end ArtinGaloisProofs.ObstructionVanishingLift

namespace ArtinGalois.DeformationLinkStatements
open ArtinGaloisProofs.ObstructionVanishingLift

theorem liftOfCoboundaryDefect_holds : LiftOfCoboundaryDefect := by
  intro p _ δ s F A _ J hp hok hA hfin hJ S ρ σ c z hρ hunr hover hsec hdef hz hc
  obtain ⟨N, hN, hNf⟩ := hz
  have hσ1 : σ 1 = 1 := hsec.1
  have hc' : ∀ a ∈ Gal F, ∀ b ∈ Gal F, σ a * th (chi δ a) (σ b) = opU hJ (c a b) * σ (a * b) :=
    fun a ha b hb => Units.ext (hdef a ha b hb)
  have hc11 : c 1 1 = 0 := by
    have := hc' 1 (one_mem _) 1 (one_mem _)
    rw [mul_one, hσ1, th_one, one_mul, mul_one, ← oneAddUnit_zero₂ hJ] at this
    exact (oneAddUnit_injective hJ this).symm
  have hz1 : z 1 = 0 := by
    have := hc 1 (one_mem _) 1 (one_mem _)
    rw [hc11, d1, adjointAction_one₃ δ σ hσ1, mul_one, sub_self, zero_add] at this
    exact this.symm
  have hsmall : ∀ j : ℕ, ∀ N', FactorsThroughGalQuotient (Gal F) N' (push (Ideal.Quotient.mk (Ring.jacobson A ^ j)) σ) →
      ∀ g ∈ Gal F, g ∈ Gal N' → ∀ i k, ((σ g).val - 1) i k ∈ Ring.jacobson A ^ j := by
    intro j N' hf g hg hg' i k
    have := hf 1 (one_mem _) g ⟨hg, hg'⟩
    simp only [one_mul, push, hσ1, map_one] at this
    exact push_eq_one.mp this i k
  have hcont : Cont (Gal F) (Ring.jacobson A) σ := by
    intro j
    obtain ⟨N', ⟨hfd, -, -⟩, hf⟩ := hsec.2 j
    exact ⟨(N'.fixingSubgroup : Set G), (IntermediateField.fixingSubgroup_isOpen N').mem_nhds (one_mem _),
      fun g hg gF => hsmall j N' hf g gF hg⟩
  let ρ' : Rep p A := fun g => opU hJ (-z g) * σ g
  have hpush : Over (Gal F) J ρ' ρ := fun g hg => by
    have := hover g hg
    simp only [push] at this
    simp only [push, ρ', map_mul, map_mk_oneAddUnit, one_mul, this]
  refine ⟨ρ', ⟨fun a ha b hb => ?_, ?_, fun g hg => ?_⟩, fun P hP hS g hg => ?_, hpush⟩
  · simp only [ρ']
    rw [twist_mul hJ, hc' a ha b hb, ← mul_assoc, oneAddUnit_mul hJ, hc a ha b hb, d1, adjointAction_ideal_neg]
    congr 2
    abel
  · refine cont_twist hJ hcont (z := fun g => -z g) ⟨N, hN.1, fun g hg u hu => ?_⟩ (by simp [hz1]) fun g _ => rfl
    simp only [hNf g hg u hu]
  · refine cong_lift (le_jac hJ) _ _ ?_
    have := congrArg Units.val (hpush g hg)
    simp only [push] at this
    have h2 : (ρ' g).val.map (Ideal.Quotient.mk J) = (ρ g).val := this
    rw [h2]
    exact hρ.red g hg
  · refine ⟨?_, (hunr P hP hS g hg).2⟩
    have hz0 : z g = 0 := by
      have := hNf 1 (one_mem _) g ⟨hg.2, hN.2.2 P hP hS hg⟩
      rwa [one_mul, hz1] at this
    have hσg : σ g = 1 := by
      ext i k
      have : ((σ g).val - 1) i k = 0 := eq_zero_of_forall_mem_jacobson_pow hA fun j => by
        obtain ⟨N', hN', hf⟩ := hsec.2 j
        exact hsmall j N' hf g hg.2 (hN'.2.2 P hP hS hg) i k
      rw [Matrix.sub_apply, sub_eq_zero] at this
      simpa using this
    simp [ρ', hz0, hσg, oneAddUnit_zero₂]

theorem liftsDifferByCocycle_holds₂ : LiftsDifferByCocycle := by
  intro p _ δ _ F A _ J hp hok hA hfin hJ H hH σ hσ
  have hσ1 : σ 1 = 1 := twistedHom_quadratic_map_one hσ.1
  refine ⟨fun σ' hσ' hover => ?_, fun z hz hzs => ?_, fun σ' x hx => ?_⟩
  · have hmem : ∀ g ∈ H, ∀ i j, ((σ' g * (σ g)⁻¹).val - 1) i j ∈ J := fun g hg => by
      refine push_eq_one.mp ?_
      have := hover g hg
      simp only [push] at this
      rw [map_mul, map_inv, this, mul_inv_cancel]
    let z : G → Matrix (Fin p) (Fin p) J := fun g i j =>
      if hg : g ∈ H then ⟨((σ' g * (σ g)⁻¹).val - 1) i j, hmem g hg i j⟩ else 0
    have hz : ∀ g ∈ H, σ' g = opU hJ (z g) * σ g := fun g hg => by
      have : opU hJ (z g) = σ' g * (σ g)⁻¹ := by
        ext i j
        show (1 : Matrix (Fin p) (Fin p) A) i j + (z g i j : A) = _
        simp [z, hg]
      rw [this, inv_mul_cancel_right]
    have hZ : Z1 H (adM δ σ) z := fun a ha b hb => by
      have h := hσ'.1 a ha b hb
      rw [hz _ (H.mul_mem ha hb), hz a ha, hz b hb, twist_mul hJ, ← hσ.1 a ha b hb] at h
      exact oneAddUnit_injective hJ (mul_right_cancel h)
    refine ⟨z, hZ, ?_, fun g hg => congrArg Units.val (hz g hg)⟩
    haveI := hfin
    obtain ⟨N, hN⟩ := finite_sep hA J
    obtain ⟨U, hU, hU'⟩ := hσ.2 N
    obtain ⟨V, hV, hV'⟩ := hσ'.2 N
    obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp (Filter.inter_mem hU hV)
    refine ⟨E, hE, fun g hg u hu => ?_⟩
    have hz0 : z u = 0 := by
      have hs := hEs hu.2
      have h1 := push_eq_one.mpr (hU' u hs.1 hu.1)
      have h2 := push_eq_one.mpr (hV' u hs.2 hu.1)
      rw [hz u hu.1, map_mul, h1, mul_one, push_eq_one] at h2
      ext i j
      refine hN _ (z u i j).2 ?_
      simpa [opU, op] using h2 i j
    rw [hZ g hg u hu.1, hz0, adjointAction_ideal_zero, add_zero]
  · refine ⟨fun g => opU hJ (z g) * σ g, ⟨fun a ha b hb => ?_, ?_⟩, fun g => rfl⟩
    · rw [twist_mul hJ, ← hσ.1 a ha b hb, ← hz a ha b hb]
    · refine cont_twist hJ hσ.2 hzs ?_ fun g _ => rfl
      have := hz 1 H.one_mem 1 H.one_mem
      rw [adjointAction_one₃ δ σ hσ1, mul_one] at this
      simpa using this
  · refine ⟨opU hJ (-x), fun g hg => ?_⟩
    have hinv : (opU hJ (-x))⁻¹ = opU hJ x := inv_eq_of_mul_eq_one_right (by
      rw [oneAddUnit_mul hJ, neg_add_cancel, oneAddUnit_zero₂])
    rw [hinv, mul_assoc, move hJ, ← mul_assoc, oneAddUnit_mul hJ]
    apply Units.ext
    rw [hx g hg, sub_eq_neg_add]
    rfl

end ArtinGalois.DeformationLinkStatements
