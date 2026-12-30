import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.Unfolding
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinAllFieldsLemmas.TateIntegralUnfolding

theorem unfold_aux {G L : Type} [CommGroup G] [CommGroup L] (i : L →* G) (U : Subgroup G) (A : Set G)
    (hA : Set.BijOn (fun a : G => (QuotientGroup.mk a : G ⧸ (i.range ⊔ U))) A Set.univ) :
    ∃ f : (Σ _a : A, L ⧸ U.comap i) → G ⧸ U, Function.Bijective f ∧
      ∀ (a : A) (l : L), f ⟨a, QuotientGroup.mk l⟩ = QuotientGroup.mk (i l * (a : G)⁻¹) := by
  refine ⟨fun p => QuotientGroup.map (U.comap i) U i le_rfl p.2 * QuotientGroup.mk ((p.1 : G)⁻¹),
    ⟨?_, ?_⟩, fun a l => rfl⟩
  · rintro ⟨a, q⟩ ⟨b, r⟩ h
    induction q using QuotientGroup.induction_on with
    | _ l =>
      induction r using QuotientGroup.induction_on with
      | _ m =>
        have h' : (i l * (a : G)⁻¹)⁻¹ * (i m * (b : G)⁻¹) ∈ U := QuotientGroup.eq.mp h
        have hab : (a : G) = b := by
          refine hA.injOn a.2 b.2 (QuotientGroup.eq.mpr ?_)
          have e : (a : G)⁻¹ * b = i (l⁻¹ * m) * ((i l * (a : G)⁻¹)⁻¹ * (i m * (b : G)⁻¹))⁻¹ := by
            simp [mul_inv_rev, mul_comm, mul_left_comm]
          rw [e]
          exact Subgroup.mul_mem_sup ⟨_, rfl⟩ (U.inv_mem h')
        obtain rfl : a = b := Subtype.ext hab
        have e : i (l⁻¹ * m) = (i l * (a : G)⁻¹)⁻¹ * (i m * (a : G)⁻¹) := by
          rw [map_mul, map_inv, mul_inv_rev, inv_inv, mul_comm (a : G) (i l)⁻¹, mul_assoc,
            mul_left_comm (a : G), mul_inv_cancel, mul_one]
        have hq : (QuotientGroup.mk l : L ⧸ U.comap i) = QuotientGroup.mk m := by
          refine QuotientGroup.eq.mpr ?_
          show i (l⁻¹ * m) ∈ U
          rw [e]
          exact h'
        rw [hq]
  · intro y
    induction y using QuotientGroup.induction_on with
    | _ g =>
      obtain ⟨a, ha, he⟩ := hA.surjOn (Set.mem_univ (QuotientGroup.mk g⁻¹ : G ⧸ (i.range ⊔ U)))
      obtain ⟨x, ⟨l, rfl⟩, u, hu, hxu⟩ := Subgroup.mem_sup.mp (QuotientGroup.eq.mp he)
      refine ⟨⟨⟨a, ha⟩, QuotientGroup.mk l⁻¹⟩, ?_⟩
      show (QuotientGroup.mk (i l⁻¹ * a⁻¹) : G ⧸ U) = QuotientGroup.mk g
      refine QuotientGroup.eq.mpr ?_
      have hu' : u = (i l)⁻¹ * (a⁻¹ * g⁻¹) := by rw [← hxu, inv_mul_cancel_left]
      have e : (i l⁻¹ * a⁻¹)⁻¹ * g = u⁻¹ := by
        rw [hu']
        simp [mul_inv_rev, mul_comm, mul_assoc]
      rw [e]
      exact U.inv_mem hu

end ArtinAllFieldsLemmas.TateIntegralUnfolding

theorem ArtinAllFieldsProofs.Z.X.headUnfold_holds : ArtinAllFieldsProofs.Z.X.HeadUnfold := by
  unfold ArtinAllFieldsProofs.Z.X.HeadUnfold
  intro K _ _ U A hA
  exact ArtinAllFieldsLemmas.TateIntegralUnfolding.unfold_aux (ArtinAllFieldsProofs.Z.X.principalIdele K) U A hA
