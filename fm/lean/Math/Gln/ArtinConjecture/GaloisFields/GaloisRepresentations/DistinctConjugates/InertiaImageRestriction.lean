import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.FromInertiaImage

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets IsAbelianProPQuotient₂ SmallV sqrtF I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum)
noncomputable section
namespace ArtinGaloisProofs.InertiaImageInvariantHom

theorem cyc_fd' (n : ℕ) (hn : 0 < n) : FiniteDimensional ℚ (cyc n) := by
  have hf : {z : Qb | z ^ n = 1}.Finite :=
    (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hn (1 : Qb))).subset fun z hz => by
      simp only [Set.mem_ofPred_eq] at hz ⊢
      simp [hz]
  have := hf.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsIntegral.isIntegral (R := ℚ) x)

theorem inertiaW_of_G (hG : ArtinGalois.BNodes23.InertiaG) : InertiaW := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 c Pv dW aw hc hsv hW
  obtain ⟨x, hx, hx0⟩ := hG p d1 d2 d3 d4 d5 d6 d7 d8 d9 c Pv dW aw hc hsv hW
  obtain ⟨hxI, hxG⟩ := Subgroup.mem_inf.mp hx
  have := d1.fdL
  have := cyc_fd' p (Fact.out : p.Prime).pos
  have hB : IsOpen ((Gal (d1.L ⊔ cyc p ⊔ sqrtF (d2.l1 : ℚ)) : Subgroup AbsGaloisRat) : Set AbsGaloisRat) :=
    IntermediateField.fixingSubgroup_isOpen _
  have := Subgroup.quotient_finite_of_isOpen _ hB
  have := Subgroup.finiteIndex_of_finite_quotient (H := Gal (d1.L ⊔ cyc p ⊔ sqrtF (d2.l1 : ℚ)))
  obtain ⟨n, hn0, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := Gal (d1.L ⊔ cyc p ⊔ sqrtF (d2.l1 : ℚ))) Subgroup.FiniteIndex.index_ne_zero x
  have one : aw 1 = 0 := by
    have := hW.hom 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact left_eq_add.mp this
  have e : ∀ m : ℕ, aw (x ^ m) = m • aw x := by
    intro m
    induction m with
    | zero => simp [one]
    | succ m ih => rw [pow_succ, hW.hom _ (pow_mem hxG m) _ hxG, ih, succ_nsmul]
  refine ⟨x ^ n, Subgroup.mem_inf.mpr ⟨pow_mem hxI n, ?_⟩, ?_⟩
  · have hxn := pow_mem hxG n
    obtain ⟨⟨hk, hF⟩, hM⟩ := (ArtinGaloisProofs.b1_b23.gal_sup.mp hxn).imp_left ArtinGaloisProofs.b1_b23.gal_sup.mp
    obtain ⟨⟨hL, hcy⟩, hs⟩ := (ArtinGaloisProofs.b1_b23.gal_sup.mp hmem).imp_left ArtinGaloisProofs.b1_b23.gal_sup.mp
    have hkp : x ^ n ∈ Gal d2.kp := ArtinGaloisProofs.b1_b23.gal_anti
      (((d7.st2.1.1.trans le_sup_left).trans le_sup_left).trans (ArtinGaloisProofs.b1_b23.base_le d9)) hF
    have hc0 : d6.c (x ^ n) = 0 := ((d6.hM _).mp hM).2
    have hω : d2.ω (x ^ n) = 1 := (ArtinGaloisProofs.b1_b23.quad_one_iff _ _).mpr
      (ArtinGaloisProofs.b1_b23.gal_mem.mp hs _ (IntermediateField.mem_adjoin_simple_self ℚ _))
    simp only [I9.K, ArtinGalois.Data.Kf, ArtinGaloisProofs.b1_b23.gal_sup]
    exact ⟨⟨⟨⟨hL, hk⟩, hF⟩, hcy⟩, (d6.hMt _).mpr ⟨hkp, hc0, hω⟩⟩
  · intro h0
    rw [e] at h0
    exact hx0 ((smul_eq_zero.mp h0).resolve_left hn0.ne')

theorem of_inertiaG (hG : ArtinGalois.BNodes23.InertiaG) : ArtinGalois.BNodes18.ConjDistinctW := of_inertia (inertiaW_of_G hG)

end ArtinGaloisProofs.InertiaImageInvariantHom
