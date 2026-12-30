import Gln.ArtinConjecture.GaloisFields.Statements.InducedRepresentation.Existence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.CrystallineUnramified
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise
open DworkFamily.St ArtinGalois.Data RegularReciprocity.PadicHodgeComparison ArtinGaloisProofs.B3tau
noncomputable section

theorem ArtinGalois.AutomorphyLiftingGlobalData.t_tau_holds : ArtinGalois.AutomorphyLiftingGlobalData.T_tau := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.T_tau ArtinGalois.AutomorphyLiftingGlobalData.TauEx
  intro cl12 h12 h11 hfield hfld hchi p _ d1 d2 d3 κ hκ hdvd
  have cl : d2.Claims := cl12.2 d1 d2
  obtain ⟨c, B, hD⟩ := hfield p d1 d2 d3
  obtain ⟨M₀, σ, hM, fdM, real, hσ, hcσ, cos, cos', cyc', cm, unrM, kills⟩ := hfld p d1 d2 d3 c B hD
  let S : InductionData p d2 := ⟨c, B, hD, M₀, σ, hM, fdM, real, hσ, hcσ, cos⟩
  obtain ⟨g₀, h0⟩ := anchor d3 d3.o0 d3.e0
  obtain ⟨g₁, h1⟩ := anchor d3 d3.o1 d3.e1
  obtain ⟨φ₀, hφ₀, hφ₀k⟩ := phi_ex d3 d3.o0
  obtain ⟨φ₁, hφ₁, hφ₁k⟩ := phi_ex d3 d3.o1
  have hq : (0 : ℚ) < d2.q1 := by exact_mod_cast d2.prime.1.pos
  have hE : ∃ a : ℚ, a < 0 ∧ d2.E = sqrtF a ∧ ¬ ∃ b : ℚ, b ^ 2 = a :=
    ⟨-(d2.q1 : ℚ), by linarith, rfl, fun ⟨b, hb⟩ => by nlinarith [sq_nonneg b]⟩
  have hsplit : SplitIn d2.E p := fun P hP hp g hg τ x hx => d3.split P hP hp g hg τ x (le_sup_left (α := Fld) hx)
  have hEM : d2.E ≤ S.InducingField := E_le_k.trans le_sup_left
  have hkill : KillsRoots d2.E S.InducingField d3.j (w S d3 κ g₀ g₁) := by
    refine kills _ fun τ => dvd_trans ?_ (w_dvd g₀ g₁ τ)
    have e : ((p : ℤ) ^ 2 - 1) = ((p ^ 2 - 1 : ℕ) : ℤ) := by
      have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      push_cast [Nat.cast_sub this]; ring
    rw [e]; exact Int.natCast_dvd_natCast.2 hdvd
  obtain ⟨ψ₁, hB12, hcr1⟩ := h12 p d2.E d3.j d3.ge7 hE hsplit S.InducingField hEM S.finiteDimensional_inducingField cm unrM (w S d3 κ g₀ g₁) (w_M g₀ g₁) hkill
  obtain ⟨χ, hχr, hχp, hχc, hχ⟩ := hchi p d1 d2 d3 c B M₀ hD hM
  let X : InducingCharacterPair S d3 (w S d3 κ g₀ g₁) := ⟨ψ₁, χ, hB12, hcr1, hχr, hχp, hχc, fun P hP => (hχ P hP).1,
    fun P hP => (hχ P hP).2⟩
  refine ⟨IndRep S.s S.InducingField X.ψ₀, B, ⟨hD.ne, fun P hP => ?_, ?_, fun cc hc => ?_, ?_, ?_, ?_, X.crys_k, X.unr_k cl,
    fun P hP hB => X.irr_at d3 hP hB, ?_⟩⟩
  · obtain ⟨r1, r2, r3, -⟩ := hD.ram P hP
    exact ⟨r1, r2, fun g hg => ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le le_sup_left (r3 hg)⟩
  · exact ArtinGaloisProofs.InducedHodgeTateWeightStep.isRep_indRep S.finiteDimensional_inducingField X.isRep_inducingCharacter S.cos'
  · exact ArtinGaloisProofs.InducedConjugateSelfDual.indRep_conjugate_selfDual S.s S.cos' X.ψ₀ X.isRep_inducingCharacter.1 cc (cc_sq hc) (fun h hh => cc_k hc hh)
      (fun h hh => S.complexConj_mul_mul_mem_gal_inducingField hc hh) (X.inducingCharacter_complexConj_eq_inv cc hc)
  · exact step S d3 κ g₀ g₁ X.isRep_inducingCharacter X.hodgeTate_inducingCharacter X.inducingCharacter_complexConj_eq_inv h0 h1
  · exact red S d3 X.norm_inducingCharacter_sub_one_lt
  · have le : Gal (d2.k' ⊔ M₀) ≤ Gal S.InducingField := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le (sup_le_sup_right ArtinGaloisProofs.DihedralCocycleKernel.k_le_k' _)
    haveI := fdM
    have fd' : FiniteDimensional ℚ ↥(d2.k' ⊔ M₀) := inferInstance
    refine ⟨d2.k' ⊔ M₀, X.ψ₀, S.s, cyc', cos', ⟨fun a ha b hb => X.isRep_inducingCharacter.1 a (le ha) b (le hb), X.isRep_inducingCharacter.2.mono le⟩,
      fun P hP j hj => ?_, ⟨1, fun h hh => ?_⟩⟩
    · have C := ctx p
      have d := C.law.cris_dR _ _ _ (X.crystalline_inducingCharacter P j hP hj)
      exact (C.law.res 1 _ _ _ _ 1 1 (open_loc C _ hj fd') (fun g hg => by
        simpa using mem_locR.2 ⟨(mem_locR.1 hg).1, le (mem_locR.1 hg).2⟩) (fun g hg => by simp)).2.2.1 d
    · have hk' : h ∈ Gal d2.k' := (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.1 hh).1
      have key : ∀ a b, ((S.s a)⁻¹ * h * S.s b ∈ Gal (d2.k' ⊔ M₀) ↔ (S.s a)⁻¹ * h * S.s b ∈ Gal S.InducingField) := by
        intro a b
        have hx : (S.s a)⁻¹ * h * S.s b ∈ Gal d2.k' :=
          (Gal d2.k').mul_mem ((Gal d2.k').mul_mem ((Gal d2.k').inv_mem (S.s_k' a)) hk') (S.s_k' b)
        show _ ∈ Gal (d2.k' ⊔ M₀) ↔ _ ∈ Gal (d2.k ⊔ M₀)
        rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup, ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup]
        exact ⟨fun t => ⟨ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le ArtinGaloisProofs.DihedralCocycleKernel.k_le_k' t.1, t.2⟩, fun t => ⟨hx, t.2⟩⟩
      simp only [one_mul, inv_one, mul_one]
      unfold IndRep
      simp only [key]
      rfl
  · exact break_induced_iff_eq_one S d3 κ g₀ g₁ h11 hκ X.isRep_inducingCharacter X.hodgeTate_inducingCharacter X.crystalline_inducingCharacter h0 h1 hφ₀ hφ₀k hφ₁ hφ₁k
