import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetDeformations.LevelRepresentations
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.PrimesBelow
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp Filter IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.JetCocycleConstruction

variable {p : ℕ} [Fact p.Prime] {E : Cf p} {δ s : Qb} {F : Fld} {ι : Type}

theorem th_one' {n : ℕ} {A : Type} [CommRing A] (u : ℤˣ) : th u (1 : GL (Fin n) A) = 1 := by
  unfold th
  split_ifs
  · rfl
  · exact Units.ext (by simp [inverseTranspose₆])

theorem adjointAction_zero {n : ℕ} {A : Type} [CommRing A] (δ : Qb) (r : G → GL (Fin n) A) (g : G) :
    adM δ r g (0 : Matrix (Fin n) (Fin n) A) = 0 := by
  ext i j; simp [adM]

theorem r0_smooth {r₀ : AutomorphyLiftingStatement.Rep p (OE E)} (hl : ArtinGalois.Lift.IsLift δ s F r₀) {R : Type} [CommRing R] [Finite R]
    (π : OE E →+* R) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal F, g ∈ Gal N → push π r₀ g = 1 := by
  have hfin : Finite (OE E ⧸ RingHom.ker π) := Finite.of_injective _ (RingHom.kerLift_injective π)
  obtain ⟨L, -, hL⟩ := max_pow_le (RingHom.ker π) hfin
  obtain ⟨U, hU, hc⟩ := hl.cont L
  obtain ⟨N, hN, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 hU
  refine ⟨N, hN, fun g hg hgN => Units.ext (Matrix.ext fun i j => ?_)⟩
  have := hc g (hsub hgN) hg i j
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal _] at this
  have h2 := hL this
  rw [RingHom.mem_ker] at h2
  have e : (push π r₀ g).val i j = π ((r₀ g).val i j) := rfl
  rw [e, Units.val_one]
  rw [Matrix.sub_apply, map_sub] at h2
  rw [sub_eq_zero.1 h2]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem fst_all {R : Type} [CommRing R] (π : OE E →+* R) (W : ℕ → G → GL (Fin p) (DualNumber R))
    (Ψ : (ℕ → G) → GL (Fin p) (DualNumber (OE E))) (r₀ : AutomorphyLiftingStatement.Rep p (OE E))
    (hWlim : ∀ g ∈ EventuallyGaloisSequences F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), W n (g n) = Matrix.GeneralLinearGroup.map (dmap π) (Ψ g))
    (hr : ∀ g ∈ EventuallyGaloisSequences F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (mf (Ψ g).val).map π = (r₀ (g n)).val.map π) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ g ∈ Gal F, mf (W n g).val = (push π r₀ g).val :=
  los (F := F) (fun n g => mf (W n g).val = (push π r₀ g).val) fun g hg =>
    ((hWlim g hg).and (hr g hg)).mono fun n ⟨h1, h2⟩ => by
      rw [h1]
      show mf ((Ψ g).val.map (dmap π)) = _
      rw [mf_map_dmap, h2]
      rfl

theorem cocycle_unramified_outside_level (hd : ∃ d : ℚ, 0 < d ∧ δ ^ 2 = -(d : Qb)) (hF : FiniteDimensional ℚ F) {r₀ : AutomorphyLiftingStatement.Rep p (OE E)}
    (hunr : UnrOff δ F (fun P => (p : Zb) ∈ P) r₀) {Qn : FrobeniusTameData ι} {k : ℕ} (hQ : Qn.Ok p k F) (i : ι)
    {R : Type} [CommRing R] (π : OE E →+* R) {m : ℕ} (hpm : ((p ^ m : ℕ) : R) = 0)
    (Wn : G → GL (Fin p) (DualNumber R)) (hG : IsTwistedGroupHom (chi δ) (Gal F) Wn)
    (hsm : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal F, g ∈ Gal N → Wn g = 1)
    (hun : ∀ P : Ideal Zb, P.IsMaximal → ¬ Qn.S p F P → ∀ g ∈ Ine P ⊓ Gal F, Wn g = 1)
    (hf : ∀ g ∈ Gal F, mf (Wn g).val = (push π r₀ g).val)
    (hτ : ∀ j, j ≠ i → Wn (Qn.τ j) = 1) :
    C1S F (fun P => (p : Zb) ∈ P ∨ Same F P (Qn.P i)) (fun g => ms (Wn g).val * (push π r₀ g)⁻¹.val) := by
  obtain ⟨d, -, hd⟩ := hd
  obtain ⟨N, hN, hNW⟩ := hsm
  have hz := z1_of δ (Gal F) Wn (push π r₀) hG hf
  have hhom : ∀ a ∈ Gal F, ∀ b ∈ Gal F, a δ = δ → Wn (a * b) = Wn a * Wn b := fun a ha b hb h => by
    rw [hG a ha b hb, ArtinGaloisProofs.LiftingIterationStep.chi_one h, ArtinGaloisProofs.LiftingIterationStep.th_one]
  have hW1 := ArtinGaloisProofs.LiftingIterationStep.twistedHom_map_one hG
  let H : Subgroup G :=
    { carrier := {u | u ∈ Gal F ∧ u δ = δ ∧ Wn u = 1}
      one_mem' := ⟨one_mem _, rfl, hW1⟩
      mul_mem' := fun {a b} ⟨ha, ha', ha''⟩ ⟨hb, hb', hb''⟩ =>
        ⟨mul_mem ha hb, by rw [AlgEquiv.mul_apply, hb', ha'], by rw [hhom a ha b hb ha', ha'', hb'', mul_one]⟩
      inv_mem' := fun {a} ⟨ha, ha', ha''⟩ =>
        ⟨inv_mem ha, by rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, ha'], by
          have := hhom a ha a⁻¹ (inv_mem ha) ha'
          rw [mul_inv_cancel, hW1, ha'', one_mul] at this
          exact this.symm⟩ }
  have hnorm : ∀ g ∈ Gal F, ∀ u ∈ H, g * u * g⁻¹ ∈ H := fun g hg u ⟨hu, hu', hu''⟩ =>
    ⟨mul_mem (mul_mem hg hu) (inv_mem hg), ArtinGaloisProofs.LiftingIterationStep.conj_fix hd hu', by
      rw [ArtinGaloisProofs.LiftingIterationStep.twistedHom_conj hG hg hu hu', hu'', th_one', mul_one, mul_inv_cancel]⟩
  haveI := hN
  haveI : FiniteDimensional ℚ (kF δ F) := ArtinGaloisProofs.LiftingIterationStep.finiteDimensional_adjoinField hF
  have hN0 : FiniteDimensional ℚ ↥(N ⊔ kF δ F : Fld) := IntermediateField.finiteDimensional_sup N (kF δ F)
  have hle : Gal (N ⊔ kF δ F : Fld) ≤ H := fun u hu => by
    have h1 : u ∈ Gal N := IntermediateField.fixingSubgroup_antitone le_sup_left hu
    have h2 := ArtinGaloisProofs.LiftingIterationStep.mem_gal_adjoinField_iff.1 (IntermediateField.fixingSubgroup_antitone le_sup_right hu)
    exact ⟨h2.1, h2.2, hNW u h2.1 h1⟩
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hF }
  obtain ⟨L, hLnf, hFL, hLH⟩ := ClassFieldsTheory.G.exists_sub (k := F) hN0 H (fun u hu => hu.1) hle
  have tame : ∀ j, j ≠ i → ∀ v ∈ Ine (Qn.P j) ⊓ Gal F, Wn v = 1 := fun j hji v hv => by
    have ht := hQ.tame j
    have fixes : ∀ w ∈ Ine (Qn.P j) ⊓ Gal F, r₀ w = 1 ∧ w δ = δ := fun w hw =>
      hunr (Qn.P j) (hQ.max j).1 (hQ.max j).2 w hw
    have hh : IsHom (Ine (Qn.P j) ⊓ Gal F) Wn := fun a ha b hb => hhom a ha.2 b hb.2 (fixes a ha).2
    have hs : IsLocallyConstantOnSubgroup (Ine (Qn.P j) ⊓ Gal F) Wn := ⟨N, hN, fun g hg u hu => by
      rw [hhom g hg.2 u hu.1.2 (fixes g hg).2, hNW u hu.1.2 hu.2, mul_one]⟩
    have hp : ∀ g ∈ Ine (Qn.P j) ⊓ Gal F, ∃ a : ℕ, Wn g ^ p ^ a = 1 := fun g hg => by
      refine ⟨m, pow_eps_one (Wn g) ?_ (p ^ m) hpm⟩
      rw [hf g hg.2]
      show (Matrix.GeneralLinearGroup.map π (r₀ g)).val = 1
      rw [(fixes g hg).1, map_one, Units.val_one]
    have := ht.2 (GL (Fin p) (DualNumber R)) Wn hh hs hp v hv
    rw [hτ j hji, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at this
    exact this
  refine ⟨L, ⟨by haveI := hLnf; infer_instance, ⟨hFL, fun g hg h hh => ?_⟩, fun P hP hS u hu => ?_⟩, fun g hg u hu => ?_⟩
  · rw [hLH] at hh ⊢
    exact hnorm g hg h hh
  · rw [hLH]
    obtain ⟨hI, hFu⟩ := Subgroup.mem_inf.1 hu
    have hp : (p : Zb) ∉ P := fun h => hS (Or.inl h)
    have hud := (hunr P hP hp u hu).2
    refine ⟨hFu, hud, ?_⟩
    by_cases hQS : Qn.S p F P
    · obtain h | ⟨j, hj⟩ := hQS
      · exact absurd h hp
      obtain ⟨g, hg, rfl⟩ := hj
      have hji : j ≠ i := fun e => hS (Or.inr (by
        subst e; exact ⟨g⁻¹, inv_mem hg, by rw [inv_smul_smul]⟩))
      have hv : g⁻¹ * u * g ∈ Ine (Qn.P j) ⊓ Gal F :=
        Subgroup.mem_inf.2 ⟨ArtinGaloisProofs.DihedralFieldConstruction.conj_mem_inertia_of_mem_smul₂ hI, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hg) hFu) hg⟩
      have hvd : (g⁻¹ * u * g) δ = δ := (hunr (Qn.P j) (hQ.max j).1 (hQ.max j).2 _ hv).2
      have e : u = g * (g⁻¹ * u * g) * g⁻¹ := by group
      rw [e, ArtinGaloisProofs.LiftingIterationStep.twistedHom_conj hG hg hv.2 hvd, tame j hji _ hv, th_one', mul_one, mul_inv_cancel]
    · exact hun P hP hQS u hu
  · have hu' : u ∈ H := hLH ▸ hu.2
    have := hz g hg u hu.1
    simp only at this
    show ms (Wn (g * u)).val * (push π r₀ (g * u))⁻¹.val = ms (Wn g).val * (push π r₀ g)⁻¹.val
    rw [this, hu'.2.2, Units.val_one, matrix_dualNumber_snd_one, zero_mul, adjointAction_zero, add_zero]

theorem loc_level (hF : FiniteDimensional ℚ F) {P : Ideal Zb} (hP : P.IsMaximal) (hloc : AutomorphyLiftingStatement.loc F P ≤ Gal (kF δ F))
    {R : Type} [CommRing R] {m : ℕ} (hpm : ((p ^ m : ℕ) : R) = 0) (π : OE E →+* R) (r₀ : AutomorphyLiftingStatement.Rep p (OE E))
    {Nr : Fld} (hNr : FiniteDimensional ℚ Nr) (hr1 : ∀ g ∈ Gal F, g ∈ Gal Nr → push π r₀ g = 1)
    (W : ℕ → G → GL (Fin p) (DualNumber R)) (Wc : G → GL (Fin p) (DualNumber R))
    (good : ℕ → Prop) (hgood : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), good n)
    (hG : ∀ n, good n → IsTwistedGroupHom (chi δ) (Gal F) (W n))
    (hsm : ∀ n, good n → ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal F, g ∈ Gal N → W n g = 1)
    (hf : ∀ n, good n → ∀ g ∈ Gal F, mf (W n g).val = (push π r₀ g).val)
    (hpt : ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), W n g = Wc g) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ g ∈ AutomorphyLiftingStatement.loc F P, W n g = Wc g := by
  have hsub : AutomorphyLiftingStatement.loc F P ≤ Gal F := inf_le_right
  refine loc_agree (LocalLiftingRing.goodLoc p F P Fact.out hF hP) W Wc hNr good hgood (fun n hn a ha b hb => ?_)
    (fun n hn => ?_) (fun n hn g hg hgN => ?_) hpt
  · rw [hG n hn a (hsub ha) b (hsub hb), ArtinGaloisProofs.LiftingIterationStep.chi_one (ArtinGaloisProofs.LiftingIterationStep.mem_gal_adjoinField_iff.1 (hloc ha)).2,
      ArtinGaloisProofs.LiftingIterationStep.th_one]
  · obtain ⟨N, hN, h⟩ := hsm n hn
    exact ⟨N, hN, fun g hg hgN => h g (hsub hg) hgN⟩
  · refine ⟨m, pow_eps_one (W n g) ?_ (p ^ m) hpm⟩
    rw [hf n hn g (hsub hg), hr1 g (hsub hg) hgN, Units.val_one]

end ArtinGaloisProofs.JetCocycleConstruction
