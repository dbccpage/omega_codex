import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.InductionTransitive
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate

open DworkFamily.St (Fld)

theorem admissible_rat : SolubleTowers.Admissible ℚ := by
  refine ⟨⊤, ℚ, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact IsTotallyReal.ofRingEquiv (Subfield.topEquiv (K := ℚ)).symm
  · refine IsGalois.of_equiv_equiv (F := ℚ) (E := ℚ) (f := (Subfield.topEquiv (K := ℚ)).symm)
      (g := RingEquiv.refl ℚ) ?_
    exact Subsingleton.elim _ _
  · refine Group.isSolvable_of_comm fun a b => ?_
    have h1 : ∀ c : Gal(ℚ/↥(⊤ : Subfield ℚ)), c = 1 := fun c => AlgEquiv.ext fun x => by
      have := congrArg (fun f : ℚ →+* ℚ => f x) (Subsingleton.elim (c : ℚ →+* ℚ) (RingHom.id ℚ))
      simpa using this
    rw [h1 a, h1 b]

theorem nilp_of_comm {G : Type} [Group G] (h : ∀ a b : G, a * b = b * a) : Group.IsNilpotent G := by
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := h }
  exact CommGroup.isNilpotent

theorem tower_Q (hT : Towers) (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k') [IsGalois ℚ k']
    (hab : ∀ a b : k' ≃ₐ[ℚ] k', a * b = b * a) : SolubleTowers.IsTower ℚ k := by
  letI := ArtinGalois.alg h
  exact (hT ℚ k k').1 (nilp_of_comm hab)

theorem comm_of_inj {G H : Type} [Group G] [Group H] (f : G →* H) (hf : Function.Injective f)
    (h : ∀ a b : H, a * b = b * a) (a b : G) : a * b = b * a :=
  hf (by rw [map_mul, map_mul, h])

theorem tower_comp (hT : Towers) (K₀ k' : Fld) [NumberField K₀] [NumberField k'] [NumberField ↥(K₀ ⊔ k')]
    [IsGalois ℚ k'] (hab : ∀ a b : k' ≃ₐ[ℚ] k', a * b = b * a) :
    letI := ArtinGalois.alg (le_sup_left : K₀ ≤ K₀ ⊔ k'); SolubleTowers.IsTower K₀ ↥(K₀ ⊔ k') := by
  letI := ArtinGalois.alg (le_sup_left : K₀ ≤ K₀ ⊔ k')
  let A := IntermediateField.restrict (le_sup_right : k' ≤ K₀ ⊔ k')
  let B := IntermediateField.restrict (le_sup_left : K₀ ≤ K₀ ⊔ k')
  have hAB : A ⊔ B = ⊤ := by
    apply IntermediateField.lift_injective (K₀ ⊔ k')
    rw [IntermediateField.lift_sup, IntermediateField.lift_restrict, IntermediateField.lift_restrict,
      IntermediateField.lift_top, sup_comm]
  let eA := IntermediateField.restrictAlgEquiv (le_sup_right : k' ≤ K₀ ⊔ k')
  haveI hk : @IsGalois ℚ _ k' _ k'.algebra' := by convert (inferInstance : IsGalois ℚ k'); skip
  haveI hkf : @FiniteDimensional ℚ k' _ _ (@Algebra.toModule _ _ _ _ k'.algebra') := by
    convert (inferInstance : FiniteDimensional ℚ k')
  haveI hA := IsGalois.of_algEquiv eA
  haveI hAf := LinearEquiv.finiteDimensional eA.toLinearEquiv
  haveI : IsGalois B ↥(K₀ ⊔ k') := IsGalois.sup_right A B hAB
  haveI : Normal ℚ A := by convert hA.to_normal; skip
  let eB := IntermediateField.restrictAlgEquiv (le_sup_left : K₀ ≤ K₀ ⊔ k')
  haveI : IsGalois K₀ ↥(K₀ ⊔ k') := IsGalois.of_equiv_equiv (F := B) (E := ↥(K₀ ⊔ k'))
    (f := eB.symm.toRingEquiv) (g := RingEquiv.refl _) (by
      ext y
      obtain ⟨x, rfl⟩ := eB.surjective y
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, AlgEquiv.toRingEquiv_eq_coe,
        AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply, RingEquiv.coe_refl, id_eq]
      rfl)
  let toB : (↥(K₀ ⊔ k') ≃ₐ[K₀] ↥(K₀ ⊔ k')) →* (↥(K₀ ⊔ k') ≃ₐ[B] ↥(K₀ ⊔ k')) :=
    { toFun := fun a => AlgEquiv.ofRingEquiv (f := a.toRingEquiv) (fun y => by
        obtain ⟨x, rfl⟩ := eB.surjective y
        show a (algebraMap K₀ ↥(K₀ ⊔ k') x) = algebraMap K₀ ↥(K₀ ⊔ k') x
        exact a.commutes x)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have htoB : Function.Injective toB := fun a b h => AlgEquiv.ext fun x => DFunLike.congr_fun h x
  let ψ := (AlgEquiv.autCongr eA.symm).toMonoidHom.comp
    ((IntermediateField.restrictRestrictAlgEquivMapHom ℚ A B ↥(K₀ ⊔ k')).comp toB)
  have hψ : Function.Injective ψ := (AlgEquiv.autCongr eA.symm).injective.comp
    ((IntermediateField.restrictRestrictAlgEquivMapHom_injective A B hAB).comp htoB)
  exact (hT K₀ ↥(K₀ ⊔ k') ↥(K₀ ⊔ k')).2 (Group.isSolvable_of_comm (comm_of_inj ψ hψ hab))

theorem not_dvd_discr (k' : Fld) [NumberField k'] (p : ℕ) (hp : p.Prime) (hs : ArtinGalois.FieldTowers.SplitsCompletely p k') :
    ¬ (p : ℤ) ∣ discr k' := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rw [NumberField.not_dvd_discr_iff_isUnramifiedIn k' (𝓞 k') hpz,
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P _ hP
  have hmem : ((p : ℤ) : 𝓞 k') ∈ P := by
    have : (p : ℤ) ∈ P.under ℤ := by rw [← hP.over]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  have hne : P ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hmem
    have : ((p : ℤ) : 𝓞 k') = ((p : ℕ) : 𝓞 k') := by push_cast; rfl
    rw [this, Nat.cast_eq_zero] at hmem
    exact hp.ne_zero hmem
  exact (hs ⟨P, inferInstance, hne⟩ (by simpa using hmem)).1

theorem discr_coprime (K₀ k' : Fld) [NumberField K₀] [NumberField k']
    (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K₀ → ArtinGalois.FieldTowers.SplitsCompletely p k') :
    IsCoprime (discr K₀) (discr k') := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  have h1 : (p : ℤ) ∣ discr K₀ := (Int.natCast_dvd_natCast.2 hd).trans (Int.gcd_dvd_left _ _)
  have h2 : (p : ℤ) ∣ discr k' := (Int.natCast_dvd_natCast.2 hd).trans (Int.gcd_dvd_right _ _)
  exact not_dvd_discr k' p hp (hs p hp h1) h2

end ArtinGaloisProofs.WeakInductionTransitivity
