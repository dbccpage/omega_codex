import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.OperatorsAtPoints
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HeckeOperatorTraces
open ArtinGalois.Fam ArtinGalois.Fam.F8t_gen
set_option maxHeartbeats 800000

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem core_tr (hBc : UnobstructedFieldExtensionCharZero) (hTr : TraceAtFieldPoint) (hLift : P_Lift) (hDesc : P_Desc)
    (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (h62 : SimplePointLifting) (i : ℕ) (hβ : D.β = i)
    (A : Type) [CommRing A] [IsDomain A] (σ : bS D c →+* A) (τ : bT D c →+* A) (hτ : τ.comp (levelwiseAlgebraMap D c) = σ)
    (hτ0 : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → τ t = 0)
    {R : ℕ → Type} [∀ n, CommRing (R n)] (l : (∀ n, R n) →+* A)
    (U : ∀ n, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (R n))
    [CharZero (⊥ : Ideal A).ResidueField]
    (hgen : C.IsUnobstructed₂ i ((algebraMap A (⊥ : Ideal A).ResidueField).comp τ))
    (hchg : ∀ (L : Type) [Field L] (ι : (⊥ : Ideal A).ResidueField →+* L),
      ChainAt C i ((ι.comp (algebraMap A _)).comp τ) (matrixFamilyImage ((ι.comp (algebraMap A _)).comp l) _ _ U))
    (hbdg : ∀ (L : Type) [Field L] (ι : (⊥ : Ideal A).ResidueField →+* L),
      ∀ x ∈ C.Bc ((ι.comp (algebraMap A _)).comp τ) i,
        matrixFamilyImage ((ι.comp (algebraMap A _)).comp l) _ _ U *ᵥ x ∈ C.Bc ((ι.comp (algebraMap A _)).comp τ) i)
    (Lp : Type) [Field Lp] [CharZero Lp] (Pts : Set (A →+* Lp))
    (hpt : ∀ X ∈ Pts, C.IsUnobstructed₂ i (X.comp τ) ∧ ChainAt C i (X.comp τ) (matrixFamilyImage (X.comp l) _ _ U) ∧
      ∀ x ∈ C.Bc (X.comp τ) i, matrixFamilyImage (X.comp l) _ _ U *ᵥ x ∈ C.Bc (X.comp τ) i) :
    ∃ u v : A, v ≠ 0 ∧ ∀ X ∈ Pts, ∃ s t : A, X s ≠ 0 ∧ s * u = t * v ∧
      ∀ (h' : ℕ) (a' : Matrix (Fin h') (Fin h') Lp), h' = C.hdim (X.comp τ) i →
        TrFam C i (X.comp τ) (matrixFamilyImage (X.comp l) _ _ U) h' a' → X t * (h' : Lp) = a'.trace * X s := by
  obtain ⟨A0, _, _, _, ρ0, g0, h0, a0, hρ0, hg0, H0⟩ :=
    hLift B D c H C hC h62 i hβ A σ τ hτ R l U ⊥ hgen
  let K := (⊥ : Ideal A).ResidueField
  let ζ : K := ρ0 a0.trace
  have gfact : ∀ (L : Type) [Field L] (Y0 : A →+* L) (ι : K →+* L), ι.comp (algebraMap A K) = Y0 →
      C.OccursInDegree i (Y0.comp τ) ∧ ChainAt C i (Y0.comp τ) (matrixFamilyImage (Y0.comp l) _ _ U) ∧
        ∀ x ∈ C.Bc (Y0.comp τ) i, matrixFamilyImage (Y0.comp l) _ _ U *ᵥ x ∈ C.Bc (Y0.comp τ) i := by
    intro L _ Y0 ι e
    subst e
    refine ⟨?_, hchg L ι, hbdg L ι⟩
    have := (hBc B D c H C K L ι ((algebraMap A K).comp τ) i).1.2 hgen
    rw [RingHom.comp_assoc]
    exact this.1.2.1
  have key0 : ∀ (L : Type) [Field L] (Y0 : A →+* L) (ι : K →+* L), ι.comp (algebraMap A K) = Y0 →
      C.hdim (Y0.comp τ) i = h0 ∧
        TrFam C i (Y0.comp τ) (matrixFamilyImage (Y0.comp l) _ _ U) h0 (a0.map (ι.comp ρ0)) := by
    intro L _ Y0 ι e
    have e' : (ι.comp ρ0).comp (algebraMap A A0) = Y0 := by rw [RingHom.comp_assoc, hρ0, e]
    have hg : (ι.comp ρ0) g0 ≠ 0 := by
      rw [RingHom.comp_apply]
      exact (map_ne_zero ι).2 hg0
    obtain ⟨hO, hCh, -⟩ := gfact L Y0 ι e
    have := H0 L (ι.comp ρ0) hg
    rw [e'] at this
    exact this hO hCh
  have h0pos : 0 < h0 := by
    have k := key0 K (algebraMap A K) (RingHom.id K) (RingHom.id_comp _)
    rw [← k.1]
    exact ArtinGaloisProofs.F8t_gen.cohomologyDim_pos_of_null_of_occurs C i _ (fun t ht => by rw [RingHom.comp_apply, hτ0 t ht, map_zero])
      (gfact K (algebraMap A K) (RingHom.id K) (RingHom.id_comp _)).1
  obtain ⟨u0, v0, hv0, hζ⟩ := IsFractionRing.div_surjective (A := A) ζ
  have hv0' : algebraMap A K v0 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv0
  have hh0 : (h0 : K) ≠ 0 := Nat.cast_ne_zero.2 h0pos.ne'
  refine ⟨u0, v0 * (h0 : A), mul_ne_zero (nonZeroDivisors.ne_zero hv0) ?_, ?_⟩
  · intro h
    apply hh0
    have := congrArg (algebraMap A K) h
    rwa [map_natCast, map_zero] at this
  intro X hX
  obtain ⟨hU1, hCh1, hBd1⟩ := hpt X hX
  have : (RingHom.ker X).IsPrime := RingHom.ker_isPrime X
  let P := RingHom.ker X
  have hP2 : P.primeCompl ≤ (IsUnit.submonoid Lp).comap X := by
    intro a ha
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
    exact isUnit_iff_ne_zero.2 fun h' => ha (RingHom.mem_ker.2 h')
  let ιP : P.ResidueField →+* Lp := Ideal.ResidueField.lift (I := P) (f := X) (hf₁ := le_rfl) (hf₂ := hP2)
  have hιP : ιP.comp (algebraMap A P.ResidueField) = X :=
    RingHom.ext fun a => Ideal.ResidueField.lift_algebraMap (I := P) X le_rfl hP2 a
  have : CharZero P.ResidueField := RingHom.charZero ιP
  have hUP : C.IsUnobstructed₂ i ((algebraMap A P.ResidueField).comp τ) := by
    apply (hBc B D c H C P.ResidueField Lp ιP ((algebraMap A P.ResidueField).comp τ) i).1.1
    rw [← RingHom.comp_assoc, hιP]
    exact hU1
  obtain ⟨A1, _, _, _, ρ, g, h, a, hρ, hg, H1⟩ := hLift B D c H C hC h62 i hβ A σ τ hτ R l U P hUP
  have gcmp : ∀ (L : Type) [Field L] (Y : A1 →+* L) (ι : K →+* L),
      ι.comp (algebraMap A K) = Y.comp (algebraMap A A1) → Y g ≠ 0 → Y a.trace = ι ζ ∧ h = h0 := by
    intro L _ Y ι e hYg
    obtain ⟨k0a, k0b⟩ := key0 L (Y.comp (algebraMap A A1)) ι e
    obtain ⟨hO, hCh, hBd⟩ := gfact L _ ι e
    obtain ⟨k1a, k1b⟩ := H1 L Y hYg hO hCh
    have htr := (hTr B D c H C hC i L _ _ hCh hBd).1 h h0 (a.map Y) (a0.map (ι.comp ρ0)) k1a.symm k0a.symm k1b k0b
    refine ⟨?_, by rw [← k1a, k0a]⟩
    rw [ArtinGaloisProofs.F8t_gen.trace_hom, htr, ← ArtinGaloisProofs.F8t_gen.trace_hom, RingHom.comp_apply]
  obtain ⟨⟨L, _, Y, ι, e, hYg⟩, s, t, hsP, hst, hρst⟩ :=
    hDesc A A1 P ρ hρ g a.trace ζ hg (fun L _ Y ι e hYg => (gcmp L Y ι e hYg).1)
  have hh : h = h0 := (gcmp L Y ι e hYg).2
  let Y1 : A1 →+* Lp := ιP.comp ρ
  have e1 : Y1.comp (algebraMap A A1) = X := by
    show (ιP.comp ρ).comp (algebraMap A A1) = X
    rw [RingHom.comp_assoc, hρ, hιP]
  have hY1g : Y1 g ≠ 0 := (map_ne_zero ιP).2 hg
  have H1X := H1 Lp Y1 hY1g
  rw [e1] at H1X
  obtain ⟨kXa, kXb⟩ := H1X hU1.1.2.1 hCh1
  have hXs : X s ≠ 0 := fun h' => hsP (RingHom.mem_ker.2 h')
  have hXt : X t = Y1 a.trace * X s := by
    rw [← hιP, RingHom.comp_apply, RingHom.comp_apply, ← hρst, map_mul]
    rfl
  refine ⟨s * (h0 : A), t, ?_, ?_, ?_⟩
  · rw [map_mul, map_natCast]
    exact mul_ne_zero hXs (Nat.cast_ne_zero.2 h0pos.ne')
  · apply IsFractionRing.injective A K
    simp only [map_mul, map_natCast]
    rw [hst, ← hζ]
    have hv1 : (algebraMap A (⊥ : Ideal A).ResidueField v0)⁻¹ * algebraMap A (⊥ : Ideal A).ResidueField v0 = 1 :=
      inv_mul_cancel₀ hv0'
    rw [div_eq_mul_inv]
    linear_combination (-(algebraMap A (⊥ : Ideal A).ResidueField u0 * algebraMap A (⊥ : Ideal A).ResidueField s *
      ((h0 : ℕ) : (⊥ : Ideal A).ResidueField))) * hv1
  · intro h' a' hh' ha'
    have htr := (hTr B D c H C hC i Lp _ _ hCh1 hBd1).1 h' h a' (a.map Y1) hh' kXa.symm ha' kXb
    have hd : (h' : Lp) = (h0 : Lp) := by rw [hh', kXa, hh]
    rw [hXt, htr, ← ArtinGaloisProofs.F8t_gen.trace_hom, map_mul, map_natCast, hd]
    ring

end ArtinGaloisProofs.HeckeOperatorTraces
