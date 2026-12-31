import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.FlatBaseChange
set_option autoImplicit false
open scoped BigOperators TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SemilinearTraceIntegrality
open ArtinGalois.FA Module

lemma polys {B : Type} [CommRing B] (f : ℕ) (γB : B ≃+* B) (hf0 : 0 < f) (hγf : γB ^ f = 1)
    {A : Type} [CommRing A] [Algebra B A] [Module.Finite B A] (x : A) :
    ∃ P : Polynomial B, P.Monic ∧ Polynomial.aeval x P = 0 ∧ P.map (γB : B →+* B) = P := by
  obtain ⟨Q, hQm, hQ⟩ := Algebra.IsIntegral.isIntegral (R := B) x
  let h : ℕ → Polynomial B := fun g => Q.map ((γB ^ g : B ≃+* B) : B →+* B)
  have h0 : h 0 = Q := by
    have : ((γB ^ 0 : B ≃+* B) : B →+* B) = RingHom.id B := by ext; simp
    simp only [h, this, Polynomial.map_id]
  refine ⟨∏ g ∈ Finset.range f, h g, ?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ fun g _ => hQm.map _
  · rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_range.2 hf0)
    rw [h0, Polynomial.aeval_def]
    exact hQ
  · rw [Polynomial.map_prod]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hh : ∀ g, (h g).map (γB : B →+* B) = h (g + 1) := by
      intro g
      simp only [h, Polynomial.map_map]
      congr 1
      ext y
      rw [pow_succ']
      rfl
    simp only [hh]
    rw [Finset.prod_range_succ, Finset.prod_range_succ' h]
    congr 1
    have : h (f' + 1) = h 0 := by simp only [h, hγf, pow_zero]
    rw [this]

lemma mx_basis_map_eq {S N N' : Type} [CommRing S] [AddCommGroup N] [Module S N] [AddCommGroup N']
    [Module S N'] (e0 : N ≃ₗ[S] N') {n : ℕ} (β : Module.Basis (Fin n) S N') (F : N → N) (G : N' → N')
    (hFG : ∀ x, e0 (F x) = G (e0 x)) : mx (β.map e0.symm) F = mx β G := by
  ext i i'
  simp [mx, Module.Basis.map_repr, Module.Basis.map_apply, hFG]

end ArtinGaloisProofs.SemilinearTraceIntegrality

open ArtinGaloisProofs.SemilinearTraceIntegrality in
theorem ArtinGalois.FA.twistedTraceIntegral_holds : ArtinGalois.FA.TwistedTraceIntegral := by
  intro htr hsyz B _ _ I _ f γB hf0 hγf hγI 𝕂 _ _ _ j d hd 𝒜 _ _ _ γ hγ a ha c BI _ _ _ AI _ _ _ _ _ _ _
    σ γ' hσ hγ'1 hγ'2 π hπ d' hd' hdd n β
  classical
  let γR : B →+* B := (γB : B →+* B)
  choose P hPm hPa hPi using fun k => polys f γB hf0 hγf (a k)
  obtain ⟨hfr, hfi⟩ := B1_free P hPm
  have hinv : ∀ k, (P k).map γR = P k := hPi
  let L := liftB1 P a hPa
  letI alg1 : Algebra (B1 P) 𝒜 := L.toRingHom.toAlgebra
  haveI : IsScalarTower B (B1 P) 𝒜 := IsScalarTower.of_algebraMap_eq (fun x => (L.commutes x).symm)
  have hL : ∀ y, γ (L y) = L (relationAlgebraMap P γR hinv y) := map_lift_eq_lift_relationAlgebraMap P γR hinv a hPa γ.toRingHom hγ ha
  have hsm : ∀ (y : B1 P) (x : 𝒜), y • x = L y * x := fun y x => Algebra.smul_def y x
  let u𝒜 : 𝒜 →ₛₗ[relationAlgebraMap P γR hinv] 𝒜 :=
    { toFun := fun x => c * γ x
      map_add' := by intro x y; simp [mul_add]
      map_smul' := by
        intro y x
        simp only [hsm, map_mul, hL]
        ring }
  let O0 : SemilinearModuleObject P γR hinv := @SemilinearModuleObject.mk B _ j P γR hinv 𝒜 _ _ _ _ _ u𝒜
  obtain ⟨e, he⟩ := sq_free (γB := γR) (hinv := hinv) hsyz hfr
  have hfe := he O0
  haveI : Module.Flat B BI := IsLocalization.flat BI I.primeCompl
  haveI : IsLocalRing BI := IsLocalization.AtPrime.isLocalRing BI I
  haveI : Module.Free BI AI := Module.Free.of_basis β
  let ψ : B ⧸ I →+* 𝕂 := algebraMap (B ⧸ I) 𝕂
  let σR : BI →+* BI := (σ : BI →+* BI)
  have hσ' : ∀ x, σR (algebraMap B BI x) = algebraMap B BI (γR x) := hσ
  have hπσ : ∀ x, π (σR x) = π x := by
    have : π.comp σR = π := IsLocalization.ringHom_ext I.primeCompl (RingHom.ext fun x => by
      simp only [RingHom.comp_apply, hσ', hπ]
      rw [show (Ideal.Quotient.mk I) (γR x) = Ideal.Quotient.mk I x from Ideal.Quotient.eq.2 (hγI x)])
    exact fun x => congrArg (fun h : BI →+* 𝕂 => h x) this
  have step : ∀ O : SemilinearModuleObject P γR hinv, Module.Free BI (BI ⊗[B] O.C) →
      Module.Free BI (BI ⊗[B] (nxt O).C) ∧ Module.Finite BI (BI ⊗[B] (nxt O).C) ∧
      ((∀ n (b : Module.Basis (Fin n) BI (BI ⊗[B] (nxt O).C)), ∃ z, TwistedTraceInBasis π d' (bcO hσ' (restrictScalarsSemilinearObject (nxt O).u)) b = ψ z) →
        ∀ m (b : Module.Basis (Fin m) BI (BI ⊗[B] O.C)), ∃ z, TwistedTraceInBasis π d' (bcO hσ' (restrictScalarsSemilinearObject O.u)) b = ψ z) := by
    intro O hO
    exact good_step hσ' π d' htr hd' hπσ (Ideal.Quotient.mk I) ψ hπ d hdd (restrictScalarsSemilinearObject (nxt O).u)
      (restrictScalarsSemilinearObject (uF O)) (restrictScalarsSemilinearObject O.u) ((LinearMap.ker (pc O)).subtype.restrictScalars B)
      ((pc O).restrictScalars B) Subtype.val_injective (pc_surjective O)
      (LinearMap.exact_subtype_ker_map _) (fun k y => rfl) (fun y => rfl)
      (fun k x => by simp [restrictScalarsSemilinearObject]) (fun x => pc_uF_eq_u_pc O x)
  have hbc : IsBaseChange BI (IsScalarTower.toAlgHom B 𝒜 AI).toLinearMap :=
    IsLocalizedModule.isBaseChange I.primeCompl BI _
  let e0 : BI ⊗[B] 𝒜 ≃ₗ[BI] AI := hbc.equiv
  have he0 : ∀ (s : BI) (m : 𝒜), e0 (s ⊗ₜ m) = algebraMap BI AI s * algebraMap 𝒜 AI m := by
    intro s m
    rw [IsBaseChange.equiv_tmul, Algebra.smul_def]
    rfl
  have hfree : ∀ i, Module.Free BI (BI ⊗[B] (sq O0 i).C) := by
    intro i
    induction i with
    | zero => exact Module.Free.of_equiv e0.symm
    | succ i ih => exact (step (sq O0 i) ih).1
  have hgood : ∀ t, t ≤ e → ∀ m (b : Module.Basis (Fin m) BI (BI ⊗[B] (sq O0 (e - t)).C)),
      ∃ z, TwistedTraceInBasis π d' (bcO hσ' (restrictScalarsSemilinearObject (sq O0 (e - t)).u)) b = ψ z := by
    intro t
    induction t with
    | zero =>
      intro _ m b
      haveI := hfe
      exact good_free hσ' π d' htr hd' hπσ (Ideal.Quotient.mk I) ψ hπ d hdd _ b
    | succ t ih =>
      intro ht
      have h1 : e - t = (e - (t + 1)) + 1 := by omega
      have ih' := ih (by omega)
      rw [h1] at ih'
      exact (step (sq O0 (e - (t + 1))) (hfree _)).2.2 ih'
  have hg0 := hgood e le_rfl
  rw [Nat.sub_self] at hg0
  obtain ⟨z, hz⟩ := hg0 n (β.map e0.symm)
  refine ⟨z, ?_⟩
  rw [← hz]
  unfold TwistedTraceInBasis
  have E1 : ∀ x, e0 ((bcO hσ' (restrictScalarsSemilinearObject O0.u)).u x) = algebraMap 𝒜 AI c * γ' (e0 x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m =>
      change e0 (uT hσ' _ (s ⊗ₜ m)) = _
      rw [uT_tmul_eq_tmul, he0, he0]
      change algebraMap BI AI (σ s) * algebraMap 𝒜 AI (c * γ m) = _
      rw [map_mul, map_mul, hγ'2, hγ'1]
      ring
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  have E2 : ∀ k x, e0 ((bcO hσ' (restrictScalarsSemilinearObject O0.u)).a k x) = algebraMap 𝒜 AI (a k) * e0 x := by
    intro k x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m =>
      change e0 (((restrictScalarsSemilinearObject O0.u).a k).baseChange BI (s ⊗ₜ m)) = _
      rw [LinearMap.baseChange_tmul, he0, he0]
      change algebraMap BI AI s * algebraMap 𝒜 AI (yv P k • m) = _
      rw [hsm, liftB1_apply_generator, map_mul]
      ring
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  congr 1
  · refine Eq.trans ?_ (congrArg (fun M => M.map π) (mx_basis_map_eq e0 β _ (fun x => algebraMap 𝒜 AI c * γ' x) E1)).symm
    ext i i'
    rfl
  · funext k
    refine Eq.trans ?_ (mx_basis_map_eq e0 β _ (fun x => algebraMap 𝒜 AI (a k) * x) (E2 k)).symm
    ext i i'
    simp [mx, LinearMap.toMatrix_apply]
