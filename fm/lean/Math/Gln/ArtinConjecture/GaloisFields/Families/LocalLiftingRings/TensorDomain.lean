import Gln.ArtinConjecture.GaloisFields.Families.LocalLiftingRings.TensorPrime
import Gln.ArtinConjecture.GaloisFields.Families.LocalLiftingRings.TensorEvaluation
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.FiniteDomains
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing TensorProduct PolarisedDeformation

noncomputable section
namespace ArtinGaloisProofs.PointRingEvaluation

theorem b55 : ArtinGalois.DeformationLinkStatements.N_b55 := by
  intro hPt hIrr hC p _ E D x₀ x₁ fd hD
  have hpO : ((p : ℕ) : OE E) ≠ 0 := by
    intro h
    have := congrArg (fun o : OE E => (o : Ql p)) h
    simp only [ZeroMemClass.coe_zero] at this
    exact LocalLiftingRing.l_ne (by simpa using this)
  have hpD : (p : D.R) ≠ 0 := fun h => hpO (by have := congrArg x₀ h; rwa [map_natCast, map_zero] at this)
  obtain ⟨d, A₀, ι₀, hP0, j₀, hj₀, hj₀f⟩ := hC p E D fd hD hpD
  haveI : IsDomain (MvPowerSeries (Fin d) E) := NoZeroDivisors.to_isDomain _
  haveI : IsDomain A₀.R := Function.Injective.isDomain ι₀ hP0.inj
  haveI : CharZero A₀.R := charZero_of_inj_zero fun n hn => by
    have h1 := congrArg (fun a => MvPowerSeries.constantCoeff (ι₀ a)) hn
    simp only [map_natCast, map_zero] at h1
    have h2 := congrArg (fun e : E => (e : Ql p)) h1
    simpa using h2
  letI : Algebra A₀.R D.R := (j₀ : A₀.R →+* D.R).toAlgebra
  haveI : Module.Finite A₀.R D.R := hj₀f
  obtain ⟨θ, Φ, s, hmon, hirr0, hroot, hs0, hsp, hψ⟩ := prim (A := A₀.R) (D := D.R) hj₀
  obtain ⟨t₀, ht₀⟩ := hIrr p E d A₀ ι₀ Φ fd hP0 hmon hirr0
  have hN : ∀ (u : A₀.R →ₐ[OE E] OE E) (i : Fin d), ∃ N : ℕ, ∀ t ≥ N, ∀ a,
      ι₀ a = MvPowerSeries.X i → ‖((u a : OE E) : Ql p)‖ ^ t < ‖(p : Ql p)‖ := by
    intro u i
    by_cases hex : ∃ a, ι₀ a = MvPowerSeries.X i
    · obtain ⟨a₁, ha₁⟩ := hex
      obtain ⟨N, hN⟩ := exists_forall_ge_pow_lt (norm_nonneg _) (norm_point_lt_one_of_mem_maximalIdeal A₀ u (X_max ha₁)) (norm_pos_iff.2 (LocalLiftingRing.l_ne (l := p)))
      refine ⟨N, fun t ht a ha => ?_⟩
      rw [hP0.inj (ha.trans ha₁.symm)]
      exact hN t ht
    · exact ⟨0, fun t _ a ha => (hex ⟨a, ha⟩).elim⟩
  choose N hN using hN
  set u₀ := x₀.comp j₀ with hu₀
  set u₁ := x₁.comp j₀ with hu₁
  obtain ⟨t, ht⟩ : ∃ t, t = t₀ + 1 + ∑ i, (N u₀ i + N u₁ i) := ⟨_, rfl⟩
  have hle : ∀ i, N u₀ i ≤ t ∧ N u₁ i ≤ t := fun i => by
    have := Finset.single_le_sum (f := fun i => N u₀ i + N u₁ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    constructor <;> omega
  have ht1 : 1 ≤ t := by omega
  have htt₀ : t₀ ≤ t := by omega
  obtain ⟨At, ιt, hPtt⟩ := (hPt p E d fd).1 t
  obtain ⟨jt, hjt, hflat, ⟨k, hk⟩, hext⟩ := (hPt p E d fd).2 t A₀ ι₀ At ιt ht1 hP0 hPtt
  have hirrt := ht₀ t htt₀ At ιt (jt : A₀.R →+* At.R) hPtt hjt
  obtain ⟨y₀', hy₀'⟩ := hext u₀ (fun i a ha => hN u₀ i t (hle i).1 a ha)
  obtain ⟨y₁', hy₁'⟩ := hext u₁ (fun i a ha => hN u₁ i t (hle i).2 a ha)
  haveI : IsDomain At.R := Function.Injective.isDomain ιt hPtt.inj
  letI : Algebra A₀.R At.R := (jt : A₀.R →+* At.R).toAlgebra
  have hTinj : Function.Injective (algebraMap A₀.R At.R) := fun a b h => hP0.inj (by
    rw [← hjt, ← hjt]; exact congrArg ιt h)
  have hsinj : Function.Injective (fun x : D.R => algebraMap A₀.R D.R s * x) :=
    mul_right_injective₀ (fun h => hs0 (hj₀ (by rw [map_zero]; exact h)))
  obtain ⟨P, hPp, htors, hqinj⟩ := tens (A := A₀.R) (D := D.R) (T := At.R) (p : At.R) hflat hTinj θ Φ s
    hsinj hsp hψ hmon hirrt
  haveI : P.IsPrime := hPp
  let qT : At.R →+* (At.R ⊗[A₀.R] D.R) ⧸ P :=
    (Ideal.Quotient.mk P).comp (algebraMap At.R (At.R ⊗[A₀.R] D.R))
  let qD : D.R →+* (At.R ⊗[A₀.R] D.R) ⧸ P :=
    (Ideal.Quotient.mk P).comp (Algebra.TensorProduct.includeRight : D.R →ₐ[A₀.R] At.R ⊗[A₀.R] D.R).toRingHom
  have hcomp : qT.comp (jt : A₀.R →+* At.R) = qD.comp (j₀ : A₀.R →+* D.R) := by
    ext a
    show Ideal.Quotient.mk P (algebraMap At.R (At.R ⊗[A₀.R] D.R) (algebraMap A₀.R At.R a)) =
      Ideal.Quotient.mk P ((Algebra.TensorProduct.includeRight : D.R →ₐ[A₀.R] At.R ⊗[A₀.R] D.R)
        (algebraMap A₀.R D.R a))
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  letI : Algebra (OE E) ((At.R ⊗[A₀.R] D.R) ⧸ P) := (qT.comp (algebraMap (OE E) At.R)).toAlgebra
  have hqDo : ∀ o : OE E, qD (algebraMap (OE E) D.R o) = algebraMap (OE E) ((At.R ⊗[A₀.R] D.R) ⧸ P) o := by
    intro o
    have h1 : algebraMap (OE E) D.R o = j₀ (algebraMap (OE E) A₀.R o) := (j₀.commutes o).symm
    have h2 : algebraMap (OE E) At.R o = jt (algebraMap (OE E) A₀.R o) := (jt.commutes o).symm
    rw [h1]
    show qD (j₀ _) = qT (algebraMap (OE E) At.R o)
    rw [h2]
    exact (RingHom.congr_fun hcomp _).symm
  let fD : D.R →ₐ[OE E] (At.R ⊗[A₀.R] D.R) ⧸ P := { qD with commutes' := hqDo }
  let fT : At.R →ₐ[OE E] (At.R ⊗[A₀.R] D.R) ⧸ P := { qT with commutes' := fun o => rfl }
  have pt : ∀ (x : D.R →ₐ[OE E] OE E) (y' : At.R →ₐ[OE E] OE E), y'.comp jt = x.comp j₀ →
      ∃ z : (At.R ⊗[A₀.R] D.R) ⧸ P →ₐ[OE E] OE E, z.comp fD = x ∧ z.comp fT = y' := by
    intro x y' hxy
    obtain ⟨e, he⟩ := exists_tensorProduct_ringHom_tmul_eq_mul₂ (A := A₀.R) (T := At.R) (D := D.R) (y' : At.R →+* OE E) (x : D.R →+* OE E)
      (RingHom.ext fun a => AlgHom.congr_fun hxy a)
    have hker : P ≤ RingHom.ker e := by
      intro z hz
      obtain ⟨m, hm⟩ := htors z hz
      have h1 := congrArg e hm
      rw [map_mul, map_zero] at h1
      have h2 : e (algebraMap At.R (At.R ⊗[A₀.R] D.R) ((p : At.R) ^ m)) = ((p : OE E)) ^ m := by
        show e (((p : At.R) ^ m) ⊗ₜ 1) = _
        rw [he, map_one, mul_one, map_pow, map_natCast]
      rw [h2] at h1
      exact RingHom.mem_ker.2 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hpO))
    let zr : (At.R ⊗[A₀.R] D.R) ⧸ P →+* OE E := Ideal.Quotient.lift P e hker
    have hzT : ∀ a, zr (qT a) = y' a := fun a => by
      show e (a ⊗ₜ 1) = _
      rw [he, map_one, mul_one]; rfl
    have hzD : ∀ d, zr (qD d) = x d := fun d => by
      show e (1 ⊗ₜ d) = _
      rw [he, map_one, one_mul]; rfl
    have hcom : ∀ o : OE E, zr (algebraMap (OE E) ((At.R ⊗[A₀.R] D.R) ⧸ P) o) = algebraMap (OE E) (OE E) o :=
      fun o => by
        show zr (qT (algebraMap (OE E) At.R o)) = _
        rw [hzT, AlgHom.commutes]
    refine ⟨{ zr with commutes' := hcom }, ?_, ?_⟩
    · exact AlgHom.ext fun d => hzD d
    · exact AlgHom.ext fun a => hzT a
  obtain ⟨z₀, hz₀, -⟩ := pt x₀ y₀' (by rw [hy₀'])
  obtain ⟨z₁, hz₁, -⟩ := pt x₁ y₁' (by rw [hy₁'])
  have hpAt : (p : At.R) ≠ 0 := fun h => hpO (by have := congrArg y₀' h; rwa [map_natCast, map_zero] at this)
  obtain ⟨e', φt, hφi, hφf, -, -⟩ := PolarisedDeformation.C.norm p E At ⊥ fd Ideal.isPrime_bot (by simpa using hpAt)
  let ψ : PS E e' →ₐ[OE E] (At.R ⊗[A₀.R] D.R) ⧸ P :=
    fT.comp ((AlgEquiv.quotientBot (OE E) At.R).toAlgHom.comp φt)
  have hψi : Function.Injective ψ := hqinj.comp ((AlgEquiv.quotientBot (OE E) At.R).injective.comp hφi)
  have hψf : (ψ : PS E e' →+* (At.R ⊗[A₀.R] D.R) ⧸ P).Finite := by
    have h1 : ((AlgEquiv.quotientBot (OE E) At.R).toAlgHom : At.R ⧸ (⊥ : Ideal At.R) →+* At.R).Finite :=
      RingHom.Finite.of_surjective _ (AlgEquiv.quotientBot (OE E) At.R).surjective
    have h2 : (algebraMap At.R (At.R ⊗[A₀.R] D.R)).Finite := RingHom.finite_algebraMap.2 inferInstance
    have h3 : (Ideal.Quotient.mk P).Finite := RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective
    exact (h3.comp h2).comp (h1.comp hφf)
  obtain ⟨B, u, -⟩ := FramedDeformation.DilatationStatements.finiteLocalCNL_holds p E e' ((At.R ⊗[A₀.R] D.R) ⧸ P) ψ z₀ fd hψi hψf
  obtain ⟨J, hJ⟩ := exists_maximalIdeal_pow_le_map (R := A₀.R) (S := D.R)
  refine ⟨B, (u : (At.R ⊗[A₀.R] D.R) ⧸ P →ₐ[OE E] B.R).comp fD,
    z₀.comp (u.symm : B.R →ₐ[OE E] (At.R ⊗[A₀.R] D.R) ⧸ P), z₁.comp u.symm,
    Function.Injective.isDomain (u.symm : B.R →+* (At.R ⊗[A₀.R] D.R) ⧸ P) u.symm.injective, ?_, ?_, J * k, ?_⟩
  · exact AlgHom.ext fun d => by simpa using AlgHom.congr_fun hz₀ d
  · exact AlgHom.ext fun d => by simpa using AlgHom.congr_fun hz₁ d
  · have e1 : maximalIdeal D.R ^ (J * k) ≤ ((maximalIdeal A₀.R) ^ k).map (j₀ : A₀.R →+* D.R) := by
      rw [pow_mul, Ideal.map_pow]; exact Ideal.pow_right_mono hJ k
    have e2 : (((u : (At.R ⊗[A₀.R] D.R) ⧸ P →ₐ[OE E] B.R).comp fD : D.R →+* B.R)).comp
        (j₀ : A₀.R →+* D.R) = ((u : (At.R ⊗[A₀.R] D.R) ⧸ P →+* B.R).comp qT).comp (jt : A₀.R →+* At.R) := by
      ext a
      show u (qD (j₀ a)) = u (qT (jt a))
      exact congrArg u (RingHom.congr_fun hcomp a).symm
    calc ((maximalIdeal D.R ^ (J * k)).map ((u : (At.R ⊗[A₀.R] D.R) ⧸ P →ₐ[OE E] B.R).comp fD))
        ≤ ((((maximalIdeal A₀.R) ^ k).map (j₀ : A₀.R →+* D.R)).map
            (((u : (At.R ⊗[A₀.R] D.R) ⧸ P →ₐ[OE E] B.R).comp fD : D.R →+* B.R))) := Ideal.map_mono e1
      _ = (((maximalIdeal A₀.R ^ k).map (jt : A₀.R →+* At.R)).map
            ((u : (At.R ⊗[A₀.R] D.R) ⧸ P →+* B.R).comp qT)) := by rw [Ideal.map_map, Ideal.map_map, e2]
      _ ≤ (Ideal.span {(p : At.R)}).map ((u : (At.R ⊗[A₀.R] D.R) ⧸ P →+* B.R).comp qT) := Ideal.map_mono hk
      _ = Ideal.span {(p : B.R)} := by rw [Ideal.map_span, Set.image_singleton, map_natCast]

end ArtinGaloisProofs.PointRingEvaluation
