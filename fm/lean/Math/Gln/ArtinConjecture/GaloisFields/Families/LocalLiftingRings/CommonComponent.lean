import Gln.ArtinConjecture.GaloisFields.Families.LocalLiftingRings.KisinRingPoints
set_option autoImplicit false
open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
noncomputable section

namespace ArtinGaloisProofs.LocalLiftingStep
variable {l : ℕ} [Fact l.Prime]

theorem kill {E : Cf l} {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {Rc : CompleteNoetherianLocalAlgebra E} (f : ∀ v, (Rv v).R →ₐ[OE E] Rc.R)
    (Z : ∀ v, Set (PolarisedDeformation.Pt (Rv v))) (z : Rc.R →ₐ[OE E] (OE E))
    (hz : ∀ v, (Algebra.ofId (OE E) (Ql l)).comp (z.comp (f v)) ∈ Z v) :
    ∀ r ∈ PolarisedDeformation.van Rc {w | ∀ v, w.comp (f v) ∈ Z v}, z r = 0 := fun r hr => by
  have h := PolarisedDeformation.ca1.mem_van.1 hr ((Algebra.ofId (OE E) (Ql l)).comp z) fun v => by
    rw [AlgHom.comp_assoc]; exact hz v
  exact Subtype.ext h
end ArtinGaloisProofs.LocalLiftingStep

theorem ArtinGalois.DeformationLinkStatements.n_b54_holds : ArtinGalois.DeformationLinkStatements.N_b54 := by
  intro hK p n _ E k₀ V r₀ r₁ fd hV
  have hloc := fun i : {P // P ∈ V} => ArtinGaloisProofs.LocalLiftingStep.loc_step hK E fd k₀ i.1 r₀ r₁ (hV i.1 i.2).1
    (hV i.1 i.2).2.1 (hV i.1 i.2).2.2
  choose R ρ I Z y₀ y₁ hhom hcont hcrys hirr hZV hy₀ hy₁ hr₀ hr₁ using hloc
  obtain ⟨⟨Rc, f, x, hcop⟩, -⟩ := PolarisedDeformation.C.cop p E {P // P ∈ V} R 1 fd
  have hGi := (PolarisedDeformation.C.copIrr p E {P // P ∈ V} R 1 Rc f x Z fd hcop hirr).1
  have hP := PolarisedDeformation.ca1.van_prime hGi
  have hPm : PolarisedDeformation.van Rc {z | ∀ v, z.comp (f v) ∈ Z v} ≤ maximalIdeal Rc.R := le_maximalIdeal hP.ne_top
  obtain ⟨-, ⟨ϖ, hϖ, hdiv⟩, -⟩ := LocalLiftingRing.A.alg.oEx p E fd
  have hϖm : ϖ ∈ maximalIdeal (LocalLiftingRing.A.alg.self E fd).R := (LocalLiftingRing.A.alg.self_mem fd ϖ).2 hϖ
  obtain ⟨z₀, ⟨hz₀f, hz₀x⟩, -⟩ := hcop.up (LocalLiftingRing.A.alg.self E fd) y₀ (fun _ => 0) (fun _ => zero_mem _)
  obtain ⟨z₁, ⟨hz₁f, hz₁x⟩, -⟩ := hcop.up (LocalLiftingRing.A.alg.self E fd) y₁ (fun _ => ϖ) (fun _ => hϖm)
  have k₀' := ArtinGaloisProofs.LocalLiftingStep.kill f Z z₀ fun v => by have h := hy₀ v; rw [← hz₀f v] at h; exact h
  have k₁' := ArtinGaloisProofs.LocalLiftingStep.kill f Z z₁ fun v => by have h := hy₁ v; rw [← hz₁f v] at h; exact h
  let 𝔓 := PolarisedDeformation.van Rc {z | ∀ v, z.comp (f v) ∈ Z v}
  have : 𝔓.IsPrime := hP
  let D := LocalLiftingRing.A.quotientCompleteLocal Rc 𝔓 hPm
  let x₀ : D.R →ₐ[OE E] OE E := Ideal.Quotient.liftₐ 𝔓 (z₀ : Rc.R →ₐ[OE E] OE E) k₀'
  let x₁ : D.R →ₐ[OE E] OE E := Ideal.Quotient.liftₐ 𝔓 (z₁ : Rc.R →ₐ[OE E] OE E) k₁'
  let m : ∀ v, (R v).R →ₐ[OE E] D.R := fun v => (Ideal.Quotient.mkₐ (OE E) 𝔓).comp (f v)
  let ρl : Ideal Zb → Rep n D.R := fun P => if h : P ∈ V then
    push (m ⟨P, h⟩ : (R ⟨P, h⟩).R →+* D.R) (ρ ⟨P, h⟩) else fun _ => 1
  have hρl : ∀ P (h : P ∈ V), ρl P = push (m ⟨P, h⟩ : (R ⟨P, h⟩).R →+* D.R) (ρ ⟨P, h⟩) :=
    fun P h => dif_pos h
  refine ⟨D, x₀, x₁, ρl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show IsDomain (Rc.R ⧸ 𝔓)
    infer_instance
  · intro a b hab
    have hn : ‖((b - a : OE E) : Ql p)‖ < 1 := LocalLiftingRing.coefficientResidue_eq_zero_iff.1 (by rw [map_sub, hab, sub_self])
    obtain ⟨c, hc⟩ := hdiv _ hn
    refine ⟨Ideal.Quotient.mk 𝔓 (algebraMap (OE E) Rc.R a + algebraMap (OE E) Rc.R c * x 0), ?_, ?_⟩
    · show z₀ (algebraMap (OE E) Rc.R a + algebraMap (OE E) Rc.R c * x 0) = a
      rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hz₀x]
      show a + c * 0 = a
      ring
    · show z₁ (algebraMap (OE E) Rc.R a + algebraMap (OE E) Rc.R c * x 0) = b
      rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hz₁x]
      show a + c * ϖ = b
      linear_combination -hc
  · intro P hP
    rw [hρl P hP]
    refine ⟨LocalLiftingRing.IsHom.isHom_push₂ _ (hhom ⟨P, hP⟩), ?_⟩
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact LocalLiftingRing.Cont.push _ (fun a ha => LocalLiftingRing.A.map_max (m ⟨P, hP⟩) ha) (hcont ⟨P, hP⟩)
  · intro P hP
    rw [hρl P hP]
    intro A _ _ _ φ hφ
    have hI : ∀ r ∈ I ⟨P, hP⟩, (m ⟨P, hP⟩ : (R ⟨P, hP⟩).R →+* D.R) r = 0 := fun r hr =>
      (Ideal.Quotient.eq_zero_iff_mem.2 (PolarisedDeformation.ca1.mem_van.2 fun z hz => by
        have h := hZV _ (hz ⟨P, hP⟩) hr
        simpa using h) : Ideal.Quotient.mk 𝔓 (f ⟨P, hP⟩ r) = 0)
    let gq : (R ⟨P, hP⟩).R ⧸ I ⟨P, hP⟩ →+* D.R := Ideal.Quotient.lift _ _ hI
    have e : push φ (push (m ⟨P, hP⟩ : (R ⟨P, hP⟩).R →+* D.R) (ρ ⟨P, hP⟩)) =
        push (φ.comp gq) (push (Ideal.Quotient.mk _) (ρ ⟨P, hP⟩)) :=
      funext fun g => Matrix.GeneralLinearGroup.ext fun i j => rfl
    rw [e]
    exact hcrys ⟨P, hP⟩ A (φ.comp gq) fun o => by
      show φ (Ideal.Quotient.mk 𝔓 (f ⟨P, hP⟩ (algebraMap (OE E) _ o))) = _
      rw [AlgHom.commutes]; exact hφ o
  · intro P hP g hg
    rw [hρl P hP]
    have h := hr₀ ⟨P, hP⟩ g hg
    rw [← hz₀f] at h
    exact Matrix.GeneralLinearGroup.ext fun i j => congrArg (fun M => M i j) h
  · intro P hP g hg
    rw [hρl P hP]
    have h := hr₁ ⟨P, hP⟩ g hg
    rw [← hz₁f] at h
    exact Matrix.GeneralLinearGroup.ext fun i j => congrArg (fun M => M i j) h
