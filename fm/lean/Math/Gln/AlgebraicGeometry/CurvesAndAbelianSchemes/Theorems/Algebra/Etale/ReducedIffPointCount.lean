import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgHom_natCard_eq_finrank_of_isReduced_of_isAlgClosed

namespace B9

theorem natCard_algHom_eq_finrank (K B : Type*) [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
    [Module.Finite K B] [IsReduced B] : Nat.card (B →ₐ[K] K) = Module.finrank K B := by
  classical
  haveI : IsArtinianRing B := IsArtinianRing.of_finite K B
  haveI : Fintype (MaximalSpectrum B) := Fintype.ofFinite _

  have hquot : ∀ I : MaximalSpectrum B, Module.finrank K (B ⧸ I.asIdeal) = 1 := by
    intro I
    letI : Field (B ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    haveI : Module.Finite K (B ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ K I.asIdeal).toLinearMap
        (Ideal.Quotient.mkₐ_surjective K I.asIdeal)
    haveI : Algebra.IsAlgebraic K (B ⧸ I.asIdeal) := Algebra.IsAlgebraic.of_finite K _
    have hbij : Function.Bijective (algebraMap K (B ⧸ I.asIdeal)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := B ⧸ I.asIdeal)
    have e : K ≃ₗ[K] (B ⧸ I.asIdeal) :=
      LinearEquiv.ofBijective (Algebra.linearMap K (B ⧸ I.asIdeal)) hbij
    rw [← e.finrank_eq, Module.finrank_self]

  let e : B ≃ₐ[K] ((I : MaximalSpectrum B) → B ⧸ I.asIdeal) :=
    AlgEquiv.ofRingEquiv (f := IsArtinianRing.equivPi B) (fun r => by
      ext I
      rfl)

  have hfin : Module.finrank K B = Fintype.card (MaximalSpectrum B) := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [hquot]

  have hker_max : ∀ φ : B →ₐ[K] K, (RingHom.ker φ.toRingHom).IsMaximal := fun φ =>
    RingHom.ker_isMaximal_of_surjective φ.toRingHom (fun k => ⟨algebraMap K B k, by simp⟩)
  let kerMap : (B →ₐ[K] K) → MaximalSpectrum B := fun φ => ⟨RingHom.ker φ.toRingHom, hker_max φ⟩
  have hinj : Function.Injective kerMap := by
    intro φ ψ h
    have hk : RingHom.ker φ.toRingHom = RingHom.ker ψ.toRingHom := congrArg MaximalSpectrum.asIdeal h
    apply AlgHom.ext
    intro b

    have h1 : b - algebraMap K B (φ b) ∈ RingHom.ker ψ.toRingHom := by
      rw [← hk, RingHom.mem_ker]
      simp
    rw [RingHom.mem_ker] at h1
    have : ψ b - φ b = 0 := by
      simpa [map_sub, AlgHom.commutes] using h1
    linear_combination -this
  have hsurj : Function.Surjective kerMap := by
    intro I
    letI : Field (B ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    haveI : Module.Finite K (B ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ K I.asIdeal).toLinearMap
        (Ideal.Quotient.mkₐ_surjective K I.asIdeal)
    haveI : Algebra.IsAlgebraic K (B ⧸ I.asIdeal) := Algebra.IsAlgebraic.of_finite K _
    have hbij : Function.Bijective (algebraMap K (B ⧸ I.asIdeal)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := B ⧸ I.asIdeal)

    let eI : K ≃ₐ[K] (B ⧸ I.asIdeal) := AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ I.asIdeal)) hbij
    let φ : B →ₐ[K] K := (eI.symm : (B ⧸ I.asIdeal) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K I.asIdeal)
    refine ⟨φ, ?_⟩
    apply MaximalSpectrum.ext
    show RingHom.ker φ.toRingHom = I.asIdeal
    ext b
    rw [RingHom.mem_ker]
    show eI.symm (Ideal.Quotient.mk I.asIdeal b) = 0 ↔ b ∈ I.asIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_eq_zero_iff _ eI.symm.injective]
  haveI : Fintype (B →ₐ[K] K) := Fintype.ofFinite _
  rw [hfin, Nat.card_eq_fintype_card]
  exact Fintype.card_of_bijective ⟨hinj, hsurj⟩
end B9

theorem solution (K B : Type*) [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B] [Module.Finite K B] [IsReduced B] : Nat.card (B →ₐ[K] K) = Module.finrank K B :=
  B9.natCard_algHom_eq_finrank K B
end S_AlgHom_natCard_eq_finrank_of_isReduced_of_isAlgClosed
end FermatProofs
end
section

theorem AlgHom.natCard_eq_finrank_of_isReduced_of_isAlgClosed (K B : Type*) [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B] [Module.Finite K B] [IsReduced B] : Nat.card (B →ₐ[K] K) = Module.finrank K B := by p2m_exact_reverting @_root_.FermatProofs.S_AlgHom_natCard_eq_finrank_of_isReduced_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_Algebra_isReduced_iff_natCard_algHom_eq_finrank_of_isAlgClosed

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option Elab.async false

open scoped TensorProduct

universe u v w

namespace ReducedAlgHomCount

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal in

theorem formallyUnramified_of_isReduced (k : Type u) [Field k] [PerfectField k]
    (A : Type w) [CommRing A] [Algebra k A] [Module.Finite k A] [IsReduced A] :
    Algebra.FormallyUnramified k A := by
  haveI : IsArtinianRing A := isArtinian_of_tower k (inferInstance : IsArtinian k A)

  let e : A ≃ₐ[k] ((I : MaximalSpectrum A) → A ⧸ I.asIdeal) := (IsArtinianRing.equivPi A).restrictScalars k
  haveI : ∀ I : MaximalSpectrum A, Algebra.FormallyUnramified k (A ⧸ I.asIdeal) := by
    intro I
    haveI : Module.Finite k (A ⧸ I.asIdeal) := inferInstance
    haveI : Algebra.IsAlgebraic k (A ⧸ I.asIdeal) := Algebra.IsAlgebraic.of_finite k _
    haveI : Algebra.IsSeparable k (A ⧸ I.asIdeal) := inferInstance
    exact Algebra.FormallyUnramified.of_isSeparable k (A ⧸ I.asIdeal)
  exact Algebra.FormallyUnramified.of_equiv e.symm

theorem isReduced_baseChange (k : Type u) [Field k] [PerfectField k]
    (K : Type v) [Field K] [Algebra k K]
    (A : Type w) [CommRing A] [Algebra k A] [Module.Finite k A] [IsReduced A] :
    IsReduced (K ⊗[k] A) := by
  haveI := formallyUnramified_of_isReduced k A
  haveI : Algebra.FormallyUnramified K (K ⊗[k] A) := inferInstance
  haveI : Algebra.EssFiniteType K (K ⊗[k] A) := inferInstance
  exact Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[k] A)

theorem natCard_eq_of_isReduced (k : Type u) [Field k] [PerfectField k]
    (K : Type v) [Field K] [Algebra k K] [IsAlgClosed K]
    (A : Type w) [CommRing A] [Algebra k A] [Module.Finite k A] [IsReduced A] :
    Nat.card (A →ₐ[k] K) = Module.finrank k A := by
  haveI := isReduced_baseChange k K A
  rw [Nat.card_congr (AlgHom.liftEquiv k K A K), AlgHom.natCard_eq_finrank_of_isReduced_of_isAlgClosed K (K ⊗[k] A),
    Module.finrank_baseChange]

def liftRed (k : Type u) [Field k] (K : Type v) [Field K] [Algebra k K]
    (A : Type w) [CommRing A] [Algebra k A] :
    (A →ₐ[k] K) ≃ (A ⧸ nilradical A →ₐ[k] K) where
  toFun f := Ideal.Quotient.liftₐ (nilradical A) f fun a ha => by
    obtain ⟨n, hn⟩ := ha
    exact IsReduced.eq_zero (f a) ⟨n, by rw [← map_pow, hn, map_zero]⟩
  invFun g := g.comp (Ideal.Quotient.mkₐ k (nilradical A))
  left_inv f := by ext a; rfl
  right_inv g := by
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

end ReducedAlgHomCount

open ReducedAlgHomCount in
theorem solution
    (k : Type u) [Field k] [PerfectField k]
    (K : Type v) [Field K] [Algebra k K] [IsAlgClosed K]
    (A : Type w) [CommRing A] [Algebra k A] [Module.Finite k A] :
    IsReduced A ↔ Nat.card (A →ₐ[k] K) = Module.finrank k A := by
  constructor
  · intro hA
    exact natCard_eq_of_isReduced k K A
  · intro hcount

    haveI : IsReduced (A ⧸ nilradical A) := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical (⊥ : Ideal A))
    have h1 : Nat.card (A →ₐ[k] K) = Module.finrank k (A ⧸ nilradical A) := by
      rw [Nat.card_congr (liftRed k K A)]
      exact natCard_eq_of_isReduced k K (A ⧸ nilradical A)

    have h2 : Module.finrank k ((nilradical A).restrictScalars k) = 0 := by
      have := Submodule.finrank_quotient_add_finrank ((nilradical A).restrictScalars k)
      have h3 : Module.finrank k (A ⧸ (nilradical A).restrictScalars k) = Module.finrank k (A ⧸ nilradical A) := rfl
      omega
    rw [← nilradical_eq_bot_iff]
    have h4 : (nilradical A).restrictScalars k = ⊥ := Submodule.finrank_eq_zero.1 h2
    exact (Submodule.restrictScalars_eq_bot_iff k A A).1 h4
end S_Algebra_isReduced_iff_natCard_algHom_eq_finrank_of_isAlgClosed
end FermatProofs
end
section

universe u v w

theorem Algebra.isReduced_iff_natCard_algHom_eq_finrank_of_isAlgClosed
    (k : Type u) [Field k] [PerfectField k]
    (K : Type v) [Field K] [Algebra k K] [IsAlgClosed K]
    (A : Type w) [CommRing A] [Algebra k A] [Module.Finite k A] :
    IsReduced A ↔ Nat.card (A →ₐ[k] K) = Module.finrank k A := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_isReduced_iff_natCard_algHom_eq_finrank_of_isAlgClosed.solution
end
