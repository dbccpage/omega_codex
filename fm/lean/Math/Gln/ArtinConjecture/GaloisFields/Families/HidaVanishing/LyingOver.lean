import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.HeckePointLift

theorem exists_lift {S T K : Type} [CommRing S] [CommRing T] [Field K] [IsAlgClosed K] (ι : S →+* T)
    (hinj : Function.Injective ι) (hι : ι.IsIntegral) (f : S →+* K) :
    ∃ x : T →+* K, x.comp ι = f := by
  let _ : Algebra S T := ι.toAlgebra
  have : Algebra.IsIntegral S T := ⟨hι⟩
  let P := RingHom.ker f
  have hP : P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQP⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (S := T) P ⊥
    (by rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot (algebraMap S T)).1 hinj]; exact bot_le)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  have : IsDomain (T ⧸ Q) := Ideal.Quotient.isDomain Q
  have : IsDomain (S ⧸ P) := Ideal.Quotient.isDomain P
  let _ : Algebra (S ⧸ P) K := (RingHom.kerLift f).toAlgebra
  have : FaithfulSMul (S ⧸ P) K := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  have : FaithfulSMul (S ⧸ P) (T ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b hab => by
    induction a using Quotient.inductionOn' with
    | h a =>
      induction b using Quotient.inductionOn' with
      | h b =>
        refine Ideal.Quotient.eq.2 ?_
        have hab' : Ideal.Quotient.mk Q (algebraMap S T a) = Ideal.Quotient.mk Q (algebraMap S T b) := hab
        rw [Ideal.Quotient.eq, ← map_sub] at hab'
        rw [show P = Q.comap (algebraMap S T) from hQP.symm]
        exact hab'
  have : Algebra.IsIntegral (S ⧸ P) (T ⧸ Q) := Algebra.IsIntegral.tower_top S
  have : Algebra.IsAlgebraic (S ⧸ P) (T ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have : Module.IsTorsionFree (S ⧸ P) (T ⧸ Q) := FaithfulSMul.to_isTorsionFree (R := S ⧸ P) (A := T ⧸ Q)
  have : Module.IsTorsionFree (S ⧸ P) K := FaithfulSMul.to_isTorsionFree (R := S ⧸ P) (A := K)
  let ψ : T ⧸ Q →ₐ[S ⧸ P] K := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun s => ψ.commutes (Ideal.Quotient.mk P s)⟩

theorem exists_pt {R T' K : Type} [CommRing R] [CommRing T'] [Field K] [IsAlgClosed K] (a : R →+* T') (t : T')
    (hint : a.IsIntegral) (ev : Polynomial R →+* K)
    (hle : ∀ g : Polynomial R, g.eval₂ a t = 0 → ev g = 0) :
    ∃ x : T' →+* K, x.comp a = ev.comp Polynomial.C ∧ x t = ev Polynomial.X := by
  let ι : Polynomial R →+* T' := Polynomial.eval₂RingHom a t
  have hk : RingHom.ker ι ≤ RingHom.ker ev := fun g hg => RingHom.mem_ker.2 (hle g (RingHom.mem_ker.1 hg))
  let ev' : Polynomial R ⧸ RingHom.ker ι →+* K := Ideal.Quotient.lift (RingHom.ker ι) ev fun g hg => RingHom.mem_ker.1 (hk hg)
  have hcomp : ι.kerLift.comp ((Ideal.Quotient.mk (RingHom.ker ι)).comp Polynomial.C) = a := by
    ext r; simp [ι]
  have hI : ι.kerLift.IsIntegral :=
    RingHom.IsIntegral.tower_top ((Ideal.Quotient.mk (RingHom.ker ι)).comp Polynomial.C) ι.kerLift (hcomp ▸ hint)
  obtain ⟨x, hx⟩ := exists_lift ι.kerLift (RingHom.kerLift_injective ι) hI ev'
  refine ⟨x, RingHom.ext fun r => ?_, ?_⟩
  · have h1 := RingHom.congr_fun hx (Ideal.Quotient.mk _ (Polynomial.C r))
    have h2 : ι.kerLift (Ideal.Quotient.mk _ (Polynomial.C r)) = a r := by simp [ι]
    rw [RingHom.comp_apply, h2] at h1
    rw [RingHom.comp_apply, h1]; rfl
  · have h1 := RingHom.congr_fun hx (Ideal.Quotient.mk _ Polynomial.X)
    have h2 : ι.kerLift (Ideal.Quotient.mk _ Polynomial.X) = t := by simp [ι]
    rw [RingHom.comp_apply, h2] at h1
    rw [h1]; rfl

end ArtinGaloisProofs.HeckePointLift
