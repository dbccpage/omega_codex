import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.IdempotentProjection.HenselIdempotent
import Gln.ArtinConjecture.GaloisFields.Statements.Germs.Lattice
set_option autoImplicit false
open scoped Classical NumberField Matrix
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice ArtinGaloisProofs.B3proj
noncomputable section
namespace ArtinGaloisProofs.NewtonIdempotentProjection

theorem comm_aeval {n : ℕ} {A : Type} [CommRing A] (M : Matrix (Fin n) (Fin n) A) (P : A[X]) : Commute (aeval M P) M := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial k a => rw [aeval_monomial]; exact (show Commute (algebraMap A _ a) M from Algebra.commutes a M).mul_left ((Commute.refl M).pow_left k)

theorem sg_neg_one (n : ℕ) (A : Type) [CommRing A] : sg n A (-1) = 1 - (2 : A) • eb n A := by
  ext i j
  simp only [sg, eb, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; split_ifs <;> norm_num
  · simp [hij]

theorem prime_mem_jacobson {p : ℕ} [Fact p.Prime] {E : Cf p} (A₀ : CompleteNoetherianLocalAlgebra E) : (p : A₀.R) ∈ Ring.jacobson A₀.R := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  have hpn : ‖(p : Ql p)‖ < 1 := by
    have h1 : ‖((p : Ql p) : ℂ_[p])‖ < 1 := by
      rw [show ((p : Ql p) : ℂ_[p]) = (p : ℂ_[p]) by simp]; exact DworkFamily.St.norm_p_lt
    rwa [PadicComplex.norm_extends] at h1
  have := A₀.lam (p : OE E) (by simpa using hpn)
  simpa using this

def ProjPhi : Prop := ∀ (U : At) (i : U.Δ.d11.gs),
  (fun n => (U.Q n).φ i) ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F) ∧ ultralimitQuadraticCharacter U.S.s (fun n => (U.Q n).φ i) = -1

def ProjMatch : Prop := ∀ (U : At) (V : GermData U), FieldsAt U → Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  InertiaProjectorFormConjugate U V π ρ → RedAt U ρ → ∀ (A₀ : CompleteNoetherianLocalAlgebra U.S.E) (f : A₀.R →+* A) (r : ArtinSoluble.MatRep U.M.S.GkF (ZMod U.B.p) A₀.R)
    (ρ₀ : (ℕ → G) → GL (Fin U.B.p) A₀.R), IntModel U ρ A₀ f r ρ₀ → ∀ (i : U.Δ.d11.gs) (P : A₀.R[X]),
    IsProj (ρ₀ fun n => (U.Q n).φ i) (aeval (ρ₀ fun n => (U.Q n).φ i).val P) →
    (ρ fun n => (U.Q n).τ i).val = 1 + (π ((GermOf U V).δ i) - 1) • (aeval (ρ₀ fun n => (U.Q n).φ i).val P).map f

theorem proj_of (hΦ : ProjPhi) (hm : ProjMatch) : Proj := by
  unfold Proj
  intro U V hF A _ _ _ hJ π hπ ρ hρ hR2 hRed A₀ f r ρ₀ hM
  refine ⟨ρ₀, fun _ _ => rfl, fun i => ?_⟩
  obtain ⟨hφ, hχ⟩ := hΦ U i
  have hres := hM.resid _ hφ
  rw [hχ, sg_neg_one] at hres
  have hres' : Cong (Ring.jacobson A₀.R) (ρ₀ fun n => (U.Q n).φ i).val (1 - (2 : A₀.R) • eb U.B.p A₀.R) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hres
  have hodd : Odd U.B.p := ⟨U.B.b, by rw [U.B.hp]⟩
  obtain ⟨c, hc⟩ := half hodd (prime_mem_jacobson A₀)
  have hcpl : IsAdicComplete (Ring.jacobson A₀.R) A₀.R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact A₀.complete
  obtain ⟨P, h1, h2⟩ := hensel hcpl hc _ hres'
  have hP : IsProj (ρ₀ fun n => (U.Q n).φ i) (aeval (ρ₀ fun n => (U.Q n).φ i).val P) :=
    ⟨h1, comm_aeval _ P, h2⟩
  exact ⟨_, hP, hm U V hF A hJ π hπ ρ hρ hR2 hRed A₀ f r ρ₀ hM i P hP⟩

end ArtinGaloisProofs.NewtonIdempotentProjection
