import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Polarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.InverseTranspose
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.AdjointRationalConjugacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.RationalTransvections

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.FiniteFieldMonodromyPolarisation
open DworkFamily DworkFamily.F DworkFamily.F.Fr DworkFamily.ResidualMatchingAllRanks.DworkCurveMonodromyGroups DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation.P
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.P DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

theorem monodromy_polarised_of_irreducible_lt (brauerNesbittIrreducibleCase_holds : C.BrauerNesbittIrreducibleCase) {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j}
    (hP : IsDworkParameterAnyRank N n u) (F : Fam N n u q j J) (hnq : n < q) (hI : IrG F) : MatrixPolarisation F := by
  intro h σ a ho ha hO hN
  obtain ⟨lam, l1, l2, l3, l4⟩ := F.polG h σ a ho ha hO hN
  have hc : ∀ g, g ∈ DworkMonodromyDomain N n u hP → h * g * h⁻¹ ∈ DworkMonodromyDomain N n u hP := fun g hg => inG0_conj hP ho hN hg
  let R : ↥(DworkMonodromyDomain N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => F.rhob g.1)
    (fun a b => F.mul _ _ a.2 b.2)
  let ρ₂ : ↥(DworkMonodromyDomain N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => F.rhob (h * g.1 * h⁻¹))
    (fun a b => by
      have := F.mul _ _ (hc _ a.2) (hc _ b.2)
      rw [← this]
      congr 1
      show h * (a.1 * b.1) * h⁻¹ = _
      group)
  let ρ₁ : ↥(DworkMonodromyDomain N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => unitSmulGL (lam g.1) (invTransposeHom (R g)))
    (fun a b => by
      show unitSmulGL (lam (a.1 * b.1)) (invTransposeHom (R (a * b))) = _
      rw [l1 _ _ a.2 b.2, map_mul, map_mul, unitSmulGL_mul])
  have hAC : IsAlgClosed (kl q) := ValuationSubring.isAlgClosed_residueField _
  have hch : ringChar (kl q) = q := by
    have : CharP (kl q) q := AutomorphicRepresentationsGL.LB.char_kl
    exact ringChar.eq _ _
  have h1v : ∀ x : ↥(DworkMonodromyDomain N n u hP), (ρ₁ x).val = ((lam x.1 : (kl q)ˣ) : kl q) • ((F.rhob x.1)⁻¹.val)ᵀ :=
    fun x => rfl
  obtain ⟨X, hX⟩ := brauerNesbittIrreducibleCase_holds (kl q) n _ ρ₁ ρ₂ (by rw [hch]; exact Or.inr hnq)
    (fun x => by
      rw [h1v, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]
      exact (l4 x.1 x.2).symm)
    (fun V hV => by
      refine eq_bot_or_eq_top_of_transpose_stable {A | ∃ g, Geo g ∧ A = (F.rhob g).val} ?_ V ?_
      · intro W hW
        exact hI W (fun g hg v hv => hW _ ⟨g, hg, rfl⟩ v hv)
      · rintro _ ⟨g, hg, rfl⟩ v hv
        let x : ↥(DworkMonodromyDomain N n u hP) := ⟨g, mem_dworkMonodromyDomain_of_geometric hP hg⟩
        have hR : (F.rhob (x⁻¹).1)⁻¹ = F.rhob g := by
          have := map_inv R x
          show (R x⁻¹)⁻¹ = R x
          rw [this, inv_inv]
        have e := hV x⁻¹ v hv
        rw [h1v, hR, Matrix.smul_mulVec] at e
        have := V.smul_mem (((lam (x⁻¹).1)⁻¹ : (kl q)ˣ) : kl q) e
        rwa [smul_smul, Units.inv_mul, one_smul] at this)
  refine ⟨lam, X, l1, l2, l3, fun g hg => ?_⟩
  have := congrArg Units.val (hX ⟨g, hg⟩)
  rw [Units.val_mul, Units.val_mul, h1v] at this
  show (ρ₂ ⟨g, hg⟩).val = _ 
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

section pf
variable {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
lemma fix_pow'X {M : Mat n K} (h : C.Fix p M) : C.Fix (p ^ f) M := fun i j => by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, pow_mul, ih, h i j]

omit [Fact p.Prime] [CharP K p] in
lemma PFix_prime_pow_of_PFix {M : GL (Fin n) K} (h : IsProjRational p M) : IsProjRational (p ^ f) M := by
  obtain ⟨μ, hμ⟩ := h
  exact ⟨μ, fix_pow'X hμ⟩

lemma PFix_prime_pow_mul {M M' : GL (Fin n) K} (h : IsProjRational (p ^ f) M) (h' : IsProjRational (p ^ f) M') : IsProjRational (p ^ f) (M * M') := by
  obtain ⟨μ, hμ⟩ := h
  obtain ⟨ν, hν⟩ := h'
  refine ⟨μ * ν, ?_⟩
  have e : ((μ * ν : Kˣ) : K) • (M * M').val = ((μ : K) • M.val) * ((ν : K) • M'.val) := by
    rw [Units.val_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e]
  exact fix_mul hμ hν

lemma PFix_prime_pow_inv {M : GL (Fin n) K} (h : IsProjRational (p ^ f) M) : IsProjRational (p ^ f) M⁻¹ := by
  obtain ⟨μ, hμ⟩ := h
  obtain ⟨M', e⟩ := D.gl_smul μ M
  refine ⟨μ⁻¹, ?_⟩
  have h1 := fix_inv M' (e ▸ hμ)
  have e2 : (M'⁻¹).val = ((μ⁻¹ : Kˣ) : K) • M⁻¹.val := by
    apply D.inv_val_of
    rw [e, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp
  rwa [e2] at h1
end pf

section tr
variable {L : Fld} {S : Sg (kp L)} {n : ℕ}

structure AdjointGoursatFiniteField {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (q : ℕ) (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)) : Prop where
  rat : ∀ h, S.σ h ∈ Gal L → IsProjRational q (Ap.ρ h)
  projFixedOutsideAdjoint : ∀ h, S.σ h ∉ Gal L → IsProjRational q (Ap.J h)
  sur : ∀ M : GL (Fin n) (kl p), IsProjRational q M → ∃ k, S.σ k = 1 ∧ ⇑(Ap.Ad k) = C.inn M.val
  goursat_joint_surjective : ∀ k₁ k₂, S.σ k₁ = 1 → S.σ k₂ = 1 → ∃ k, S.σ k = 1 ∧ Ap.Ad k = Ap.Ad k₁ ∧ Al.Ad k = Al.Ad k₂

def HasRationalReferencePoint {p : ℕ} [Fact p.Prime] (q : ℕ) (A B : PolarisedRepWithAdjoint S L n (kl p)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (Hs : Set G) : Prop :=
  ∃ Z : GL (Fin n) (kl p), C.Fix q Z.val ∧
    ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Hs → ⇑(A.Ad g) ∘ C.inn Z.val = C.inn Z.val ∘ ⇑(B.Ad g)
end tr

end DworkFamily.ResidualMatchingAllRanks.FiniteFieldMonodromyPolarisation
