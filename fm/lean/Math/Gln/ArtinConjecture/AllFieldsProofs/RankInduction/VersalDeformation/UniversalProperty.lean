import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {E : PField p}

theorem lift (L : Dom E) (c : Cmp F n L) (S : F.Lev) {B : Type} [CommRing B] [Algebra L B] [ArtinSoluble.CA.IsCNL B]
    [IsLocalHom (algebraMap L B)] (P : Sol F n B) (hP : IsSol S P) (hc : P.c = cmpMap (algebraMap L B) c) :
    ∃ φ : U c S →ₐ[L] B, IsLocalHom φ ∧ (uSol c S).map φ = P ∧
      ∀ φ' : U c S →ₐ[L] B, IsLocalHom φ' → (uSol c S).map φ' = P → φ' = φ := by
  have hmem : ∀ a, coords P a ∈ maximalIdeal B := by
    rintro (⟨g, i, k⟩ | ⟨v, i⟩ | ⟨v, i, k⟩)
    exacts [hP.rep.res g i k, hP.η_res v i, hP.j_res v i k]
  let f : Ser L (SolutionCoordinate F n) →ₐ[L] B := Ser.ev L (coords P)
  have hf : ∀ a, f (Ser.X L a) = coords P a := fun a => Ser.ev_X hmem a
  have hloc : IsLocalHom f := (Ser.isLocalHom_iff f).2 fun a => (hf a).symm ▸ hmem a
  have hsol : solOf (cmpMap (algebraMap L B) c) (fun a => f (Ser.X L a)) = P := by
    simp only [hf]
    obtain ⟨x, η, j, c'⟩ := P
    obtain rfl : c' = cmpMap (algebraMap L B) c := hc
    refine Sol.ext ?_ rfl ?_ rfl
    · funext g; ext i k; simp [solOf, coords]
    · funext v; ext i k; simp [solOf, coords]
  have hker : solIdeal c S ≤ RingHom.ker f :=
    iInf_le_of_le B <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
      iInf_le_of_le f <| iInf_le_of_le hloc <| iInf_le_of_le (hsol.symm ▸ hP) le_rfl
  let φ : U c S →ₐ[L] B := Ideal.Quotient.liftₐ (solIdeal c S) f fun a ha => hker ha
  have hmk : ∀ r, φ (Ideal.Quotient.mk _ r) = f r := fun r => rfl
  refine ⟨φ, ⟨fun a ha => ?_⟩, ?_, fun φ' hφ'loc hφ' => ?_⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hmk] at ha
    exact (hloc.1 r ha).map _
  ·
    refine Eq.trans ?_ hsol
    refine Sol.ext ?_ rfl ?_ ?_
    · funext g; ext i k
      simp [uSol, solOf, hmk, Matrix.one_apply, apply_ite φ]
    · funext v; ext i k
      simp [uSol, solOf, hmk, Matrix.one_apply, apply_ite φ]
    · funext v g; ext i k
      simp [uSol, solOf, cmpMap]
  ·
    have hX : ∀ a, f (Ser.X L a) = φ' (Ideal.Quotient.mk _ (Ser.X L a)) := by
      intro a
      rw [hf]
      have h := congrArg (fun Q => coords Q a) hφ'
      rw [← h]
      cases a <;> simp [coords, uSol, solOf, Matrix.one_apply, apply_ite φ']
    have e := Ser.hom_ext f (φ'.comp (Ideal.Quotient.mkₐ L (solIdeal c S))) hX
    refine AlgHom.ext fun a => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hmk, e]; rfl

end ArtinAllFieldsProofs.EventuallyVersal
