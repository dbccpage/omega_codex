import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Main
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))}

def IsSymm (P P' : GPt F n R) : Prop :=
  ∃ (s : Fin n → Rˣ) (u : Mat n R), IsUnit (Ot.of P.t u) ∧ (∀ j, P'.t j = s j * P.t j) ∧
    ∀ g, triangularAlgebraMul P.t u (toMat (fun j => (s j : R)) (P'.x g).y) = triangularAlgebraMul P.t (P.x g).y u

theorem isSymm_of_above (A : Type) [CommRing A] [CA.IsCNL A] [IsLocalRing R] [IsArtinianRing R] [Algebra A R]
    {x : Pt O (S.Tor (n + 1)) R} {P P' : GPt F n R} (h : IsChainPt x.centre) (hA : x.ContOver A)
    (f : IsFlagged S A P) (f' : IsFlagged S A P') (a : P.Above x) (a' : P'.Above x) : IsSymm P P' := by
  obtain ⟨_, _, _, k⟩ := FlagFilling.exists_def h hA f a
  obtain ⟨_, _, _, k'⟩ := FlagFilling.exists_def h hA f' a'
  exact k.sym k'

theorem fills_of_carries (P : Th.ComplexesTheorems) (hF : F.F1) (hd : S.IsDeep) (hS : S.Large) (h : Th.Carries S n) : Th.Fills S n := by
  intro A _ _ R _ _ _ _ x Q seed chain hA f a
  obtain ⟨_, _, _, k⟩ := FlagFilling.exists_def ⟨hF, hd, hS, seed, chain⟩ hA f a
  obtain ⟨_, m, _, _, _, k'⟩ := FlagFilling.exists_def_of_on h k.seed hA (k.on P h)
  exact ⟨k.on P h, fun w hw φ hφ => (m w hw φ hφ).trans ((k'.sym k).charpolyRev φ)⟩

end ArtinAllFields.EisensteinLadder
