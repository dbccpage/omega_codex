import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PolarLetter
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PolarMeasure.IntegrationRelations
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open ArtinSoluble Iwasawa Sh
variable {p n M : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W O L : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] {C : Ctx F W} {𝔯 : Rings p W}
  [CommRing O] [IsDomain O] [CA.IsCNL O] [PComplete p O] [Field L] [CharZero L]

theorem Step.drops (P : Step C 𝔯 n M) (f : 𝔯.Λ →+* O) [IsLocalHom f] (clear : P.Clear f) (x : 𝔯.Λ →+* L) (under : RingHom.ker x ≤ RingHom.ker f)
    {ρ : MatRep F.G (Fin n) O} {χ} (hχ : χ = lastChr (P.at_ f)) (pair : IsPair C.S ρ χ) (reg : ∃ g, IsReg C.S ρ χ g)
    (simple : Simple C.S ρ χ {a | (P.at_ x).δ (.last n) a = 1}) (μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T))
    (hμ : ∀ T, IsDeepModulus C.S T → Associated (μ T) (xi T ρ * xi T (MatRep.ofChar χ))) :
    ∃ z : List (Name C.S) →₀ 𝔯.Λ, evalWords f (fun ν => integral (μ ν.T) ν.l) z ≠ 0 ∧
      P.Drops x (evalWords x (fun ν : Name C.S => P.op x ⊥ (C.katz 𝔯 _ fun g => (ν.l g : 𝔯.Λ))) z) := by
  classical
  by_contra hne
  have H : ∀ z : List (Name C.S) →₀ 𝔯.Λ, P.Drops x (evalWords x (fun ν : Name C.S => P.op x ⊥ (C.katz 𝔯 _ fun g => (ν.l g : 𝔯.Λ))) z) →
      evalWords f (fun ν => integral (μ ν.T) ν.l) z = 0 := fun z hz => by
    by_contra h
    exact hne ⟨z, h, hz⟩
  have inner := ArtinAllFieldsProofs.PolarMeasureRelations.integ_relation_of_const_relation P f clear x under μ H
  obtain ⟨y', ok', nb', φ, hφ, trunc⟩ := ArtinAllFieldsProofs.PolarMeasureRelations.trunc_id P
  exact ArtinAllFieldsProofs.PolarMeasureRelations.drops_core P f x hχ pair simple μ hμ (fun μ' hμ' => P.divided f clear x under ok' nb' φ trunc f (RingHom.id O)
    (fun _ _ h => h) (by rw [hφ]; ext; rfl) hχ pair reg simple μ' hμ') inner

end ArtinAllFields.EF.BlockStep₂
