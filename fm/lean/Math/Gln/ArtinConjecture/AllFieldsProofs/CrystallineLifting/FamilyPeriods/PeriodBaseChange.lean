import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
namespace ArtinAllFieldsProofs.TwistedFamilyCongruence
variable {p : ℕ} [Fact p.Prime]

theorem twistedDualFamily_baseChange {n : ℕ} {A A' : Type} [CommRing A] [CommRing A'] (x : A →+* A') {𝒦 : PField p}
    (ρ : 𝒦.fixingSubgroup → Mat n A) (δ : 𝒦.fixingSubgroup →* A) :
    PeriodModule.bcR x (trTw ρ δ) = trTw (fun s => (ρ s).map x) (x.toMonoidHom.comp δ) := by
  funext g
  simp only [PeriodModule.bcR, trTw]
  split_ifs with h
  · ext a b; simp
  · ext a b; simp [Matrix.one_apply, apply_ite x]

theorem per_zero {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] {E E' : PadicHodge.PadicCoeffField p}
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] {H : Subgroup (PadicHodge.Γ p)}
    {V : PadicHodge.Γ p → Matrix ι ι A} {o : PadicHodge.OE E →ₐ[ℤ_[p]] A} (o' : PadicHodge.OE E' →ₐ[ℤ_[p]] A) {g : ℕ} {x : ι → PadicHodge.BmaxPlusWithCoefficients p A}
    (h : PeriodModule.Per H V o g (fun _ => 0) x) : PeriodModule.Per H V o' g (fun _ => 0) x :=
  ⟨h.1, h.2.1, fun _ _ => by simp⟩

end ArtinAllFieldsProofs.TwistedFamilyCongruence
