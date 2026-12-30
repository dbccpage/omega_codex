import Gln.ArtinConjecture.GaloisFields.Families.Slices.LayerProductFactorization
set_option autoImplicit false
open NumberField Matrix Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SliceFieldSequenceReindex

section build
variable {p : ℕ} [Fact p.Prime] {B : ArtinSoluble.Z.Base p} {star : Bool} {G : Geo B star ∅} (T : ArtinGalois.ZZ.Tower G)
  {E : Type} [CommRing E] (ι : T.Lim →+* E) (Pt : (E →+* ℂ_[p]) → Form → Prop) (F : ArtinGalois.HidaFactorExtension.HidaFac E)

def pull (i : Fin (F.n + 1)) (x : F.Λ i →+* ℂ_[p]) : E →+* ℂ_[p] :=
  (x.comp (Pi.evalRingHom F.Λ i)).comp F.q.toRingHom

abbrev Tri : Type := Σ (_ : Form), Σ (j : ℕ), ((T.D j).R →+* ℂ_[p])

def Good (Yn : E →+* ℂ_[p]) (t : Tri T) : Prop :=
  Pt Yn t.1 ∧ (T.D t.2.1).OccursInComplex (RingHom.id _) t.2.2 t.1 ∧
    ∃ ev : WittExtendedSubring G.O ⊗[G.O] (T.D t.2.1).R →+* ℂ_[p], (∀ o r, ev (o ⊗ₜ r) = o * t.2.2 r) ∧
      ∀ a : T.Lim, Yn (ι a) = ev (a.1 t.2.1)

variable {T ι Pt}
variable (hocc : ∀ Yn π', Pt Yn π' → ∃ j, ∃ y' : (T.D j).R →+* ℂ_[p], ∃ ev : WittExtendedSubring G.O ⊗[G.O] (T.D j).R →+* ℂ_[p],
    (T.D j).OccursInComplex (RingHom.id _) y' π' ∧ (∀ o r, ev (o ⊗ₜ r) = o * y' r) ∧ ∀ a, Yn (ι a) = ev (a.1 j))

include hocc in
theorem good_of {Yn : E →+* ℂ_[p]} {π' : Form} (h : Pt Yn π') : ∃ t, Good T ι Pt Yn t := by
  obtain ⟨j, y', ev, ho, he, hl⟩ := hocc Yn π' h
  exact ⟨⟨π', j, y'⟩, h, ho, ev, he, hl⟩

variable (hden : ∀ i (a : F.Λ i), (∀ Y' : F.Λ i →+* ℂ_[p], (∃ π', Pt (pull F i Y') π') → Y' a = 0) → a = 0)

include hden in
theorem exists_pt (i : Fin (F.n + 1)) : ∃ Y' : F.Λ i →+* ℂ_[p], ∃ π', Pt (pull F i Y') π' := by
  by_contra h
  push Not at h
  exact one_ne_zero (hden i 1 fun Y' hY => absurd hY (by push Not; exact h Y'))

end build
end ArtinGaloisProofs.SliceFieldSequenceReindex
