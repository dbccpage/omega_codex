import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LevelTowers
import Gln.ArtinConjecture.GaloisFields.Families.Slices.ProductFactorization
set_option autoImplicit false
open Filter ArtinSoluble ArtinSoluble.Z
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SlicePointFormSelection
section hida
variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {Mx : Set QPlace} {G : ArtinGalois.Z.Geo B star Mx}
  (𝒯 : ArtinGalois.ZZ.Tower G) {E : Type} [CommRing E] (ι : 𝒯.Lim →+* E) {n : ℕ} {Λ : Fin (n + 1) → Type}
  [∀ i, CommRing (Λ i)] [∀ i, IsDomain (Λ i)] [∀ i, IsIntegrallyClosed (Λ i)] (q : E ≃+* ∀ i, Λ i) (i : Fin (n + 1))
  (P : (E →+* ℂ_[p]) → Form → Prop)

def phi : 𝒯.Lim →+* Λ i := (Pi.evalRingHom Λ i).comp (q.toRingHom.comp ι)

def toE (Y : Λ i →+* ℂ_[p]) : E →+* ℂ_[p] := (Y.comp (Pi.evalRingHom Λ i)).comp q.toRingHom

def IsLevelPointData (Y : Λ i →+* ℂ_[p]) (π : Form) (d : Σ j, (𝒯.D j).R →+* ℂ_[p]) : Prop :=
  ∃ ev : ArtinGalois.Z.WittExtendedSubring G.O ⊗[G.O] (𝒯.D d.1).R →+* ℂ_[p], (𝒯.D d.1).OccursInComplex (RingHom.id _) d.2 π ∧
    (∀ o r, ev (o ⊗ₜ r) = o * d.2 r) ∧ ∀ a : 𝒯.Lim, Y (phi 𝒯 ι q i a) = ev (a.1 d.1)

variable (hP : ∀ Yn π', P Yn π' → ∃ j, ∃ y' : (𝒯.D j).R →+* ℂ_[p],
    ∃ ev : ArtinGalois.Z.WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R →+* ℂ_[p], (𝒯.D j).OccursInComplex (RingHom.id _) y' π' ∧
      (∀ o r, ev (o ⊗ₜ r) = o * y' r) ∧ ∀ a : 𝒯.Lim, Yn (ι a) = ev (a.1 j))
  (hD : ∀ a : Λ i, (∀ Y : Λ i →+* ℂ_[p], (∃ π', P (toE q i Y) π') → Y a = 0) → a = 0)

include hD in
theorem ex_pt : ∃ Y : Λ i →+* ℂ_[p], ∃ π', P (toE q i Y) π' := by
  by_contra h
  push Not at h
  exact one_ne_zero (hD 1 fun Y hY => absurd hY (by simpa using h Y))

include hP in
theorem ex_dat (Y : Λ i →+* ℂ_[p]) (π : Form) (h : P (toE q i Y) π) : ∃ d, IsLevelPointData 𝒯 ι q i Y π d := by
  obtain ⟨j, y', ev, h1, h2, h3⟩ := hP _ _ h
  exact ⟨⟨j, y'⟩, ev, h1, h2, fun a => h3 a⟩

open Classical in
def formAtPoint (Y : Λ i →+* ℂ_[p]) : Form :=
  if h : ∃ π', P (toE q i Y) π' then h.choose else (ex_pt q i P hD).choose_spec.choose

open Classical in
def levelPointAtPoint (Y : Λ i →+* ℂ_[p]) : Σ j, (𝒯.D j).R →+* ℂ_[p] :=
  if h : ∃ d, IsLevelPointData 𝒯 ι q i Y (formAtPoint q i P hD Y) d then h.choose else
    (ex_dat 𝒯 ι q i P hP _ _ (ex_pt q i P hD).choose_spec.choose_spec).choose

theorem formAtPoint_spec (Y : Λ i →+* ℂ_[p]) (h : ∃ π', P (toE q i Y) π') : P (toE q i Y) (formAtPoint q i P hD Y) := by
  unfold formAtPoint; rw [dif_pos h]; exact h.choose_spec

theorem levelPointAtPoint_spec (Y : Λ i →+* ℂ_[p]) (h : ∃ π', P (toE q i Y) π') :
    IsLevelPointData 𝒯 ι q i Y (formAtPoint q i P hD Y) (levelPointAtPoint 𝒯 ι q i P hP hD Y) := by
  have h' := ex_dat 𝒯 ι q i P hP Y _ (formAtPoint_spec q i P hD Y h)
  unfold levelPointAtPoint; rw [dif_pos h']; exact h'.choose_spec

def mkHida (hι : ι.Finite)
    (hH : ∀ v ∉ G.S, ∀ k, ∃ h : E, ∀ Yn π', P Yn π' → Yn h = (π'.H B.ι v).coeff k) : ArtinGalois.ZZ.Hida 𝒯 where
  Λ := Λ i
  alg := (phi 𝒯 ι q i).toAlgebra
  fin := by
    have hs : ((Pi.evalRingHom Λ i).comp q.toRingHom).Finite :=
      RingHom.Finite.of_surjective _ ((Function.surjective_eval i).comp q.surjective)
    exact hs.comp hι
  pts := {Y | ∃ π', P (toE q i Y) π'}
  dense := hD
  j Y := (levelPointAtPoint 𝒯 ι q i P hP hD Y).1
  y Y := (levelPointAtPoint 𝒯 ι q i P hP hD Y).2
  π := formAtPoint q i P hD
  lies := fun Y hY => by
    obtain ⟨ev, -, h2, h3⟩ := levelPointAtPoint_spec 𝒯 ι q i P hP hD Y hY
    exact ⟨ev, h2, fun a => h3 a⟩
  occ := fun Y hY => (levelPointAtPoint_spec 𝒯 ι q i P hP hD Y hY).choose_spec.1
  hecke := fun v hv k => by
    obtain ⟨h, hh⟩ := hH v hv k
    exact ⟨q h i, fun Y hY => hh _ _ (formAtPoint_spec q i P hD Y hY)⟩

end hida
end ArtinGaloisProofs.SlicePointFormSelection
