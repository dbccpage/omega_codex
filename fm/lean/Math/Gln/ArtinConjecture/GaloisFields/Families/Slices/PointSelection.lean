import Gln.ArtinConjecture.GaloisFields.Families.Slices.PullbackPoints
set_option autoImplicit false
open NumberField Matrix Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SliceFieldSequenceReindex

section hida
variable {p : ℕ} [Fact p.Prime] {B : ArtinSoluble.Z.Base p} {star : Bool} {G : Geo B star ∅} (T : ArtinGalois.ZZ.Tower G)
  {E : Type} [CommRing E] (ι : T.Lim →+* E) (Pt : (E →+* ℂ_[p]) → Form → Prop) (F : ArtinGalois.HidaFactorExtension.HidaFac E)

def sel (x0 : Tri T) (i : Fin (F.n + 1)) (x : F.Λ i →+* ℂ_[p]) : Tri T :=
  haveI : Nonempty (Tri T) := ⟨x0⟩
  Classical.epsilon (Good T ι Pt (pull F i x))

theorem good_selectedPoint (x0 : Tri T) (i : Fin (F.n + 1)) (x : F.Λ i →+* ℂ_[p]) (h : ∃ t, Good T ι Pt (pull F i x) t) :
    Good T ι Pt (pull F i x) (sel T ι Pt F x0 i x) := by
  haveI : Nonempty (Tri T) := ⟨x0⟩
  exact Classical.epsilon_spec h

theorem evalRingHom_comp_surjective (i : Fin (F.n + 1)) : Function.Surjective ((Pi.evalRingHom F.Λ i).comp F.q.toRingHom) := by
  intro b
  refine ⟨F.q.symm (Pi.single i b), ?_⟩
  simp

def hida (hfin : ι.Finite) (x0 : Tri T)
    (hocc : ∀ Yn π', Pt Yn π' → ∃ j, ∃ y' : (T.D j).R →+* ℂ_[p], ∃ ev : WittExtendedSubring G.O ⊗[G.O] (T.D j).R →+* ℂ_[p],
      (T.D j).OccursInComplex (RingHom.id _) y' π' ∧ (∀ o r, ev (o ⊗ₜ r) = o * y' r) ∧ ∀ a, Yn (ι a) = ev (a.1 j))
    (hhk : ∀ v ∉ G.S, ∀ i, ∃ h : E, ∀ Yn π', Pt Yn π' → Yn h = (π'.H B.ι v).coeff i)
    (hden : ∀ i (a : F.Λ i), (∀ Y' : F.Λ i →+* ℂ_[p], (∃ π', Pt (pull F i Y') π') → Y' a = 0) → a = 0)
    (i : Fin (F.n + 1)) : ArtinGalois.ZZ.Hida T :=
  letI : Algebra T.Lim (F.Λ i) := (((Pi.evalRingHom F.Λ i).comp F.q.toRingHom).comp ι).toAlgebra
  { Λ := F.Λ i
    fin := (RingHom.Finite.of_surjective _ (evalRingHom_comp_surjective F i)).comp hfin
    pts := {x | ∃ π', Pt (pull F i x) π'}
    dense := hden i
    j := fun x => (sel T ι Pt F x0 i x).2.1
    y := fun x => (sel T ι Pt F x0 i x).2.2
    π := fun x => (sel T ι Pt F x0 i x).1
    lies := fun x hx => by
      obtain ⟨π', hπ⟩ := hx
      obtain ⟨-, -, ev, he, hl⟩ := good_selectedPoint T ι Pt F x0 i x (good_of hocc hπ)
      exact ⟨ev, he, fun a => hl a⟩
    occ := fun x hx => by
      obtain ⟨π', hπ⟩ := hx
      exact (good_selectedPoint T ι Pt F x0 i x (good_of hocc hπ)).2.1
    hecke := fun v hv k => by
      obtain ⟨h, hh⟩ := hhk v hv k
      refine ⟨F.q h i, fun x hx => ?_⟩
      obtain ⟨π', hπ⟩ := hx
      exact hh _ _ (good_selectedPoint T ι Pt F x0 i x (good_of hocc hπ)).1 }

end hida
end ArtinGaloisProofs.SliceFieldSequenceReindex
