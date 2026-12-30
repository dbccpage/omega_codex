import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CompletionSplitting.QuotientMultiplication
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Module
open scoped TensorProduct
namespace ArtinGaloisProofs.CircleQuotientSplitting
noncomputable section

variable {p : ℕ} [Fact p.Prime]

structure IsEquivariantCircleMap (z : Fl p) (Φ : Q p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p) : Prop where
  surj : Function.Surjective Φ
  ker : ∀ q, Φ q = 0 ↔ ∃ (a : Q p) (r : Polynomial ℤ_[p]), q = (p : Q p) * a + algebraMap _ (Q p) r
  mulX : ∀ q, Φ (X p * q) = ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 (Φ q)
  act : ∀ g q, Φ (annulusGaloisAction p g q) = ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g (Φ q)

section W
variable {z : Fl p} {Φ : Q p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p} (h : IsEquivariantCircleMap z Φ)
include h

theorem circleAction_add (g : Γ p) (x y : ArtinGalois.FrobeniusAnnulusCircle.Circ p) : ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g (x + y) = ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g x + ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g y := by
  obtain ⟨a, rfl⟩ := h.surj x
  obtain ⟨b, rfl⟩ := h.surj y
  rw [← map_add, ← h.act, ← h.act, ← h.act, map_add, map_add]

theorem circleAction_zero (g : Γ p) : ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g 0 = 0 := by
  have := circleAction_add h g 0 0
  simpa using this

theorem circleAction_mulX_one (g : Γ p) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) :
    ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 x) = ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 (ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g x) := by
  obtain ⟨a, rfl⟩ := h.surj x
  rw [← h.mulX, ← h.act, ← h.act, ← h.mulX, map_mul, annulusGaloisAction_X]

theorem circleAction_mulX (g : Γ p) (k : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) :
    ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z k x) = ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z k (ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g x) := by
  induction k generalizing x with
  | zero => rw [mulX_zero, mulX_zero]
  | succ k ih =>
    rw [show k + 1 = 1 + k by ring, ← mulX_mulX, ← mulX_mulX, circleAction_mulX_one h, ih]

theorem circleAction_mem_uniformiserPowSubgroup (g : Γ p) (n : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (hx : x ∈ UniformiserPowSubgroup z n) : ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g x ∈ UniformiserPowSubgroup z n := by
  obtain ⟨x', rfl⟩ := exists_mulX_eq_of_mem z n x hx
  rw [circleAction_mulX h]
  exact mulX_mem_uniformiserPowSubgroup z n _

def mapWAddHom (g : Γ p) : ArtinGalois.FrobeniusAnnulusCircle.Circ p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p where
  toFun := ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g
  map_zero' := circleAction_zero h g
  map_add' := circleAction_add h g

def mapWQuotient (g : Γ p) (n : ℕ) : CircleQuotientByPow z n →+ CircleQuotientByPow z n :=
  QuotientAddGroup.map _ _ (mapWAddHom h g) (fun x hx => circleAction_mem_uniformiserPowSubgroup h g n x hx)

theorem mapWQuotient_mk (g : Γ p) (n : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) : mapWQuotient h g n (mkC z n x) = mkC z n (ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g x) := rfl

end W

section Psi
variable {z : Fl p} {n : ℕ} {ι V : Type} [AddCommGroup V] [Module (ZMod p) V]

def Psi (B : Basis (Fin n × ι) (ZMod p) V) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) : V →ₗ[ZMod p] (ι →₀ CircleQuotientByPow z n) :=
  Finsupp.linearCombination (ZMod p) (fun j : Fin n × ι => Finsupp.single j.2 (mkC z n (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z j.1 x))) ∘ₗ
    B.repr.toLinearMap

theorem Psi_basis (B : Basis (Fin n × ι) (ZMod p) V) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (j : Fin n × ι) :
    Psi (z := z) B x (B j) = Finsupp.single j.2 (mkC z n (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z j.1 x)) := by
  simp [Psi]

theorem Psi_add (B : Basis (Fin n × ι) (ZMod p) V) (x y : ArtinGalois.FrobeniusAnnulusCircle.Circ p) :
    Psi (z := z) B (x + y) = Psi B x + Psi B y := by
  refine B.ext fun j => ?_
  rw [LinearMap.add_apply, Psi_basis, Psi_basis, Psi_basis, ← Finsupp.single_add, ← map_add]
  congr 2
  exact (mulXAddHom z j.1).map_add x y

theorem Psi_zero (B : Basis (Fin n × ι) (ZMod p) V) : Psi (z := z) B 0 = 0 := by
  have := Psi_add (z := z) B 0 0
  simpa using this

theorem Psi_mulX (B : Basis (Fin n × ι) (ZMod p) V) (k : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (v : V) :
    Psi (z := z) B (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z k x) v = Finsupp.mapRange (mulXQuotient z n k) (map_zero _) (Psi B x v) := by
  have : Psi (z := z) B (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z k x) =
      (Finsupp.mapRange.linearMap ((mulXQuotient z n k).toZModLinearMap p)) ∘ₗ Psi B x := by
    refine B.ext fun j => ?_
    rw [LinearMap.comp_apply, Psi_basis, Psi_basis, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    congr 1
    change _ = mulXQuotient z n k (mkC z n _)
    rw [mulXQuotient_mk, mulX_mulX, mulX_mulX, add_comm]
  rw [this]; rfl

theorem Psi_mapW {Φ : Q p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p} (h : IsEquivariantCircleMap z Φ) (B : Basis (Fin n × ι) (ZMod p) V) (g : Γ p)
    (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (v : V) :
    Psi (z := z) B (ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g x) v = Finsupp.mapRange (mapWQuotient h g n) (map_zero _) (Psi B x v) := by
  have : Psi (z := z) B (ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g x) =
      (Finsupp.mapRange.linearMap ((mapWQuotient h g n).toZModLinearMap p)) ∘ₗ Psi B x := by
    refine B.ext fun j => ?_
    rw [LinearMap.comp_apply, Psi_basis, Psi_basis, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    congr 1
    change _ = mapWQuotient h g n (mkC z n _)
    rw [mapWQuotient_mk, circleAction_mulX h]
  rw [this]; rfl

end Psi
end
end ArtinGaloisProofs.CircleQuotientSplitting
