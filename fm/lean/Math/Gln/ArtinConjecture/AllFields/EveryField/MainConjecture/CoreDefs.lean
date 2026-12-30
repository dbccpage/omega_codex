import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Blk (Unr)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p}

structure Ground (B : Base p) (K : Fld E) where
  field : IsFixedField K.G
  t : Bool
  X : K.Lev
  fixed : ∀ w ∈ X, w.IsFixed
  tame : (tames X).Nonempty
  ψ₀ : K.G →* (Unr p)ˣ
  has : (Gal.wildLev K).Has ψ₀
  one : ∀ g, (p : Unr p) ∣ ψ₀ g - 1

variable {B : Base p} {K : Fld E} (𝔤 : Ground B K) {ι I R O : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [IsCNL R] [PComplete p R]
  [CommRing O] [IsCNL O] [PComplete p O] [Ints p O] (j : Unr p →+* R)

structure Members (mem : I → R →+* O) : Prop where
  finite : Finite I
  inj : ∀ r, (∀ a, mem a r = 0) → r = 0
  unr : ∀ a, (mem a).comp j = Ints.unr

namespace Ground
variable (O) in
def chr {F} (h : F ≤ K) : F.G →* Oˣ := (Units.map Ints.unr.toMonoidHom).comp (𝔤.ψ₀.comp (Fld.res h).toMonoidHom)

def IsFinal (mem : I → R →+* O) [∀ a, IsLocalHom (mem a)] (x : MatRep K.G ι R) (𝔞 : Ideal R) (F : Fld E) (h : IsInGaloisPExtension K F) : Prop :=
  let y := x.pull (Fld.res h.le).toMonoidHom
  ∃ (S₀ : F.Lev) (θ : Sys F R) (N : ℕ → ℕ), Mod (𝔤.X.above h.le) S₀ ∧ (∀ S, Mod S₀ S → HasPole N (θ S)) ∧
    SelmerMod B 𝔤.t j (𝔤.X.above h.le) S₀ y θ 𝔞 ∧ ∀ a, HasValues B (𝔤.chr O h.le) 𝔤.X.set S₀ (y.map (mem a)) fun S => measureRingMap (mem a) (θ S)

def FinalFields (n : ℕ) : Prop := ∀ (A : Type) [CommRing A] [IsCNL A] [Algebra ℤ_[p] A] (𝔞 : Ideal A) (e : ℕ), maximalIdeal A ^ e ≤ 𝔞 → 𝔞 ≠ ⊤ →
  ∀ᶠ i in atTop, ∀ (P : Rep p n A) F (h : IsInGaloisPExtension K F), (∃ N, IsRep E K.G N P) → IsTuple (Gal.wildLev F) P → Reached P 𝔞 F → Cyclic P 𝔞 i F →
  ∀ (R O I : Type) [CommRing R] [IsCNL R] [PComplete p R] [CommRing O] [IsCNL O] [PComplete p O] [Ints p O] (j : Unr p →+* R) (φ : A →+* R)
    [IsLocalHom φ] (mem : I → R →+* O) [∀ a, IsLocalHom (mem a)], Members j mem → 𝔤.IsFinal j mem ((P.map φ).rep K) (𝔞.map φ) F h

structure IsEigen (S₀ : K.Lev) (x : MatRep K.G ι O) (θ : Sys K O) : Prop where
  pole : ∃ N, ∀ S, Mod S₀ S → HasPole N (θ S)
  norms : HasNorms S₀ x θ
  values : HasValues B (𝔤.chr O le_rfl) 𝔤.X.set S₀ x θ
  res : SelmerMod B 𝔤.t Ints.unr 𝔤.X S₀ x θ (maximalIdeal O)

def IsLimit (Q : K.Lev) (Q' : ℕ → K.Lev) (x' : ℕ → MatRep K.G ι O) (θ : Sys K (UltraRing O)) : Prop :=
  ∃ θ' : ℕ → Sys K O, (∀ᶠ m in NatHyperfilter, 𝔤.IsEigen (𝔤.X ⊔ Q' m) (x' m) (θ' m)) ∧ ∀ S ≥ 𝔤.X ⊔ Q, ∃ S', Stages S S' ∧ IsLim (fun m => θ' m (S' m)) (θ S)

def Interpolates {n : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (Q : K.Lev) (P : Rep p n A) (φ : A →+* R) (θ : Sys K R) : Prop :=
  ∀ r ≠ (0 : R), ∃ (O₀ O O' : Type) (_ : CommRing O₀) (_ : IsDomain O₀) (_ : IsDiscreteValuationRing O₀) (_ : IsCNL O₀) (_ : Algebra ℤ_[p] O₀)
    (_ : CommRing O) (_ : IsCNL O) (_ : PComplete p O) (_ : Ints p O) (_ : CommRing O') (_ : IsCNL O') (z : A →ₐ[ℤ_[p]] O₀) (i : O₀ →+* O)
    (u : UltraRing O →+* O') (y : R →+* O') (_ : IsLocalHom z) (_ : IsLocalHom i) (_ : IsLocalHom u) (_ : IsLocalHom y),
    y r ≠ 0 ∧ (∀ a, y (φ a) = u (algebraMap O _ (i (z a)))) ∧ (∀ a, y (j a) = u (algebraMap O _ (Ints.unr a))) ∧
    ∃ (Q' : _) (Z : ℕ → Rep p n A) (Θ : _), IsApprox Q (P.map z) Q' (fun m => (Z m).map z) ∧
      𝔤.IsLimit Q Q' (fun m => (((Z m).map z).map i).rep K) Θ ∧ ∀ S ≥ 𝔤.X ⊔ Q, measureRingMap u (Θ S) = measureRingMap y (θ S)
end Ground

end ArtinAllFields.EF.MC
