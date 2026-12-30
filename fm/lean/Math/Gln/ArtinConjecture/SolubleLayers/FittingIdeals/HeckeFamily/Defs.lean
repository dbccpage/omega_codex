import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs

noncomputable section

namespace ArtinSoluble.R

open Polynomial IsLocalRing

variable {p : ℕ} [Fact p.Prime]

structure Family (D : Setting p) where
  𝕋 : Type
  [commRing : CommRing 𝕋]
  [isNormalCompleteNoetherianLocal₂ : CA.IsNormalCompleteNoetherianLocal 𝕋]
  [charZero : CharZero 𝕋]
  [algebra : Algebra ℤ_[p] 𝕋]
  [charP : CharP (ResidueField 𝕋) p]
  [finite : Finite (ResidueField 𝕋)]
  𝕋W : Type
  [commRingW : CommRing 𝕋W]
  [isCompleteNoetherianLocalW : CA.IsCNL 𝕋W]
  [algebraW : Algebra 𝕋 𝕋W]
  [isLocalHomW : IsLocalHom (algebraMap 𝕋 𝕋W)]
  [faithfulW : FaithfulSMul 𝕋 𝕋W]
  H : Place p → 𝕋[X]
  Hplus : Marked p → 𝕋[X]
  Hminus : Marked p → 𝕋[X]
  δ : Marked p → 𝕋
  central : D.GK →* 𝕋ˣ
  Θ : Bool → ∀ S : Set (Place p), Iwasawa 𝕋W (Cl (D.K : Subgroup (𝔾 p)) S)
  O : Type
  [commRingO : CommRing O]
  [isNormalCompleteNoetherianLocalO : CA.IsNormalCompleteNoetherianLocal O]
  [charZeroO : CharZero O]
  [charPResidueField : CharP (ResidueField O) p]
  axis : 𝕋 →+* Iwasawa O D.W
  ψ : ZMod p → 𝔾 p → Oˣ
  ψ_mul : ∀ j, ∀ g ∈ D.kF, ∀ h ∈ D.kF, ψ j (g * h) = ψ (D.act h j) g * ψ j h

namespace Setting

variable (D : Setting p)

abbrev GkF : Type := (D.kF : Subgroup (𝔾 p))

def cyclotomicCharacterK : D.GK →* ℤ_[p]ˣ := (eps p).toMonoidHom.comp (Subgroup.subtype _)

def monomial {A : Type} [CommRing A] (U : Subgroup (𝔾 p)) (hU : U ≤ D.F) (a : ZMod p → 𝔾 p → Aˣ)
    (ha : ∀ j, ∀ g ∈ U, ∀ h ∈ U, a j (g * h) = a (D.act h j) g * a j h) : MatRep U (ZMod p) A where
  toFun g := Matrix.of fun i j => if i = D.act g j then (a j g : A) else 0
  map_one' := by
    ext i j
    have : a j 1 = 1 := by simpa using ha j 1 U.one_mem 1 U.one_mem
    simp [Matrix.one_apply, this]
  map_mul' g h := by
    ext i j
    simp [Matrix.mul_apply, D.act_mul (hU g.2) (hU h.2), ha _ _ g.2 _ h.2]

end Setting

namespace Family

attribute [instance] commRing isNormalCompleteNoetherianLocal₂ charZero algebra charP finite commRingW isCompleteNoetherianLocalW algebraW isLocalHomW faithfulW
  commRingO isNormalCompleteNoetherianLocalO charZeroO charPResidueField

variable {D : Setting p} (Y : Family D)

def seed : MatRep D.GkF (ZMod p) Y.O := D.monomial _ (fun _ h => h.1) Y.ψ Y.ψ_mul

def ind : MatRep D.GK (ZMod p) (Iwasawa Y.O D.W) :=
  D.monomial _ D.K_le_F (fun j g => Units.map (algebraMap Y.O _).toMonoidHom (Y.ψ j g) * Iwasawa.univChar Y.O D.W (D.ξ j g))
    fun j g hg h hh => by
      rw [Y.ψ_mul j g (D.K_le_kF hg) h (D.K_le_kF hh), D.ξ_mul hg hh, map_mul, map_mul, mul_mul_mul_comm]

def origin : Y.𝕋 →+* Y.O := (Iwasawa.aug Y.O D.W).toRingHom.comp Y.axis

def 𝔓 : Ideal Y.𝕋 := RingHom.ker ((Iwasawa.mapCoeff D.W (residue Y.O)).comp Y.axis)

def twistChar (S : Set (Place p)) : D.GK →* (Iwasawa Y.𝕋 (Cl (D.K : Subgroup (𝔾 p)) S))ˣ :=
  (Units.map (algebraMap ℤ_[p] _).toMonoidHom).comp D.sqrtEps * (Iwasawa.univChar Y.𝕋 _).comp (toCl _ S).toMonoidHom

structure IsBaseChange {D' : Setting p} (Y' : Family D') (f : Y'.𝕋 →+* Y.𝕋) : Prop where
  le : D'.K ≤ D.K
  c_eq : D'.c * D.c⁻¹ ∈ D.K
  ω_eq : ∀ g ∈ D'.K, D'.ω g = D.ω g
  rot_eq : ∀ g ∈ D'.K, D'.rot g = D.rot g
  isLocalHom : IsLocalHom f
  H_eq : ∀ w ∉ D.pR ∪ D'.pR, w.Split D.K D'.K → (Y'.H w).map f = Y.H w

end Family

end ArtinSoluble.R
