import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.SeparationDefs
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}

variable (S) in
def IsRigid {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] (Z : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup → V) (F : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup → k) : Prop :=
  ∀ U : OpenSubgroup S.LevelClassGroup, (∀ g, IsOfFinOrder g → g ∈ U) → ∀ ω : S.LevelClassGroup ⧸ U.toSubgroup → ℤ, (∀ g h, D.K.ε g = D.K.ε h → ω (S.toCl g) = ω (S.toCl h)) →
    ∀ g, ∑ᶠ h : S.LevelClassGroup ⧸ U.toSubgroup, (ω h - ω (g / h)) • F (U, (g / h).out) • Z (U, h.out) = 0

variable (𝔞 : LevelAlphabet 𝔱 S) (ℓ : Bool → OpenSubgroup S.LevelClassGroup × S.LevelClassGroup → 𝔞.L) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (b : ℕ) (M : GeometricPointModule (𝒰 (OO W) D.K n) 𝔞.L)

abbrev down : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L := M.on (M.g.comp (data (OO W) D.K n).toRingHom) M.ρ
def IsModuleOnLocus (I : Ideal (𝒰 (OO W) D.K n)) : Prop := RingHom.ker M.g = I ∧ 𝔞.Occurs false b (down 𝔞 M)
def Meets (𝔷 : Ideal (𝒰 (OO W) D.K n)) : Prop := M.ker ≤ kerOf (gen 𝔷) (𝔞.val 𝔶 (gen 𝔷))
def Rigid : Prop := ∀ s, IsRigid S (M.ρ ∘ ℓ s) (𝔞.val 𝔶 M.g ∘ ℓ s)

def Kills (m : ℕ) (f : Pol (𝕋 (OO W) D.K n) 𝔞.L) : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (g : 𝕋 (OO W) D.K n →+* R) (val),
  (maximalIdeal R).comap g = hecke ((blk D b).locus 𝔶 S) → g (uT _ _ n).w ^ m = 0 → IsComp 𝔱 n b S (𝔞.set n) g val →
    ∀ x y, ((x * f * y).coeff.sum fun w a => g a * val (FreeMonoid.lift (𝔞.op n) w)) = 0
def Linked : Prop := IsModuleOnLocus 𝔞 b M ((blk D b).locus 𝔶 S) ∧ ∃ m, ∀ f, Kills 𝔞 𝔶 b m f → f ∈ (down 𝔞 M).ker

def NoRigidModuleMeets (𝔷 : Ideal (𝒰 (OO W) D.K n)) : Prop := ∀ M, IsModuleOnLocus 𝔞 b M ((blk D b).locus 𝔶 S) → Rigid 𝔞 ℓ 𝔶 M → ¬ Meets 𝔞 𝔶 M 𝔷

variable (C : Cut n) (d : 𝔞.L → 𝔞.L →₀ C.𝕋₃ (OO W) D.K)

def Falls : Prop := ∀ M 𝔰, IsModuleOnLocus 𝔞 (C.c + b) M ((zer D (C.c + b) {C.edge}).locus 𝔶 S) → Rigid 𝔞 ℓ 𝔶 M → Foot (C.c + b) 𝔶 S 𝔰 →
  (p : 𝒰 (OO W) D.K n) ∉ 𝔰 → Meets 𝔞 𝔶 M 𝔰 → 𝔞.OnEnd C d false b (down 𝔞 M)

def Inherits : Prop := ∀ M : GeometricPointModule (𝒰 (OO W) D.K n) 𝔞.L, RingHom.ker M.g = (zer D (C.c + b) {C.edge}).locus 𝔶 S →
  let M' := M.on (M.g.comp (C.constituentSubMap (OO W) D.K).toRingHom) M.ρ
  𝔞.Occurs false b (down 𝔞 M') → Rigid 𝔞 ℓ 𝔶 (M.on M.g (subst d (M.g.comp (C.data₃ (OO W) D.K).toRingHom) M.ρ)) → Rigid 𝔞 ℓ (summand 𝔶 C.c C.k) M'

end ArtinAllFields.EF.Rat.LinkedModules
