import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Radical.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

structure UnipotentRadicalHypotheses (X : Side p K) (B : Blk N M K) (S : Set (Pl K)) (A₁ A : Set (Pos K)) (I₀ : Pos K) (k : ℕ) : Prop where
  supp₁ : X.IsSupp S A₁
  supp : X.IsSupp S A
  inv₁ : B.Inv X A₁
  inv : B.Inv X A
  sub : A₁ ⊆ A
  key : OneKey S B A₁ A
  mem : I₀ ∈ A \ A₁
  kpos : 0 < k
  klt : k < N
  shape : ∀ v, I₀ v ⊆ .range N ∧ (I₀ v).card = k

def UnipotentOnCycles {R : Type} [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (B : Blk N M K) (S : Set (Pl K))
    (δ : Fin N → (Af K)ˣ →* Rˣ) (A₁ A : Set (Pos K)) (I₀ : Pos K) (k : ℕ) (u : Kˣ) (n e : ℕ)
    (z : par (EndAndLeviPositions.stp N K k)) (V : Rep.{0} R (GA K M)) : Prop :=
  KillsBy (Psi X (blockCoefficients X S δ B V) A₁ A k) (conjMap (flatB X (blockCoefficients X S δ B V) A₁ A k) (rad (EndAndLeviPositions.stp N K k)) z)
    (chi S δ B I₀ u ^ n) e

def lvl (T : Set (Pl K)) (m : ℕ) : Subgroup (GA K M) := (cong m K M).map (part T)

def permRep {R : Type} [CommRing R] (J J' : Subgroup (GA K M)) (W₀ : Type) [AddCommGroup W₀] [Module R W₀] :
    Representation R J ((J ⧸ J'.subgroupOf J) → W₀) where
  toFun j := LinearMap.funLeft R W₀ (fun x => j⁻¹ • x)
  map_one' := LinearMap.ext fun f => funext fun x => by simp [LinearMap.funLeft]
  map_mul' a b := LinearMap.ext fun f => funext fun x => by simp [LinearMap.funLeft, mul_smul]

def perm {R : Type} [CommRing R] (J J' : Subgroup (GA K M)) (W₀ : Type) [AddCommGroup W₀] [Module R W₀] :
    Rep.{0} R J :=
  Rep.of (permRep J J' W₀)

end ArtinAllFieldsProofs.StrataBlockAnnihilation
