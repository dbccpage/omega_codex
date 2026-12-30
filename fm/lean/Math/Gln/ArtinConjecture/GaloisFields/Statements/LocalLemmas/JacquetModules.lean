import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.CyclicBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGalois.ParahoricJacquetModule
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)
section loc
variable {x : LocalCorrespondence.LF} {n : ℕ}
def NO (i : ℕ) : Subgroup (GL (Fin n) x.K) :=
  Subgroup.closure {g | ∃ u : RamanujanSelberg.Blk n i → x.K, (∀ p, Valued.v (u p) ≤ 1) ∧ g = RamanujanSelberg.uni u}
def NmO (i c : ℕ) (ϖ : x.Kˣ) : Subgroup (GL (Fin n) x.K) :=
  Subgroup.closure {g | ((∀ a b : Fin n, a ≠ b → ¬ (i ≤ a.val ∧ b.val < i) → g.val a b = 0) ∧ (∀ a : Fin n, g.val a a = 1) ∧
      ∀ a b : Fin n, i ≤ a.val → b.val < i → Valued.v (g.val a b) ≤ Valued.v ((ϖ : x.K) ^ c))}
def ParahoricCongruenceSubgroup (i c : ℕ) (ϖ : x.Kˣ) : Subgroup (GL (Fin n) x.K) :=
  Subgroup.closure {g | g ∈ RamanujanSelberg.KO x.v n ∧ ∀ a b : Fin n, i ≤ a.val → b.val < i → Valued.v (g.val a b) ≤ Valued.v ((ϖ : x.K) ^ c)}
def Pos (i : ℕ) (ϖ : x.Kˣ) (l : GL (Fin n) x.K) : Prop := IsLev i l ∧
  (∀ u ∈ NO (x := x) (n := n) i, l * u * l⁻¹ ∈ NO (x := x) (n := n) i) ∧
  ∀ u ∈ NmO (x := x) (n := n) i 0 ϖ, l⁻¹ * u * l ∈ NmO (x := x) (n := n) i 0 ϖ
def star (σ : LocalCorrespondence.Irr x n) (i : ℕ) (l : GL (Fin n) x.K) (v : σ.V) : σ.V :=
  ∑ᶠ h : ↥(NO (x := x) (n := n) i) ⧸ (((NO (x := x) (n := n) i).map (MulAut.conj l).toMonoidHom).subgroupOf (NO i)),
    σ.π ((Quotient.out h : ↥(NO (x := x) (n := n) i)) * l) v
def ParahoricEigenvectors (σ : LocalCorrespondence.Irr x n) (i c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) : Set σ.V :=
  {v | ∀ g ∈ ParahoricCongruenceSubgroup (x := x) (n := n) i c ϖ, σ.π g v = χ (secondBlockDet i g) • v}
def centralBlockOperator (σ : LocalCorrespondence.Irr x n) (i : ℕ) (ϖ : x.Kˣ) (v : σ.V) : σ.V := star σ i (lp i ϖ) v
def InvertiblePartEigenspace (σ : LocalCorrespondence.Irr x n) (i c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) : Set σ.V :=
  {v | v ∈ ParahoricEigenvectors σ i c ϖ χ ∧ ∀ m : ℕ, ∃ u ∈ ParahoricEigenvectors σ i c ϖ χ, (centralBlockOperator σ i ϖ)^[m] u = v}
def idx (i : ℕ) (l : GL (Fin n) x.K) : ℕ :=
  ((((NO (x := x) (n := n) i).map (MulAut.conj l).toMonoidHom).subgroupOf (NO (x := x) (n := n) i))).index

end loc
end ArtinGalois.ParahoricJacquetModule

namespace ArtinGalois.ParahoricJacquetModule
def GEv {V : Type} [AddCommGroup V] [Module ℂ V] (T : V → V) (c : ℂ) (v : V) : Prop :=
  ∃ m : ℕ, (fun u => T u - c • u)^[m] v = 0
def JacAdm : Prop := ∀ (x : LocalCorrespondence.LF) (n i : ℕ) (σ : LocalCorrespondence.Irr x n) (χ : x.K →*₀ ℂ), FiniteDimensional ℂ (ArtinGalois.CyclicBaseChangeInputs.JacquetModuleEigenspace σ i χ)
def ParahoricEigenspaceFinite : Prop := ∀ (x : LocalCorrespondence.LF) (n i c : ℕ) (σ : LocalCorrespondence.Irr x n) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ),
  FiniteDimensional ℂ (Submodule.span ℂ (ParahoricEigenvectors σ i c ϖ χ))
end ArtinGalois.ParahoricJacquetModule
namespace ArtinGalois.ParahoricJacquetModule
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
section loc1
variable {x : LocalCorrespondence.LF} {n : ℕ}
def InvertiblePartIsoJacquet : Prop := ∀ (x : LocalCorrespondence.LF) (n i c : ℕ) (σ : LocalCorrespondence.Irr x n), σ.Generic → i ≤ n → 1 ≤ c →
  ∀ (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ), IsChi c ϖ χ →
  Set.InjOn (fun v => (Submodule.Quotient.mk v : Jac σ i)) (InvertiblePartEigenspace σ i c ϖ χ) ∧
  (fun v => (Submodule.Quotient.mk v : Jac σ i)) '' (InvertiblePartEigenspace σ i c ϖ χ) = (JacquetModuleEigenspace σ i χ : Set (Jac σ i)) ∧
  ∀ l v, Pos i ϖ l → (Submodule.Quotient.mk (star σ i l v) : Jac σ i) = (idx i l : ℂ) • Submodule.Quotient.mk (σ.π l v)
def InvertiblePartIsoJacquetOfAdmissible : Prop := JacAdm → ParahoricEigenspaceFinite → InvertiblePartIsoJacquet
end loc1
end ArtinGalois.ParahoricJacquetModule

namespace ArtinGalois.ParahoricJacquetModule
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)
open DworkFamily.St (Ql)
section l4
variable {x : LocalCorrespondence.LF} {n : ℕ}
def forgetMonodromy (V : WD x n) : WD x n := ⟨V.ρ, 0, V.smooth, IsNilpotent.zero, fun w => by simp, V.ss⟩
def IsCharacterOfWeilDeligneRep (a : LocalCorrespondence.ArtinMapFamily) (U : WD x 1) (ch : x.K →*₀ ℂ) : Prop := ∀ w, U.ρ w 0 0 = ch (a x w : x.K)
def IsPair (χ : x.K →*₀ ℂ) (i : ℕ) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) : Prop :=
  (∀ k (u : x.K), Valued.v u = 1 → A k u = 1) ∧ (∀ k (u : x.K), Valued.v u = 1 → B k u = χ u)
def chP (ϖ : x.Kˣ) (i : ℕ) (A : Fin i → x.K →*₀ ℂ) (j : ℕ) : ℂ :=
  (Real.sqrt (x.q : ℝ) : ℂ) ^ (j * (i - j)) / (Real.sqrt (x.q : ℝ) : ℂ) ^ (j * (n - i)) *
    (Finset.univ.val.map fun k => A k ϖ).esymm j
def chM (ϖ : x.Kˣ) (i : ℕ) (B : Fin (n - i) → x.K →*₀ ℂ) (j : ℕ) : ℂ :=
  (Real.sqrt (x.q : ℝ) : ℂ) ^ (j * (n - i - j)) * (Real.sqrt (x.q : ℝ) : ℂ) ^ (j * i) *
    (Finset.univ.val.map fun k => B k ϖ).esymm j
def hkQ (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ) (l : GL (Fin n) x.K) (y : Jac σ i) : Jac σ i :=
  hk σ i χ l (Quotient.out y)
def JacquetGenEigenspace (σ : LocalCorrespondence.Irr x n) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) (i : ℕ) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) :
    Submodule ℂ (Jac σ i) := Submodule.span ℂ {y | y ∈ JacquetModuleEigenspace σ i χ ∧
  (∀ j, 1 ≤ j → j ≤ i → GEv (hkQ σ i χ (lp j ϖ)) (chP (n := n) ϖ i A j) y) ∧
  (∀ j, 1 ≤ j → j ≤ n - i → GEv (hkQ σ i χ (lm i j ϖ)) (chM ϖ i B j) y)}
def SuppAB (a : LocalCorrespondence.ArtinMapFamily) (r : LocalCorrespondence.Rec) (σ : LocalCorrespondence.Irr x n) (i : ℕ) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) : Prop :=
  ∃ U : Fin n → WD x 1, WD.IsSum U 0 (forgetMonodromy (r x n σ)) ∧ ∃ e : Fin i ⊕ Fin (n - i) ≃ Fin n,
    (∀ k, IsCharacterOfWeilDeligneRep a (U (e (.inl k))) (A k)) ∧ ∀ k, IsCharacterOfWeilDeligneRep a (U (e (.inr k))) (B k)
def Apart (ϖ : x.Kˣ) (i : ℕ) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) : Prop :=
  ∀ k l, (∀ u : x.K, Valued.v u = 1 → B l u = 1) →
    A k ϖ ≠ B l ϖ ∧ A k ϖ ≠ (x.q : ℂ) * B l ϖ ∧ (x.q : ℂ) * A k ϖ ≠ B l ϖ
def L4 : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (x : LocalCorrespondence.LF) (n i c : ℕ) (σ : LocalCorrespondence.Irr x n), σ.Generic → i ≤ n → 1 ≤ c →
  ∀ (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ), IsChi c ϖ χ → ∀ (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ), IsPair χ i A B →
  (JacquetGenEigenspace σ ϖ χ i A B ≠ ⊥ → SuppAB a r σ i A B) ∧
  (Apart ϖ i A B → ((SuppAB a r σ i A B ∧ (r x n σ).N = 0) → Module.finrank ℂ (JacquetGenEigenspace σ ϖ χ i A B) = 1) ∧
    (¬ (SuppAB a r σ i A B ∧ (r x n σ).N = 0) → JacquetGenEigenspace σ ϖ χ i A B = ⊥))
end l4
end ArtinGalois.ParahoricJacquetModule

namespace ArtinGalois.ParahoricJacquetModule
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)
open DworkFamily.St (Ql)
section loc2
variable {x : LocalCorrespondence.LF} {n : ℕ}
def hkJ (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ) (l : GL (Fin n) x.K) (v : σ.V) : σ.V :=
  ∑ᶠ h ∈ MulAction.orbit (IntegralLeviSubgroup (x := x) (n := n) i) (l : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i),
    (χ (secondBlockDet i (Quotient.out h)))⁻¹ • star σ i (Quotient.out h) v
def RootsCong {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q : ℝ) (m : ℕ) (e : ℕ → ℝ) (c : ℕ → ℂ) (s : ℂ) : Prop :=
  ∃ α : Fin m → ℂ, (∀ k, ‖ι.symm (α k) - ι.symm s‖ < 1) ∧
    ∀ j ≤ m, (-1 : ℂ) ^ j * (q ^ e j : ℝ) * c j = (-1 : ℂ) ^ j * (Finset.univ.val.map α).esymm j
def TwoBlockEigenspaceLine : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (x : LocalCorrespondence.LF) (b : ℕ) (σ : LocalCorrespondence.Irr x (2 * b + 1)), σ.Generic →
  ‖ι.symm (x.q : ℂ) - 1‖ < 1 → ∀ (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ), IsChi 1 ϖ χ → ∀ Φ : x.W, (a x Φ : x.K) = ϖ →
  let Sel : Submodule ℂ σ.V := Submodule.span ℂ {v | v ∈ InvertiblePartEigenspace σ (b + 1) 1 ϖ χ ∧ ∃ cp cm : ℕ → ℂ,
    RootsCong ι (x.q : ℝ) (b + 1) (fun j => ((j : ℝ) * (j - 1) / 2 - j * b)) cp 1 ∧
    RootsCong ι (x.q : ℝ) b (fun j => ((j : ℝ) * (j + 1) / 2)) cm (-1) ∧
    (∀ j, 1 ≤ j → j ≤ b + 1 → GEv (hkJ σ (b + 1) χ (lp j ϖ)) (cp j) v) ∧
    (∃ cz : ℂ, cz ≠ 0 ∧ GEv (centralBlockOperator σ (b + 1) ϖ) cz v ∧
      ∀ j, 1 ≤ j → j ≤ b → GEv (hkJ σ (b + 1) χ (lp (b + 1) ϖ * lm (b + 1) j ϖ)) (cz * cm j) v) ∧ cp 0 = 1 ∧ cm 0 = 1}
  let Cond3 : Prop := ∃ U : Fin (2 * b + 1) → WD x 1, WD.IsSum U 0 (r x _ σ) ∧
    ∀ k : Fin (2 * b + 1), (k.val < b + 1 → (U k).Unr ∧ ‖ι.symm ((U k).ρ Φ 0 0) - 1‖ < 1) ∧
      (b + 1 ≤ k.val → (∀ w, LocalCorrespondence.LF.deg w = 0 → (U k).ρ w 0 0 = χ (a x w : x.K)) ∧ (U k).N = 0 ∧
        ‖ι.symm ((U k).ρ Φ 0 0) + 1‖ < 1)
  (Cond3 → Module.finrank ℂ Sel = 1) ∧ (¬ Cond3 → Sel = ⊥)

def TwoBlockEigenspaceLineOfJacquet : Prop := L4 → InvertiblePartIsoJacquet → TwoBlockEigenspaceLine
def MonomialSubgroup (ϖ : x.Kˣ) : Subgroup (GL (Fin n) x.K) := Subgroup.closure {g | Mono ϖ g}
def J1g (i : ℕ) : Subgroup (GL (Fin n) x.K) := Subgroup.closure (J1 (x := x) (n := n) i)
def BiInv {B : Type} (J' J : Subgroup (GL (Fin n) x.K)) (f : GL (Fin n) x.K → B) : Prop :=
  ∀ g, ∀ j ∈ J, ∀ j' ∈ J', f (j' * g * j) = f g
def HasFiniteCosetSupport {B : Type} [Zero B] (J : Subgroup (GL (Fin n) x.K)) (f : GL (Fin n) x.K → B) : Prop :=
  Set.Finite {h : GL (Fin n) x.K ⧸ J | f (Quotient.out h) ≠ 0}
def conv {B : Type} [CommRing B] (J2 : Subgroup (GL (Fin n) x.K)) (f g : GL (Fin n) x.K → B) (y : GL (Fin n) x.K) : B :=
  ∑ᶠ h : GL (Fin n) x.K ⧸ J2, f (Quotient.out h) * g ((Quotient.out h)⁻¹ * y)
def monomialConvolution {B : Type} [CommRing B] (ϖ : x.Kˣ) (J2 : Subgroup (GL (Fin n) x.K)) (f g : GL (Fin n) x.K → B)
    (y : GL (Fin n) x.K) : B :=
  ∑ᶠ h : ↥(MonomialSubgroup (x := x) (n := n) ϖ) ⧸ J2.subgroupOf (MonomialSubgroup ϖ),
    f ((Quotient.out h : ↥(MonomialSubgroup (x := x) (n := n) ϖ)) : GL (Fin n) x.K) *
      g (((Quotient.out h : ↥(MonomialSubgroup (x := x) (n := n) ϖ)) : GL (Fin n) x.K)⁻¹ * y)
def ParahoricHeckeRestrictionBijective : Prop := ∀ (x : LocalCorrespondence.LF) (n i : ℕ) (ϖ : x.Kˣ), RamanujanSelberg.Unif x.v ϖ → i ≤ n →
  ∀ (B : Type) [CommRing B], ((x.q : B) = 1) →
  let Js : Set (Subgroup (GL (Fin n) x.K)) := {RamanujanSelberg.KO x.v n, J1g i}
  (∀ J' ∈ Js, ∀ J ∈ Js,
    (∀ f : GL (Fin n) x.K → B, BiInv J' J f → HasFiniteCosetSupport J f → (∀ y, Mono ϖ y → f y = 0) → f = 0) ∧
    (∀ f' : GL (Fin n) x.K → B, (∀ y u u', Mono ϖ y → Mono ϖ u → Mono ϖ u' → u ∈ J → u' ∈ J' → f' (u' * y * u) = f' y) →
      Set.Finite {h : ↥(MonomialSubgroup (x := x) (n := n) ϖ) ⧸ J.subgroupOf (MonomialSubgroup ϖ) |
        f' ((Quotient.out h : ↥(MonomialSubgroup (x := x) (n := n) ϖ)) : GL (Fin n) x.K) ≠ 0} →
      ∃ f, BiInv J' J f ∧ HasFiniteCosetSupport J f ∧ ∀ y, Mono ϖ y → f y = f' y)) ∧
  ∀ J1' ∈ Js, ∀ J2' ∈ Js, ∀ J3' ∈ Js, ∀ f g : GL (Fin n) x.K → B, BiInv J1' J2' f → BiInv J2' J3' g →
    HasFiniteCosetSupport J2' f → HasFiniteCosetSupport J3' g → ∀ y, Mono ϖ y → conv J2' f g y = monomialConvolution ϖ J2' f g y
def HeckeRestrictionBijectiveOfBruhat : Prop := Bruhat → ParahoricHeckeRestrictionBijective
end loc2
end ArtinGalois.ParahoricJacquetModule

namespace ArtinGalois.ParahoricJacquetModule
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)
open DworkFamily.St (Ql)
section loc3
variable {x : LocalCorrespondence.LF} {n : ℕ}
def val {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (z : ℂ) : ℝ := -Real.logb p ‖ι.symm z‖
def OrdinaryEigenspaceLine : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (x : LocalCorrespondence.LF) (N c : ℕ) (σ : LocalCorrespondence.Irr x N), σ.Generic → 2 ≤ N → 1 ≤ c →
  ∀ (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ), IsChi c ϖ χ → ∀ Φ : x.W, (a x Φ : x.K) = ϖ → ∀ s : Fin N → ℝ,
  let vq : ℝ := val ι (x.q : ℂ)
  let S : ℕ → ℝ := fun i => ∑ k : Fin N with k.val < i, s k
  0 < vq → (∀ k k' : Fin N, k.val + 1 = k'.val → s k + 2 * vq ≤ s k') →
  (∀ ω : x.Kˣ →* ℂˣ, σ.IsCentralCharacter ω → val ι (ω ϖ : ℂ) = S N) →
  (∀ (i : ℕ) (v : σ.V) (e : ℂ), 0 < i → i < N → v ≠ 0 → v ∈ InvertiblePartEigenspace σ (N - 1) c ϖ χ →
    e ≠ 0 → GEv (hkJ σ (N - 1) χ (lp i ϖ)) e v → vq * (i * (N - i) / 2 : ℝ) + S i ≤ val ι e) →
  let Sel : Submodule ℂ σ.V := Submodule.span ℂ {v | v ∈ InvertiblePartEigenspace σ (N - 1) c ϖ χ ∧ ∃ cz : ℂ,
    val ι cz = vq * ((N - 1) / 2 : ℝ) + S (N - 1) ∧ GEv (centralBlockOperator σ (N - 1) ϖ) cz v}
  let Ordy : Prop := ∃ U : Fin N → WD x 1, WD.IsSum U 0 (r x _ σ) ∧
    ∀ k : Fin N, (k.val < N - 1 → (U k).Unr) ∧
      (k.val = N - 1 → (∀ w, LocalCorrespondence.LF.deg w = 0 → (U k).ρ w 0 0 = χ (a x w : x.K)) ∧ (U k).N = 0 ∧
        val ι ((U k).ρ Φ 0 0) = S N - S (N - 1))
  (Ordy → Module.finrank ℂ Sel = 1) ∧ (¬ Ordy → Sel = ⊥)
def OrdinaryEigenspaceLineOfJacquet : Prop := L4 → InvertiblePartIsoJacquet → OrdinaryEigenspaceLine
end loc3
end ArtinGalois.ParahoricJacquetModule
