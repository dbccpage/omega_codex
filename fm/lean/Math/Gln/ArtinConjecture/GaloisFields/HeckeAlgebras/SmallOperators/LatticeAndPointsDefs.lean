import Gln.ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AutomorphicForms
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter
namespace ArtinGalois.SmallHeckeOperators
open ArtinGalois.UGrp ArtinGalois.UGrpF

def opA {R : Type} [NormedRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : ℝ := ⨆ i, ∑ j, ‖A i j‖
def opF {R : Type} [NormedRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : ℝ := ⨆ i, ⨆ j, ‖A i j‖

section gl
variable (K : Type) [Field K] [NumberField K] (N : ℕ)
abbrev Gam : Subgroup (AutomorphicRepresentationsGL.GA K (Fin N)) := SimpleTraceFormula.Gam K N (Real.log 2)
variable {K N}
def adelicSizeGL (g : AutomorphicRepresentationsGL.GA K (Fin N)) : ℝ :=
  (∏ w, max (opA (g.1.1 w).val) (opA (g.1.1 w)⁻¹.val)) * (∏ w, max (opA (g.1.2 w).val) (opA (g.1.2 w)⁻¹.val)) *
    ∏ᶠ v : RamanujanSelberg.Pl K, max (opF (SimpleTraceFormula.cp v g.2).val) (opF (SimpleTraceFormula.cp v g.2)⁻¹.val)
end gl

def quotientSize {H : Type} [Group H] (sz : H → ℝ) (Γ : Subgroup H) (x : H) : ℝ := ⨅ γ : Γ, sz (γ.1 * x)
def szF {H : Type} (sz : H → ℝ) (f : H → ℂ) : ℝ := ⨆ x : Function.support f, sz x.1

section u
variable {Kp : Type} [Field Kp] [NumberField Kp] {n : ℕ} (D : Datum Kp (Fin n))
def adelicSize (g : UnitaryAdelicPoints₂ D) : ℝ :=
  (∏ᶠ v : RamanujanSelberg.Pl Kp, max (⨆ i, ⨆ j, max ‖(ent D v (loc D v g) i j).re‖ ‖(ent D v (loc D v g) i j).im‖)
      (⨆ i, ⨆ j, max ‖(ent D v (loc D v g⁻¹) i j).re‖ ‖(ent D v (loc D v g⁻¹) i j).im‖)) *
  ∏ w : InfinitePlace Kp, max (⨆ i, ∑ j, (‖(entInf D g w i j).1‖ + ‖(entInf D g w i j).2‖))
      (⨆ i, ∑ j, (‖(entInf D g⁻¹ w i j).1‖ + ‖(entInf D g⁻¹ w i j).2‖))
end u

section large
variable {K : Type} [Field K] [NumberField K]
def DegOne (w : RamanujanSelberg.Pl K) : Prop := (Ideal.absNorm w.asIdeal).Prime
def TrivAt (χ : AutomorphicRepresentationsGL.Hecke K) (w : RamanujanSelberg.Pl K) : Prop := ∀ x, χ.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x) = 1
def Large (S : Set (RamanujanSelberg.Pl K)) : Prop := ∃ Φ : Finset (AutomorphicRepresentationsGL.Hecke K), (∀ χ ∈ Φ, ∃ m : ℕ, 0 < m ∧ ∀ x, χ.χ x ^ m = 1) ∧
  ∀ᶠ w in cofinite, DegOne w → (∀ χ ∈ Φ, TrivAt χ w) → w ∈ S
variable (K) in
def largeF : Filter (RamanujanSelberg.Pl K) := Filter.generate {S | Large S}
end large

section hecke
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
variable (K) in
abbrev Pt : Type := RamanujanSelberg.Pl K → Multiset ℂ

variable (K N) in
structure SphericalHeckeElement where
  S : Finset (RamanujanSelberg.Pl K)
  f : (∀ w : S, GL (Fin N) (w.1.adicCompletion K)) → ℂ
  bi : ∀ k k' g, (∀ w, k w ∈ RamanujanSelberg.KO w.1 N) → (∀ w, k' w ∈ RamanujanSelberg.KO w.1 N) → f (k * g * k') = f g
  fin : ∃ F : Finset (∀ w : S, GL (Fin N) (w.1.adicCompletion K)), ∀ g, f g ≠ 0 →
    ∃ y ∈ F, ∃ k, (∀ w, k w ∈ RamanujanSelberg.KO w.1 N) ∧ g = y * k

namespace SphericalHeckeElement
variable (h : SphericalHeckeElement K N)
def MaximalCompactAtPlaces : Subgroup (∀ w : h.S, GL (Fin N) (w.1.adicCompletion K)) := Subgroup.pi Set.univ fun w => RamanujanSelberg.KO w.1 N
def UnitriangularAtPlaces : Subgroup (∀ w : h.S, GL (Fin N) (w.1.adicCompletion K)) := Subgroup.pi Set.univ fun _ =>
  Subgroup.closure {g | ∀ a b, b ≤ a → g.val a b = (1 : Matrix (Fin N) (Fin N) _) a b}
def ϖ (w : RamanujanSelberg.Pl K) : (w.adicCompletion K)ˣ := Classical.epsilon (RamanujanSelberg.Unif w)
def dμ (μ : h.S → Fin N → ℤ) : ∀ w : h.S, GL (Fin N) (w.1.adicCompletion K) := fun w => SymplecticTransfer.dg fun i => ϖ w.1 ^ μ w i
def δh (μ : h.S → Fin N → ℤ) : ℝ := ∏ w, RamanujanSelberg.q w.1 ^ (-(∑ i : Fin N, ∑ j : Fin N, if i < j then ((μ w i : ℝ) - μ w j) else 0) / 2)
def ev (x : Pt K) : ℂ := ∑ᶠ μ : h.S → Fin N → ℤ, (h.δh μ : ℂ) *
  (∑ᶠ u : h.UnitriangularAtPlaces ⧸ (h.UnitriangularAtPlaces ⊓ h.MaximalCompactAtPlaces).subgroupOf h.UnitriangularAtPlaces, h.f (h.dμ μ * (u.out : ∀ w : h.S, _))) *
  ∏ w, ∏ i : Fin N, ((x w.1).toList.getD (i : ℕ) 1) ^ μ w i
def szS (g : ∀ w : h.S, GL (Fin N) (w.1.adicCompletion K)) : ℝ := ∏ w, max (opF (g w).val) (opF (g w)⁻¹.val)
def sz : ℝ := ⨆ g : Function.support h.f, h.szS g.1
def l1 : ℝ := ∑ᶠ y : (∀ w : h.S, GL (Fin N) (w.1.adicCompletion K)) ⧸ h.MaximalCompactAtPlaces, ‖h.f y.out‖
def cost : ℕ := sInf {L : ℕ | 1 ≤ L ∧ h.sz ≤ Real.exp L ∧ h.l1 ≤ Real.exp L}
def IsSupportedAt₂ (T : Set (RamanujanSelberg.Pl K)) : Prop := ∀ w ∈ h.S, w ∈ T
end SphericalHeckeElement

abbrev MvLaurentPolynomial₂ (d : ℕ) : Type := (Fin d → ℤ) →₀ ℂ
def MvLaurentPolynomial₂.ev {d : ℕ} (p : MvLaurentPolynomial₂ d) (z : Fin d → ℂ) : ℂ := p.sum fun e c => c * ∏ i, z i ^ e i
def MvLaurentPolynomial₂.cost {d : ℕ} (p : MvLaurentPolynomial₂ d) : ℕ := sInf {L : ℕ | 1 ≤ L ∧ (∀ e ∈ p.support, ∑ i, |e i| ≤ (L : ℤ)) ∧
  p.sum (fun _ c => ‖c‖) ≤ Real.exp L}

def Far {X F : Type} (cost : F → ℕ) (ev : F → X → ℂ) (Z : Set X) (x : X) : Prop :=
  ∀ A : ℝ, ∃ h : F, ev h x = 1 ∧ ∀ z ∈ Z, ‖ev h z‖ < Real.exp (-(A * cost h))

def IsIsobaricOfLength (r : ℕ) (x : Pt K) : Prop := ∃ (ρ : Fin r → RamanujanSelberg.Form K) (s : Fin r → ℂ) (S : Set (RamanujanSelberg.Pl K)), Large S ∧
  ∀ w ∈ S, ∃ a : Fin r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat w (ρ i).φ (a i)) ∧
    x w = ∑ i, (a i).map (· * (RamanujanSelberg.q w : ℂ) ^ (-s i))
def IsIsobaric (x : Pt K) : Prop := ∃ r, 1 ≤ r ∧ IsIsobaricOfLength r x
def Eis (x : Pt K) : Prop := ∃ r, 2 ≤ r ∧ IsIsobaricOfLength r x

def HasAdelicSatakeParameter (w : RamanujanSelberg.Pl K) (φ : AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) (a : Multiset ℂ) : Prop := a.card = N ∧
  (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ∀ g, φ (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w k) = φ g) ∧
  ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ i ≤ N, ∀ g,
    (∑ᶠ h ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) ((RamanujanSelberg.blockScalarDiagonal i ϖ : AutomorphicComparison.GLv (Fin N) w) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin N)),
      φ (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w h.out)) = √(RamanujanSelberg.q w) ^ (i * (N - i)) * a.esymm i * φ g
def HasSatakePointGL (φ : AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) (T : Set (RamanujanSelberg.Pl K)) (x : Pt K) : Prop := ∀ w ∈ T, HasAdelicSatakeParameter w φ (x w)
end hecke

section ptu
variable {Kp : Type} [Field Kp] [NumberField Kp] {n : ℕ} (D : Datum Kp (Fin n))
  {K : Type} [Field K] [NumberField K] [Algebra Kp K] (E : Ext D K)
def PtU (σ : Submodule ℂ ((ud D).H → ℂ)) (T : Set (RamanujanSelberg.Pl K)) (x : Pt K) : Prop := ∀ w ∈ T, ∀ v, Split D v →
  (IsPlaceOfRoot D E v (sOf D v) w → (ud D).SatRep σ v (x w)) ∧
  (IsPlaceOfRoot D E v (-sOf D v) w → (ud D).SatRep σ v ((x w).map (·⁻¹)))
end ptu
end ArtinGalois.SmallHeckeOperators
