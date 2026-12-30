import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Bounded
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Defs
import Gln.ArtinConjecture.AllFields.Chains.ToCochainComplex
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta
open Ch ArtinAllFields.Cx
open CategoryTheory
variable {p n N q r : ℕ} [Fact p.Prime] {K A R W : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup W] [Module A W] {X : Side p K}

def IsKroneckerKernelImage (f : A →+* R) (κ : X.KroneckerData A) (κ' : X.KroneckerData R) : Prop := ∀ N₁ N₂ s U, kernel κ' N₁ N₂ s U = f (kernel κ N₁ N₂ s U)

variable (K) in
structure Ops (C : CyclicPatchedModules.Cx A) where
  Z : Set (Pl K) → ((Af K)ˣ → A) → (C ⟶ C)
  T : Pl K → ℕ → (C ⟶ C)

def Ops.ofSys (κ : X.KroneckerData A) {Ψ : OrdinaryCoefficientSystem N K A W} (h : IsDifferentialGraded A Ψ.Ch) : Ops K h.cx :=
  ⟨fun T la => h.toHom h (X.zeta T (kernel κ N N) la Ψ), fun v i => h.toHom h (hecke v i Ψ)⟩

def params (S : Set (Pl K)) (δ : (Af K)ˣ →* Aˣ) (u : Fin (r + 1) → Kˣ) (a : Fin (r + 1)) : A := δ (part S (princ (u a))) - 1

def bdLetter (κ : X.KroneckerData A) (T : Set (Pl K)) (χ : (Af K)ˣ →* Aˣ) (la : (Af K)ˣ → A) (x : (Af K)ˣ) : A := zetaOne κ T fun h => la (x * h) * χ h

def Framed (κ : X.KroneckerData A) (S : Set (Pl K)) (n : ℕ) (χ : (Af K)ˣ →* Aˣ) (u : Fin (r + 1) → A) (ψ : Fin (r + 1) → Chr p K) (b : Bool) (c : A)
    (bound : ℤ → ℕ) {E Y : CyclicPatchedModules.Cx A} (oE : Ops K E) (oY : Ops K Y) : Prop :=
  let g : ℤ := (deg K * n : ℕ)
  let kills (la : (Af K)ˣ → A) := IsClassFn S la ∧ RankOneChains.IsPolar p S fun x => Ideal.Quotient.mk (CyclicPatchedModules.spanPSupIU p u) (la x * χ x)
  ∃ Φ : CyclicPatchedModules.Frame r E Y, CyclicPatchedModules.IsSplit (Φ.incl false) Φ.proj ∧
    Φ.Laws p u g (fun s => oE.Z S fun x => (if s = b then (eps p .univ A x : A) else 1) * χ x⁻¹)
      (fun a => oE.Z S fun x => ((ψ a x).toAdd.val : A) * χ x⁻¹) ∧
    (∃ z : ((Af K)ˣ → A) → Φ.FrameOperator, (∀ la, IsClassFn S la → (z la).IsZeta p u g ∧ (z la).onX = oY.Z S la ∧ (z la).onE = oE.Z S (bdLetter κ S χ la)) ∧
      ∀ la la' (m : List ((Af K)ˣ → A)), kills la → kills la' → (∀ x ∈ m, IsClassFn S x) → (z la * (m.map z).prod * z la').IsPolar p u g bound) ∧
    (∀ T, IsLev p T → S ⊆ T → ∀ la, IsClassFn T la → ∃ f : Φ.FrameOperator, f.IsBdry u g ∧ f.onX = oY.Z T la ∧ f.onE = c • oE.Z T (bdLetter κ T χ la)) ∧
    ∀ v ∉ S, ∀ i, ∃ f : Φ.FrameOperator, f.IsBdry u g ∧ f.onX = oY.T v (i + 1) ∧ f.onE = oE.T v (i + 1) - (χ (unif v) : A) • oE.T v i

structure IsStage (X : Side p K) (S : Set (Pl K)) (δ : Fin (n + 1) → (Af K)ˣ →* Aˣ) (χ : (Af K)ˣ →* Aˣ) (u : Fin (r + 1) → Kˣ)
    (τ : Fin (r + 1) → Chr q K) : Prop where
  char : IsChar p S δ
  cls : IsClassFn S χ
  glob : ∀ x, (δ (.last n) (part S x) : A) - χ (part S x) ∈ CyclicPatchedModules.ParameterIdeal (params S (δ (.last n)) u)
  coact : ∀ a, ∃ Δ : A →+* Cyc A q, (∀ x, Cyc.aug A q (Δ x) = x) ∧
    ∀ i x, Δ (δ i (part S x)) = .single (if i = .last n then τ a (part S x) else 1) (δ i (part S x) : A)
  free : TorFree p (A ⧸ CyclicPatchedModules.spanPSupIU p (params S (δ (.last n)) u)) S X.P fun i : Fin n => δ i.castSucc / χ

end ArtinAllFields.Zeta
