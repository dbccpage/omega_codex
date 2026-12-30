import Gln.AbcConjecture.NumberFields.Torelli.Curve.Defs

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real
open Module (finrank)
open Polynomial (eval)

namespace Surf
variable (S : Surf)

def SurfaceRiemannRoch (g : ℕ) : Prop := ∀ (Φ : S.MeromorphicFunctionField₃) a D, S.IsDiv 1 a D → Φ.V.PlacesRiemannRoch g D

def HasParts (p : ℤ) (a : S.C → ℂ) (T : Finset S.C) (m : S.C → ℂ → ℂ) : Prop := S.Nice p a ∧
  (∀ P ∈ T, 0 ≤ meromorphicOrderAt (S.rd p 0 a P - m P) (S.pt P)) ∧ ∀ P ∉ T, S.HolAt p a P

def MLForm : Prop := ∀ (T : Finset S.C) (m : S.C → ℂ → ℂ), (∀ P ∈ T, MeromorphicAt (m P) (S.pt P)) →
  ∑ P ∈ T, planeResidue (m P) (S.pt P) = 0 → ∃ a, S.HasParts 1 a T m

def MittagLefflerFunctionStatement : Prop := ∀ (T : Finset S.C) (m : S.C → ℂ → ℂ), (∀ P ∈ T, MeromorphicAt (m P) (S.pt P)) →
  (∀ b, (∀ P, S.HolAt 1 b P) → ∑ P ∈ T, planeResidue (m P * S.rd 1 0 b P) (S.pt P) = 0) → ∃ a, S.HasParts 0 a T m

def Dbar : Prop := ∀ β, (∀ P, S.SmoothAt 0 1 β P) → (∀ b, (∀ P, S.HolAt 1 b P) → S.int (fun P => b P * β P) = 0) →
  ∃ u, (∀ P, S.SmoothAt 0 0 u P) ∧ S.delBar₂ 0 u = β

def Poisson : Prop := ∀ ν, (∀ P, S.SmoothAt 1 1 ν P) → S.int ν = 0 → ∃ u, (∀ P, S.SmoothAt 0 0 u P) ∧ S.lap u = ν

end Surf

namespace Curve
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W}
  (c : Curve Λ)

def AllForms (K : Submodule ℂ W) : Prop := ∀ a, (∀ P, c.HolAt 1 a P) → ∃ w ∈ K, a = c.form w

def Abel : Prop := ∀ D : c.C →₀ ℤ, D.degree = 0 → ((∃ a, c.IsDiv 0 a D) ↔ c.aj D ∈ Λ)

def Jacobi (K : Submodule ℂ W) : Prop := ∀ y ∈ K, ∀ Q, ∃ T : Multiset c.C, T.card = finrank ℂ K ∧
  c.sum T - finrank ℂ K • c.x Q - y ∈ Λ

def Rigid : Prop := ∀ (T : Finset c.C) (T' : Multiset c.C), LinearIndepOn ℂ c.vel T → T'.card = T.card →
  c.sum T' - c.sum T.val ∈ Λ → T' = T.val

def General (g : ℕ) : Prop := ∀ (O : Set c.C) (T₀ : Finset c.C) (N : ℕ), O.Infinite →
  (∀ T ⊆ T₀, T.card ≤ g → LinearIndepOn ℂ c.vel T) → ∃ T₁ : Finset c.C, ↑T₁ ⊆ O ∧ T₁.card = N ∧ Disjoint T₀ T₁ ∧
    ∀ T : Finset c.C, (↑T : Set c.C) ⊆ T₀ ∪ T₁ → T.card ≤ g → LinearIndepOn ℂ c.vel T

def Mittag (K : Submodule ℂ W) : Prop := ∀ (T : Finset c.C) (m : c.C → ℂ → ℂ),
  (∀ P ∈ T, MeromorphicAt (m P) (c.pt P)) → ∃ (k : c.C → ℂ), ∃ w ∈ K, ∀ P, ∃ u, AnalyticAt ℂ u (c.pt P) ∧
    (P ∈ T → ∀ᶠ z in 𝓝[≠] (c.pt P), k (c.loc P z) = m P z + u z + ⟪c.lf P z, w⟫_ℂ) ∧
    (P ∉ T → ∀ᶠ z in 𝓝 (c.pt P), k (c.loc P z) = u z + ⟪c.lf P z, w⟫_ℂ)

structure Theory (K : Submodule ℂ W) : Prop where
  emb : c.Emb
  forms : c.AllForms K
  abel : c.Abel
  jacobi : c.Jacobi K
  rr : c.SurfaceRiemannRoch (finrank ℂ K)
  rigid : c.Rigid
  general : c.General (finrank ℂ K)
  mittagLefflerForm : c.MLForm
  mittagLefflerFun : c.MittagLefflerFunctionStatement
  dbar : c.Dbar
  poisson : c.Poisson
  mittag : c.Mittag K

structure RConst (s : W → ℂ) (κ : W) : Prop where
  zeros : ∀ e Z, c.Zeros 1 s e Z → c.sum Z + κ - e ∈ Λ
  theta : ∀ y, s y = 0 ↔ ∃ T : Multiset c.C, T.card + 1 = finrank ℂ W ∧ y + c.sum T + κ ∈ Λ

structure Invol (e : W) (σ : c.C ≃ₜ c.C) : Prop where
  iso : c.IsIso c.toSurf σ
  sum : ∀ P, c.x P + c.x (σ P) - e ∈ Λ
  invol : ∀ P, σ (σ P) = P
  odd : ∀ w, c.back c.toSurf σ 1 0 (c.form w) = -c.form w
  fin : {P | σ P = P}.Finite

structure HyperModel (K : Submodule ℂ W) (σ : c.C → c.C) (R : c.C) (X Y : c.C → ℂ) (F : Polynomial ℂ) : Prop where
  meromorphicX : c.IsMeromorphicTensor 0 X
  meromorphicY : c.IsMeromorphicTensor 0 Y
  pole : ∀ P, P = R ∨ P = σ R → c.ord 0 X P = (-1 : ℤ) ∧ c.ord 0 Y P = (-(finrank ℂ K + 1) : ℤ)
  hol : ∀ P, P ≠ R → P ≠ σ R → c.HolAt 0 X P ∧ c.HolAt 0 Y P ∧ Y P ^ 2 = eval (X P) F ∧ X (σ P) = X P ∧
    Y (σ P) = -Y P ∧ (Y P = 0 ↔ σ P = P) ∧ (c.del 0 X P = 0 ↔ σ P = P) ∧ (σ P = P → c.del 0 Y P ≠ 0)
  sep : F.Separable
  deg : F.natDegree = 2 * finrank ℂ K + 2
  fibre : ∀ P Q, P ≠ R → P ≠ σ R → Q ≠ R → Q ≠ σ R → X P = X Q → Q = P ∨ Q = σ P
  onto : ∀ t, ∃ P, P ≠ R ∧ P ≠ σ R ∧ X P = t
  forms : ∀ a, (∃ w ∈ K, a =ᶠ[cofinite] c.form w) ↔ ∃ p : Polynomial ℂ, p.degree < finrank ℂ K ∧
    a =ᶠ[cofinite] fun P => eval (X P) p * c.del 0 X P / Y P
  field : ∀ a, c.IsMeromorphicTensor 0 a → ∃ p q d : Polynomial ℂ, d ≠ 0 ∧
    a =ᶠ[cofinite] fun P => (eval (X P) p + eval (X P) q * Y P) / eval (X P) d

end Curve

def ZeroSum : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) [DiscreteTopology Λ]
  (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W'] (Λ' : AddSubgroup W') [DiscreteTopology Λ']
  (c : Curve Λ) (m : c.toSurf.Map Λ') (n : ℕ) (s : W → ℂ) (β : W →L[ℂ] W'), Level Λ n s →
    (∀ v w, ⟪w, β v⟫_ℂ = c.int fun P => m.curve.form w P * conj (c.form v P)) →
      ∃ κ, ∀ e Z, c.Zeros n s e Z → m.curve.sum Z + κ - n • β e ∈ Λ'

def Integral : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) (c : Curve Λ), Principal Λ →
    (∀ α : W →L[ℂ] W, (∀ v w, c.gram v w = ⟪v, α w⟫_ℂ) → ∀ l ∈ Λ, α l ∈ Λ) ∧
      ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ n : ℤ, (c.gram x y).im = n

def SumOne : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) (n : ℕ) (c : Fin n → Curve Λ) (m : Fin n → ℕ), Principal Λ →
    (∑ k, m k * (c k).deg).re ≤ finrank ℂ W → (∀ w ≠ 0, ∃ k, m k ≠ 0 ∧ (c k).form w ≠ 0) →
      ∀ v w, ∑ k, m k * (c k).gram v w = ⟪v, w⟫_ℂ

def Split : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) (n : ℕ) (c : Fin n → Curve Λ) (m : Fin n → ℕ), Principal Λ →
    (∀ k, m k ≠ 0) → (∀ k, ∃ P, (c k).vel P ≠ 0) → (∀ v w, ∑ k, m k * (c k).gram v w = ⟪v, w⟫_ℂ) →
      (∀ k, m k = 1) ∧ ∃ K : Fin n → Submodule ℂ W, (∀ k, K k ≠ ⊥) ∧ (∀ w, ∑ k, (K k).starProjection w = w) ∧
        (∀ k, Splits Λ (K k)) ∧ ∀ k, (c k).MinimalIn (K k)

def CycleOrth : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) (Z : Cycle Λ),
    (∀ k l, k ≠ l → Z.K k ⟂ Z.K l) ∧ ∑ k, finrank ℂ (Z.K k) = finrank ℂ W ∧ (¬Product Λ → Nontrivial W → Jac Λ ∧ Z.n = 1)

def Simple : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) [DiscreteTopology Λ] (c : Curve Λ) (K : Submodule ℂ W) (s : W → ℂ) (F : Finset c.C),
    Level Λ 1 s → c.MinimalIn K →
      IsOpen {e | ∃ Z, c.Zeros 1 s e Z ∧ Z.Nodup ∧ ∀ P ∈ F, P ∉ Z} ∧
      Dense {e | ∃ Z, c.Zeros 1 s e Z ∧ Z.Nodup ∧ ∀ P ∈ F, P ∉ Z} ∧
      ∀ e (T : Finset c.C), c.Zeros 1 s e T.val → LinearIndepOn ℂ c.vel T

def Riemann : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) [DiscreteTopology Λ] [Nontrivial W] (c : Curve Λ) (s : W → ℂ), Level Λ 1 s → c.Minimal →
    ∃ κ, c.RConst s κ ∧ (∀ T : Finset c.C, T.card = finrank ℂ W → LinearIndepOn ℂ c.vel T →
      c.Zeros 1 s (c.sum T.val + κ) T.val) ∧ ∀ a, (∀ y, s y = 0 → s (y + a) = 0) → a ∈ Λ

def OneCurve : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) (c : Curve Λ) (K : Submodule ℂ W), Principal Λ → Splits Λ K → K ≠ ⊥ →
    c.MinimalIn K → c.Theory K

def NotProduct : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W), Principal Λ → Jac Λ → ¬Product Λ

def Albanese : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W)
  (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W'] (Λ' : AddSubgroup W') [DiscreteTopology Λ']
  (c : Curve Λ) (m : c.toSurf.Map Λ'), Principal Λ → Nontrivial W → c.Minimal → ∃ (β : W →L[ℂ] W') (e : W'),
    (∀ l ∈ Λ, β l ∈ Λ') ∧ ∀ P, m.curve.vel P = β (c.vel P) ∧ m.curve.x P - β (c.x P) - e ∈ Λ'

def TorelliLaw : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) (c c' : Curve Λ), Principal Λ → c.Minimal → c'.Minimal →
    ∃ e, c'.image = (· + e) '' c.image ∨ c'.image = (e - ·) '' c.image

def SymLaws : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) (c : Curve Λ), Principal Λ → c.Minimal → 2 ≤ finrank ℂ W →
    (∃ e, Sym Λ ((· + e) '' c.image)) ∧ (∀ e, (· + e) '' c.image ⊆ c.image → e ∈ Λ) ∧
    (Sym Λ c.image → ∀ e, (Sym Λ ((· + e) '' c.image) ↔ (2 * finrank ℂ W - 2) • e ∈ Λ) ∧
      (Sym Λ ((e - ·) '' c.image) ↔ (2 * finrank ℂ W - 2) • e ∈ Λ)) ∧
    (∀ s κ, Theta Λ s → c.RConst s κ → (Sym Λ c.image ↔ 2 • κ ∈ Λ)) ∧
    ∀ a D, c.IsDiv 1 a D → (Sym Λ c.image ↔ c.aj D ∈ Λ)

def Hyper : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) [DiscreteTopology Λ] (c : Curve Λ) (K : Submodule ℂ W) (e : W), K ≠ ⊥ → c.MinimalIn K →
    c.Theory K → (e - ·) '' c.image ⊆ c.image → ∃ σ, c.Invol e σ ∧ ∀ R, σ R ≠ R → ∃ X Y F, c.HyperModel K σ R X Y F

def EnergyBound : Prop := ∀ (S : Surf) (ν : S.C → ℂ), S.Poisson → (∀ P, S.SmoothAt 1 1 ν P) → S.int ν = 0 →
    ∀ u, (∀ P, S.SurfaceContDiffAt 1 0 0 u P) → ‖S.int fun P => u P * ν P‖ ^ 2 ≤ S.nsq (S.delBar₂ 0 u) * S.energy ν

def SeesForm : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W) [DiscreteTopology Λ] (c : Curve Λ) (v w : W), c.Minimal → ⟪v, w⟫_ℂ = 0 → v ≠ 0 → w ≠ 0 →
    ∃ P, c.form v P * conj (c.form w P) ≠ c.form w P * conj (c.form v P)

end AbcNumberFields.Torelli
