import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Polydisc

open PadicHodge
open scoped TensorProduct

namespace ArtinSoluble.P
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def Over (f : ℕ) (s : Γ p) (τ : ZMod f) : Prop := ∀ x : Qp p, x ^ p ^ f = x → s x = x ^ p ^ τ.val

def IsExt (f : ℕ) (H : Subgroup (Γ p)) : Prop := IsOpen (H : Set (Γ p)) ∧ ∀ g ∈ H, Over f g 0

def IsHom {M : Type} [Add M] [TopologicalSpace M] (H : Subgroup (Γ p)) (l : Γ p → M) : Prop :=
  (∀ a ∈ H, ∀ b ∈ H, l (a * b) = l a + l b) ∧ ContinuousOn l H

def IsChar (H : Subgroup (Γ p)) (μ : Γ p → (Qp p)ˣ) : Prop :=
  (∀ a ∈ H, ∀ b ∈ H, μ (a * b) = μ a * μ b) ∧ ContinuousOn (fun g => (μ g : Qp p)) H

def logEps (g : Γ p) : ℚ_[p] := padicLogarithm (((cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])

def HasWt (l : Γ p → Qp p) (s : Γ p) (a : Qp p) : Prop :=
  ∃ β : ℂ_[p], ∀ᶠ g in nhds (1 : Γ p), ((s⁻¹ (l g - logEps g • a) : Qp p) : ℂ_[p]) = σC g β - β

def wtHom (l : Γ p → Qp p) (s : Γ p) : Qp p := Classical.epsilon (HasWt l s)

def wt (μ : Γ p → (Qp p)ˣ) (s : Γ p) : Qp p := wtHom (fun g => padicLogarithm (μ g : Qp p)) s

def along {σ : Type} (π : Γ p → σ → ℤ_[p]) (χ : Chars p σ) : Γ p → (Qp p)ˣ := fun g => χ (.ofAdd (π g))

variable {U : Type} [AddCommGroup U] [Module (Qp p) U]

structure IsRep (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Prop where
  one : ρ 1 = 1
  mul : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b
  cont : ∀ (φ : Module.Dual (Qp p) U) (u : U), ContinuousOn (fun g => φ (ρ g u)) H

def twist (ρ : Γ p → Module.End (Qp p) U) (μ : Γ p → (Qp p)ˣ) : Γ p → Module.End (Qp p) U :=
  fun g => (μ g : Qp p) • ρ g

def ofChar (μ : Γ p → (Qp p)ˣ) : Γ p → Module.End (Qp p) (Qp p) := twist 1 μ

def ofMatrix {A n : Type} [CommRing A] [Algebra (Qp p) A] [Fintype n] (ρ : Γ p → Matrix n n A) :
    Γ p → Module.End (Qp p) (n → A) := fun g => (ρ g).mulVecLin.restrictScalars (Qp p)

def IsMatrixOf (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) {n : ℕ} (r : LRep p n) : Prop :=
  ∃ b : Module.Basis (Fin n) (Qp p) U, ∀ g ∈ H, (r g).val = LinearMap.toMatrix b b (ρ g)

def IsCrys (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Prop :=
  ∃ (n : ℕ) (r : LRep p n), IsMatrixOf H ρ r ∧ Crys H r

def Z1 (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Submodule (Qp p) (Γ p → U) where
  carrier := {c | (∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + ρ a (c b)) ∧
    ∀ φ : Module.Dual (Qp p) U, ContinuousOn (fun g => φ (c g)) H}
  zero_mem' := ⟨by simp, fun φ => continuousOn_const (c := φ 0)⟩
  add_mem' h k := ⟨fun a ha b hb => by simp only [Pi.add_apply, h.1 a ha b hb, k.1 a ha b hb, map_add]; abel,
    fun φ => ((h.2 φ).add (k.2 φ)).congr fun g _ => by simp⟩
  smul_mem' r c h := ⟨fun a ha b hb => by simp [h.1 a ha b hb],
    fun φ => ((continuousOn_const (c := r)).mul (h.2 φ)).congr fun g _ => by simp⟩

def B1 (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Submodule (Qp p) (Γ p → U) where
  carrier := {c | ∃ u, ∀ g ∈ H, c g = ρ g u - u}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨u, h⟩ ⟨v, k⟩ => ⟨u + v, fun g hg => by simp only [Pi.add_apply, h g hg, k g hg, map_add]; abel⟩
  smul_mem' r _ := fun ⟨u, h⟩ => ⟨r • u, fun g hg => by simp [h g hg, smul_sub]⟩

def IsFamily {σ : Type} (H : Subgroup (Γ p)) (π : Γ p → σ → ℤ_[p]) (ρ : Γ p → Module.End (Qp p) U)
    (c : Chars p σ → Γ p → U) : Prop :=
  (∀ χ, c χ ∈ Z1 H (twist ρ (along π χ))) ∧
    ∀ g ∈ H, ∀ φ : Module.Dual (Qp p) U, IsIwasawa fun χ => φ (c χ g)

def IsCrisIncl (j : Acris p →+* BdRPlus p) : Prop :=
  (∀ x : Acris0 p, j (algebraMap _ _ x) = algebraMap (AinfP p) _ x.1) ∧
    ∀ k : ℕ, ∃ m : ℕ, ∀ z, ∃ r : Ainf p,
      (p : BdRPlus p) ^ m * j z - algebraMap (AinfP p) _ (algebraMap _ _ r) ∈
        (kerP p).map (algebraMap (AinfP p) (BdRPlus p)) ^ k

variable (p)

def BcrisFrobeniusInvariants : Set (BdR p) :=
  {x | ∃ (j : Acris p →+* BdRPlus p) (J : Bcris p →+* BdR p) (b : Bcris p), IsCrisIncl j ∧
    (∀ z, J (algebraMap (Acris p) _ z) = algebraMap (BdRPlus p) _ (j z)) ∧ φB b = b ∧ J b = x}

def Bplus : Set (BdR p) := Set.range (algebraMap (BdRPlus p) (BdR p))

abbrev BdRScalarExtension : Type := Qp p ⊗[ℤ_[p]] BdR p

def idem (f : ℕ) (τ : ZMod f) : BdRScalarExtension p :=
  ((p : Qp p) ^ f - 1)⁻¹ • ∑ᶠ z ∈ {z : Qp p × Fl p | z.2 ^ (p ^ f - 1) = 1 ∧ (z.2.untilt : ℂ_[p]) = z.1},
    (z.1 ^ p ^ τ.val)⁻¹ ⊗ₜ[ℤ_[p]]
      algebraMap (BdRPlus p) (BdR p) (algebraMap (AinfP p) _ (algebraMap (Ainf p) _ (tm z.2)))

variable {p}

def deRhamTensorRep (ρ : Γ p → Module.End (Qp p) U) : Γ p → Module.End (Qp p) (BdRScalarExtension p ⊗[Qp p] U) :=
  fun g => TensorProduct.map (algClosureTensorMap (σD g)).toLinearMap (ρ g)

variable (U) in
def per (S : Set (BdR p)) : Submodule (Qp p) (BdRScalarExtension p ⊗[Qp p] U) :=
  Submodule.span _ {x | ∃ b ∈ S, ∃ u : U, x = ((1 : Qp p) ⊗ₜ[ℤ_[p]] b) ⊗ₜ u}

def KerExpStar (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) (e : BdRScalarExtension p) (c : Γ p → U) : Prop :=
  ∃ u ∈ per U (Bplus p), ∀ g ∈ H, e ⊗ₜ c g = deRhamTensorRep ρ g u - u

def IsExp (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) (a : BdRScalarExtension p ⊗[Qp p] U) (c : Γ p → U) : Prop :=
  ∃ b ∈ per U (BcrisFrobeniusInvariants p), b - a ∈ per U (Bplus p) ∧ ∀ g ∈ H, (1 : BdRScalarExtension p) ⊗ₜ c g = deRhamTensorRep ρ g b - b

def ImExp (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) (e : BdRScalarExtension p) (c : Γ p → U) : Prop :=
  ∃ a, IsExp H ρ (e • a) c

def HasBePeriod (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Prop :=
  ∃ b ∈ per U (BcrisFrobeniusInvariants p), b ≠ 0 ∧ ∀ g ∈ H, deRhamTensorRep ρ g b = b

def Generic (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Prop :=
  ¬ HasBePeriod H (twist (fun g => (ρ g⁻¹).dualMap) epsL)

def AlwaysGeneric (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Prop :=
  ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → Generic H' ρ

end
end ArtinSoluble.P
