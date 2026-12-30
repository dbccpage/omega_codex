import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMaps
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory
variable {A : Type} [CommRing A] {r : ℕ} {E X : Cx A}

abbrev ParameterIdeal (u : Fin (r + 1) → A) : Ideal A := Ideal.span (Set.range u)
abbrev spanPSupIU (p : ℕ) (u : Fin (r + 1) → A) : Ideal A := Ideal.span {(p : A)} ⊔ ParameterIdeal u

abbrev Cap (r : ℕ) : Type := Option (Fin (r + 1))
def capDeg (c : Cap r) : ℤ := if c = none then 2 else 1
def deg (η : List (Cap r)) : ℤ := (η.map capDeg).sum
def word (κ : Cap r → Mat X X) : List (Cap r) → Mat X X
  | [] => mat (𝟙 X)
  | c :: η => κ c ∘[deg η] word κ η
def alt (η : List (Cap r)) : ℤ := Matrix.det (.of fun i a : Fin (r + 1) => if η[i.1]? = some (some a) then 1 else 0)
def words (r b : ℕ) : Finset (List (Cap r)) := (List.finite_length_le (Cap r) b).toFinset

structure Frame (r : ℕ) (E X : Cx A) where
  W : Cx A
  B : Bool → Cx A
  incl : ∀ s, B s ⟶ W
  proj : W ⟶ X
  aug : ∀ s, Mat (B s) E
  Θ : Mat W E
  i₀ : Mat E X
  capB : ∀ s, Cap r → Mat (B s) (B s)
  capW : Cap r → Mat W W
  capX : Cap r → Mat X X

namespace Frame
variable (Φ : Frame r E X) (p : ℕ) (u : Fin (r + 1) → A) (g : ℤ)

structure Laws (Z : Bool → (E ⟶ E)) (dZ : Fin (r + 1) → (E ⟶ E)) : Prop where
  augmentation_compatibility : ∀ s, IsChainMapMod (ParameterIdeal u) g (Φ.aug s)
  Theta_isChainMap : IsChainMapMod (ParameterIdeal u) g Φ.Θ
  iZero_isChainMap : IsChainMapMod (spanPSupIU p u) (-g - r) Φ.i₀
  capB_isChainMap : ∀ s c, IsChainMapMod (spanPSupIU p u) (capDeg c) (Φ.capB s c)
  capW_isChainMap : ∀ c, IsChainMapMod (spanPSupIU p u) (capDeg c) (Φ.capW c)
  capX_isChainMap : ∀ c, IsChainMapMod (spanPSupIU p u) (capDeg c) (Φ.capX c)
  cap_incl : ∀ c, Null (spanPSupIU p u) (capDeg c) (Φ.capW c ∘[0] mat (Φ.incl false) - mat (Φ.incl false) ∘[capDeg c] Φ.capB false c)
  cap_proj : ∀ c, Null (spanPSupIU p u) (capDeg c) (Φ.capX c ∘[0] mat Φ.proj - mat Φ.proj ∘[capDeg c] Φ.capW c)
  deriv : ∀ a, ∃ D : Derivation ℤ A (A ⧸ spanPSupIU p u), (∀ b, D (u b) = if a = b then 1 else 0) ∧ IsDeriv D (Φ.capX (some a))
  units : ∀ a, Null ⊥ 0 (u a • mat (𝟙 (Φ.B true)))
  point : ∃ pt : Mat E (Φ.B true), IsChainMapMod (ParameterIdeal u) (-g) pt ∧ Null (ParameterIdeal u) 0 (Φ.aug true ∘[-g] pt - mat (𝟙 E))
  Θ_incl : ∀ s, Null (ParameterIdeal u) g (Φ.Θ ∘[0] mat (Φ.incl s) - mat (Z s) ∘[g] Φ.aug s)
  i₀_Z : Null (spanPSupIU p u) (-g - r) (Φ.i₀ ∘[0] mat (Z false))
  mirror : ∀ η, deg η = r → ∃ m : Mat E Φ.W, IsChainMapMod (spanPSupIU p u) (-g) m ∧
    Null (spanPSupIU p u) (-g) (mat Φ.proj ∘[-g] m - word Φ.capX η ∘[-g - r] Φ.i₀) ∧
    Null (spanPSupIU p u) (-g - r) (Φ.i₀ ∘[0] (Φ.Θ ∘[-g] m - ∑ a, alt (some a :: η) • mat (dZ a)))

@[ext] structure FrameOperator where
  onE : E ⟶ E
  onX : X ⟶ X
  onW : Φ.W ⟶ Φ.W
  onB : ∀ s, Φ.B s ⟶ Φ.B s

instance : Monoid Φ.FrameOperator where
  one := ⟨𝟙 _, 𝟙 _, 𝟙 _, fun _ => 𝟙 _⟩
  mul a b := ⟨b.onE ≫ a.onE, b.onX ≫ a.onX, b.onW ≫ a.onW, fun s => b.onB s ≫ a.onB s⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

variable {Φ}
structure FrameOperator.IsBdry (f : Φ.FrameOperator) : Prop where
  incl : Inter (ParameterIdeal u) 0 (mat (Φ.incl false)) (f.onB false) f.onW
  proj : Inter (ParameterIdeal u) 0 (mat Φ.proj) f.onW f.onX
  aug : Inter (ParameterIdeal u) g (Φ.aug false) (f.onB false) f.onE

structure FrameOperator.IsZeta (f : Φ.FrameOperator) : Prop where
  incl : ∀ s, f.onB s ≫ Φ.incl s = Φ.incl s ≫ f.onW
  proj : f.onW ≫ Φ.proj = Φ.proj ≫ f.onX
  aug : ∀ s, ∃ c : A, IsUnit c ∧ Inter (ParameterIdeal u) g (Φ.aug s) (f.onB s) (c • f.onE)
  i₀ : ∃ c : A, IsUnit c ∧ Inter (spanPSupIU p u) (-g - r) Φ.i₀ (c • f.onE) f.onX
  capB : ∀ s c, Inter (spanPSupIU p u) (capDeg c) (Φ.capB s c) (f.onB s) (f.onB s)
  capW : ∀ c, Inter (spanPSupIU p u) (capDeg c) (Φ.capW c) f.onW f.onW
  capX : ∀ c, Inter (spanPSupIU p u) (capDeg c) (Φ.capX c) f.onX f.onX

structure FrameOperator.IsPolar (b : ℤ → ℕ) (f : Φ.FrameOperator) : Prop where
  ends : ∀ s, ∃ k : List (Cap r) → Mat E (Φ.B s), (∀ η, IsChainMapMod (spanPSupIU p u) (-g - deg η) (k η)) ∧ Null (spanPSupIU p u) 0
    (mat (f.onB s) - fun i => ∑ η ∈ words r (b i), (k η ∘[g] Φ.aug s ∘[deg η] word (Φ.capB s) η) i)
  pole : ∃ k : List (Cap r) → Mat Φ.W E, (∀ η, IsChainMapMod (spanPSupIU p u) (g + r - deg η) (k η)) ∧ Null (spanPSupIU p u) 0
    (mat (Φ.proj ≫ f.onX) - fun i => ∑ η ∈ words r (b i), (word Φ.capX η ∘[-g - r] Φ.i₀ ∘[g + r - deg η] k η) i)

variable (Φ) in
structure IsCut : Prop where
  ffE : IsTermwiseFiniteFree E
  ffX : IsTermwiseFiniteFree X
  ffW : IsTermwiseFiniteFree Φ.W
  ffB : ∀ s, IsTermwiseFiniteFree (Φ.B s)
  tri : ∀ 𝔟, IsTri 𝔟 (Φ.incl false) Φ.proj
  polar : ∃ b, (1 : Φ.FrameOperator).IsPolar p u g b

end Frame
end ArtinAllFields.CyclicPatchedModules
