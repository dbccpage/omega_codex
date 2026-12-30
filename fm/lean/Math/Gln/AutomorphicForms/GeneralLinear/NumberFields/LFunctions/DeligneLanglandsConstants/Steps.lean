import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.Steps

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)

def SolomonInduction : Prop := ∀ (Γ : Type) [Group Γ] [Finite Γ], IsMulCommutative Γ ∨ (∃ A : Subgroup Γ, A.Normal ∧ IsMulCommutative A ∧ ¬ A ≤ .center Γ) ∨
  (1 : Γ → ℂ) ∈ AddSubgroup.closure {F | ∃ H : Subgroup Γ, H ≠ ⊤ ∧ F = Automorphic.ind (1 : H → ℂ)}
def IsClass {Γ : Type} [Group Γ] (φ : Γ → ℂ) : Prop := ∀ g h, φ (h * g * h⁻¹) = φ g
structure St_induce (Γ : Type) [Group Γ] (H : Subgroup Γ) [H.FiniteIndex] : Prop where
  add (φ φ' : H → ℂ) : Automorphic.ind (φ + φ') = Automorphic.ind φ + Automorphic.ind φ'
  mul (φ : H → ℂ) (F : Γ → ℂ) : IsClass F → Automorphic.ind (fun h : H => φ h * F h) = Automorphic.ind φ * F
  tower (J : Subgroup Γ) [J.FiniteIndex] (φ : J → ℂ) : J ≤ H → IsClass φ → Automorphic.ind (Automorphic.ind fun w : J.subgroupOf H => φ ⟨w.1.1, w.2⟩) = Automorphic.ind φ
  inflate (Γ' : Type) [Group Γ'] (s : Γ' →* Γ) (φ : H → ℂ) : Function.Surjective s → IsClass φ → Automorphic.ind (fun w : H.comap s => φ ⟨s w, w.2⟩) = Automorphic.ind φ ∘ s
  char [TopologicalSpace Γ] [IsTopologicalGroup Γ] : IsOpen (H : Set Γ) → Automorphic.IsChar H.index (Automorphic.ind (1 : H → ℂ))
  orbit (X : Type) [MulAction Γ X] (x : X) (φ : X → Γ → ℂ) g : H = MulAction.stabilizer Γ x → (∀ h y u, u • y = y → φ (h • y) (h * u * h⁻¹) = φ y u) →
    Automorphic.ind (fun h : H => φ x h) g = ∑ᶠ y ∈ MulAction.orbit Γ x ∩ MulAction.fixedBy X g, φ y g
def St_brauer : Prop := ∀ (Γ V : Type) [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V), (Set.range ρ).Finite →
  (fun g => ρ.character g - ρ.character 1) ∈ AddSubgroup.closure
    {F | ∃ (H : Subgroup Γ) (l : H →* Circle), (∀ g, ρ g = 1 → ∃ h : g ∈ H, l ⟨g, h⟩ = 1) ∧ F = Automorphic.ind fun h => (l h : ℂ) - 1}

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
structure Piece (t : K →+* PadicAlgCl p) : Type 1 where
  E : Type
  [fld : Field E]
  [num : NumberField E]
  [alg : Algebra K E]
  t' : E →+* PadicAlgCl p
  lies : t'.comp (algebraMap K E) = t
  u : Pl E
  a : Weil t' →ₜ* (kv u)ˣ
  artin : IsArtinMap t' u a
  ξ : (kv u)ˣ →ₜ* Circle
attribute [instance] Piece.fld Piece.num Piece.alg
def Piece.char {t : K →+* PadicAlgCl p} (P : Piece t) : Weil t → ℂ := induce P.t' t fun w => (P.ξ (P.a w) : ℂ) - 1

variable (K) [AdeleTopologyProperties K]
def St_generators : Prop := ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) d (σ : Weil t → ℂ), Automorphic.IsChar d σ →
  σ ∈ AddSubgroup.closure {F | ∃ y, F = normPow t y ∨ ∃ P : Piece t, IsOfFinOrder P.ξ ∧ F = normPow t y * P.char}
def St_rankOne [AdeleTopologyProperties ℚ] : Prop := ∀ f : Form K, Eigen f → f.n = 1 → (∀ v β a w, EpsilonFactors₂.IsEps v f β a w ↔ β = lr (FunctorialLifts₂.sat f) v ∧ (a, w) = EpsilonFactors₂.epsilonExponentAndRootNumber v f) ∧
  (∀ v a d, Sat v f.φ a → EpsilonFactors₂.Dif d → EpsilonFactors₂.epsilonExponentAndRootNumber v f = (0, a.prod ^ d v)) ∧ ∀ (F F₀ : RealIsobaricSum ℚ) (w : Pl ℚ), Has F (inductionToRat (FunctorialLifts₂.sat f)) → Has F₀ (inductionToRat (ch 1 : Sys K)) →
    ∏ᶠ v ∈ {v : Pl K | v.under (𝓞 ℚ) = w}, (EpsilonFactors₂.epsilonExponentAndRootNumber v f).2 = EpsilonFactors₂.root F w / EpsilonFactors₂.root F₀ w
def St_tate : Prop := ∀ (v : Pl K) (ξ : (kv v)ˣ →ₜ* Circle), (∃! z, IsTate ξ z) ∧ ∀ z, IsTate ξ z → (ξ = 1 → z = 1) ∧
  (∀ χ h, IsChar χ → (∀ x, cu χ v x = ξ x) → (z : ℂ) = (EpsilonFactors₂.epsilonExponentAndRootNumber v ⟨1, one_pos, fun g => χ (GeneralLinearGroup.det g), h⟩).2) ∧
  ∃ k : ℤ, ∀ (y : ℝ) (ξ' : (kv v)ˣ →ₜ* Circle) z', (∀ x, (ξ' x : ℂ) = ξ x * (‖x.val‖ : ℂ) ^ (y * I)) → IsTate ξ' z' → (z' : ℂ) = qs v (y * I) ^ k * z
def St_isolated : Prop := GoodField K → Always K fun R _ t v => Depends K R → ∀ (P : Piece t) z, IsOfFinOrder P.ξ → IsTate P.ξ z →
  ∃ Y γ Y₀ γ₀, Has Y γ ∧ Has Y₀ γ₀ ∧ onWeil t (R t γ - R t γ₀) = P.char ∧ plain v Y = z * plain v Y₀
def St_hom : Prop := GoodField K → Always K fun R _ t v => Depends K R → ∃ e : AddChar (Weil t → ℂ) Circle,
  e 1 = 1 ∧ (∀ Y γ, Has Y γ → (e (onWeil t (R t γ)) : ℂ) = plain v Y) ∧ ∀ P : Piece t, IsTate P.ξ (e P.char)
def St_end : Prop := ∀ R : Family, Laws R → (∀ (E : Type) [Field E] [NumberField E] [AdeleTopologyProperties E], GoodField E → Inputs E R) → EndConstants

end GeneralLinearForms.Deligne
