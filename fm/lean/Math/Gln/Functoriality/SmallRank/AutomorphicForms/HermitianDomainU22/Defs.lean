import Mathlib
import Gln.ForMathlib.Compatibility.Statements
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
abbrev RankFourIndex : Type := Fin 2 ⊕ Fin 2
def Sfm (A : Type) [CommRing A] : Matrix RankFourIndex RankFourIndex A := fromBlocks 0 1 1 0
def majorantMatrix₂ (z : Matrix RankFourIndex (Fin 2) ℂ) : Matrix RankFourIndex RankFourIndex ℂ :=
  Sfm ℂ - (2 : ℂ) • (Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ)
def majorantNormSq₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (v : RankFourIndex → ℂ) : ℝ := (star v ⬝ᵥ (majorantMatrix₂ z *ᵥ v)).re
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
def cmConj : F →+* F := (IsCMField.complexConj F : F ≃ₐ[maximalRealSubfield F] F).toRingEquiv.toRingHom
abbrev Frame₃ : Type := InfinitePlace F → Matrix RankFourIndex (Fin 2) ℂ
abbrev PlacewiseMatrixTwo : Type := InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ
def IsUni {F : Type} [Field F] [NumberField F] [IsCMField F] (g : GL RankFourIndex F) : Prop :=
  (g.val.map (cmConj F))ᵀ * Sfm F * g.val = Sfm F
variable {F}
def IsNeg (Z : Frame₃ F) : Prop := ∀ w, (-((Z w)ᴴ * Sfm ℂ * Z w)).PosDef
def actF (g : Matrix RankFourIndex RankFourIndex F) (Z : Frame₃ F) : Frame₃ F := fun w => g.map w.embedding * Z w
def changeFrame₃ (Z : Frame₃ F) (h : PlacewiseMatrixTwo F) : Frame₃ F := fun w => Z w * h w
def detProd (h : PlacewiseMatrixTwo F) : ℂ := ∏ w, (h w).det
def standardFrame₂ (ζ : PlacewiseMatrixTwo F) : Frame₃ F := fun w => fromRows (ζ w) 1
def petF (Z : Frame₃ F) : ℝ := ∏ w, (-((Z w)ᴴ * Sfm ℂ * Z w)).det.re
def nrmF (Z : Frame₃ F) (v : RankFourIndex → F) : ℝ := ∏ w : InfinitePlace F, majorantNormSq₂ (Z w) fun i => w.embedding (v i)
structure Arith (Γ : Subgroup (GL RankFourIndex F)) (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (n : ℕ) : Prop where
  uni : ∀ γ ∈ Γ, IsUni γ
  fg : Λ.FG
  span : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤
  ten : 10 ≤ n
  lev : ∀ γ ∈ Γ, ∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = n • v'
  cong : ∃ m : ℕ, 0 < m ∧ ∀ γ : GL RankFourIndex F, IsUni γ → (∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = m • v') → γ ∈ Γ
structure IsHermitianModularForm (Γ : Subgroup (GL RankFourIndex F)) (k : ℕ) (f : Frame₃ F → ℂ) : Prop where
  hol : DifferentiableOn ℂ f {Z | IsNeg Z}
  hom : ∀ Z h, IsNeg Z → detProd h ≠ 0 → detProd h ^ k * f (changeFrame₃ Z h) = f Z
  inv : ∀ γ ∈ Γ, ∀ Z, IsNeg Z → f (actF γ.val Z) = f Z
def spanL (L : Matrix RankFourIndex (Fin 2) F) : Submodule F (RankFourIndex → F) := LinearMap.range L.mulVecLin
def IsSemi (L : Matrix RankFourIndex (Fin 2) F) : Prop := Function.Injective L.mulVec ∧
  ∀ w : InfinitePlace F, ((L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding).PosSemidef
def planeRadical₂ (L : Matrix RankFourIndex (Fin 2) F) : Submodule F (RankFourIndex → F) :=
  (LinearMap.ker ((L.map (cmConj F))ᵀ * Sfm F * L).mulVecLin).map L.mulVecLin
def planeFramePairing₂ (L : Matrix RankFourIndex (Fin 2) F) (Z : Frame₃ F) : ℂ := ∏ w : InfinitePlace F, (fromCols (L.map w.embedding) (Z w)).det
def subspaceStabilizer (Γ : Subgroup (GL RankFourIndex F)) (W : Submodule F (RankFourIndex → F)) : Subgroup Γ where
  carrier := {γ | ∀ v, γ.1.val *ᵥ v ∈ W ↔ v ∈ W}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb v => by
    have : (a * b).1.val *ᵥ v = a.1.val *ᵥ (b.1.val *ᵥ v) := by simp
    rw [this, ha, hb]
  inv_mem' := fun {a} ha v => by
    have : a.1.val *ᵥ ((a⁻¹).1.val *ᵥ v) = v := by simp [← Units.val_mul]
    rw [← ha, this]
def poincareEisenstein (Γ : Subgroup (GL RankFourIndex F)) (L : Matrix RankFourIndex (Fin 2) F) (k : ℕ) (Z : Frame₃ F) : ℂ :=
  ∑' q : Γ ⧸ subspaceStabilizer Γ (spanL L), ((planeFramePairing₂ (q.out.1.val * L) Z) ^ k)⁻¹
def IsWt (k : ℕ) : Prop := Even k ∧ 12 < k
def InDom (ζ : PlacewiseMatrixTwo F) : Prop := ∀ w, (-(ζ w + (ζ w)ᴴ)).PosDef
structure IsKlingenStandardSeq (ζ : ℕ → PlacewiseMatrixTwo F) (z : InfinitePlace F → ℂ) : Prop where
  dom : ∀ m, InDom (ζ m)
  neg : ∀ w, (z w).re < 0
  lim : ∀ w, Tendsto (fun m => ζ m w 1 1) atTop (𝓝 (z w))
  bdd : ∃ C : ℝ, ∀ m w, ‖ζ m w 0 1‖ ≤ C ∧ ‖ζ m w 1 0‖ ≤ C ∧ |(ζ m w 0 0).im| ≤ C
  top : ∀ w, Tendsto (fun m => (ζ m w 0 0).re) atTop atBot
structure IsSiegelStandardSeq (ζ : ℕ → PlacewiseMatrixTwo F) : Prop where
  dom : ∀ m, InDom (ζ m)
  bdd : ∃ C : ℝ, ∀ m w i j, ‖(ζ m w - (ζ m w)ᴴ) i j‖ ≤ C
  top : ∀ (w) (R : ℝ), ∀ᶠ m in atTop, (-(ζ m w + (ζ m w)ᴴ) - (R : ℂ) • 1).PosDef
abbrev BoundaryDatum (F : Type) [Field F] [NumberField F] : Type := Option (InfinitePlace F → ℂ)
def IsStandardSeq (ζ : ℕ → PlacewiseMatrixTwo F) : BoundaryDatum F → Prop
  | some z => IsKlingenStandardSeq ζ z
  | none => IsSiegelStandardSeq ζ
def standardIsotropicSubspace₂ (F : Type) [Field F] (one : Bool) : Submodule F (RankFourIndex → F) :=
  Submodule.span F (if one then {Pi.single (Sum.inl 0) 1} else {Pi.single (Sum.inl 0) 1, Pi.single (Sum.inl 1) 1})
def cuspSubspace₂ (g : GL RankFourIndex F) (one : Bool) : Submodule F (RankFourIndex → F) := (standardIsotropicSubspace₂ F one).map g.val.mulVecLin
def wtW (one : Bool) : RankFourIndex → ℤ
  | Sum.inl i => if one ∧ i = 1 then 0 else 1
  | Sum.inr i => if one ∧ i = 1 then 0 else -1
structure IsSieg (Γ : Subgroup (GL RankFourIndex F)) (G₀ : Finset (GL RankFourIndex F)) (𝔖 : Set (PlacewiseMatrixTwo F)) : Prop where
  uni : ∀ g ∈ G₀, IsUni g
  dom : ∀ ζ ∈ 𝔖, InDom ζ
  cov : ∀ Z, IsNeg Z → ∃ γ ∈ Γ, ∃ g ∈ G₀, ∃ ζ ∈ 𝔖, ∃ h, detProd h ≠ 0 ∧ actF γ.val Z = changeFrame₃ (actF g.val (standardFrame₂ ζ)) h
  sub : ∀ ζ : ℕ → PlacewiseMatrixTwo F, (∀ m, ζ m ∈ 𝔖) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ((∃ ζ₀, InDom ζ₀ ∧ Tendsto (ζ ∘ φ) atTop (𝓝 ζ₀)) ∨ ∃ δ, IsStandardSeq (ζ ∘ φ) δ)
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def complexFrameAction₂ (M : InfinitePlace F → Matrix RankFourIndex RankFourIndex ℂ) (Z : Frame₃ F) : Frame₃ F := fun w => M w * Z w
def unipotentAtPlaces (E : Matrix RankFourIndex RankFourIndex F) (s : ℂ) : InfinitePlace F → Matrix RankFourIndex RankFourIndex ℂ :=
  fun w => 1 + s • E.map w.embedding
def HasModerateGrowth₂ (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (k : ℕ) (f : Frame₃ F → ℂ) : Prop :=
  ∃ C c : ℝ, ∀ Z, IsNeg Z → ∀ H : ℝ, 1 ≤ H → (∀ v ∈ Λ, v ≠ 0 → 1 ≤ H * nrmF Z v) →
    ‖f Z‖ ^ 2 * petF Z ^ k ≤ C * H ^ c
def IsMon (E : Matrix RankFourIndex RankFourIndex F) : Prop :=
  E ≠ 0 ∧ E * E = 0 ∧ ∀ s : ℂ, 0 ≤ s.im → ∀ Z, IsNeg Z → IsNeg (complexFrameAction₂ (unipotentAtPlaces E s) Z)
def VanishesAtCusps (Γ : Subgroup (GL RankFourIndex F)) (k : ℕ) (f : Frame₃ F → ℂ) : Prop :=
  ∀ E : Matrix RankFourIndex RankFourIndex F, IsMon E → (∃ γ ∈ Γ, γ.val = 1 + E) → ∀ Z, IsNeg Z →
    Tendsto (fun y : ℝ => ‖f (complexFrameAction₂ (unipotentAtPlaces E (y * Complex.I)) Z)‖ ^ 2 * petF (complexFrameAction₂ (unipotentAtPlaces E (y * Complex.I)) Z) ^ k)
      atTop (𝓝 0)
def leviMatrix₂ (g : GL RankFourIndex F) (one : Bool) (T : ℕ) : Matrix RankFourIndex RankFourIndex F :=
  g.val * diagonal (fun i => (T : F) ^ wtW one i) * g⁻¹.val
structure IsArc (Zf : ℂ → Frame₃ F) (c : ℝ) (T : Matrix RankFourIndex RankFourIndex F) : Prop where
  hol : DifferentiableOn ℂ Zf {u | c < u.im}
  neg : ∀ u, c < u.im → IsNeg (Zf u)
  mon : ∀ u, c < u.im → ∃ h, detProd h ≠ 0 ∧ Zf (u + 1) = changeFrame₃ (actF T (Zf u)) h

def TSiegA (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∃ G₀ 𝔖, IsSieg Γ G₀ 𝔖
def EisensteinModerateGrowth₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  TSiegA F → ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    IsHermitianModularForm Γ k (poincareEisenstein Γ L k) ∧ HasModerateGrowth₂ Λ k (poincareEisenstein Γ L k)
def EisensteinStandardLimits (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k → ∀ g : GL RankFourIndex F, IsUni g →
    ∃ ℓ : BoundaryDatum F → ℂ, (∀ ζ δ, IsStandardSeq ζ δ → Tendsto (fun m => poincareEisenstein Γ L k (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 (ℓ δ))) ∧
      ∀ δ, ℓ δ ≠ 0 → ∃ γ ∈ Γ, cuspSubspace₂ g δ.isSome ≤ planeRadical₂ (γ.val * L)
def BoundaryNonvanishing₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ g : GL RankFourIndex F, IsUni g → ∀ δ : BoundaryDatum F,
    (∀ z, δ = some z → ∀ w, (z w).re < 0) →
    ∃ L, IsSemi L ∧ planeRadical₂ L = cuspSubspace₂ g δ.isSome ∧ ∃ k₀, ∀ k, k₀ ≤ k → IsWt k → ∀ ζ, IsStandardSeq ζ δ →
      ¬ Tendsto (fun m => poincareEisenstein Γ L k (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 0)
def InteriorNonvanishingSeparation₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ Z, IsNeg Z →
    (∃ L, IsSemi L ∧ ∃ k₀, ∀ k, k₀ ≤ k → IsWt k → poincareEisenstein Γ L k Z ≠ 0) ∧
    ∀ Z', IsNeg Z' → (¬ ∃ γ ∈ Γ, ∃ h, detProd h ≠ 0 ∧ Z' = changeFrame₃ (actF γ.val Z) h) →
      ∃ L L', IsSemi L ∧ IsSemi L' ∧ ∃ k₀, ∀ k, k₀ ≤ k → IsWt k →
        poincareEisenstein Γ L k Z * poincareEisenstein Γ L' k Z' ≠ poincareEisenstein Γ L k Z' * poincareEisenstein Γ L' k Z
def BasePointFreeBound (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  TSiegA F → ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n →
    ∃ (N K : ℕ) (L : Fin N → Matrix RankFourIndex (Fin 2) F) (k : Fin N → ℕ) (c : ℝ), 0 < c ∧ (∀ j, IsSemi (L j)) ∧
      (∀ j, IsWt (k j) ∧ k j ∣ K) ∧ ∀ Z, IsNeg Z →
        c ≤ ∑ j, ‖poincareEisenstein Γ (L j) (k j) Z‖ ^ (2 * (K / k j)) * petF Z ^ K
def FreeProperlyDiscontinuous (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n →
    (∀ γ ∈ Γ, ∀ Z, IsNeg Z → ∀ h, actF γ.val Z = changeFrame₃ Z h → γ = 1) ∧
    ∀ Z, IsNeg Z → ∃ U ∈ 𝓝 Z, ∀ γ ∈ Γ, ∀ Z' ∈ U, IsNeg Z' → ∀ Z'' ∈ U, ∀ h, actF γ.val Z' = changeFrame₃ Z'' h → γ = 1
def THtInf (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ (Z : ℕ → Frame₃ F) (v : ℕ → RankFourIndex → F),
    (∀ m, IsNeg (Z m)) → (∀ m, v m ∈ Λ ∧ v m ≠ 0) → Tendsto (fun m => nrmF (Z m) (v m)) atTop (𝓝 0) →
    ¬ ∃ (γ : ℕ → Γ) (h : ℕ → PlacewiseMatrixTwo F) (Z₀ : Frame₃ F), IsNeg Z₀ ∧ (∀ m, detProd (h m) ≠ 0) ∧
      Tendsto (fun m => changeFrame₃ (actF (γ m).1.val (Z m)) (h m)) atTop (𝓝 Z₀)
def TStdShort (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (ζ : ℕ → PlacewiseMatrixTwo F) δ, Λ.FG → IsStandardSeq ζ δ →
    (∀ v ∈ standardIsotropicSubspace₂ F δ.isSome, Tendsto (fun m => nrmF (standardFrame₂ (ζ m)) v) atTop (𝓝 0)) ∧
    ∃ c > 0, ∀ᶠ m in atTop, ∀ v ∈ Λ, v ∉ standardIsotropicSubspace₂ F δ.isSome → c ≤ nrmF (standardFrame₂ (ζ m)) v
def TStdStab (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (ζ : ℕ → PlacewiseMatrixTwo F) δ, IsStandardSeq ζ δ →
    (∀ p : GL RankFourIndex F, IsUni p → (∀ v, p.val *ᵥ v ∈ standardIsotropicSubspace₂ F δ.isSome ↔ v ∈ standardIsotropicSubspace₂ F δ.isSome) →
      ∃ (ζ' : ℕ → PlacewiseMatrixTwo F) (δ' : BoundaryDatum F) (h : ℕ → PlacewiseMatrixTwo F), IsStandardSeq ζ' δ' ∧ δ'.isSome = δ.isSome ∧ (∀ m, detProd (h m) ≠ 0) ∧
        ∀ m, actF p.val (standardFrame₂ (ζ m)) = changeFrame₃ (standardFrame₂ (ζ' m)) (h m)) ∧
    ∀ (t : ℕ → ℝ) (a b : ℝ), 0 < a → (∀ m, a ≤ t m ∧ t m ≤ b) →
      ∃ (ζ' : ℕ → PlacewiseMatrixTwo F) (h : ℕ → PlacewiseMatrixTwo F), IsStandardSeq ζ' δ ∧ (∀ m, detProd (h m) ≠ 0) ∧
        ∀ m, complexFrameAction₂ (fun _ => diagonal fun i => ((t m : ℂ) ^ wtW δ.isSome i)) (standardFrame₂ (ζ m)) = changeFrame₃ (standardFrame₂ (ζ' m)) (h m)
def MajorantGrowthAlongDisc (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ N : ℕ, ∀ (Zf : ℂ → Frame₃ F) (c : ℝ), DifferentiableOn ℂ Zf {u | c < u.im} → (∀ u, c < u.im → IsNeg (Zf u)) →
    ∀ u₀ : ℂ, c + 1 ≤ u₀.im → ∃ C > 0, ∀ u : ℂ, u₀.im ≤ u.im → |u.re - u₀.re| ≤ 1 → ∀ v : RankFourIndex → F,
      C⁻¹ * (u.im - c) ^ (-(N : ℤ)) * nrmF (Zf u₀) v ≤ nrmF (Zf u) v ∧
        nrmF (Zf u) v ≤ C * (u.im - c) ^ N * nrmF (Zf u₀) v
def DiscMonodromyDichotomy₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (γ : Γ),
    IsArc Zf c γ.1.val →
    (γ = 1 → ∃ (Z₀ : Frame₃ F) (h : ℂ → PlacewiseMatrixTwo F), IsNeg Z₀ ∧ (∀ u, detProd (h u) ≠ 0) ∧
      Tendsto (fun u => changeFrame₃ (Zf u) (h u)) (Filter.comap Complex.im atTop) (𝓝 Z₀)) ∧
    (γ ≠ 1 → IsMon (γ.1.val - 1) ∧ ∀ u : ℂ, c + 1 ≤ u.im → ∀ w (v : RankFourIndex → ℂ),
      majorantNormSq₂ (Zf u w) ((γ.1.val - 1).map w.embedding *ᵥ v) ≤ (C₀ / (u.im - c)) ^ 2 * majorantNormSq₂ (Zf u w) v)
def TDecay : Prop := ∀ (ψ : ℂ → ℂ) (Y M : ℝ), 0 < Y → (∀ w, ψ (w + 1) = ψ w) →
  DifferentiableOn ℂ ψ {w | -Y < w.im} → ContinuousOn ψ {w | -Y ≤ w.im} → (∀ w, w.im = -Y → ‖ψ w‖ ≤ M) →
  Tendsto ψ (Filter.comap Complex.im atTop) (𝓝 0) →
  ∀ w, -Y ≤ w.im → ‖ψ w‖ ≤ M * Real.exp (-2 * Real.pi * (w.im + Y))
def TDecArc (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∃ c₁ > 0, ∀ k f, IsHermitianModularForm Γ k f → HasModerateGrowth₂ Λ k f → VanishesAtCusps Γ k f →
    ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL RankFourIndex F) (one : Bool) (T : ℕ), IsUni g → 1 ≤ T →
      (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace₂ g one) →
      ∃ C c' y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 →
        ‖f (actF (leviMatrix₂ g one T) (Zf u))‖ ^ 2 * petF (Zf u) ^ k ≤
          C * u.im ^ c' * Real.exp (-c₁ * (T : ℝ) ^ 2 * u.im)
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def HasBoundaryValuesOnFrames (f : Frame₃ F → ℂ) : Prop := ∀ g : GL RankFourIndex F, IsUni g → ∃ v : BoundaryDatum F → ℂ,
  DifferentiableOn ℂ (fun z => v (some z)) {z | ∀ w, (z w).re < 0} ∧
  ∀ ζ δ, IsStandardSeq ζ δ → Tendsto (fun m => f (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 (v δ))
def IsCuspR (f : Frame₃ F → ℂ) : Prop := ∀ g : GL RankFourIndex F, IsUni g →
  ∀ ζ δ, IsStandardSeq ζ δ → Tendsto (fun m => f (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 0)
def NoLimR (Γ : Subgroup (GL RankFourIndex F)) (Z : ℕ → Frame₃ F) : Prop := ∀ (Z₀ : Frame₃ F) (φ : ℕ → ℕ) (γ : ℕ → GL RankFourIndex F)
  (h : ℕ → PlacewiseMatrixTwo F), IsNeg Z₀ → StrictMono φ → (∀ m, γ m ∈ Γ) → (∀ m, detProd (h m) ≠ 0) →
  ¬ Tendsto (fun m => changeFrame₃ (actF (γ m).val (Z (φ m))) (h m)) atTop (𝓝 Z₀)
structure IsBoundedBelowFormFamily (Γ : Subgroup (GL RankFourIndex F)) (k : ℕ) {M : ℕ} (f : Fin M → Frame₃ F → ℂ) : Prop where
  mf : ∀ i, IsHermitianModularForm Γ k (f i)
  mod : ∃ Λ : Submodule (𝓞 F) (RankFourIndex → F), Λ.FG ∧ Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤ ∧ ∀ i, HasModerateGrowth₂ Λ k (f i)
  bv : ∀ i, HasBoundaryValuesOnFrames (f i)
  int : ∀ Z, IsNeg Z → ∃ i, f i Z ≠ 0
  boundary₂ : ∀ g : GL RankFourIndex F, IsUni g → ∀ ζ δ, IsStandardSeq ζ δ →
    ∃ i, ¬ Tendsto (fun m => f i (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 0)
  low : ∃ c : ℝ, 0 < c ∧ ∀ Z, IsNeg Z → ∃ i, c ≤ ‖f i Z‖ ^ 2 * petF Z ^ k
def familySup {M : ℕ} (f : Fin M → Frame₃ F → ℂ) (Z : Frame₃ F) : ℝ := ⨆ i, ‖f i Z‖
def SeriesBoundaryValues₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    HasBoundaryValuesOnFrames (poincareEisenstein Γ L k) ∧ ∀ g : GL RankFourIndex F, IsUni g → ∀ ζ δ, IsStandardSeq ζ δ →
      ¬ Tendsto (fun m => poincareEisenstein Γ L k (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 0) →
      ∃ γ ∈ Γ, (cuspSubspace₂ g δ.isSome).map γ.val.mulVecLin ≤ planeRadical₂ L
def StandardSequencePropertiesOver (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  (∀ ζ : PlacewiseMatrixTwo F, InDom ζ → ∀ g : GL RankFourIndex F, IsUni g → IsNeg (actF g.val (standardFrame₂ ζ))) ∧
  (∀ (Z : Frame₃ F) (g : GL RankFourIndex F), IsUni g → IsNeg Z → IsNeg (actF g.val Z)) ∧
  (∀ (Z : Frame₃ F) (h : PlacewiseMatrixTwo F), detProd h ≠ 0 → IsNeg Z → IsNeg (changeFrame₃ Z h)) ∧
  (∀ (g g' : GL RankFourIndex F) ζ δ, IsUni g → IsUni g' → IsStandardSeq ζ δ → cuspSubspace₂ g' δ.isSome = cuspSubspace₂ g δ.isSome →
    ∃ (ζ' : ℕ → PlacewiseMatrixTwo F) (δ' : BoundaryDatum F) (h : ℕ → PlacewiseMatrixTwo F), δ'.isSome = δ.isSome ∧ IsStandardSeq ζ' δ' ∧
      ∀ m, detProd (h m) ≠ 0 ∧ actF g.val (standardFrame₂ (ζ m)) = changeFrame₃ (actF g'.val (standardFrame₂ (ζ' m))) (h m)) ∧
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n (g : GL RankFourIndex F) ζ δ, Arith Γ Λ n → IsUni g → IsStandardSeq ζ δ →
    NoLimR Γ fun m => actF g.val (standardFrame₂ (ζ m))
def TNz (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ g : GL RankFourIndex F, IsUni g →
  ∀ ζ δ, IsStandardSeq ζ δ → ∃ L k₀, IsSemi L ∧ planeRadical₂ L = cuspSubspace₂ g δ.isSome ∧ ∀ k, k₀ ≤ k → IsWt k →
    ¬ Tendsto (fun m => poincareEisenstein Γ L k (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 0)
def ExistsSeriesProductFamily₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  TSiegA F → ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ K₀ : ℕ, 0 < K₀ →
    ∃ (M K : ℕ) (L : Fin M → Matrix RankFourIndex (Fin 2) F) (k : Fin M → ℕ), 0 < K ∧ K₀ ∣ K ∧ (∀ i, IsSemi (L i) ∧ IsWt (k i) ∧ k i ∣ K) ∧
      IsBoundedBelowFormFamily Γ K fun i Z => poincareEisenstein Γ (L i) (k i) Z ^ (K / k i)
def TArc (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  TSiegA F → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (Γ Γ' : Subgroup (GL RankFourIndex F)) Λ n Λ' n',
  Arith Γ Λ n → Arith Γ' Λ' n' → Γ' ≤ Γ → ∀ (g : GL RankFourIndex F) (one : Bool) (T : ℕ) (p N : ℝ), IsUni g → 0 < T → 0 < p →
  N * p < c₀ * T ^ 2 → ∀ (k e m M : ℕ) (s : Fin M → Frame₃ F → ℂ) (f : Frame₃ F → ℂ) (L : Matrix RankFourIndex (Fin 2) F),
  IsBoundedBelowFormFamily Γ k s → IsHermitianModularForm Γ (k * e) f → IsCuspR f → (∃ C : ℝ, ∀ Z, IsNeg Z → ‖f Z‖ ≤ C * familySup s Z ^ e) →
  (∀ γ ∈ Γ', ∀ Z, IsNeg Z → f (actF (leviMatrix₂ g one T) (actF γ.val Z)) = f (actF (leviMatrix₂ g one T) Z)) →
  IsSemi L → planeRadical₂ L = cuspSubspace₂ g one → IsWt (k * m) →
  ∀ (Z : ℂ → Frame₃ F) (γ : GL RankFourIndex F) (x : ℕ → ℂ) (ε B : ℝ), DifferentiableOn ℂ Z {v | 0 < v.im} →
  (∀ v : ℂ, 0 < v.im → IsNeg (Z v)) → γ ∈ Γ →
  (∀ v : ℂ, 0 < v.im → ∃ h, detProd h ≠ 0 ∧ Z (v + p) = changeFrame₃ (actF γ.val (Z v)) h) →
  (∀ i, 0 < (x i).im ∧ |(x i).re| ≤ B) → Tendsto (fun i => (x i).im) atTop atTop → NoLimR Γ (fun i => Z (x i)) →
  0 < ε → (∀ i, ε * familySup s (Z (x i)) ^ m ≤ ‖poincareEisenstein Γ' L (k * m) (Z (x i))‖) →
  ∃ C : ℝ, ∀ i, ‖f (actF (leviMatrix₂ g one T) (Z (x i)))‖ ≤ C * Real.exp (-N * (x i).im) * familySup s (Z (x i)) ^ e
def WittIsotropicSubspaceIsCusp₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (one : Bool) (W : Submodule F (RankFourIndex → F)), Module.finrank F W = (if one then 1 else 2) →
    (∀ v ∈ W, ∀ v' ∈ W, (fun i => cmConj F (v i)) ⬝ᵥ (Sfm F *ᵥ v') = 0) → ∃ g : GL RankFourIndex F, IsUni g ∧ cuspSubspace₂ g one = W
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantStandardSequence

def quadFormTwo (Q : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) : ℝ := (star x ⬝ᵥ (Q *ᵥ x)).re

theorem splitForm_mul_fromRows₄ {n : Type} (A B : Matrix (Fin 2) n ℂ) :
    Sfm ℂ * fromRows A B = fromRows B A := by
  unfold Sfm
  rw [fromBlocks_mul_fromRows]
  simp

theorem frame_form (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (fromRows A B)ᴴ * Sfm ℂ * fromRows A B = Aᴴ * B + Bᴴ * A := by
  rw [Matrix.mul_assoc, splitForm_mul_fromRows₄, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

theorem std_form (ζ : Matrix (Fin 2) (Fin 2) ℂ) :
    (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * Sfm ℂ * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ) = ζ + ζᴴ := by
  rw [frame_form]; simp [add_comm]

theorem quad_expand (A B : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ ((Aᴴ * B + Bᴴ * A) *ᵥ x) = star (A *ᵥ x) ⬝ᵥ (B *ᵥ x) + star (B *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star x) Aᴴ,
    dotProduct_mulVec (star x) Bᴴ, star_mulVec, star_mulVec]

theorem neg_low_det (Z : Matrix RankFourIndex (Fin 2) ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) : Z.toRows₂.det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hZ.dotProduct_mulVec_pos hx
  have hZe : Z = fromRows Z.toRows₁ Z.toRows₂ := (fromRows_toRows Z).symm
  rw [hZe, frame_form, neg_mulVec, dotProduct_neg, quad_expand, hz] at h1
  simp at h1

theorem inj_of_det {n : Type} [Fintype n] [DecidableEq n] (h : Matrix n n ℂ) (hd : h.det ≠ 0) :
    Function.Injective h.mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det h).mpr (isUnit_iff_ne_zero.mpr hd))

theorem chg_neg (Z : Matrix RankFourIndex (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ) (hd : h.det ≠ 0)
    (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) : (-((Z * h)ᴴ * Sfm ℂ * (Z * h))).PosDef := by
  have := hZ.conjTranspose_mul_mul_same (inj_of_det h hd)
  have e : -((Z * h)ᴴ * Sfm ℂ * (Z * h)) = hᴴ * -(Zᴴ * Sfm ℂ * Z) * h := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rwa [e]

theorem frame_split (Z : Matrix RankFourIndex (Fin 2) ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) :
    Z = fromRows (Z.toRows₁ * Z.toRows₂⁻¹) (1 : Matrix (Fin 2) (Fin 2) ℂ) * Z.toRows₂ ∧
      (-((Z.toRows₁ * Z.toRows₂⁻¹) + (Z.toRows₁ * Z.toRows₂⁻¹)ᴴ)).PosDef := by
  have hd := neg_low_det Z hZ
  have hu : IsUnit Z.toRows₂.det := isUnit_iff_ne_zero.mpr hd
  have e1 : Z = fromRows (Z.toRows₁ * Z.toRows₂⁻¹) (1 : Matrix (Fin 2) (Fin 2) ℂ) * Z.toRows₂ := by
    rw [fromRows_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu]
    simp [fromRows_toRows]
  refine ⟨e1, ?_⟩
  have hi : (Z.toRows₂⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv]; simpa using hd
  have h2 := chg_neg Z _ hi hZ
  have e2 : Z * Z.toRows₂⁻¹ = fromRows (Z.toRows₁ * Z.toRows₂⁻¹) (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have e3 := congrArg (· * Z.toRows₂⁻¹) e1
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] at e3
    exact e3
  rw [e2, std_form] at h2
  exact h2

theorem neg_inv_eq (Q : Matrix (Fin 2) (Fin 2) ℂ) (hu : IsUnit Q.det) : (-Q)⁻¹ = -Q⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv _ hu]

theorem star_dotProduct_splitForm_mulVec₂ (a b : Fin 2 → ℂ) :
    star (Sum.elim a b) ⬝ᵥ (Sfm ℂ *ᵥ Sum.elim a b) = star a ⬝ᵥ b + star b ⬝ᵥ a := by
  unfold Sfm
  rw [fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]

theorem majorantNormSq_fromRows_eq_re_add (ζ : Matrix (Fin 2) (Fin 2) ℂ) (hQ : (-(ζ + ζᴴ)).PosDef) (a b : Fin 2 → ℂ) :
    majorantNormSq₂ (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim a b) = (star a ⬝ᵥ b + star b ⬝ᵥ a).re +
      2 * quadFormTwo (-(ζ + ζᴴ))⁻¹ (a + ζᴴ *ᵥ b) := by
  set Q := -(ζ + ζᴴ) with hQd
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have e0 : (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * Sfm ℂ * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ) = -Q := by rw [std_form, hQd, neg_neg]
  have e1 : Sfm ℂ * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ) = fromRows 1 ζ := splitForm_mul_fromRows₄ _ _
  have e2 : (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * Sfm ℂ = fromCols 1 ζᴴ := by
    have hs : (Sfm ℂ : Matrix RankFourIndex RankFourIndex ℂ)ᴴ = Sfm ℂ := by simp [Sfm, fromBlocks_conjTranspose]
    have : ((Sfm ℂ) * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * Sfm ℂ := by
      rw [conjTranspose_mul, hs]
    rw [← this, e1, conjTranspose_fromRows_eq_fromCols_conjTranspose]; simp
  have e3 : fromCols (1 : Matrix (Fin 2) (Fin 2) ℂ) ζᴴ *ᵥ Sum.elim a b = a + ζᴴ *ᵥ b := by
    rw [fromCols_mulVec_sumElim]; simp
  unfold majorantNormSq₂ majorantMatrix₂ quadFormTwo
  rw [e0, neg_inv_eq Q hu]
  set p := a + ζᴴ *ᵥ b with hp
  have e4 : Sfm ℂ * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ) * -Q⁻¹ * (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * Sfm ℂ =
      -((fromCols (1 : Matrix (Fin 2) (Fin 2) ℂ) ζᴴ)ᴴ * Q⁻¹ * fromCols 1 ζᴴ) := by
    rw [Matrix.mul_assoc _ _ (Sfm ℂ), e2, e1, conjTranspose_fromCols_eq_fromRows_conjTranspose]
    simp [fromBlocks_neg]
  rw [e4, sub_mulVec, dotProduct_sub, star_dotProduct_splitForm_mulVec₂, smul_mulVec, dotProduct_smul, neg_mulVec,
    dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, e3, dotProduct_mulVec (star _) _ (Q⁻¹ *ᵥ p),
    ← star_mulVec, e3]
  simp [Complex.sub_re, Complex.add_re]
  ring

theorem majorantNormSq_fromRows_eq₂ (ζ : Matrix (Fin 2) (Fin 2) ℂ) (hQ : (-(ζ + ζᴴ)).PosDef) (a b : Fin 2 → ℂ) :
    majorantNormSq₂ (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim a b) =
      2 * quadFormTwo (-(ζ + ζᴴ))⁻¹ (a - ((1 / 2 : ℂ) • (ζ - ζᴴ)) *ᵥ b) + 1 / 2 * quadFormTwo (-(ζ + ζᴴ)) b := by
  rw [majorantNormSq_fromRows_eq_re_add ζ hQ]
  set Q := -(ζ + ζᴴ) with hQd
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  set X := (1 / 2 : ℂ) • (ζ - ζᴴ) with hX
  set u := a - X *ᵥ b with hud
  set w := Q⁻¹ *ᵥ u with hw
  have hH : Qᴴ = Q := hQ.1.eq
  have hXH : Xᴴ = -X := by
    rw [hX, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    simp only [star_div₀, star_one, star_ofNat]
    ext i j; simp; ring
  have hp : a + ζᴴ *ᵥ b = u - (1 / 2 : ℂ) • (Q *ᵥ b) := by
    rw [hud, hX, hQd, smul_mulVec, sub_mulVec, neg_mulVec, add_mulVec]
    module
  have hq : Q⁻¹ *ᵥ (u - (1 / 2 : ℂ) • (Q *ᵥ b)) = w - (1 / 2 : ℂ) • b := by
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec]
  have hQw : Q *ᵥ w = u := by
    rw [hw, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  have f1 : star (Q *ᵥ b) ⬝ᵥ w = star b ⬝ᵥ u := by
    rw [star_mulVec, hH, ← dotProduct_mulVec, hQw]
  have f2 : star (Q *ᵥ b) ⬝ᵥ b = star b ⬝ᵥ (Q *ᵥ b) := by
    rw [star_mulVec, hH, ← dotProduct_mulVec]
  have f3 : star (X *ᵥ b) ⬝ᵥ b = -(star b ⬝ᵥ (X *ᵥ b)) := by
    rw [star_mulVec, hXH, ← dotProduct_mulVec, neg_mulVec, dotProduct_neg]
  have f4 : star u ⬝ᵥ b + star b ⬝ᵥ u = star a ⬝ᵥ b + star b ⬝ᵥ a := by
    rw [hud, star_sub, sub_dotProduct, dotProduct_sub, f3]; ring
  have hs : star ((1 / 2 : ℂ) • (Q *ᵥ b)) = (1 / 2 : ℂ) • star (Q *ᵥ b) := by
    rw [star_smul]; simp
  have main : star (u - (1 / 2 : ℂ) • (Q *ᵥ b)) ⬝ᵥ (w - (1 / 2 : ℂ) • b) =
      star u ⬝ᵥ w - (1 / 2 : ℂ) * (star u ⬝ᵥ b + star b ⬝ᵥ u) + (1 / 4 : ℂ) * (star b ⬝ᵥ (Q *ᵥ b)) := by
    rw [star_sub, hs, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, f1, f2]
    simp only [smul_eq_mul]
    ring
  unfold quadFormTwo
  rw [hp, hq, main, f4, ← hw]
  generalize star a ⬝ᵥ b + star b ⬝ᵥ a = A
  generalize star u ⬝ᵥ w = B
  generalize star b ⬝ᵥ Q *ᵥ b = C
  simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
  ring

theorem quad_nonneg {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosDef) (x : Fin 2 → ℂ) : 0 ≤ quadFormTwo Q x := by
  by_cases hx : x = 0
  · simp [quadFormTwo, hx]
  · exact (hQ.re_dotProduct_pos hx).le

theorem half_quadFormTwo_le_majorantNormSq (ζ : Matrix (Fin 2) (Fin 2) ℂ) (hQ : (-(ζ + ζᴴ)).PosDef) (a b : Fin 2 → ℂ) :
    1 / 2 * quadFormTwo (-(ζ + ζᴴ)) b ≤ majorantNormSq₂ (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim a b) := by
  rw [majorantNormSq_fromRows_eq₂ ζ hQ]
  have := quad_nonneg hQ.inv (a - ((1 / 2 : ℂ) • (ζ - ζᴴ)) *ᵥ b)
  linarith

theorem majorantNormSq_fromRows_elim_zero (ζ : Matrix (Fin 2) (Fin 2) ℂ) (hQ : (-(ζ + ζᴴ)).PosDef) (a : Fin 2 → ℂ) :
    majorantNormSq₂ (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim a 0) = 2 * quadFormTwo (-(ζ + ζᴴ))⁻¹ a := by
  rw [majorantNormSq_fromRows_eq₂ ζ hQ]
  simp [quadFormTwo]

def euclideanNormSqTwo (x : Fin 2 → ℂ) : ℝ := ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2

theorem quad_two (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) : quadFormTwo M x =
    (star (x 0) * (M 0 0 * x 0 + M 0 1 * x 1) + star (x 1) * (M 1 0 * x 0 + M 1 1 * x 1)).re := by
  simp [quadFormTwo, dotProduct, mulVec, Fin.sum_univ_two]

theorem quad_sub_smul (Q : Matrix (Fin 2) (Fin 2) ℂ) (R : ℝ) (x : Fin 2 → ℂ) :
    quadFormTwo (Q - (R : ℂ) • 1) x = quadFormTwo Q x - R * euclideanNormSqTwo x := by
  rw [quad_two, quad_two, euclideanNormSqTwo, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im]
  ring

theorem quad_ge {Q : Matrix (Fin 2) (Fin 2) ℂ} {R : ℝ} (h : (Q - (R : ℂ) • 1).PosDef) (x : Fin 2 → ℂ) :
    R * euclideanNormSqTwo x ≤ quadFormTwo Q x := by
  have := quad_nonneg h x
  rw [quad_sub_smul] at this
  linarith

theorem quad_herm {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.IsHermitian) (x : Fin 2 → ℂ) : quadFormTwo Q x =
    (Q 0 0).re * ‖x 0‖ ^ 2 + (Q 1 1).re * ‖x 1‖ ^ 2 + 2 * (star (x 0) * Q 0 1 * x 1).re := by
  have h00 := hQ.apply 0 0
  have h11 := hQ.apply 1 1
  have h10 := hQ.apply 0 1
  rw [Complex.star_def, Complex.conj_eq_iff_real] at h00 h11
  obtain ⟨c0, e0⟩ := h00
  obtain ⟨c1, e1⟩ := h11
  rw [quad_two, ← h10, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, e0, e1]
  simp [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im]
  ring

end MajorantStandardSequence
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantFiniteness
open MajorantStandardSequence

def quadFormFour (M : Matrix RankFourIndex RankFourIndex ℂ) (x : RankFourIndex → ℂ) : ℝ := (star x ⬝ᵥ (M *ᵥ x)).re

theorem majorantNormSq_eq_quadFormFour (z : Matrix RankFourIndex (Fin 2) ℂ) (x : RankFourIndex → ℂ) : majorantNormSq₂ z x = quadFormFour (majorantMatrix₂ z) x := rfl

theorem majorantMatrix_mul_right₄ (z : Matrix RankFourIndex (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ) (hd : h.det ≠ 0) :
    majorantMatrix₂ (z * h) = majorantMatrix₂ z := by
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hd
  have hu' : IsUnit hᴴ.det := by
    rw [det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (by simpa using hd)
  have e : (z * h)ᴴ * Sfm ℂ * (z * h) = hᴴ * (zᴴ * Sfm ℂ * z) * h := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  unfold majorantMatrix₂
  rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul]
  congr 2
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu, Matrix.nonsing_inv_mul_cancel_left _ _ hu']

theorem conj_majorantMatrix_unitary_mul (g : Matrix RankFourIndex RankFourIndex ℂ) (z : Matrix RankFourIndex (Fin 2) ℂ) (hg : gᴴ * Sfm ℂ * g = Sfm ℂ) :
    gᴴ * majorantMatrix₂ (g * z) * g = majorantMatrix₂ z := by
  have e : (g * z)ᴴ * Sfm ℂ * (g * z) = zᴴ * Sfm ℂ * z := by
    rw [conjTranspose_mul]
    calc zᴴ * gᴴ * Sfm ℂ * (g * z) = zᴴ * (gᴴ * Sfm ℂ * g) * z := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg]
  unfold majorantMatrix₂
  rw [e, Matrix.mul_sub, Matrix.sub_mul, hg, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  rw [conjTranspose_mul]
  calc gᴴ * (Sfm ℂ * (g * z) * (zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * gᴴ) * Sfm ℂ) * g
      = (gᴴ * Sfm ℂ * g) * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * (gᴴ * Sfm ℂ * g) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hg]

theorem quadFormFour_mulVec (M : Matrix RankFourIndex RankFourIndex ℂ) (g : Matrix RankFourIndex RankFourIndex ℂ) (x : RankFourIndex → ℂ) :
    quadFormFour M (g *ᵥ x) = quadFormFour (gᴴ * M * g) x := by
  unfold quadFormFour
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star x) gᴴ, star_mulVec]

theorem quadFormFour_parallelogram (M : Matrix RankFourIndex RankFourIndex ℂ) (a b : RankFourIndex → ℂ) :
    quadFormFour M (a + b) + quadFormFour M (a - b) = 2 * quadFormFour M a + 2 * quadFormFour M b := by
  unfold quadFormFour
  simp only [star_add, star_sub, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, Complex.add_re, Complex.sub_re]
  ring

theorem quadFormFour_smul (M : Matrix RankFourIndex RankFourIndex ℂ) (t : ℝ) (x : RankFourIndex → ℂ) :
    quadFormFour M ((t : ℂ) • x) = t ^ 2 * quadFormFour M x := by
  unfold quadFormFour
  simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring

theorem majorant_eq_quadFormTwo_add_quadFormTwo (ζ : Matrix (Fin 2) (Fin 2) ℂ) (hQ : (-(ζ + ζᴴ)).PosDef) (b u : Fin 2 → ℂ) :
    majorantNormSq₂ (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim ((-(ζ + ζᴴ)) *ᵥ u - ζᴴ *ᵥ b) b) =
      quadFormTwo (-(ζ + ζᴴ)) (b + u) + quadFormTwo (-(ζ + ζᴴ)) u := by
  rw [majorantNormSq_fromRows_eq_re_add ζ hQ]
  set Y := -(ζ + ζᴴ) with hY
  have hh : Yᴴ = Y := hQ.isHermitian
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have e1 : Y *ᵥ u - ζᴴ *ᵥ b + ζᴴ *ᵥ b = Y *ᵥ u := by abel
  have e2 : quadFormTwo Y⁻¹ (Y *ᵥ u) = quadFormTwo Y u := by
    unfold quadFormTwo
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec, star_mulVec, hh, ← dotProduct_mulVec]
  have e3 : star b ⬝ᵥ (ζᴴ *ᵥ b) + star (ζᴴ *ᵥ b) ⬝ᵥ b = -(star b ⬝ᵥ (Y *ᵥ b)) := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, hY, neg_mulVec, dotProduct_neg,
      neg_neg, add_mulVec, dotProduct_add, add_comm]
  have e4 : star (Y *ᵥ u) ⬝ᵥ b = star u ⬝ᵥ (Y *ᵥ b) := by
    rw [star_mulVec, hh, ← dotProduct_mulVec]
  rw [e1, e2]
  unfold quadFormTwo
  simp only [star_sub, sub_dotProduct, dotProduct_sub, star_add, add_dotProduct, dotProduct_add,
    mulVec_add, e4, Complex.add_re, Complex.sub_re]
  have e5 := congrArg Complex.re e3
  simp only [Complex.add_re, Complex.neg_re] at e5
  linarith

theorem quadFormTwo_nonneg {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.PosDef) (x : Fin 2 → ℂ) : 0 ≤ quadFormTwo Y x := by
  by_cases hx : x = 0
  · simp [hx, quadFormTwo]
  · exact (Complex.pos_iff.mp (hY.dotProduct_mulVec_pos hx)).1.le

theorem quadFormTwo_pos {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.PosDef) {x : Fin 2 → ℂ} (hx : x ≠ 0) :
    0 < quadFormTwo Y x := (Complex.pos_iff.mp (hY.dotProduct_mulVec_pos hx)).1

theorem majorantNormSq_pos₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) {x : RankFourIndex → ℂ} (hx : x ≠ 0) :
    0 < majorantNormSq₂ z x := by
  obtain ⟨e1, hY⟩ := frame_split z hz
  have hd := neg_low_det z hz
  set ζ := z.toRows₁ * z.toRows₂⁻¹ with hζ
  have hm : majorantNormSq₂ z x = majorantNormSq₂ (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)) x := by
    unfold majorantNormSq₂
    rw [show majorantMatrix₂ z = majorantMatrix₂ (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)) by
      conv_lhs => rw [e1]
      exact majorantMatrix_mul_right₄ _ _ hd]
  set Y := -(ζ + ζᴴ) with hYd
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit
  set a : Fin 2 → ℂ := fun i => x (Sum.inl i) with ha
  set b : Fin 2 → ℂ := fun i => x (Sum.inr i) with hb
  have hxe : x = Sum.elim a b := by
    funext i; cases i <;> rfl
  set u := Y⁻¹ *ᵥ (a + ζᴴ *ᵥ b) with hu'
  have hau : a = Y *ᵥ u - ζᴴ *ᵥ b := by
    rw [hu', mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]; abel
  rw [hm, hxe, hau, hYd, majorant_eq_quadFormTwo_add_quadFormTwo ζ hY b u, ← hYd]
  by_cases h0 : u = 0
  · have hb0 : b ≠ 0 := by
      intro hb0
      apply hx
      have : a = 0 := by rw [hau, h0, hb0]; simp
      rw [hxe, this, hb0]
      funext i; cases i <;> rfl
    have := quadFormTwo_pos hY (x := b + u) (by simpa [h0] using hb0)
    have := quadFormTwo_nonneg hY u
    linarith
  · have := quadFormTwo_pos hY h0
    have := quadFormTwo_nonneg hY (b + u)
    linarith

theorem majorantNormSq_nonneg₃ (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (x : RankFourIndex → ℂ) :
    0 ≤ majorantNormSq₂ z x := by
  by_cases hx : x = 0
  · simp [hx, majorantNormSq₂]
  · exact (majorantNormSq_pos₂ z hz hx).le

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem uni_place {g : GL RankFourIndex F} (hg : IsUni g) (w : InfinitePlace F) :
    (g.val.map w.embedding)ᴴ * Sfm ℂ * g.val.map w.embedding = Sfm ℂ := by
  have hS : (Sfm F).map w.embedding = Sfm ℂ := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Sfm, Matrix.one_apply]
  have h1 := congrArg (fun M => M.map w.embedding) hg
  simp only [Matrix.map_mul, hS] at h1
  have h2 : ((g.val.map (cmConj F))ᵀ).map w.embedding = (g.val.map w.embedding)ᴴ := by
    ext i j
    simp [cmConj, conjTranspose_apply, IsCMField.complexEmbedding_complexConj]
  rwa [h2] at h1

theorem conj_majorantMatrix_eq_of_mul_eq (g : Matrix RankFourIndex RankFourIndex ℂ) (hg : gᴴ * Sfm ℂ * g = Sfm ℂ) (z' z'' : Matrix RankFourIndex (Fin 2) ℂ)
    (h : Matrix (Fin 2) (Fin 2) ℂ) (hz' : (-(z'ᴴ * Sfm ℂ * z')).PosDef) (e : g * z' = z'' * h) :
    gᴴ * majorantMatrix₂ z'' * g = majorantMatrix₂ z' := by
  have hd : h.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hz'.dotProduct_mulVec_pos hx
    have e2 : z'ᴴ * Sfm ℂ * z' = (g * z')ᴴ * Sfm ℂ * (g * z') := by
      rw [conjTranspose_mul]
      calc z'ᴴ * Sfm ℂ * z' = z'ᴴ * (gᴴ * Sfm ℂ * g) * z' := by rw [hg]
        _ = _ := by simp only [Matrix.mul_assoc]
    have e3 : ((z'' * h)ᴴ * Sfm ℂ * (z'' * h)) *ᵥ x = 0 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec x z'' h, hz]
      simp
    rw [e2, e, neg_mulVec, e3] at h1
    simp at h1
  rw [← majorantMatrix_mul_right₄ z'' h hd, ← e, conj_majorantMatrix_unitary_mul g z' hg]

end MajorantFiniteness
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantFiniteness
open MajorantStandardSequence

theorem continuous_quadFormFour : Continuous fun p : Matrix RankFourIndex RankFourIndex ℂ × (RankFourIndex → ℂ) => quadFormFour p.1 p.2 := by
  unfold quadFormFour
  exact Complex.continuous_re.comp
    ((continuous_star.comp continuous_snd).dotProduct (continuous_fst.matrix_mulVec continuous_snd))

theorem quadFormFour_zero (M : Matrix RankFourIndex RankFourIndex ℂ) : quadFormFour M 0 = 0 := by simp [quadFormFour]

theorem quad_bound (M₀ : Matrix RankFourIndex RankFourIndex ℂ) (hp : ∀ x, x ≠ 0 → 0 < quadFormFour M₀ x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ M in 𝓝 M₀, ∀ x, c * ‖x‖ ^ 2 ≤ quadFormFour M x ∧ quadFormFour M x ≤ C * ‖x‖ ^ 2 := by
  have hK : IsCompact (Metric.sphere (0 : RankFourIndex → ℂ) 1) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : RankFourIndex → ℂ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hc : Continuous fun x => quadFormFour M₀ x := continuous_quadFormFour.comp (Continuous.prodMk_right M₀)
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  obtain ⟨x₁, hx₁, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  have nz : ∀ x ∈ Metric.sphere (0 : RankFourIndex → ℂ) 1, x ≠ 0 := by
    intro x hx h0
    simp [h0] at hx
  have hc0 : 0 < quadFormFour M₀ x₀ := hp _ (nz _ hx₀)
  have hc1 : 0 < quadFormFour M₀ x₁ := hp _ (nz _ hx₁)
  set c := quadFormFour M₀ x₀
  set C := quadFormFour M₀ x₁
  refine ⟨c / 2, 2 * C, by positivity, by positivity, ?_⟩
  have key : ∀ᶠ M in 𝓝 M₀, ∀ x ∈ Metric.sphere (0 : RankFourIndex → ℂ) 1, c / 2 < quadFormFour M x ∧ quadFormFour M x < 2 * C := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have h1 : c ≤ quadFormFour M₀ x := hmin hx
    have h2 : quadFormFour M₀ x ≤ C := hmax hx
    have : ∀ᶠ p : Matrix RankFourIndex RankFourIndex ℂ × (RankFourIndex → ℂ) in 𝓝 (M₀, x), quadFormFour p.1 p.2 ∈ Set.Ioo (c / 2) (2 * C) :=
      continuous_quadFormFour.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    exact this
  filter_upwards [key] with M hM x
  by_cases hx : x = 0
  · simp [hx, quadFormFour_zero]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ Metric.sphere (0 : RankFourIndex → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul]
    simp [hn]
  have hs := quadFormFour_smul M ‖x‖⁻¹ x
  obtain ⟨h1, h2⟩ := hM _ hu
  rw [hs] at h1 h2
  have hq : 0 < ‖x‖ ^ 2 := by positivity
  have hi : (‖x‖⁻¹) ^ 2 * ‖x‖ ^ 2 = 1 := by field_simp
  constructor
  · have := mul_lt_mul_of_pos_right h1 hq
    nlinarith
  · have := mul_lt_mul_of_pos_right h2 hq
    nlinarith

theorem form_cont : Continuous fun y : Matrix RankFourIndex (Fin 2) ℂ => yᴴ * Sfm ℂ * y :=
  (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id

theorem continuous_splitForm_sub_two_smul : Continuous fun p : Matrix RankFourIndex (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
    Sfm ℂ - (2 : ℂ) • (Sfm ℂ * p.1 * p.2 * p.1ᴴ * Sfm ℂ) := by
  exact continuous_const.sub (((((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_snd).matrix_mul
    continuous_fst.matrix_conjTranspose).matrix_mul continuous_const).const_smul (2 : ℂ))

theorem form_inv_cont {z : Matrix RankFourIndex (Fin 2) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    ContinuousAt (fun y : Matrix RankFourIndex (Fin 2) ℂ => (yᴴ * Sfm ℂ * y)⁻¹) z := by
  have hd : (zᴴ * Sfm ℂ * z).det ≠ 0 := by
    have h1 := (Matrix.isUnit_iff_isUnit_det _).mp hz.isUnit
    intro h0
    rw [det_neg, h0] at h1
    simp at h1
  have hinv : ContinuousAt (Inv.inv : Matrix (Fin 2) (Fin 2) ℂ → _) (zᴴ * Sfm ℂ * z) := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hd
  exact ContinuousAt.comp (f := fun y : Matrix RankFourIndex (Fin 2) ℂ => yᴴ * Sfm ℂ * y) hinv form_cont.continuousAt

theorem continuousAt_majorantMatrix₂ {z : Matrix RankFourIndex (Fin 2) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : ContinuousAt majorantMatrix₂ z := by
  have hP : ContinuousAt (fun y : Matrix RankFourIndex (Fin 2) ℂ => (y, (yᴴ * Sfm ℂ * y)⁻¹)) z :=
    continuousAt_id.prodMk (form_inv_cont hz)
  have e : majorantMatrix₂ = (fun p : Matrix RankFourIndex (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      Sfm ℂ - (2 : ℂ) • (Sfm ℂ * p.1 * p.2 * p.1ᴴ * Sfm ℂ)) ∘
      (fun y : Matrix RankFourIndex (Fin 2) ℂ => (y, (yᴴ * Sfm ℂ * y)⁻¹)) := by
    funext y
    simp only [Function.comp, majorantMatrix₂]
  rw [e]
  exact continuous_splitForm_sub_two_smul.continuousAt.comp hP

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem continuousAt_majorantMatrix_frame₂ {Z₀ : Frame₃ F} (hZ : IsNeg Z₀) (w : InfinitePlace F) :
    ContinuousAt (fun Z : Frame₃ F => majorantMatrix₂ (Z w)) Z₀ :=
  ContinuousAt.comp (f := fun Z : Frame₃ F => Z w) (continuousAt_majorantMatrix₂ (hZ w)) (continuous_apply w).continuousAt

theorem frame_bound {Z₀ : Frame₃ F} (hZ : IsNeg Z₀) :
    ∃ c C : InfinitePlace F → ℝ, (∀ w, 0 < c w) ∧ (∀ w, 0 < C w) ∧ ∀ᶠ Z in 𝓝 Z₀, ∀ w x,
      c w * ‖x‖ ^ 2 ≤ majorantNormSq₂ (Z w) x ∧ majorantNormSq₂ (Z w) x ≤ C w * ‖x‖ ^ 2 := by
  have h := fun w => quad_bound (majorantMatrix₂ (Z₀ w)) (fun x hx => majorantNormSq_pos₂ (Z₀ w) (hZ w) hx)
  choose c C hc hC hev using h
  refine ⟨c, C, hc, hC, ?_⟩
  rw [eventually_all]
  exact fun w => (continuousAt_majorantMatrix_frame₂ hZ w).eventually (hev w)

theorem one_le_prod {y : 𝓞 F} (hy : y ≠ 0) : 1 ≤ ∏ w : InfinitePlace F, w (y : F) ^ 2 := by
  have h := InfinitePlace.prod_eq_abs_norm (y : F)
  have e : ∀ w : InfinitePlace F, w (y : F) ^ w.mult = w (y : F) ^ 2 := fun w => by
    rw [InfinitePlace.mult, if_neg]
    simpa using IsTotallyComplex.isComplex (K := F) w
  simp only [e] at h
  rw [h, ← Algebra.coe_norm_int]
  have hn : Algebra.norm ℤ y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
  have := Int.one_le_abs hn
  exact_mod_cast this

theorem den_lat {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hfg : Λ.FG) :
    ∃ D : 𝓞 F, D ≠ 0 ∧ ∀ v ∈ Λ, ∀ i, ∃ y : 𝓞 F, (D : F) * v i = y := by
  classical
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F))
    (S ×ˢ (Finset.univ : Finset RankFourIndex)) (fun p : (RankFourIndex → F) × RankFourIndex => p.1 p.2)
  refine ⟨b, nonZeroDivisors.ne_zero b.2, fun v hv => ?_⟩
  rw [← hS] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    intro i
    obtain ⟨y, hy⟩ := hb (x, i) (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)
    refine ⟨y, ?_⟩
    simpa [Algebra.smul_def, eq_comm] using hy.symm
  | zero => exact fun i => ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro i
    obtain ⟨p, hp⟩ := hx i
    obtain ⟨q, hq⟩ := hy i
    exact ⟨p + q, by simp [mul_add, hp, hq]⟩
  | smul a x _ hx =>
    intro i
    obtain ⟨p, hp⟩ := hx i
    refine ⟨a * p, ?_⟩
    simp only [RingOfIntegers.coe_eq_algebraMap] at hp
    simp only [Pi.smul_apply, map_mul, Algebra.smul_def, RingOfIntegers.coe_eq_algebraMap]
    rw [← hp]
    ring

theorem den_span {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hs : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤)
    (x : RankFourIndex → F) : ∃ d : 𝓞 F, d ≠ 0 ∧ d • x ∈ Λ := by
  have hx : x ∈ Submodule.span F (Λ : Set (RankFourIndex → F)) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqy⟩ := hy
    refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
    have : (p * q) • (x + y) = q • p • x + p • q • y := by
      rw [smul_add, mul_comm, mul_smul, mul_comm, mul_smul]
    rw [this]
    exact Λ.add_mem (Λ.smul_mem _ hpx) (Λ.smul_mem _ hqy)
  | smul a x _ hx =>
    obtain ⟨d, hd, hdx⟩ := hx
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hq1 : algebraMap (𝓞 F) F q ≠ 0 := by simpa using hq0
    refine ⟨d * q, mul_ne_zero hd hq0, ?_⟩
    have : (d * q) • ((algebraMap (𝓞 F) F p / algebraMap (𝓞 F) F q) • x) = p • d • x := by
      funext i
      show (d * q) • ((algebraMap (𝓞 F) F p / algebraMap (𝓞 F) F q) * x i) = p • d • x i
      simp only [Algebra.smul_def, map_mul]
      field_simp
    rw [this]
    exact Λ.smul_mem _ hdx

end MajorantFiniteness
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantFiniteness
open MajorantStandardSequence

theorem step_bound (M g : Matrix RankFourIndex RankFourIndex ℂ) (hM : ∀ x, 0 ≤ quadFormFour M x) (hiso : gᴴ * M * g = M)
    (X Y : RankFourIndex → ℂ) (t : ℝ) (e : g *ᵥ X = X + (t : ℂ) • Y) : t ^ 2 * quadFormFour M Y ≤ 4 * quadFormFour M X := by
  have h1 := quadFormFour_parallelogram M (g *ᵥ X) X
  have h2 : quadFormFour M (g *ᵥ X) = quadFormFour M X := by rw [quadFormFour_mulVec, hiso]
  have h3 : g *ᵥ X - X = (t : ℂ) • Y := by rw [e]; abel
  rw [h2, h3, quadFormFour_smul] at h1
  linarith [hM (g *ᵥ X + X)]

theorem drift (M g : Matrix RankFourIndex RankFourIndex ℂ) (hM : ∀ x, 0 ≤ quadFormFour M x) (hiso : gᴴ * M * g = M)
    (X Y : RankFourIndex → ℂ) (t : ℝ) (ht : t ≠ 0) (e1 : g *ᵥ X = X + (t : ℂ) • Y) (e2 : g *ᵥ Y = Y) :
    quadFormFour M Y ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hj : ∀ j : ℕ, quadFormFour M (X + ((j * t : ℝ) : ℂ) • Y) = quadFormFour M X := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e3 : X + (((j + 1 : ℕ) * t : ℝ) : ℂ) • Y = g *ᵥ (X + ((j * t : ℝ) : ℂ) • Y) := by
        rw [mulVec_add, mulVec_smul, e1, e2]
        push_cast
        module
      rw [e3, quadFormFour_mulVec, hiso, ih]
  have hb : ∀ j : ℕ, ((j : ℝ) * t) ^ 2 * quadFormFour M Y ≤ 4 * quadFormFour M X := by
    intro j
    have h1 := quadFormFour_parallelogram M (X + ((j * t : ℝ) : ℂ) • Y) X
    have h3 : X + ((j * t : ℝ) : ℂ) • Y - X = ((j * t : ℝ) : ℂ) • Y := by abel
    rw [hj, h3, quadFormFour_smul] at h1
    linarith [hM (X + ((j * t : ℝ) : ℂ) • Y + X)]
  have ha : 0 < t ^ 2 * quadFormFour M Y := by positivity
  obtain ⟨j, hj'⟩ := exists_nat_gt (4 * quadFormFour M X / (t ^ 2 * quadFormFour M Y))
  rw [div_lt_iff₀ ha] at hj'
  have h5 := hb (j + 1)
  push_cast at h5
  have h6 : ((j : ℝ) + 1) ^ 2 * (t ^ 2 * quadFormFour M Y) ≥ (j : ℝ) * (t ^ 2 * quadFormFour M Y) := by
    have : (j : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact mul_le_mul_of_nonneg_right this ha.le
  nlinarith

theorem descent {A : Type} [Zero A] (f : A → A) (hf0 : f 0 = 0) (hd : ∀ x, f (f x) = 0 → f x = 0)
    (v : A) (k : ℕ) (h : f^[k] v = 0) : f v = 0 := by
  have key : ∀ k : ℕ, f^[k + 1] v = 0 → f v = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro h2
      apply ih
      rw [Function.iterate_succ_apply'] at h2 ⊢
      rw [Function.iterate_succ_apply'] at h2
      exact hd _ h2
  apply key k
  rw [Function.iterate_succ_apply', h, hf0]

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def embedVector₂ (w : InfinitePlace F) (v : RankFourIndex → F) : RankFourIndex → ℂ := fun i => w.embedding (v i)

theorem embedVector_mulVec (w : InfinitePlace F) (A : Matrix RankFourIndex RankFourIndex F) (v : RankFourIndex → F) :
    embedVector₂ w (A *ᵥ v) = A.map w.embedding *ᵥ embedVector₂ w v := by
  funext i
  exact RingHom.map_mulVec w.embedding A v i

theorem eq_zero_of_embedVector_eq_zero (w : InfinitePlace F) {v : RankFourIndex → F} (h : embedVector₂ w v = 0) : v = 0 := by
  funext i
  have := congrFun h i
  simpa [embedVector₂] using this

theorem nrm_eq (Z : Frame₃ F) (v : RankFourIndex → F) : nrmF Z v = ∏ w, majorantNormSq₂ (Z w) (embedVector₂ w v) := rfl

theorem nrm_low {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hfg : Λ.FG) {Z₀ : Frame₃ F} (hZ : IsNeg Z₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Z in 𝓝 Z₀, ∀ v ∈ Λ, v ≠ 0 → c ≤ nrmF Z v := by
  obtain ⟨c, C, hc, hC, hev⟩ := frame_bound hZ
  obtain ⟨D, hD, hden⟩ := den_lat hfg
  have hDF : (D : F) ≠ 0 := by simpa using hD
  have hP : 0 < ∏ w : InfinitePlace F, w (D : F) ^ 2 :=
    Finset.prod_pos fun w _ => by have := (w.pos_iff).mpr hDF; positivity
  have hcp : 0 < ∏ w, c w := Finset.prod_pos fun w _ => hc w
  refine ⟨(∏ w, c w) / ∏ w : InfinitePlace F, w (D : F) ^ 2, div_pos hcp hP, ?_⟩
  filter_upwards [hev] with Z hZ' v hv hv0
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
  obtain ⟨y, hy⟩ := hden v hv i
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy
    simp [hDF, hi] at hy
  have h1 := one_le_prod hy0
  rw [← hy] at h1
  simp only [map_mul, mul_pow, Finset.prod_mul_distrib] at h1
  have h2 : ∏ w : InfinitePlace F, (c w * w (v i) ^ 2) ≤ nrmF Z v := by
    rw [nrm_eq]
    refine Finset.prod_le_prod₀ (fun w _ => by have := hc w; positivity) fun w _ => ?_
    refine le_trans ?_ (hZ' w (embedVector₂ w v)).1
    refine mul_le_mul_of_nonneg_left ?_ (hc w).le
    have h3 : w (v i) ≤ ‖embedVector₂ w v‖ := by
      rw [← InfinitePlace.norm_embedding_eq]
      exact norm_le_pi_norm (embedVector₂ w v) i
    exact pow_le_pow_left₀ (by positivity) h3 2
  rw [Finset.prod_mul_distrib] at h2
  refine le_trans ?_ h2
  rw [div_le_iff₀ hP, mul_assoc]
  exact le_mul_of_one_le_right hcp.le (by rwa [mul_comm])

theorem lat_nil {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hfg : Λ.FG) {Z₀ : Frame₃ F} (hZ : IsNeg Z₀)
    (f : (RankFourIndex → F) → RankFourIndex → F) (hΛ : ∀ v ∈ Λ, f v ∈ Λ)
    (hc : ∀ w v, majorantNormSq₂ (Z₀ w) (embedVector₂ w (f v)) ≤ (1 / 25) * majorantNormSq₂ (Z₀ w) (embedVector₂ w v)) :
    ∀ v ∈ Λ, ∃ k : ℕ, f^[k] v = 0 := by
  obtain ⟨c, hc0, hlow⟩ := nrm_low hfg hZ
  have hlow' := hlow.self_of_nhds
  set q : ℝ := (1 / 25) ^ Fintype.card (InfinitePlace F) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := pow_lt_one₀ (by norm_num) (by norm_num) Fintype.card_ne_zero
  have hnn : ∀ v, 0 ≤ nrmF Z₀ v := fun v => Finset.prod_nonneg fun w _ => majorantNormSq_nonneg₃ _ (hZ w) _
  have hstep : ∀ v, nrmF Z₀ (f v) ≤ q * nrmF Z₀ v := by
    intro v
    have := Finset.prod_le_prod₀ (s := Finset.univ) (fun w _ => majorantNormSq_nonneg₃ (Z₀ w) (hZ w) (embedVector₂ w (f v)))
      (fun w _ => hc w v)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at this
    exact this
  have hit : ∀ (k : ℕ) v, nrmF Z₀ (f^[k] v) ≤ q ^ k * nrmF Z₀ v := by
    intro k v
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc _ ≤ q * nrmF Z₀ (f^[k] v) := hstep _
        _ ≤ q * (q ^ k * nrmF Z₀ v) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = _ := by ring
  have hmem : ∀ (k : ℕ) v, v ∈ Λ → f^[k] v ∈ Λ := by
    intro k v hv
    induction k with
    | zero => simpa using hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact hΛ _ ih
  intro v hv
  by_contra hne
  push Not at hne
  have hN := hnn v
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hc0 (by linarith : 0 < nrmF Z₀ v + 1)) hq1
  have h1 := hlow' _ (hmem k v hv) (hne k)
  have h2 := hit k v
  rw [lt_div_iff₀ (by linarith)] at hk
  have : 0 < q ^ k := by positivity
  nlinarith

theorem rigid {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {Z₀ : Frame₃ F} (hZ : IsNeg Z₀) {γ : GL RankFourIndex F} (hγ : γ ∈ Γ)
    (hiso : ∀ w : InfinitePlace F, (γ.val.map w.embedding)ᴴ * majorantMatrix₂ (Z₀ w) * γ.val.map w.embedding = majorantMatrix₂ (Z₀ w)) :
    γ = 1 := by
  have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hA.ten
  have hn : (n : F) ≠ 0 := by
    have : n ≠ 0 := by have := hA.ten; omega
    exact_mod_cast this
  set f : (RankFourIndex → F) → RankFourIndex → F := fun v => (n : F)⁻¹ • (γ.val *ᵥ v - v) with hf
  have hT : ∀ v, γ.val *ᵥ v = v + (n : F) • f v := by
    intro v
    simp only [hf, smul_smul, mul_inv_cancel₀ hn, one_smul]
    abel
  have hTw : ∀ w v, γ.val.map w.embedding *ᵥ embedVector₂ w v = embedVector₂ w v + (((n : ℝ)) : ℂ) • embedVector₂ w (f v) := by
    intro w v
    rw [← embedVector_mulVec, hT]
    funext i
    simp [embedVector₂]
  have hM : ∀ w x, 0 ≤ quadFormFour (majorantMatrix₂ (Z₀ w)) x := fun w x => majorantNormSq_nonneg₃ _ (hZ w) x
  have hΛ : ∀ v ∈ Λ, f v ∈ Λ := by
    intro v hv
    obtain ⟨v', hv', e⟩ := hA.lev γ hγ v hv
    have : f v = v' := by
      simp only [hf, e]
      rw [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hn, one_smul]
    rwa [this]
  have hc : ∀ w v, majorantNormSq₂ (Z₀ w) (embedVector₂ w (f v)) ≤ (1 / 25) * majorantNormSq₂ (Z₀ w) (embedVector₂ w v) := by
    intro w v
    have h1 := step_bound _ _ (hM w) (hiso w) _ _ _ (hTw w v)
    have h2 : 0 ≤ quadFormFour (majorantMatrix₂ (Z₀ w)) (embedVector₂ w (f v)) := hM w _
    have h3 : (100 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    simp only [majorantNormSq_eq_quadFormFour]
    nlinarith
  have hd : ∀ x, f (f x) = 0 → f x = 0 := by
    intro x hx
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    apply eq_zero_of_embedVector_eq_zero w
    by_contra h0
    have e2 : γ.val.map w.embedding *ᵥ embedVector₂ w (f x) = embedVector₂ w (f x) := by
      rw [hTw, hx]
      funext i
      simp [embedVector₂]
    have h1 := drift _ _ (hM w) (hiso w) _ _ (n : ℝ) (by positivity) (hTw w x) e2
    have h2 := majorantNormSq_pos₂ _ (hZ w) h0
    rw [majorantNormSq_eq_quadFormFour] at h2
    linarith
  have hf0 : f 0 = 0 := by simp [hf]
  have hfix : ∀ v ∈ Λ, f v = 0 := fun v hv => by
    obtain ⟨k, hk⟩ := lat_nil hA.fg hZ f hΛ hc v hv
    exact descent f hf0 hd v k hk
  have hlin : γ.val.mulVecLin = LinearMap.id := by
    refine LinearMap.ext_on hA.span fun v hv => ?_
    simp [hT v, hfix v hv]
  apply Units.ext
  apply Matrix.toLin'.injective
  rw [Units.val_one, Matrix.toLin'_one, Matrix.toLin'_apply']
  exact hlin

end MajorantFiniteness
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantFiniteness
open MajorantStandardSequence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem lat_pres {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {γ : GL RankFourIndex F} (hγ : γ ∈ Γ) {v : RankFourIndex → F} (hv : v ∈ Λ) : γ.val *ᵥ v ∈ Λ := by
  obtain ⟨v', hv', e⟩ := hA.lev γ hγ v hv
  rw [sub_eq_iff_eq_add'.mp e]
  exact Λ.add_mem hv (nsmul_mem hv' n)

theorem den_group {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n) :
    ∃ E : 𝓞 F, E ≠ 0 ∧ ∀ γ ∈ Γ, ∀ i j, IsIntegral ℤ ((E : F) * γ.val i j) := by
  obtain ⟨D, hD, hden⟩ := den_lat hA.fg
  choose d hd hdm using fun j : RankFourIndex => den_span hA.span (Pi.single j 1)
  refine ⟨D * ∏ j, d j, mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr fun j _ => hd j), fun γ hγ i j => ?_⟩
  obtain ⟨r, hr⟩ : d j ∣ ∏ j, d j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  obtain ⟨y, hy⟩ := hden _ (lat_pres hA hγ (hdm j)) i
  have e1 : d j • (Pi.single j 1 : RankFourIndex → F) = (d j : F) • (Pi.single j 1 : RankFourIndex → F) := by
    funext k
    simp [Algebra.smul_def]
  rw [e1, mulVec_smul, mulVec_single_one] at hy
  have e2 : ((D * ∏ j, d j : 𝓞 F) : F) * γ.val i j = ((r * y : 𝓞 F) : F) := by
    have hy' : (D : F) * ((d j : F) * γ.val i j) = y := hy
    rw [hr]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul] at hy' ⊢
    linear_combination (algebraMap (𝓞 F) F r) * hy'
  rw [e2]
  exact RingOfIntegers.isIntegral_coe _

theorem bdd_fin {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    (B : ℝ) (hB : 0 ≤ B) :
    {γ : GL RankFourIndex F | γ ∈ Γ ∧ ∀ (w : InfinitePlace F) i j, ‖γ.val.map w.embedding i j‖ ≤ B}.Finite := by
  obtain ⟨E, hE, hint⟩ := den_group hA
  have hEF : (E : F) ≠ 0 := by simpa using hE
  set B' : ℝ := (∑ w : InfinitePlace F, w (E : F)) * B
  have hX := Embeddings.finite_of_norm_le F ℂ B'
  set X := {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B'}
  have hM : {M : RankFourIndex → RankFourIndex → F | ∀ i, M i ∈ {g : RankFourIndex → F | ∀ j, g j ∈ X}}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => hX
  have hinj : Function.Injective fun γ : GL RankFourIndex F => (fun i j => (E : F) * γ.val i j : RankFourIndex → RankFourIndex → F) := by
    intro a b hab
    apply Units.ext
    ext i j
    exact mul_left_cancel₀ hEF (congrFun (congrFun hab i) j)
  refine (hM.preimage hinj.injOn).subset fun γ hγ i j => ⟨hint γ hγ.1 i j, fun φ => ?_⟩
  have h1 := hγ.2 (InfinitePlace.mk φ) i j
  simp only [Matrix.map_apply, InfinitePlace.norm_embedding_eq] at h1
  rw [map_mul, norm_mul, ← InfinitePlace.apply, ← InfinitePlace.apply]
  refine mul_le_mul ?_ h1 (by positivity) (Finset.sum_nonneg fun w _ => by positivity)
  exact Finset.single_le_sum (f := fun w : InfinitePlace F => w (E : F)) (fun w _ => by positivity) (Finset.mem_univ _)

theorem act_rel {γ : GL RankFourIndex F} (hu : IsUni γ) {Z' Z'' : Frame₃ F} {h : PlacewiseMatrixTwo F} (hZ : IsNeg Z')
    (e : actF γ.val Z' = changeFrame₃ Z'' h) (w : InfinitePlace F) :
    (γ.val.map w.embedding)ᴴ * majorantMatrix₂ (Z'' w) * γ.val.map w.embedding = majorantMatrix₂ (Z' w) :=
  conj_majorantMatrix_eq_of_mul_eq _ (uni_place hu w) _ _ (h w) (hZ w) (congrFun e w)

theorem entry_bound {c C : ℝ} (hc : 0 < c) (z' z'' : Matrix RankFourIndex (Fin 2) ℂ) (g : Matrix RankFourIndex RankFourIndex ℂ)
    (hrel : gᴴ * majorantMatrix₂ z'' * g = majorantMatrix₂ z') (h1 : ∀ x, c * ‖x‖ ^ 2 ≤ majorantNormSq₂ z'' x) (h2 : ∀ x, majorantNormSq₂ z' x ≤ C * ‖x‖ ^ 2)
    (i j : RankFourIndex) : ‖g i j‖ ^ 2 ≤ C / c := by
  set e : RankFourIndex → ℂ := Pi.single j 1
  have he : ‖e‖ = 1 := by simp [e, Pi.norm_single]
  have h3 : majorantNormSq₂ z'' (g *ᵥ e) = majorantNormSq₂ z' e := by
    rw [majorantNormSq_eq_quadFormFour, majorantNormSq_eq_quadFormFour, quadFormFour_mulVec, hrel]
  have h4 : ‖g i j‖ ≤ ‖g *ᵥ e‖ := by
    have := norm_le_pi_norm (g *ᵥ e) i
    simpa [e, mulVec_single_one] using this
  have h5 := h1 (g *ᵥ e)
  have h6 := h2 e
  rw [he, h3] at *
  rw [le_div_iff₀ hc]
  have h7 : ‖g i j‖ ^ 2 ≤ ‖g *ᵥ e‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith

theorem free_main {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {Z₀ : Frame₃ F} (hZ : IsNeg Z₀) :
    ∃ U ∈ 𝓝 Z₀, ∀ γ ∈ Γ, ∀ Z' ∈ U, IsNeg Z' → ∀ Z'' ∈ U, ∀ h, actF γ.val Z' = changeFrame₃ Z'' h → γ = 1 := by
  obtain ⟨c, C, hc, hC, hev⟩ := frame_bound hZ
  set B : ℝ := 1 + ∑ w, C w / c w with hBd
  have hsum : ∀ w, C w / c w ≤ ∑ w, C w / c w := fun w =>
    Finset.single_le_sum (f := fun w => C w / c w) (fun w _ => (div_pos (hC w) (hc w)).le) (Finset.mem_univ w)
  have hB : 0 ≤ B := by
    have : 0 ≤ ∑ w, C w / c w := Finset.sum_nonneg fun w _ => (div_pos (hC w) (hc w)).le
    linarith
  have hS := bdd_fin hA B hB
  set S := {γ : GL RankFourIndex F | γ ∈ Γ ∧ ∀ (w : InfinitePlace F) i j, ‖γ.val.map w.embedding i j‖ ≤ B}
  have hsep : ∀ᶠ q : Frame₃ F × Frame₃ F in 𝓝 (Z₀, Z₀), ∀ γ ∈ S \ {1}, ¬ ∀ w : InfinitePlace F,
      (γ.val.map w.embedding)ᴴ * majorantMatrix₂ (q.2 w) * γ.val.map w.embedding = majorantMatrix₂ (q.1 w) := by
    refine (Filter.eventually_all_finite (hS.subset Set.sdiff_subset)).mpr fun γ hγ => ?_
    have h0 : ¬ ∀ w : InfinitePlace F, (γ.val.map w.embedding)ᴴ * majorantMatrix₂ (Z₀ w) * γ.val.map w.embedding = majorantMatrix₂ (Z₀ w) :=
      fun hall => hγ.2 (rigid hA hZ hγ.1.1 hall)
    push Not at h0
    obtain ⟨w, hw⟩ := h0
    have c1 : ContinuousAt (fun q : Frame₃ F × Frame₃ F => majorantMatrix₂ (q.1 w)) (Z₀, Z₀) :=
      ContinuousAt.comp (f := Prod.fst) (g := fun Z : Frame₃ F => majorantMatrix₂ (Z w)) (continuousAt_majorantMatrix_frame₂ hZ w) continuousAt_fst
    have c2 : ContinuousAt (fun q : Frame₃ F × Frame₃ F => majorantMatrix₂ (q.2 w)) (Z₀, Z₀) :=
      ContinuousAt.comp (f := Prod.snd) (g := fun Z : Frame₃ F => majorantMatrix₂ (Z w)) (continuousAt_majorantMatrix_frame₂ hZ w) continuousAt_snd
    have c3 : ContinuousAt (fun q : Frame₃ F × Frame₃ F => (γ.val.map w.embedding)ᴴ * majorantMatrix₂ (q.2 w) *
        γ.val.map w.embedding - majorantMatrix₂ (q.1 w)) (Z₀, Z₀) :=
      ((continuous_mul_const _).continuousAt.comp ((continuous_const_mul _).continuousAt.comp c2)).sub c1
    filter_upwards [c3.eventually_ne (sub_ne_zero.mpr hw)] with q hq hall
    exact hq (sub_eq_zero.mpr (hall w))
  rw [nhds_prod_eq] at hsep
  obtain ⟨U₁, hU₁, hsub⟩ := Filter.mem_prod_self_iff.mp hsep
  refine ⟨U₁ ∩ {Z | ∀ w x, c w * ‖x‖ ^ 2 ≤ majorantNormSq₂ (Z w) x ∧ majorantNormSq₂ (Z w) x ≤ C w * ‖x‖ ^ 2},
    Filter.inter_mem hU₁ hev, ?_⟩
  intro γ hγ Z' hZ' hneg Z'' hZ'' h e
  by_contra hne
  have hrel := act_rel (hA.uni γ hγ) hneg e
  have hmem : γ ∈ S \ {1} := by
    refine ⟨⟨hγ, fun w i j => ?_⟩, hne⟩
    have h1 := entry_bound (hc w) (Z' w) (Z'' w) _ (hrel w) (fun x => (hZ''.2 w x).1)
      (fun x => (hZ'.2 w x).2) i j
    have h2 := hsum w
    have h3 := norm_nonneg (γ.val.map w.embedding i j)
    rw [hBd]
    nlinarith [sq_nonneg (‖γ.val.map w.embedding i j‖ - 1)]
  exact hsub (Set.mk_mem_prod hZ'.1 hZ''.1) γ hmem hrel

theorem nrm_inv {g : GL RankFourIndex F} (hu : IsUni g) (Z : Frame₃ F) {h : PlacewiseMatrixTwo F} (hh : detProd h ≠ 0) (v : RankFourIndex → F) :
    nrmF (changeFrame₃ (actF g.val Z) h) (g.val *ᵥ v) = nrmF Z v := by
  rw [nrm_eq, nrm_eq]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hd : (h w).det ≠ 0 := Finset.prod_ne_zero_iff.mp hh w (Finset.mem_univ w)
  rw [embedVector_mulVec, majorantNormSq_eq_quadFormFour, majorantNormSq_eq_quadFormFour]
  show quadFormFour (majorantMatrix₂ (g.val.map w.embedding * Z w * h w)) _ = _
  rw [majorantMatrix_mul_right₄ _ _ hd, quadFormFour_mulVec, conj_majorantMatrix_unitary_mul _ _ (uni_place hu w)]

end MajorantFiniteness

open MajorantFiniteness

theorem freeProperlyDiscontinuous_holds (F : Type) [Field F] [NumberField F] [IsCMField F] : FreeProperlyDiscontinuous F := by
  intro Γ Λ n hA
  refine ⟨fun γ hγ Z hZ h e => ?_, fun Z hZ => free_main hA hZ⟩
  obtain ⟨U, hU, hm⟩ := free_main hA hZ
  exact hm γ hγ Z (mem_of_mem_nhds hU) hZ Z (mem_of_mem_nhds hU) h e

theorem htInfA (F : Type) [Field F] [NumberField F] [IsCMField F] : THtInf F := by
  rintro Γ Λ n hA Z v - hv hlim ⟨γ, h, Z₀, hZ₀, hh, ht⟩
  obtain ⟨c, hc, hlow⟩ := nrm_low hA.fg hZ₀
  obtain ⟨m, h1, h2⟩ := ((ht.eventually hlow).and (hlim.eventually (Iio_mem_nhds hc))).exists
  have hm := lat_pres hA (γ m).2 (hv m).1
  have hne : (γ m).1.val *ᵥ v m ≠ 0 := fun h0 =>
    (hv m).2 (Matrix.mulVec_injective_of_isUnit (γ m).1.isUnit (by rw [h0, mulVec_zero]))
  have h3 := h1 _ hm hne
  rw [nrm_inv (hA.uni _ (γ m).2) _ (hh m)] at h3
  exact absurd h2 (not_lt.mpr h3)

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantStandardSequence

theorem herm_data {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.IsHermitian) :
    Q 0 0 = ((Q 0 0).re : ℂ) ∧ Q 1 1 = ((Q 1 1).re : ℂ) ∧ Q 1 0 = star (Q 0 1) := by
  have h00 := hQ.apply 0 0
  have h11 := hQ.apply 1 1
  have h10 := hQ.apply 0 1
  rw [Complex.star_def, Complex.conj_eq_iff_real] at h00 h11
  obtain ⟨c0, e0⟩ := h00
  obtain ⟨c1, e1⟩ := h11
  refine ⟨by rw [e0]; simp, by rw [e1]; simp, ?_⟩
  rw [← h10, star_star]

def hermitianDet₂ (Q : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (Q 0 0).re * (Q 1 1).re - ‖Q 0 1‖ ^ 2

theorem det_herm {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.IsHermitian) : Q.det = (hermitianDet₂ Q : ℂ) := by
  obtain ⟨e0, e1, e2⟩ := herm_data hQ
  rw [det_fin_two, e2, hermitianDet₂, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  conv_lhs => rw [e0, e1]
  push_cast
  ring

theorem det_pos' {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosDef) : 0 < hermitianDet₂ Q := by
  have h := hQ.det_pos
  rw [det_herm hQ.1] at h
  exact_mod_cast h

theorem quad_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    quadFormTwo ((c : ℂ) • M) x = c * quadFormTwo M x := by
  unfold quadFormTwo
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem quad_adj {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.IsHermitian) (x : Fin 2 → ℂ) :
    quadFormTwo !![Q 1 1, -Q 0 1; -Q 1 0, Q 0 0] x =
      (Q 1 1).re * ‖x 0‖ ^ 2 + (Q 0 0).re * ‖x 1‖ ^ 2 - 2 * (star (x 0) * Q 0 1 * x 1).re := by
  obtain ⟨e0, e1, e2⟩ := herm_data hQ
  rw [quad_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  rw [e2]
  conv_lhs => rw [e0, e1]
  simp [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im]
  ring

theorem inv_quad {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosDef) (x : Fin 2 → ℂ) :
    quadFormTwo Q⁻¹ x * hermitianDet₂ Q =
      (Q 1 1).re * ‖x 0‖ ^ 2 + (Q 0 0).re * ‖x 1‖ ^ 2 - 2 * (star (x 0) * Q 0 1 * x 1).re := by
  have hD := det_pos' hQ
  have hinv : Q⁻¹ = (((hermitianDet₂ Q)⁻¹ : ℝ) : ℂ) • !![Q 1 1, -Q 0 1; -Q 1 0, Q 0 0] := by
    rw [Matrix.inv_def, adjugate_fin_two, Ring.inverse_eq_inv', det_herm hQ.1]
    simp
  rw [hinv, quad_smul, quad_adj hQ.1]
  field_simp

theorem inv_low {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosDef) (a : Fin 2 → ℂ) :
    ‖a 1‖ ^ 2 ≤ (Q 1 1).re * quadFormTwo Q⁻¹ a := by
  have hD := det_pos' hQ
  have I := inv_quad hQ a
  have key : hermitianDet₂ Q * ((Q 1 1).re * quadFormTwo Q⁻¹ a - ‖a 1‖ ^ 2) =
      ‖((Q 1 1).re : ℂ) * a 0 - Q 0 1 * a 1‖ ^ 2 := by
    have e : hermitianDet₂ Q * ((Q 1 1).re * quadFormTwo Q⁻¹ a - ‖a 1‖ ^ 2) =
        (Q 1 1).re * (quadFormTwo Q⁻¹ a * hermitianDet₂ Q) - hermitianDet₂ Q * ‖a 1‖ ^ 2 := by ring
    rw [e, I]
    simp only [hermitianDet₂]
    rw [← Complex.normSq_eq_norm_sq (((Q 1 1).re : ℂ) * a 0 - Q 0 1 * a 1),
      ← Complex.normSq_eq_norm_sq (a 0), ← Complex.normSq_eq_norm_sq (a 1),
      ← Complex.normSq_eq_norm_sq (Q 0 1)]
    simp [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im]
    ring
  have : 0 ≤ hermitianDet₂ Q * ((Q 1 1).re * quadFormTwo Q⁻¹ a - ‖a 1‖ ^ 2) := by rw [key]; positivity
  have := nonneg_of_mul_nonneg_right this hD
  linarith

theorem inv_le {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosDef) {R : ℝ} (hR : 0 < R)
    (h : (Q - (R : ℂ) • 1).PosDef) (a : Fin 2 → ℂ) : R * quadFormTwo Q⁻¹ a ≤ euclideanNormSqTwo a := by
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  set t := Q⁻¹ *ᵥ a with ht
  have hQt : Q *ᵥ t = a := by rw [ht, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  have e1 : quadFormTwo Q t = quadFormTwo Q⁻¹ a := by
    unfold quadFormTwo
    rw [← ht, hQt]
    have : star a ⬝ᵥ t = star (star t ⬝ᵥ a) := by
      simp [dotProduct, Fin.sum_univ_two, mul_comm]
    rw [this, Complex.star_def, Complex.conj_re]
  have h1 := quad_ge h t
  rw [e1] at h1
  have h2 : 0 ≤ euclideanNormSqTwo a - 2 * R * quadFormTwo Q⁻¹ a + R ^ 2 * euclideanNormSqTwo t := by
    have e2 : euclideanNormSqTwo a - 2 * R * quadFormTwo Q⁻¹ a + R ^ 2 * euclideanNormSqTwo t =
        ‖a 0 - (R : ℂ) * t 0‖ ^ 2 + ‖a 1 - (R : ℂ) * t 1‖ ^ 2 := by
      have e3 : quadFormTwo Q⁻¹ a = (star (a 0) * t 0 + star (a 1) * t 1).re := by
        simp [quadFormTwo, ← ht, dotProduct, Fin.sum_univ_two]
      rw [e3, euclideanNormSqTwo, euclideanNormSqTwo]
      simp only [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im]
      ring
    rw [e2]; positivity
  nlinarith

theorem diag_re (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : ((-(A + Aᴴ)) i i).re = -2 * (A i i).re := by
  simp [conjTranspose_apply]; ring

theorem off_norm (A : Matrix (Fin 2) (Fin 2) ℂ) : ‖(-(A + Aᴴ)) 0 1‖ ≤ ‖A 0 1‖ + ‖A 1 0‖ := by
  have : (-(A + Aᴴ)) 0 1 = -(A 0 1 + star (A 1 0)) := by simp [conjTranspose_apply]
  rw [this, norm_neg]
  exact (norm_add_le _ _).trans (by simp)

theorem norm_zero_sq_le_euclideanNormSqTwo (x : Fin 2 → ℂ) : ‖x 0‖ ^ 2 ≤ euclideanNormSqTwo x := by
  have := sq_nonneg ‖x 1‖
  unfold euclideanNormSqTwo; linarith

theorem norm_one_sq_le_euclideanNormSqTwo (x : Fin 2 → ℂ) : ‖x 1‖ ^ 2 ≤ euclideanNormSqTwo x := by
  have := sq_nonneg ‖x 0‖
  unfold euclideanNormSqTwo; linarith

end MajorantStandardSequence
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UniformisedCompactification.FlatFrameCoordinates
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def matrixTauCoord₂ (z : Matrix RankFourIndex (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := z.toRows₁ * z.toRows₂⁻¹

theorem splitForm_mulVec₃ (v : RankFourIndex → ℂ) : Sfm ℂ *ᵥ v = Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl) := by
  ext (i | i) <;> simp [Sfm, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type, one_apply]

theorem det_ne_of_neg (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : z.toRows₂.det ≠ 0 := by
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hzx : z *ᵥ x = Sum.elim (z.toRows₁ *ᵥ x) 0 := by
    conv_lhs => rw [← fromRows_toRows z]
    rw [fromRows_mulVec, hx]
  have key : star x ⬝ᵥ ((-(zᴴ * Sfm ℂ * z)) *ᵥ x) = 0 := by
    rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec,
      ← star_mulVec, hzx, splitForm_mulVec₃]
    simp [dotProduct, Fintype.sum_sum_type]
  exact (hz.dotProduct_mulVec_pos hx0).ne' key

theorem matrixTauCoord_mul₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ) (hh : h.det ≠ 0) :
    matrixTauCoord₂ (z * h) = matrixTauCoord₂ z := by
  have e : z * h = fromRows (z.toRows₁ * h) (z.toRows₂ * h) := by
    conv_lhs => rw [← fromRows_toRows z]
    rw [fromRows_mul]
  rw [matrixTauCoord₂, matrixTauCoord₂, e, toRows₁_fromRows, toRows₂_fromRows, Matrix.mul_inv_rev, Matrix.mul_assoc,
    ← Matrix.mul_assoc h, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hh), Matrix.one_mul]

theorem eq_mul_of_matrixTauCoord_eq₂ (z z' : Matrix RankFourIndex (Fin 2) ℂ) (h1 : z.toRows₂.det ≠ 0) (h2 : z'.toRows₂.det ≠ 0)
    (e : matrixTauCoord₂ z = matrixTauCoord₂ z') : z' = z * (z.toRows₂⁻¹ * z'.toRows₂) := by
  have ez : ∀ H : Matrix (Fin 2) (Fin 2) ℂ, z * H = fromRows (z.toRows₁ * H) (z.toRows₂ * H) := fun H => by
    conv_lhs => rw [← fromRows_toRows z]
    rw [fromRows_mul]
  rw [ez, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h1), Matrix.one_mul]
  have : z.toRows₁ * z.toRows₂⁻¹ * z'.toRows₂ = z'.toRows₁ := by
    change matrixTauCoord₂ z * _ = _
    rw [e, matrixTauCoord₂, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h2), Matrix.mul_one]
  rw [this, fromRows_toRows]

theorem det_inv_mul_ne (a b : Matrix (Fin 2) (Fin 2) ℂ) (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    (a⁻¹ * b).det ≠ 0 := by
  rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_ne_zero (inv_ne_zero ha) hb

theorem neg_mul_same (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (h : Matrix (Fin 2) (Fin 2) ℂ)
    (hh : h.det ≠ 0) : (-((z * h)ᴴ * Sfm ℂ * (z * h))).PosDef := by
  have e : -((z * h)ᴴ * Sfm ℂ * (z * h)) = hᴴ * (-(zᴴ * Sfm ℂ * z)) * h := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rw [e]
  exact hz.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det h).2
    (isUnit_iff_ne_zero.2 hh)))

theorem det_ne_zero_of_detProd_ne_zero₂ (h : PlacewiseMatrixTwo F) (hh : detProd h ≠ 0) (w : InfinitePlace F) : (h w).det ≠ 0 :=
  Finset.prod_ne_zero_iff.1 hh w (Finset.mem_univ _)

theorem isNeg_changeFrame {Z : Frame₃ F} (hZ : IsNeg Z) {h : PlacewiseMatrixTwo F} (hh : ∀ w, (h w).det ≠ 0) : IsNeg (changeFrame₃ Z h) :=
  fun w => neg_mul_same (Z w) (hZ w) (h w) (hh w)

theorem splitForm_map_ringHom₂ (e : F →+* ℂ) : (Sfm F).map e = Sfm ℂ := by
  simp [Sfm, fromBlocks_map]

theorem uni_map {g : GL RankFourIndex F} (hg : IsUni g) (w : InfinitePlace F) :
    (g.val.map w.embedding)ᴴ * Sfm ℂ * g.val.map w.embedding = Sfm ℂ := by
  have h1 := congrArg (fun M => M.map w.embedding) hg
  simp only [Matrix.map_mul, splitForm_map_ringHom₂] at h1
  rw [← h1]
  congr 2
  ext a b
  simp [conjTranspose_apply, cmConj, IsCMField.complexEmbedding_complexConj]

theorem isNeg_actF {g : GL RankFourIndex F} (hg : IsUni g) {Z : Frame₃ F} (hZ : IsNeg Z) : IsNeg (actF g.val Z) := by
  intro w
  have e : (actF g.val Z w)ᴴ * Sfm ℂ * actF g.val Z w = (Z w)ᴴ * Sfm ℂ * Z w := by
    simp only [actF, conjTranspose_mul]
    calc _ = (Z w)ᴴ * ((g.val.map w.embedding)ᴴ * Sfm ℂ * g.val.map w.embedding) * Z w := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [uni_map hg w]
  rw [e]; exact hZ w

theorem std_form (ζ : PlacewiseMatrixTwo F) (w : InfinitePlace F) :
    (standardFrame₂ ζ w)ᴴ * Sfm ℂ * standardFrame₂ ζ w = ζ w + (ζ w)ᴴ := by
  ext a b
  simp only [standardFrame₂]
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Sfm, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, conjTranspose_apply, fromRows_apply_inl, fromRows_apply_inr]
  simp [one_apply, Matrix.add_apply, conjTranspose_apply]
  fin_cases a <;> fin_cases b <;> simp

theorem neg_std_iff (ζ : PlacewiseMatrixTwo F) : IsNeg (standardFrame₂ ζ) ↔ InDom ζ := by
  refine forall_congr' fun w => ?_
  rw [std_form, add_comm]

end UniformisedCompactification.FlatFrameCoordinates
end
end
