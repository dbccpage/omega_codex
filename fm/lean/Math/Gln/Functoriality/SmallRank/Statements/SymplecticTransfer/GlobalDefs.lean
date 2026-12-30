import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.Defs
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
abbrev Pf := {v : Pl F // v ∉ S0}
def Af : Type := Πʳ v : Pf F S0, [Fv F v.1, v.1.adicCompletionIntegers F]
instance : CommRing (Af F S0) := inferInstanceAs <|
  CommRing (Πʳ v : Pf F S0, [Fv F v.1, v.1.adicCompletionIntegers F])
instance : TopologicalSpace (Af F S0) := inferInstanceAs <|
  TopologicalSpace (Πʳ v : Pf F S0, [Fv F v.1, v.1.adicCompletionIntegers F])
variable {F S0} in
def finiteAdeleEval (v : Pf F S0) : Af F S0 →+* Fv F v.1 where
  toFun a := a.1 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def toFiniteAdelesAway : F →+* Af F S0 where
  toFun x := ⟨fun v => toV v.1 x, (Subtype.val_injective.tendsto_cofinite).eventually
    (algebraMap F (FiniteAdeleRing (𝓞 F) F) x).2⟩
  map_one' := Subtype.ext <| funext fun _ => map_one _
  map_mul' _ _ := Subtype.ext <| funext fun _ => map_mul _ _ _
  map_zero' := Subtype.ext <| funext fun _ => map_zero _
  map_add' _ _ := Subtype.ext <| funext fun _ => map_add _ _ _
instance : Algebra F (Af F S0) := (toFiniteAdelesAway F S0).toAlgebra
def finiteAdelicAbs (x : Af F S0) : ℝ := ∏ᶠ v, ‖finiteAdeleEval v x‖
abbrev FiniteAdelicSymplecticGroup := Sp n (Af F S0)
abbrev FiniteAdelicGL₅ := GL (Fin n) (Af F S0)
abbrev GA := SAdicSymplecticGroup F S0 n × FiniteAdelicSymplecticGroup F S0 n
variable {F S0 n}
def toLocalProductGroup (γ : Sp n F) : SAdicSymplecticGroup F S0 n := (fun w => spMap (re w) γ, fun v => spMap (toV v.1) γ)
variable (S0 n) in
def ΓG : Subgroup (GA F S0 n) :=
  Subgroup.closure (Set.range fun γ : Sp n F => (toLocalProductGroup γ, spMap (toFiniteAdelesAway F S0) γ))
variable (S0) in
def adelicUnipotentRadicalSp (wt : Fin n ⊕ Fin n → ℤ) : Subgroup (GA F S0 n) := Subgroup.closure
  {g | (∀ w, Rad wt (g.1.1 w).val) ∧ (∀ v, Rad wt (g.1.2 v).val) ∧ Rad wt g.2.val}
variable (S0 n) in
def 𝒩G : Set (Subgroup (GA F S0 n)) := {U | ∃ j, 1 ≤ j ∧ j ≤ n ∧ U = adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)}
structure GlobalAddCharacter (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F))
    extends Psi F S0 where
  loc : (v : Pf F S0) → AddChar (Fv F v.1) Circle
  loc_cont : ∀ v, Continuous (loc v)
  loc_triv : ∀ v x, ‖x‖ ≤ 1 → loc v x = 1
  prod : ∀ q : F, toPsi.f q = ∏ᶠ v, (loc v (toV v.1 q) : ℂ)
  ne : ∀ v, loc v ≠ 1
  neR : ∀ w, α w ≠ 0
  neS : ∀ v, ψS v ≠ 1
  unram : ∀ᶠ v in cofinite, Unram v.1 (loc v)
def GlobalAddCharacter.re (ψ : GlobalAddCharacter F S0) (w : InfinitePlace F) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (ψ.α w * x : ℝ))
def GlobalAddCharacter.N (ψ : GlobalAddCharacter F S0) (x : GA F S0 n) : ℂ := (∏ w, ψ.re w (genericCharacterArg 2⁻¹ (x.1.1 w))) *
  (∏ v, (ψ.ψS v (genericCharacterArg 2⁻¹ (x.1.2 v)) : ℂ)) * ∏ᶠ v, (ψ.loc v (genericCharacterArg 2⁻¹ (spMap (finiteAdeleEval v) x.2)) : ℂ)
def IsSubgroupFundamentalDomain {H : Type} [Group H] [MeasurableSpace H] (Γ : Subgroup H) (D : Set H) (μ : Measure H) : Prop :=
  IsFundamentalDomain Γ D μ
structure SymplecticMeasureData (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) where
  μ : Measure (GA F S0 n)
  haar : μ.IsHaarMeasure
  D : Set (GA F S0 n)
  fd : IsSubgroupFundamentalDomain (ΓG S0 n) D μ
  ν : Measure (adelicUnipotentRadicalSp S0 (wtB n))
  E : Set (adelicUnipotentRadicalSp (F := F) S0 (wtB n))
  q : IsQ (ΓG S0 n) _ ν E
def Wφ (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (φ : GA F S0 n → ℂ) (g : GA F S0 n) : ℂ :=
  ∫ u in m.E, φ (u.1 * g) * ψ.N u.1 ∂m.ν
def Kre (n : ℕ) : Subgroup (Sp n ℝ) := Subgroup.closure {k | InRealMaxCompactSp k.val}
def dhalf (g : Sp n ℝ) : ℝ := ∏ j : Fin n, ((g.val.toRows₂ * g.val.toRows₂ᵀ).submatrix
  (fun i : {i : Fin n // i ≤ j} => i.1) (fun i : {i : Fin n // i ≤ j} => i.1)).det ^ (-1 / 2 : ℝ)
def HarishChandraXi (g : Sp n ℝ) : ℝ := ∫ k : Kre n, dhalf (k.1 * g) ∂normalizedHaar (Kre n) Set.univ
structure Sigma0 (F : Type) [Field F] [NumberField F] (S0 : Finset (Pl F)) (n : ℕ) (κ : ℝ) where
  re : InfinitePlace F → URep (Sp n ℝ)
  decay : ∀ w u u', (re w).IsKFiniteVector (Kre n) u → (re w).IsKFiniteVector (Kre n) u' →
    ∃ C, ∀ g, ‖(re w).co u u' g‖ ≤ C * HarishChandraXi g ^ (1 + κ)
  fin : (v : S0) → URep (Sp n (Fv F v.1))
  sc : ∀ v u u', (fin v).IsKFiniteVector (Kv n v.1) u → (fin v).IsKFiniteVector (Kv n v.1) u' →
    HasCompactSupport ((fin v).co u u')
def Contains {H : Type} [Group H] [TopologicalSpace H] (m : SymplecticMeasureData F S0 n)
    (σ : Submodule ℂ (GA F S0 n → ℂ)) (σ₀ : URep H) (j : H → GA F S0 n) : Prop :=
  ∃ φ ∈ σ, ∃ u : σ₀.E, u ≠ 0 ∧ ∀ g, ∫ x in m.D, φ (x * j g) * starRingEnd ℂ (φ x) ∂m.μ = σ₀.co u u g
open Classical in
def realPlaceEmbeddingSp (w : InfinitePlace F) (g : Sp n ℝ) : GA F S0 n := ((Pi.mulSingle w g, 1), 1)
open Classical in
def jS (v : S0) (g : Sp n (Fv F v.1)) : GA F S0 n := ((1, Pi.mulSingle v g), 1)
def IsCusp (m : SymplecticMeasureData F S0 n) (σ : Submodule ℂ (GA F S0 n → ℂ)) : Prop :=
  CuspRep (ΓG S0 n) (𝒩G S0 n) m.μ m.D σ
def Generic (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ : Submodule ℂ (GA F S0 n → ℂ)) : Prop :=
  ∃ φ ∈ σ, Wφ ψ m φ 1 ≠ 0
def InT {κ : ℝ} (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
    (σ : Submodule ℂ (GA F S0 n → ℂ)) : Prop := IsCusp m σ ∧ Generic ψ m σ ∧
  (∀ w, Contains m σ (σ0.re w) (realPlaceEmbeddingSp w)) ∧ ∀ v, Contains m σ (σ0.fin v) (jS v)
abbrev WMs (S0 : Finset (Pl F)) (n : ℕ) := (v : Pf F S0) → Submodule ℂ (Sp n (Fv F v.1) → ℂ)
def IsNormalizedSphericalSp {v : Pl F} (W : Sp n (Fv F v) → ℂ) : Prop := W 1 = 1 ∧ ∀ k ∈ Kv n v, rt k W = W
def IsPureWhittakerTensorSp (𝒲 : WMs S0 n) (W : (v : Pf F S0) → Sp n (Fv F v.1) → ℂ) : Prop :=
  (∀ v, W v ∈ 𝒲 v) ∧ ∀ᶠ v in cofinite, IsNormalizedSphericalSp (W v)
def IsComp (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ : Submodule ℂ (GA F S0 n → ℂ)) (𝒲 : WMs S0 n) : Prop :=
  (∀ v, IsWhittakerModel₂ (ψ.loc v) (𝒲 v)) ∧ (∀ᶠ v in cofinite, ∃ W ∈ 𝒲 v, IsNormalizedSphericalSp W) ∧
  ∀ φ ∈ σ, IsOpen {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) φ = φ} → ∀ g : SAdicSymplecticGroup F S0 n,
    (fun h => Wφ ψ m φ (g, h)) ∈ Submodule.span ℂ
      {P | ∃ W, IsPureWhittakerTensorSp 𝒲 W ∧ P = fun h : FiniteAdelicSymplecticGroup F S0 n => ∏ᶠ v, W v (spMap (finiteAdeleEval v) h)}
structure LF where
  P : Polynomial ℂ
  Pd : Polynomial ℂ
  c : ℂ
  k : ℤ
abbrev LT (S0 : Finset (Pl F)) (n : ℕ) := (v : Pf F S0) → Submodule ℂ (Sp n (Fv F v.1) → ℂ) →
  ∀ (β : Blocks n) (i : Fin β.r), SqInt v.1 (β.B i) → LF
section
variable (ℒ : LT S0 n) {v : Pf F S0} (𝒲 : Submodule ℂ (Sp n (Fv F v.1) → ℂ)) (𝔣 : Fam n v.1)
def iL (z : Fin 𝔣.β.r → ℂ) : ℂ := ∏ i, (ℒ v 𝒲 𝔣.β i (𝔣.δ i)).P.eval ((qv v.1 : ℂ) ^ (-z i))
def iLd (z : Fin 𝔣.β.r → ℂ) : ℂ := ∏ i, (ℒ v 𝒲 𝔣.β i (𝔣.δ i)).Pd.eval ((qv v.1 : ℂ) ^ (-z i))
def eps (z : Fin 𝔣.β.r → ℂ) : ℂ := ∏ i, (ℒ v 𝒲 𝔣.β i (𝔣.δ i)).c *
  (qv v.1 : ℂ) ^ (-((ℒ v 𝒲 𝔣.β i (𝔣.δ i)).k * z i))
end
structure Datum (F : Type) [Field F] [NumberField F] (S0 : Finset (Pl F)) (n : ℕ) (b0 : ℝ) where
  fam : (v : Pf F S0) → Fam n v.1
  z : ∀ v, Fin (fam v).β.r → ℂ
  lang : ∀ v, Antitone fun i => (z v i).re
  bd : ∀ v i, |(z v i).re| ≤ b0
  unr : ∀ᶠ v in cofinite, (fam v).Unr
  LR : LocalFactorsTheory.LocalLFactorData
  LRd : LocalFactorsTheory.LocalLFactorData
  reg : LR.Reg (b0 + 1) ∧ LRd.Reg (b0 + 1) ∧ LR.a = LRd.a
  eR : ℂ → ℂ
  realEpsilonEqExponential : ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, eR s = c * (A : ℂ) ^ s
variable {b0 : ℝ}
abbrev Datum.P (φ : Datum F S0 n b0) (ψ : GlobalAddCharacter F S0) (v : Pf F S0) := (φ.fam v).FamilyWhittakerModel (ψ.loc v) (φ.z v)
def IsNormalizedSphericalGL {v : Pl F} (W : GL (Fin n) (Fv F v) → ℂ) : Prop := W 1 = 1 ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W
def whittakerEulerProduct (W : (v : Pf F S0) → GL (Fin n) (Fv F v.1) → ℂ) (a : FiniteAdelicGL₅ F S0 n) : ℂ :=
  ∏ᶠ v, W v (GeneralLinearGroup.map (finiteAdeleEval v) a)
def Datum.Pif (φ : Datum F S0 n b0) (ψ : GlobalAddCharacter F S0) : Submodule ℂ (FiniteAdelicGL₅ F S0 n → ℂ) :=
  Submodule.span ℂ {P | ∃ W, (∀ v, W v ∈ φ.P ψ v) ∧ (∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) ∧ P = whittakerEulerProduct W}
def Nice {κ : ℝ} (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n)
    (φ : Datum F S0 n b0) : Prop := ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 →
  ∃ Λ Λd : ℂ → ℂ, Differentiable ℂ Λ ∧ LocalFactorsTheory.BddStrips Λ ∧ ∀ s : ℂ,
    (b0 + 2 ≤ s.re → Λ s = (φ.LR.inv s)⁻¹ * ∏' v, (iL ℒ (𝒲 v) (φ.fam v) fun i => s + φ.z v i)⁻¹ ∧
      Λd s = (φ.LRd.inv s)⁻¹ * ∏' v, (iLd ℒ (𝒲 v) (φ.fam v) fun i => s - φ.z v i)⁻¹) ∧
    Λ s = φ.eR s * (∏ᶠ v, eps ℒ (𝒲 v) (φ.fam v) fun i => s + φ.z v i) * Λd (1 - s)
end SymplecticTransfer
