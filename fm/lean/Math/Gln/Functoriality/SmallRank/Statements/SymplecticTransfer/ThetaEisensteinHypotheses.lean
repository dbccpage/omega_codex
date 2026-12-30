import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinDefs
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
abbrev FnL (n : ℕ) (v : Pl F) := GL (Fin n) (Fv F v) → ℂ
def localHaarGL (n : ℕ) (v : Pl F) : Measure (GL (Fin n) (Fv F v)) := normalizedHaar _ (IntegralGLSubgroup v (Fin n))
def rightConvolution₂ (h f : FnL n v) : FnL n v := fun g => ∫ x, h x * f (g * x) ∂localHaarGL n v
def eJ (J : Subgroup (GL (Fin n) (Fv F v))) (f : FnL n v) : FnL n v :=
  fun g => ∫ j : J, f (g * j.1) ∂normalizedHaar J Set.univ
def Fam.SubQ (𝔤 : Fam n v) (z : 𝔤.Z) (𝒱 : Submodule ℂ (FnL n v)) : Prop :=
  ∃ A ≤ 𝔤.InducedFamilySpace z, IsRightInvariantSpace A ∧ ∃ T : 𝔤.Fn →ₗ[ℂ] FnL n v, A.map T = 𝒱 ∧ ∀ h, ∀ ξ ∈ A, T (rt h ξ) = rt h (T ξ)
def InBern (n : ℕ) (v : Pl F) : Prop := ∀ 𝔤 : Fam n v, 𝔤.IsSupercuspidalFamily₂ →
  ∃ (N : ℕ) (π : Fin (N + 1) → Equiv.Perm (Fin 𝔤.β.r)) (c : Fin (N + 1) → 𝔤.Z)
    (J : Subgroup (GL (Fin n) (Fv F v))), IsOpen (J : Set (GL (Fin n) (Fv F v))) ∧ J ≤ IntegralGLSubgroup v _ ∧
    (∀ j j', ∃ j'', ∀ (z : 𝔤.Z) i, LocalFactorsTheory.powerPoint (qv v) (fun i => (z (π j (π j' i)) + c j (π j' i)) + c j' i) i =
      LocalFactorsTheory.powerPoint (qv v) (fun i => z (π j'' i) + c j'' i) i) ∧ (∃ j, π j = 1 ∧ c j = 0) ∧
    (∀ z 𝒱, IrrAdmFn 𝒱 → 𝔤.SubQ z 𝒱 → ∃ f ∈ 𝒱, eJ J f ≠ 0) ∧
    ∀ a : 𝔤.Z → ℂ, LocalFactorsTheory.Laurent (qv v) a → (∀ j z, a (fun i => z (π j i) + c j i) = a z) →
      ∃ h : FnL n v, IsLocallyConstant h ∧ HasCompactSupport h ∧
        (∀ 𝒱, IrrAdmFn 𝒱 → (∀ z, 𝔤.SubQ z 𝒱 → ∀ f ∈ 𝒱, rightConvolution₂ h f = a z • eJ J f) ∧
          ((∀ z, ¬ 𝔤.SubQ z 𝒱) → ∀ f ∈ 𝒱, rightConvolution₂ h f = 0)) ∧
        (𝔤.β.r = 1 → ∀ j, 1 ≤ j → j < n → ∀ ν : Measure (unipotentRadicalGL (om n j) (Fv F v)), ν.IsHaarMeasure →
          ∀ x y, ∫ u, h (x * u.1 * y) ∂ν = 0)
def InSep (n : ℕ) (v : Pl F) : Prop := ∀ h : FnL n v, IsLocallyConstant h → HasCompactSupport h →
  (∀ 𝒱, IrrAdmFn 𝒱 → ∀ f ∈ 𝒱, rightConvolution₂ h f = 0) → h = 0
def InGen (n : ℕ) (χ : AddChar (Fv F v) Circle) : Prop := ∀ (𝔤 : Fam n v) z 𝒱, IrrAdmFn 𝒱 → IsWhittakerSpace χ 𝒱 →
  𝔤.SubQ z 𝒱 → 𝒱 ≤ 𝔤.FamilyWhittakerModel χ z
def InSupp (n : ℕ) (χ : AddChar (Fv F v) Circle) : Prop :=
  (∀ 𝒱 : Submodule ℂ (FnL n v), IrrAdmFn 𝒱 → ∃ 𝔤 : Fam n v, 𝔤.IsSupercuspidalFamily₂ ∧ ∃ z, 𝔤.SubQ z 𝒱) ∧
  (∀ 𝒱 : Submodule ℂ (FnL n v), IrrAdmFn 𝒱 → (∃ W ∈ 𝒱, W ≠ 0 ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W) →
    ∃ 𝔤 : Fam n v, 𝔤.Unr ∧ ∃ z, 𝔤.SubQ z 𝒱) ∧
  (∀ (𝔣 : Fam n v) z, ∃ 𝒱, IrrAdmFn 𝒱 ∧ 𝒱 ≤ 𝔣.FamilyWhittakerModel χ z) ∧ ∃ 𝔤 : Fam n v, 𝔤.IsSupercuspidalFamily₂ ∧ 𝔤.β.r = 1
def KirillovRestrictionOnto (n : ℕ) (χ : AddChar (Fv F v) Circle) : Prop := ∀ P : Submodule ℂ (FnL n v), P ≠ ⊥ → IsRightInvariantSpace P →
  (∀ W ∈ P, FSmooth W) → IsWhittakerSpace χ P → ∀ J : Subgroup (GL (Fin n) (Fv F v)),
  IsOpen (J : Set (GL (Fin n) (Fv F v))) → J ≤ IntegralGLSubgroup v _ → (∀ u ∈ J, UniT u → χ (supA u.val) = 1) →
  ∃ W ∈ P, ∀ p : GL (Fin n) (Fv F v), eA n _ ᵥ* p.val = eA n _ →
    (p ∈ J → W p = 1) ∧ (W p ≠ 0 → ∃ u, UniT u ∧ u⁻¹ * p ∈ J)
end loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n) (C : SemilocalMetaplecticCovers ψ n)
  (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ)
def InGamMul : Prop := ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v (𝔣 𝔤 : Fam n v.1) z z',
  𝔣.FamilyWhittakerModel (ψ.loc v) z ⊓ 𝔤.FamilyWhittakerModel (ψ.loc v) z' ≠ ⊥ → ∀ s : ℂ,
    gN ℒ (𝒲 v) 𝔣 (fun i => z i + s) * gD ℒ (𝒲 v) 𝔤 (fun i => z' i + s) =
    gN ℒ (𝒲 v) 𝔤 (fun i => z' i + s) * gD ℒ (𝒲 v) 𝔣 (fun i => z i + s)
def InSpecL : Prop := l.m.μ.IsMulRightInvariant ∧ l.m.μ l.m.D < ⊤ ∧ (∀ v : Pl F, (localHaarGL n v).IsMulRightInvariant) ∧
  (∀ μ : Measure (GL (Fin n) (RR F S0)), μ.IsHaarMeasure → μ.IsMulRightInvariant) ∧
  ∀ A ∈ C2 ((ΓL F S0 _).subgroupOf (G1 F S0 _)) (𝒩L F S0 _) l.m.μ l.m.D,
    (∀ ρ, l.Cusp ρ → ∀ φ ∈ ρ, ∫ g in l.m.D, A g * starRingEnd ℂ (φ g) ∂l.m.μ = 0) → A = 0
def InFourier : Prop := ∀ ρ, l.Cusp ρ → ∀ φ ∈ ρ, (WL ψ l (ex φ) = 0 → φ = 0) ∧
  (IsSmoothKFiniteGL (ex φ) → ∀ Rp : Set (GL (Fin n) F), (∀ p ∈ Rp, eA n F ᵥ* p.val = eA n F) →
    (∀ p : GL (Fin n) F, eA n F ᵥ* p.val = eA n F → ∃! r, r ∈ Rp ∧ UniT (p * r⁻¹)) →
    ∀ a, HasSum (fun r : Rp => WL ψ l (ex φ) (rationalToAdelicGL₃ r.1 * a)) (ex φ a))
def FlathUniquenessGL : Prop := ∀ ρ, l.Cusp ρ → (∃ 𝒰, IsCompL ψ l ρ 𝒰) ∧ ∀ 𝒰, IsCompL ψ l ρ 𝒰 →
  (∀ φ ∈ ρ, FinSmooth (ex φ) → ∀ h0 W, IsPureWhittakerTensorGL 𝒰 W → ∃ φ' ∈ ρ,
    ex φ' ∈ Submodule.span ℂ (Set.range fun h => rt ((1, h) : AdelicGL F S0 (Fin n)) (ex φ)) ∧
    ∀ g h, WL ψ l (ex φ') (g, h) = WL ψ l (ex φ) (g, h0) * whittakerEulerProduct W h) ∧
  ∀ v (𝔣 : Fam n v.1) z, 𝔣.Unr → 𝒰 v ≤ 𝔣.FamilyWhittakerModel (ψ.loc v) z → (∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W) → ∀ i, |(z i).re| ≤ 1 / 2
def InBddL : Prop := ∀ μ : Measure (GL (Fin n) (RR F S0)), μ.IsHaarMeasure → ∀ ρ, l.Cusp ρ → ∀ φ ∈ ρ,
  (FinSmooth (ex φ) → ∀ η, Test η → ∃ B, ∀ a, ‖conv μ (ex φ) η a‖ ≤ B) ∧
  (IsSmoothKFiniteGL (ex φ) → ∃ η, Test η ∧ conv μ (ex φ) η = ex φ)
def PeterWeylDensity : Prop := ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] (f : K → ℂ), Continuous f → ∀ e > (0 : ℝ), ∃ f' : K → ℂ, Continuous f' ∧ (∀ k, ‖f k - f' k‖ < e) ∧
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun p : K × K => fun k => f' (p.1 * k * p.2)))
def WhittakerOccursIn (σ : Submodule ℂ (GA F S0 n → ℂ)) (WR : SAdicSymplecticGroup F S0 n → ℂ) : Prop :=
  ∃ φ ∈ σ, IsSmoothKFiniteSp φ ∧ ∃ h0, WR = fun g => Wφ ψ m φ (g, h0)
def WhittakerUniquenessSemilocal : Prop := ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 →
  (∀ σ', InT ψ m σ0 σ' → ∀ WR, WhittakerOccursIn ψ m σ' WR → WhittakerOccursIn ψ m σ WR) ∧
  (∀ WR W, WhittakerOccursIn ψ m σ WR → IsPureWhittakerTensorSp 𝒲 W → ∃ φ ∈ σ, IsSmoothKFiniteSp φ ∧
    ∀ g h, Wφ ψ m φ (g, h) = WR g * ∏ᶠ v, W v (spMap (finiteAdeleEval v) h)) ∧
  ∀ φ ∈ σ, IsSmoothKFiniteSp φ → ∀ N : ℕ, ∃ B, ∀ g, ∃ γ, ‖φ g‖ * (1 + htA (ιG S0 γ * g)) ^ N ≤ B
def InEis : Prop := ∀ ρ, l.Cusp ρ → ∀ Rp, IsRepsP Rp → ∀ ν E, IsQ (ΓG S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) ν E →
  (∀ du f, Sec C M ρ du f → ∃ X : ℝ, ∀ s : ℂ, X < s.re → ∀ x, Summable fun γ : Rp => eisT C M ε (fl C M s f) x γ) ∧
  ∀ f, Sec C M ρ false f → ∃ (D : ℂ → ℂ) (Et : ℂ → AdelicMetaplecticGroup C M → ℂ) (k : ℕ) (μ : Fin k → ℂ → ℂ)
    (f' : Fin k → AdelicMetaplecticGroup C M → ℂ) (X : ℝ), Differentiable ℂ D ∧ D ≠ 0 ∧ (∀ j, Differentiable ℂ (μ j) ∧ Sec C M ρ true (f' j)) ∧
    (∀ x, Differentiable ℂ fun s => Et s x) ∧ (∀ s, GenFn C M (Et s)) ∧
    (∀ s₀, ∃ B r : ℝ, ∀ᶠ s in nhds s₀, ∀ x, ‖Et s x‖ ≤ B * (1 + htA (prH C M x)) ^ r) ∧
    (∀ s : ℂ, X < s.re → ∀ x, Et s x = D s * eis C M ε Rp (fl C M s f) x ∧
      Integrable (fun u => fl C M s f ((longWeylElementLift C M)⁻¹ * nH C M u.1 * x)) ν ∧
      D s * (ε (longWeylElementLift C M) * ∫ u, fl C M s f ((longWeylElementLift C M)⁻¹ * nH C M u.1 * x) ∂ν) = ∑ j, μ j s * fl C M (-s) (f' j) x) ∧
    ∀ s : ℂ, s.re < -X → ∀ x, Et s x = ∑ j, μ j s * eis C M ε Rp (fl C M (-s) (f' j)) x
structure GenericLocalParameters (𝒰 : PMs S0 n) where
  fam : (v : Pf F S0) → Fam n v.1
  z : ∀ v, (fam v).Z
  le : ∀ v, 𝒰 v ≤ (fam v).FamilyWhittakerModel (ψ.loc v) (z v)
def UnrOff {𝒰 : PMs S0 n} (p : GenericLocalParameters ψ 𝒰) (𝒲 : WMs S0 n) (S : Finset (Pf F S0)) : Prop :=
  ∀ v ∉ S, (p.fam v).Good (ψ.loc v) ∧ (∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W) ∧ ∃ W ∈ 𝒲 v, IsNormalizedSphericalSp W
def PartialLFunction {𝒰 : PMs S0 n} (p : GenericLocalParameters ψ 𝒰) (𝒲 : WMs S0 n) (S : Finset (Pf F S0)) (s : ℂ) : ℂ :=
  ∏' v : {v // v ∉ S}, (iL ℒ (𝒲 v) (p.fam v) fun i => s + p.z v i)⁻¹
def LSd {𝒰 : PMs S0 n} (p : GenericLocalParameters ψ 𝒰) (𝒲 : WMs S0 n) (S : Finset (Pf F S0)) (s : ℂ) : ℂ :=
  ∏' v : {v // v ∉ S}, (iLd ℒ (𝒲 v) (p.fam v) fun i => s - p.z v i)⁻¹
def RankinSelbergFunctionalEquation : Prop := ∀ ρ 𝒰, l.Cusp ρ → IsCompL ψ l ρ 𝒰 → ∃ gn gd : ℂ → ℂ, Differentiable ℂ gn ∧
  Differentiable ℂ gd ∧ gn ≠ 0 ∧ gd ≠ 0 ∧ ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ (p : GenericLocalParameters ψ 𝒰) S,
  UnrOff ψ p 𝒲 S → ∃ (D A B : ℂ → ℂ) (X : ℝ), Differentiable ℂ D ∧ D ≠ 0 ∧ Differentiable ℂ A ∧
    Differentiable ℂ B ∧ (∀ s : ℂ, X < s.re → A s = D s * PartialLFunction ψ ℒ p 𝒲 S (s + 1 / 2) ∧
      B (-s) = D (-s) * LSd ψ ℒ p 𝒲 S (s + 1 / 2)) ∧
    ∀ s, A s * (gd s * ∏ v ∈ S, gD ℒ (𝒲 v) (p.fam v) fun i => p.z v i + s) =
      B s * (gn s * ∏ v ∈ S, gN ℒ (𝒲 v) (p.fam v) fun i => p.z v i + s)
def GodementModerateGrowth (S0 : Finset (Pl F)) (n : ℕ) : Prop := ∀ Rp, IsRepsP Rp → ∀ x : ℝ, (n : ℝ) + 1 < x → ∃ B r : ℝ,
  ∀ g : GA F S0 n, ∀ s : Finset Rp, ∑ γ ∈ s, AdelicIwasawaHeight (ιG S0 γ.1 * g) ^ x ≤ B * (1 + htA g) ^ r
def InProdHaar : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (A B : Subgroup H) (μ : Measure H) (α : Measure A) (β : Measure B), IsClosed (A : Set H) →
  IsClosed (B : Set H) → IsCompact ((A ⊓ B : Subgroup H) : Set H) → IsOpen {g | ∃ a ∈ A, ∃ b ∈ B, g = a * b} →
  μ.IsHaarMeasure → μ.IsMulRightInvariant → α.IsHaarMeasure → β.IsHaarMeasure →
  ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : H → ENNReal, Measurable φ →
    ∫⁻ g in {g | ∃ a ∈ A, ∃ b ∈ B, g = a * b}, φ g ∂μ = c * ∫⁻ a, ∫⁻ b, φ (a.1 * (b.1)⁻¹) ∂β ∂α
structure InputsEis : Prop where
  eps : IsEps C M ε
  loc : ∀ v : Pf F S0, InBern n v.1 ∧ InSep n v.1 ∧ InGen n (ψ.loc v) ∧ InSupp n (ψ.loc v) ∧ KirillovRestrictionOnto n (ψ.loc v)
  gam : InGamMul ψ m σ0 ℒ
  spec : InSpecL l
  four : InFourier ψ l
  flath : FlathUniquenessGL ψ l
  bdd : InBddL l
  pw : PeterWeylDensity
  whR : WhittakerUniquenessSemilocal ψ m σ0
  eis : InEis ψ M C l ε
  rs : RankinSelbergFunctionalEquation ψ m σ0 ℒ l
  god : GodementModerateGrowth S0 n
  prod : InProdHaar
  qU : ∃ ν E, IsQ (ΓG S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) ν E
end SymplecticTransfer
