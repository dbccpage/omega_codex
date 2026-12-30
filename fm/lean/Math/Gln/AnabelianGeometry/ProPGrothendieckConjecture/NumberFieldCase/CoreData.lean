import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Module Filter Matrix
open scoped Pointwise
section
variable {G X Y : Type} [Group G] (R : Type) [Field R] (ρ : G →* Equiv.Perm X) (σ : G →* Equiv.Perm Y)
def ac (g : G) : End R (X → R) := LinearMap.funLeft R R (ρ g⁻¹)
def meanOfConjugates (c : G) : End R (X → R) := ((Set.range fun g => ρ (g * c * g⁻¹)).ncard : R)⁻¹ • ∑ᶠ s ∈ Set.range fun g => ρ (g * c * g⁻¹), LinearMap.funLeft R R s
def ConjugationEigenspace (c : G) (t : ℚ) : Submodule R (X → R) := (meanOfConjugates R ρ c).eigenspace (t : R)
variable {R}
def IsStableUnderSet (S : Set G) (A : Submodule R (X → R)) : Prop := ∀ g ∈ S, A.map (ac R ρ g) ≤ A
def gs (A : Submodule R (X → R)) : Submodule R (X → R) := ⨆ g, A.map (ac R ρ g)
def fx (S : Set G) (A : Submodule R (X → R)) : ℕ := finrank R ↥(A ⊓ ⨅ g ∈ S, (ac R ρ g).eqLocus 1)
def NormKills (p : ℕ) (d : G) (A : Submodule R (X → R)) : Prop := A ≤ LinearMap.ker (∑ i ∈ Finset.range p, ac R ρ (d ^ i))
def pr : G →* Equiv.Perm (X × Y) := .mk' (fun g => (ρ g).prodCongr (σ g)) fun g h => by ext x <;> simp
def sm : G →* Equiv.Perm (X ⊕ Y) := (Equiv.Perm.sumCongrHom X Y).comp (ρ.prod σ)
def Eqv (S : Set G) (φ : Matrix Y X R) : Prop := ∀ g ∈ S, ∀ y x, φ (σ g y) (ρ g x) = φ y x
variable [Fintype X]
def Gd (φ : Matrix Y X R) (f : X → R) : Prop := ∀ g, φ *ᵥ ac R ρ g f = ac R σ g (φ *ᵥ f)
def pp (A : Submodule R (X → R)) : Submodule R (X → R) := ⨅ u ∈ A, LinearMap.ker (dotProductBilin R R u)
def gr (φ : Matrix Y X R) (A : Submodule R (X → R)) : Submodule R (X ⊕ Y → R) :=
  A.map ((LinearEquiv.sumArrowLequivProdArrow X Y R R).symm.toLinearMap.comp (LinearMap.id.prod φ.mulVecLin))
open Classical in
def jm (R : Type) [Field R] (J : Y → X) : Matrix Y X R := .of fun y x => if J y = x then 1 else 0
end
section
variable (p : ℕ) [Fact p.Prime] {X Y : Type}
abbrev UnitsModPrimePow (r : ℕ) : Type := (ZMod (p ^ (r + 1)))ˣ
def ru (r : ℕ) : ℤ_[p]ˣ →* UnitsModPrimePow p r := Units.map (PadicInt.toZModPow (r + 1)).toMonoidHom
def UnitsReductionKernel (r : ℕ) : Subgroup (UnitsModPrimePow p r) := (ZMod.unitsMap (pow_dvd_pow p r.le_succ)).ker
variable {p} {R : Type} [Field R]
def nw (r : ℕ) (A : Submodule R (X → R)) : Submodule R (X × UnitsModPrimePow p r → R) := (⨅ a, A.comap (LinearMap.funLeft R R (·, a))) ⊓
  ⨅ (x) (a), LinearMap.ker (∑ᶠ b ∈ UnitsReductionKernel p r, LinearMap.proj (x, a * b) : (X × UnitsModPrimePow p r → R) →ₗ[R] R)
def tm (r : ℕ) (φ : Matrix Y X R) : Matrix (Y × UnitsModPrimePow p r) (X × UnitsModPrimePow p r) R := φ.kronecker 1
def tc {r : ℕ} (ψ : UnitsModPrimePow p r →* Rˣ) : (X → R) →ₗ[R] (X × UnitsModPrimePow p r → R) := LinearMap.pi fun y => (ψ y.2 : R) • LinearMap.proj y.1
def bc (A : Submodule ℚ (X → ℚ)) : Submodule ℂ_[p] (X → ℂ_[p]) := Submodule.span _ ((fun m x => ((m x : ℚ) : ℂ_[p])) '' (A : Set (X → ℚ)))
def mc [Fintype X] (φ : Matrix Y X ℚ) : (X → ℂ_[p]) →ₗ[ℂ_[p]] (Y → ℂ_[p]) := (φ.map ((↑) : ℚ → ℂ_[p])).mulVecLin
variable (p) (Ω : Type) [Field Ω] [Algebra ℚ Ω]
abbrev RatGaloisGroup : Type := Ω ≃ₐ[ℚ] Ω
structure Fr where
  lg : ℂ_[p] → ℂ_[p]
  τ : Ω →+* ℂ_[p]
  w : Ideal (𝓞 Ω)
  c : RatGaloisGroup Ω
  a : (RatGaloisGroup Ω → ℂ_[p]) → (Ω →+* ℂ_[p]) → ℂ_[p]
  hl : IsPadicLogOnNormOne lg
  hw : IsPlaceOfEmbedding₃ τ w
  hc : IsComplexConjugationMap c
  ty : IsAdditiveCharacterType a
  rd : ∀ (F : IntermediateField ℚ Ω) [NumberField F] (ψ : (Ω ≃ₐ[F] Ω) →* Multiplicative ℂ_[p]) f, IsFiniteRankAdditiveMap F.fixingSubgroup f → (∀ g, (ψ g).toAdd = f (rs F g)) →
    ∃ (d : _) (b : (F →+* ℂ_[p]) → ℂ_[p]), Fd p ψ d ∧ (∀ x : 𝓞 F, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → (om d (Ideal.span {x})).toAdd = ∑ s, b s * lg (s x)) ∧ ∀ t, a f t = b (t.comp (algebraMap F Ω))
variable {Ω}
def cr (r : ℕ) : RatGaloisGroup Ω →* UnitsModPrimePow p r := (ru p r).comp (cy p ℚ Ω)
def tw (ρ : RatGaloisGroup Ω →* Equiv.Perm X) (r : ℕ) : RatGaloisGroup Ω →* Equiv.Perm (X × UnitsModPrimePow p r) := pr ρ ((MulAction.toPermHom _ _).comp (cr p r))
variable {p} (Φ : Fr p Ω) (ρ : RatGaloisGroup Ω →* Equiv.Perm X) (σ : RatGaloisGroup Ω →* Equiv.Perm Y)
def HasOpenKernel₃ : Prop := IsOpen (ρ.ker : Set (RatGaloisGroup Ω))
def Fr.D : Subgroup (RatGaloisGroup Ω) := MulAction.stabilizer _ Φ.w
def Fr.UnitLogarithmSpan : Submodule ℂ_[p] (X → ℂ_[p]) := Submodule.span _ {v | ∃ u : X → (𝓞 Ω)ˣ, (∀ g x, ((u (ρ g x) : 𝓞 Ω) : Ω) = g ((u x : 𝓞 Ω) : Ω)) ∧ v = fun x => Φ.lg (Φ.τ ((u x : 𝓞 Ω) : Ω))}
def IsEquivariantCharacterFamily (U : Subgroup (RatGaloisGroup Ω)) (f : RatGaloisGroup Ω → X → ℂ_[p]) : Prop := U.Normal ∧ IsOpen (U : Set (RatGaloisGroup Ω)) ∧ (∀ y, IsFiniteRankAdditiveMap U (f · y)) ∧ ∀ g, ∀ x ∈ U, ∀ y, f (g * x * g⁻¹) (ρ g y) = f x y
def Fr.wt (f : RatGaloisGroup Ω → X → ℂ_[p]) : X → ℂ_[p] := fun y => Φ.a (f · y) Φ.τ
def Fr.WeightsOfFamilies (A : Submodule ℚ (X → ℚ)) : Set (X → ℂ_[p]) := {v | ∃ U f, IsEquivariantCharacterFamily ρ U f ∧ (∀ x ∈ U ⊓ Φ.D, f x ∈ bc A) ∧ v = Φ.wt f}
def Fr.H (A : Submodule ℚ (X → ℚ)) : Submodule ℂ_[p] (X → ℂ_[p]) := Submodule.span _ (Φ.WeightsOfFamilies ρ A)
def Fr.I (U : Subgroup (RatGaloisGroup Ω)) (T A : Submodule ℚ (X → ℚ)) (θ : ℤ_[p]ˣ →* ℂ_[p]) : Submodule ℂ_[p] (↥(U ⊓ (cy p ℚ Ω).ker) → X → ℂ_[p]) := Submodule.span _
  {f | (∀ y, IsFiniteRankAdditiveMap ⊤ (f · y)) ∧ (∀ g x x' y, x'.1 = g * x.1 * g⁻¹ → f x' (ρ g y) = θ (cy p ℚ Ω g) * f x y) ∧ ∀ x, f x ∈ bc T ∧ (x.1 ∈ Φ.D → f x ∈ bc A) ∧
    ∀ q : Ideal (𝓞 Ω), q.IsMaximal → (p : 𝓞 Ω) ∉ q → x.1 ∈ q.inertia (RatGaloisGroup Ω) → f x = 0}
variable [Fintype X] [Fintype Y]
def Fr.C : Submodule ℂ_[p] (X → ℂ_[p]) := pp (Φ.UnitLogarithmSpan ρ)
def Fr.PreservesLocalImages (φ : Matrix Y X ℚ) : Prop := ∀ U f, IsEquivariantCharacterFamily ρ U f → ∃ U' f', IsEquivariantCharacterFamily σ U' f' ∧ ∀ x ∈ U' ⊓ Φ.D, f' x = mc (p := p) φ (f x)
def Fr.PreservesUnitAnnihilators (φ : Matrix Y X ℚ) : Prop := ∀ᶠ r in atTop, (Φ.C (tw p ρ r) ⊓ nw r ⊤).map (mc (tm r φ)) ≤ Φ.C (tw p σ r)
variable (p) in
def IsCharacterClosedSubgroup (H : Subgroup (RatGaloisGroup Ω)) : Prop := IsClosed (H : Set (RatGaloisGroup Ω)) ∧ H ≤ (cr p 0).ker ∧ ∀ (U : Subgroup (RatGaloisGroup Ω)) (z : RatGaloisGroup Ω → ℂ_[p]), IsFiniteRankAdditiveMap U z → H ≤ U → ∀ x ∈ H, z x = 0
variable (p) in
def IsContinuousHomToQuotient (H L K : Subgroup (RatGaloisGroup Ω)) (h : RatGaloisGroup Ω → RatGaloisGroup Ω) : Prop := IsCharacterClosedSubgroup p H ∧ H ≤ L ∧ (∀ l ∈ L, ∀ x ∈ H, l * x * l⁻¹ ∈ H) ∧ IsOpen (L : Set (RatGaloisGroup Ω)) ∧ IsOpen (K : Set (RatGaloisGroup Ω)) ∧
  (∀ x ∈ K, h x ∈ L ∧ ∀ y ∈ K, (h (x * y))⁻¹ * (h x * h y) ∈ H) ∧ ∀ V : Subgroup (RatGaloisGroup Ω), IsOpen (V : Set (RatGaloisGroup Ω)) → H ≤ V → IsOpen {x | x ∈ K ∧ h x ∈ V}
def Fr.Lw (H K : Subgroup (RatGaloisGroup Ω)) (h J : RatGaloisGroup Ω → RatGaloisGroup Ω) : Prop := ∀ d ∈ Φ.D, ∀ x ∈ K, ∀ i, (J (d * i * x))⁻¹ * (d * J i * h x) ∈ H
end
def ForallWeightData (T : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω], Fr p Ω → Prop) : Prop := KummerCharacters₂.E.ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ Φ, T p Ω Φ
def ForallPermutationRep (T : ∀ (p : ℕ) [Fact p.Prime] (Ω X : Type) [Field Ω] [Algebra ℚ Ω] [Fintype X], Fr p Ω → (RatGaloisGroup Ω →* Equiv.Perm X) → Prop) : Prop :=
  ForallWeightData fun p _ Ω _ _ Φ => ∀ (X : Type) [Fintype X] (ρ : RatGaloisGroup Ω →* Equiv.Perm X), HasOpenKernel₃ ρ → T p Ω X Φ ρ
def ForallPermutationRepPair (T : ∀ (p : ℕ) [Fact p.Prime] (Ω X Y : Type) [Field Ω] [Algebra ℚ Ω] [Fintype X] [Fintype Y], Fr p Ω → (RatGaloisGroup Ω →* Equiv.Perm X) → (RatGaloisGroup Ω →* Equiv.Perm Y) → Prop) : Prop :=
  ForallPermutationRep fun p _ Ω X _ _ _ Φ ρ => ∀ (Y : Type) [Fintype Y] (σ : RatGaloisGroup Ω →* Equiv.Perm Y), HasOpenKernel₃ σ → T p Ω X Y Φ ρ σ
def ForallLocalHomData (T : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω], Fr p Ω → (H L K : Subgroup (RatGaloisGroup Ω)) → (h J : RatGaloisGroup Ω → RatGaloisGroup Ω) → Prop) : Prop :=
  ForallWeightData fun p _ Ω _ _ Φ => ∀ H L K h J, IsContinuousHomToQuotient p H L K h → Φ.Lw H K h J → T p Ω Φ H L K h J
def WeightDataExists : Prop := KummerCharacters₂.E.ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ lg τ, IsPadicLogOnNormOne lg → ∃ Φ : Fr p Ω, Φ.lg = lg ∧ Φ.τ = τ
def AnnihilatorLinearAlgebra : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Type) [Fintype X], (∀ (R : Type) [Field R] [CharZero R] (A : Submodule R (X → R)), pp (pp A) = A ∧ finrank R A + finrank R (pp A) = Fintype.card X ∧
    ∀ r, finrank R (nw (p := p) (r + 1) A) = finrank R A * (p ^ r * (p - 1) ^ 2)) ∧ ∀ A : Submodule ℚ (X → ℚ), finrank ℂ_[p] (bc (p := p) A) = finrank ℚ A ∧ bc (pp A) = pp (bc (p := p) A) ∧ IsCompl A (pp A) ∧
  (∀ A', bc (A ⊓ A') = bc (p := p) A ⊓ bc A') ∧ (∀ r, bc (nw r A) = nw (p := p) r (bc (p := p) A)) ∧ (∀ (Y : Type) (φ : Matrix Y X ℚ), bc (A.map φ.mulVecLin) = (bc A).map (mc (p := p) φ)) ∧
  ∃ e : Matrix X X ℚ, eᵀ = e ∧ e * e = e ∧ LinearMap.range e.mulVecLin = A ∧ (∀ b : Matrix X X ℚ, A.map b.mulVecLin ≤ A → A.map bᵀ.mulVecLin ≤ A → b * e = e * b) ∧
    ∀ S : Submodule ℂ_[p] (X → ℂ_[p]), S.map (mc e) ≤ S → finrank ℂ_[p] ↥(S ⊓ bc A) + finrank ℂ_[p] ↥(pp S ⊓ bc A) = finrank ℚ A
def HS : Prop := ForallPermutationRep fun _ _ _ _ _ _ _ Φ ρ => (∀ A, (Φ.H ρ A : Set _) = Φ.WeightsOfFamilies ρ A ∧ Φ.H ρ A ≤ Φ.C ρ ⊓ bc A) ∧ ∀ U f, IsEquivariantCharacterFamily ρ U f → Φ.wt f = 0 → ∀ x ∈ U, f x = 0
def OpenKernelAndEquivariantMaps : Prop := ForallPermutationRepPair fun p _ _ _ _ _ _ _ _ Φ ρ σ => HasOpenKernel₃ (sm ρ σ) ∧ (∀ r, HasOpenKernel₃ (tw p ρ r)) ∧ ∀ φ, (Eqv ρ σ ⊤ φ → (Φ.UnitLogarithmSpan ρ).map (mc φ) ≤ Φ.UnitLogarithmSpan σ ∧ (Φ.C ρ).map (mc φ) ≤ Φ.C σ ∧ ∀ U f, IsEquivariantCharacterFamily ρ U f → IsEquivariantCharacterFamily σ U (mc (p := p) φ ∘ f)) ∧
  (Φ.PreservesLocalImages ρ σ φ → ∀ A, (Φ.H ρ A).map (mc φ) ≤ Φ.H σ (A.map φ.mulVecLin) ∧ finrank ℂ_[p] (Φ.H ρ A) ≤ finrank ℂ_[p] (Φ.H (sm ρ σ) (gr φ A)))
def DimensionOnNewParts : Prop := ForallWeightData fun p _ Ω _ _ Φ => ∀ U : OpenNormalSubgroup (RatGaloisGroup Ω), ∀ᶠ r in atTop, ∀ (X : Type) [Fintype X] (ρ : RatGaloisGroup Ω →* Equiv.Perm X), U.toSubgroup ⊓ (cr p r).ker ≤ ρ.ker →
  ∀ d ∈ U, cr p r d ∈ UnitsReductionKernel p r → ∀ T, IsStableUnderSet ρ ⊤ T → NormKills ρ p d T → finrank ℂ_[p] ↥(Φ.C ρ ⊓ bc T) + fx ρ {Φ.c} T = finrank ℚ T
def GaloisSubgroupFunctionStatement : Prop := KummerCharacters₂.E.ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ (U V : Subgroup (RatGaloisGroup Ω)) (z : RatGaloisGroup Ω → ℂ_[p]), U.Normal → IsOpen (V : Set (RatGaloisGroup Ω)) → IsFiniteRankAdditiveMap U z → (∀ v ∈ V, ∀ x ∈ U, z (v * x * v⁻¹) = z x) →
  ∃ z', IsFiniteRankAdditiveMap V z' ∧ ∀ x ∈ U ⊓ V, z' x = z x
def CharacterClosedLeCyclotomicKer : Prop := KummerCharacters₂.E.ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => (∀ H : Subgroup (RatGaloisGroup Ω), IsCharacterClosedSubgroup p H → H ≤ (cy p ℚ Ω).ker) ∧ (∀ c : RatGaloisGroup Ω, IsComplexConjugationMap c → c * c = 1 ∧ cy p ℚ Ω c = -1) ∧ ∀ (U J : Subgroup (RatGaloisGroup Ω)) (w : Ideal (𝓞 Ω)),
  IsOpen (U : Set (RatGaloisGroup Ω)) → w.IsMaximal → (p : 𝓞 Ω) ∈ w → J.relIndex (w.inertia (RatGaloisGroup Ω)) ≠ 0 → ∀ᶠ r in atTop, ∃ d ∈ U ⊓ J ⊓ w.inertia (RatGaloisGroup Ω), Subgroup.zpowers (cr p r d) = UnitsReductionKernel p r ∧ orderOf (cr p r d) = p
def UltrametricSubspaceStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (V : Type) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V] (W : Submodule ℚ_[p] V), IsClosed (W : Set V) →
  ∀ v ∉ W, ∃ l : V →L[ℚ_[p]] ℚ_[p], l v ≠ 0 ∧ ∀ x ∈ W, l x = 0
def SeriesInfiniteZerosStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (b : ℕ → ℤ_[p]), {e : ℂ_[p] | ‖e‖ < 1 ∧ HasSum (fun n => (b n : ℚ_[p]) • e ^ n) 0}.Infinite → b = 0
def IR : Prop := ∀ (p : ℕ) [Fact p.Prime] (V : Type) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V] [CompleteSpace V] (P : V →L[ℚ_[p]] V) (n k : ℕ) (ev : V →L[ℚ_[p]] (Fin n → ℚ_[p])),
  (∀ v, ‖P v‖ ≤ ‖v‖ ∧ ‖v‖ ≤ max ‖P v‖ ‖ev v‖ ∧ Tendsto (fun N => P^[N] v) atTop (nhds 0)) → ∀ E : Set ℂ_[p], E = {e | ‖e‖ < 1 ∧ k ≤ Module.rank ℂ_[p] (End.eigenspace (P.toLinearMap.baseChange ℂ_[p]) e)} →
  E.Infinite → ∀ e, ‖e‖ < 1 → IsAlgebraic ℚ_[p] e → e ∈ E
def ForallPermutationRepWithSubspaces (T : ∀ (p : ℕ) [Fact p.Prime] (Ω X : Type) [Field Ω] [Algebra ℚ Ω] [Fintype X], Fr p Ω → (RatGaloisGroup Ω →* Equiv.Perm X) → Subgroup (RatGaloisGroup Ω) → (T A : Submodule ℚ (X → ℚ)) → Prop) : Prop :=
  ForallPermutationRep fun p _ Ω X _ _ _ Φ ρ => ∀ (U : OpenNormalSubgroup (RatGaloisGroup Ω)) S A, U.toSubgroup ≤ ρ.ker ⊓ (cr p 0).ker → IsStableUnderSet ρ ⊤ S → IsStableUnderSet ρ Φ.D A → T p Ω X Φ ρ U.toSubgroup S A
def UnitCharacterStatement : Prop := ForallPermutationRepWithSubspaces fun p _ _ _ _ _ _ Φ ρ U T A => ∀ (θ₀ : ℤ_[p]ˣ →* ℂ_[p]) (Θ : Set (ℤ_[p]ˣ →* ℂ_[p])) (k : ℕ), Continuous θ₀ → (∀ u, IsAlgebraic ℚ_[p] (θ₀ u)) → Θ.Infinite →
  (∀ θ ∈ Θ, Continuous θ ∧ (∀ u, IsOfFinOrder u → θ u = θ₀ u) ∧ k ≤ Module.rank ℂ_[p] (Φ.I ρ U T A θ)) → k ≤ Module.rank ℂ_[p] (Φ.I ρ U T A θ₀)
def KummerCharacterStatement : Prop := ForallPermutationRepWithSubspaces fun p _ _ _ _ _ _ Φ ρ U T A => ∀ r (ψ : UnitsModPrimePow p r →* ℂ_[p]ˣ) (θ : ℤ_[p]ˣ →* ℂ_[p]), (∀ u, θ u * ψ (ru p r u) = algebraMap ℚ_[p] ℂ_[p] (u : ℤ_[p])) →
  finrank ℂ_[p] ↥((Φ.UnitLogarithmSpan (tw p ρ r)).comap (tc ψ) ⊓ bc A) ≤ Module.rank ℂ_[p] (Φ.I ρ U ⊤ A θ) ∧ (ψ (-1) = -1 → (∃ d ∈ U, ψ (cr p r d) ≠ 1) → (finrank ℚ T - fx ρ {Φ.c} T : ℕ) ≤ Module.rank ℂ_[p] (Φ.I ρ U T T θ))
def DescentToFiniteLevel : Prop := ForallPermutationRepWithSubspaces fun p _ _ _ _ _ _ Φ ρ U T A => Module.rank ℂ_[p] (Φ.I ρ U T T 1) ≤ finrank ℂ_[p] (Φ.H ρ T) ∧ ∀ r (ψ : UnitsModPrimePow p r →* ℂ_[p]ˣ) (θ : ℤ_[p]ˣ →* ℂ_[p]), (∀ u, θ u * ψ (ru p r u) = 1) →
  ∀ d ∈ U ⊓ Φ.D, cr p r d ∈ UnitsReductionKernel p r → ψ (cr p r d) ≠ 1 → Module.rank ℂ_[p] (Φ.I ρ U ⊤ A θ) ≤ finrank ℂ_[p] ((Φ.H (tw p ρ r) (nw r A)).comap (tc ψ))
def NewPartSubmoduleStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Type) [Fintype X] (r : ℕ), ∀ S ≤ nw r (⊤ : Submodule ℂ_[p] (X → ℂ_[p])), (∀ b : UnitsModPrimePow p r, S.map (LinearMap.funLeft _ _ (Prod.map id (· * b))) ≤ S) →
  finrank ℂ_[p] S = ∑ᶠ (ψ : UnitsModPrimePow p r →* ℂ_[p]ˣ) (_ : ¬ UnitsReductionKernel p r ≤ ψ.ker), finrank ℂ_[p] (S.comap (tc ψ))
def ReflectionInequality : Prop := ForallPermutationRep fun p _ _ _ _ _ _ Φ ρ => ∀ A, IsStableUnderSet ρ Φ.D A → ∀ᶠ r in atTop, finrank ℂ_[p] ↥(Φ.UnitLogarithmSpan (tw p ρ r) ⊓ bc (nw r A)) ≤ finrank ℂ_[p] (Φ.H (tw p ρ r) (nw r A))
def CharacterFamilyRankBound : Prop := ForallPermutationRep fun p _ _ _ _ _ _ Φ ρ => ∀ T, IsStableUnderSet ρ ⊤ T → finrank ℚ T ≤ finrank ℂ_[p] (Φ.H ρ T) + fx ρ {Φ.c} T
def LocalImageEqAnnihilator : Prop := ForallPermutationRep fun p _ _ _ _ _ _ Φ ρ => ∀ᶠ r in atTop, ∀ T, IsStableUnderSet ρ ⊤ T → Φ.H (tw p ρ r) (nw r T) = Φ.C (tw p ρ r) ⊓ bc (nw r T) ∧
  2 * finrank ℂ_[p] (Φ.H (tw p ρ r) (nw r T)) = finrank ℚ (nw (p := p) r T) ∧ 2 * finrank ℂ_[p] ↥(Φ.UnitLogarithmSpan (tw p ρ r) ⊓ bc (nw r T)) = finrank ℚ (nw (p := p) r T)
def PreservationTransfer : Prop := ForallPermutationRepPair fun p _ _ _ _ _ _ _ _ Φ ρ σ => ∀ φ, ((∀ r, Φ.PreservesLocalImages (tw p ρ r) (tw p σ r) (tm r φ)) → Φ.PreservesUnitAnnihilators ρ σ φ) ∧ (Eqv ρ σ Φ.D φ → Φ.PreservesUnitAnnihilators ρ σ φ → Φ.PreservesUnitAnnihilators σ ρ φᵀ)
def SubspaceFunctionBound : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (g : Submodule ℚ V → ℕ) (A : Submodule ℚ V) (S : Set (V ≃ₗ[ℚ] V)) (μ : ℚ), (∀ P Q, g (P ⊔ Q) + g (P ⊓ Q) ≤ g P + g Q) →
  (∀ e ∈ S, A.map e.toLinearMap ≤ A ∧ ∀ P, g (P.map e.toLinearMap) = g P) → (∀ P ≤ A, (∀ e ∈ S, P.map e.toLinearMap ≤ P) → μ * finrank ℚ P ≤ g P) → ∀ P ≤ A, μ * finrank ℚ P ≤ g P
def IsFiniteDimLogarithmVectorSpace {p : ℕ} [Fact p.Prime] {X : Type} (lg : ℂ_[p] → ℂ_[p]) (W : Submodule ℚ (X → ℂ_[p])) : Prop :=
  FiniteDimensional ℚ W ∧ ∀ u ∈ W, ∀ x, u x ∈ Submodule.span ℚ (lg '' {z | ‖z‖ = 1 ∧ IsAlgebraic ℚ z})
def an {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X] (W : Submodule ℚ (X → ℂ_[p])) (P : Submodule ℚ (X → ℚ)) : ℕ := finrank ℚ ↥(W ⊓ Submodule.span ℚ (pp (bc (p := p) P) : Set (X → ℂ_[p])))
def R0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Type) [Fintype X] (lg : ℂ_[p] → ℂ_[p]) (W : Submodule ℚ (X → ℂ_[p])) (A : Submodule ℚ (X → ℚ)) (μ : ℚ), KummerCharacters₂.LogarithmMatrixZeroBlockBound p → IsPadicLogOnNormOne lg → IsFiniteDimLogarithmVectorSpace lg W → 0 ≤ μ →
  (∀ P ≤ A, μ * finrank ℚ P + an W P ≤ finrank ℚ W) → (1 + μ) * finrank ℂ_[p] ↥(pp (Submodule.span ℂ_[p] (W : Set (X → ℂ_[p]))) ⊓ bc A) ≤ finrank ℚ A
def LogarithmVectorsSpanStatement : Prop := ForallPermutationRep fun p _ _ X _ _ _ Φ ρ => ∃ W, IsFiniteDimLogarithmVectorSpace Φ.lg W ∧ Submodule.span ℂ_[p] (W : Set (X → ℂ_[p])) = Φ.UnitLogarithmSpan ρ ∧ ∀ P, an W P + fx ρ {Φ.c} (gs ρ P) = finrank ℚ W + fx ρ ⊤ (gs ρ P)
def PermutationRepRankBound : Prop := ForallPermutationRep fun p _ _ X _ _ _ Φ ρ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ A (S : Set ((X → ℚ) ≃ₗ[ℚ] (X → ℚ))) (μ : ℚ), 0 ≤ μ → fx ρ ⊤ (gs ρ A) = 0 →
  (∀ e ∈ S, A.map e.toLinearMap ≤ A ∧ ((∃ g, e.toLinearMap = ac ℚ ρ g) ∨ ∀ g, Commute (ac ℚ ρ g) e.toLinearMap)) →
  (∀ P ≤ A, (∀ e ∈ S, P.map e.toLinearMap ≤ P) → μ * finrank ℚ P ≤ fx ρ {Φ.c} (gs ρ P)) → (1 + μ) * finrank ℂ_[p] ↥(Φ.C ρ ⊓ bc A) ≤ finrank ℚ A
def ConjugationEigenspaceDecomposition : Prop := ∀ (G X R : Type) [Group G] [Fintype X] [Field R] [CharZero R] (ρ : G →* Equiv.Perm X) (c : G), c * c = 1 → ⨆ t, ConjugationEigenspace R ρ c t = ⊤ ∧ ∀ t, IsStableUnderSet ρ ⊤ (ConjugationEigenspace R ρ c t) ∧
  (∀ T ≤ ConjugationEigenspace R ρ c t, IsStableUnderSet ρ ⊤ T → 2 * (fx ρ {c} T : ℚ) = (1 + t) * finrank R T) ∧ (∃ π : Matrix X X ℚ, πᵀ = π ∧ Eqv ρ ρ ⊤ π ∧ ∀ s, ∀ f ∈ ConjugationEigenspace R ρ c s, π.map ((↑) : ℚ → R) *ᵥ f = if s = t then f else 0) ∧
  (∀ (Y : Type) [Fintype Y] (σ : G →* Equiv.Perm Y) φ, Eqv ρ σ ⊤ φ → (ConjugationEigenspace R ρ c t).map φ.mulVecLin ≤ ConjugationEigenspace R σ c t) ∧
  ∀ s, s * s = 1 → ∀ m, (m ∈ ConjugationEigenspace R ρ c s ↔ ∀ g x, m (ρ (g * c * g⁻¹) x) = s * m x) ∧ (m ∈ ConjugationEigenspace R ρ c s → ∀ f ∈ ConjugationEigenspace R ρ c t, m * f ∈ ConjugationEigenspace R ρ c (s * t))
def ClosedSubgroupFixesRootOfP : Prop := KummerCharacters₂.E.ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ H : Subgroup (RatGaloisGroup Ω), IsCharacterClosedSubgroup p H → ∀ y : Ω, y ^ p = p → ∀ x ∈ H, x y = y
def ConjugatesDifferOnTransitive {G A : Type} [Group G] [Group A] (D W : Subgroup G) (η : W →* A) : Prop := (∀ g, ∃ d ∈ D, d⁻¹ * g ∈ W) ∧
  ∀ g g', g⁻¹ * g' ∉ W → ∃ x ∈ D ⊓ W.normalCore, ∃ y y' : W, y = g⁻¹ * x * g ∧ y' = g'⁻¹ * x * g' ∧ η y ≠ η y'
def ClosedSubgroupCharacterExists : Prop := ForallWeightData fun p _ Ω _ _ Φ => ∀ H : Subgroup (RatGaloisGroup Ω), IsCharacterClosedSubgroup p H → ∃ (W : Subgroup (RatGaloisGroup Ω)) (k : ℕ) (ξ : W →* Multiplicative (ZMod (p ^ k))), W.index = p ∧ H ≤ ξ.ker.map W.subtype ∧
  IsOpen (ξ.ker.map W.subtype : Set (RatGaloisGroup Ω)) ∧ ConjugatesDifferOnTransitive Φ.D W ξ ∧ ∃! q : RatGaloisGroup Ω ⧸ W, Φ.c • q = q
abbrev qt {G : Type} [Group G] (V : Subgroup G) : G →* Equiv.Perm (G ⧸ V) := MulAction.toPermHom _ _
def IsSimpleStableSubmodule {G X R : Type} [Group G] [Field R] (ρ : G →* Equiv.Perm X) (S : Set G) (A : Submodule R (X → R)) : Prop := IsStableUnderSet ρ S A ∧ ∀ P ≤ A, IsStableUnderSet ρ S P → P = ⊥ ∨ P = A
def MonomialRepresentations₂ : Prop := ∀ (G E : Type) [Group G] [Field E] [CharZero E] (D W V : Subgroup G) [Finite (G ⧸ V)] (η : W →* Eˣ) (c g₀ : G) (s : ℚ) (y₀ : W) (P : Submodule E (G ⧸ V → E)), ConjugatesDifferOnTransitive D W η → V ≤ η.ker.map W.subtype →
  c * c = 1 → (∃! q : G ⧸ W, c • q = q) → y₀ = g₀⁻¹ * c * g₀ → (η y₀ : E) = s → (∀ f, f ∈ P ↔ ∀ g (y : W), f (g * y : G) = η y * f g) →
  IsStableUnderSet (qt V) ⊤ P ∧ IsSimpleStableSubmodule (qt V) D P ∧ P ≤ ConjugationEigenspace E (qt V) c (s / W.index) ∧ ∃ f ∈ P, f (1 : G) = 1 ∧ ∀ g ∉ W, f g = 0
def GraphOverSimpleModule : Prop := ForallWeightData fun p _ Ω _ _ Φ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ U : OpenNormalSubgroup (RatGaloisGroup Ω), ∀ᶠ r in atTop, ∀ (X Y E : Type) [Fintype X] [Fintype Y] [Field E] [NumberField E] (ρ : RatGaloisGroup Ω →* Equiv.Perm X) (σ : RatGaloisGroup Ω →* Equiv.Perm Y)
  (J : Y → X) (P : Submodule E (X → E)) (t₀ : ℚ), ∀ d ∈ U, U.toSubgroup ⊓ (cr p r).ker ≤ ρ.ker ⊓ σ.ker → cr p r d ∈ UnitsReductionKernel p r → (∀ g ∈ Φ.D, ∀ y, J (σ g y) = ρ g (J y)) → Φ.PreservesLocalImages ρ σ (jm ℚ J) →
  IsStableUnderSet ρ ⊤ P → IsSimpleStableSubmodule ρ Φ.D P → P ≤ ConjugationEigenspace E ρ Φ.c t₀ → NormKills ρ p d P → ∀ Q, Q = P.map (jm E J).mulVecLin → NormKills σ p d Q →
  (∀ t ≠ t₀, ¬ Q ≤ ⨆ s ≠ t, ConjugationEigenspace E σ Φ.c s → ∃ k : ℚ, 1 ≤ k ∧ 1 - t₀ ≤ (1 - t) * k ∧ (3 + t₀ + (1 + t) * k) * (1 - t₀) ≤ 4) ∧ (t₀ < 0 → -1 < t₀ → Q ≤ ConjugationEigenspace E σ Φ.c t₀ → ∀ f ∈ P, Gd ρ σ (jm E J) f)
def FamilyPullback₂ : Prop := ForallLocalHomData fun _ _ Ω _ _ Φ H L K h J => (∀ (X Y : Type) [Fintype X] [Fintype Y] (ρ : RatGaloisGroup Ω →* Equiv.Perm X) (σ : RatGaloisGroup Ω →* Equiv.Perm Y) (j : Y → X), HasOpenKernel₃ ρ → HasOpenKernel₃ σ →
    (∀ y, ∃ y₀ x₀ g, y = σ g y₀ ∧ (∀ s, σ s y₀ = y₀ → s ∈ K) ∧ (∀ s ∈ H, ρ s x₀ = x₀) ∧ (∀ s, ρ s x₀ = x₀ → s ∈ L) ∧ ∀ i, j (σ i y₀) = ρ (J i) x₀) → Φ.PreservesLocalImages ρ σ (jm ℚ j)) ∧
  ∀ V z, H ≤ V → V ≤ L → IsFiniteRankAdditiveMap V z → ∀ i : RatGaloisGroup Ω, Φ.a (z ∘ h) (Φ.τ.comp i) = Φ.a z (Φ.τ.comp (J i))
def L1 : Prop := ForallLocalHomData fun p _ Ω _ _ Φ _ _ K h J => (∃ U : OpenNormalSubgroup (RatGaloisGroup Ω), ∀ x ∈ U, x ∈ K ∧ cy p ℚ Ω (h x) = cy p ℚ Ω x) ∧ ∀ g i, cy p ℚ Ω (J (g * Φ.c * g⁻¹ * i)) = -cy p ℚ Ω (J i)
def LA : Prop := ForallLocalHomData fun p _ Ω _ _ _ _ _ _ _ J => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ g i, cy p ℚ Ω (J (g * i)) = cy p ℚ Ω g * cy p ℚ Ω (J i)
section
variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] (B : Subalgebra ℚ (Matrix Γ Γ ℚ))
abbrev lm {G : Type} [Group G] (π : G →* Γ) : G →* Equiv.Perm Γ := (MulAction.toPermHom Γ Γ).comp π
def IsInvariantMatrixFamily (S : Set Γ) : Prop := (∀ b ∈ B, bᵀ ∈ B ∧ ∀ y x k, b (y * k) (x * k) = b y x) ∧ ∀ s ∈ S, LinearMap.toMatrix' (ac ℚ (lm (.id Γ)) s) ∈ B
def IsStableUnderMatrices (A : Submodule ℚ (Γ → ℚ)) : Prop := ∀ b ∈ B, A.map b.mulVecLin ≤ A
def IsRankPair (c : Γ) (x : Bool → Submodule ℚ (Γ → ℚ) → ℚ) : Prop := ∀ A, IsStableUnderMatrices B A → x true A + x false A ≤ finrank ℚ A ∧ (IsStableUnderSet (lm (.id Γ)) ⊤ A → x true A = fx (lm (.id Γ)) {c} A ∧ x true A + x false A = finrank ℚ A) ∧
  ∀ i, 0 ≤ x i A ∧ (∀ A', IsStableUnderMatrices B A' → Disjoint A A' → x i (A ⊔ A') = x i A + x i A') ∧ (∀ φ, (∀ b ∈ B, Commute b φ) → Disjoint A (LinearMap.ker φ.mulVecLin) → x i (A.map φ.mulVecLin) = x i A) ∧
    ((∀ P ≤ A, IsStableUnderMatrices B P → P = ⊥ ∨ P = A) → (∀ v ∈ A, ∃ b ∈ B, v = b *ᵥ Pi.single 1 1) → finrank ℚ A * x i (gs (lm (.id Γ)) A) ≤ x i A * (finrank ℚ A + x i (gs (lm (.id Γ)) A)))
end
def DoubleCentralizerTranspose : Prop := ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Subalgebra ℚ (Matrix n n ℚ)), (∀ a ∈ A, aᵀ ∈ A) → Subalgebra.centralizer ℚ (Subalgebra.centralizer ℚ (A : Set (Matrix n n ℚ)) : Set (Matrix n n ℚ)) = A
def ForallFiniteGroupWeightData (T : ∀ (p : ℕ) [Fact p.Prime] (Ω Γ : Type) [Field Ω] [Algebra ℚ Ω] [Group Γ] [Fintype Γ] [DecidableEq Γ], Fr p Ω → (RatGaloisGroup Ω →* Γ) → Prop) : Prop :=
  ForallWeightData fun p _ Ω _ _ Φ => ∀ (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] (π : RatGaloisGroup Ω →* Γ), Function.Surjective π → IsOpen (π.ker : Set (RatGaloisGroup Ω)) → T p Ω Γ Φ π
def BB : Prop := ForallFiniteGroupWeightData fun _ _ _ _ _ _ _ _ _ Φ π => ∃ B, IsInvariantMatrixFamily B (π '' Φ.D) ∧ ∀ φ, Eqv (lm π) (lm π) Φ.D φ ∧ Φ.PreservesUnitAnnihilators (lm π) (lm π) φ ↔ ∀ b ∈ B, Commute b φ
def RankPairStatement : Prop := ForallFiniteGroupWeightData fun p _ _ _ _ _ _ _ _ Φ π => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ B, IsInvariantMatrixFamily B (π '' Φ.D) → (∀ φ, (∀ b ∈ B, Commute b φ) → Φ.PreservesUnitAnnihilators (lm π) (lm π) φ) → ∃ x, IsRankPair B (π Φ.c) x
def RankEqualityCase : Prop := ∀ (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] B (D : Subgroup Γ) (c : Γ) x (φ : Matrix Γ Γ ℚ) V ρ, ρ = lm (.id Γ) → c * c = 1 → IsInvariantMatrixFamily B D → IsRankPair B c x → (∀ b ∈ B, Commute b φ) →
  IsSimpleStableSubmodule ρ ⊤ V → 0 < fx ρ {c} V → fx ρ {c} V < finrank ℚ V → (∀ f ∈ V, Gd ρ ρ φ f) ∨ 2 * fx ρ {c} V = finrank ℚ V ∧ ∃ (θ : Matrix Γ Γ ℚ) (A : Bool → Submodule ℚ (Γ ⊕ Γ → ℚ)), Eqv ρ ρ ⊤ θ ∧
    A true ⊔ A false = gr (θ * φ) V ∧ Disjoint (gs (sm ρ ρ) (A true)) (gs (sm ρ ρ) (A false)) ∧ ∑ i, fx (sm ρ ρ) D (gs (sm ρ ρ) (A i)) = 2 * fx ρ D V ∧
    ∀ i, IsStableUnderSet (sm ρ ρ) D (A i) ∧ (∀ P ≤ A i, P ≠ ⊥ → gs (sm ρ ρ) P = gs (sm ρ ρ) (A i)) ∧ fx (sm ρ ρ) {c} (gs (sm ρ ρ) (A i)) = finrank ℚ (A i) ∧ fx (sm ρ ρ) ⊤ (gs (sm ρ ρ) (A i)) = 0
open Classical in
def SplitPlaceGeneratorReciprocity : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsTotallyComplex K] lg (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative ℂ_[p]) d
  (b : (K →+* ℂ_[p]) → ℂ_[p]) (w : Ideal (𝓞 Ω)) (y : 𝓞 K) (n : ℕ), IsPadicLogOnNormOne lg → IsFiniteRankAdditiveMap ⊤ (fun g => (ψ g).toAdd) → Fd p ψ d → (∀ x : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → (om d (Ideal.span {x})).toAdd = ∑ s, b s * lg (s x)) →
  w.IsMaximal → (p : 𝓞 Ω) ∈ w → MulAction.stabilizer (Ω ≃ₐ[K] Ω) w ≤ ψ.ker → Ideal.span {y} = w.comap (algebraMap (𝓞 K) (𝓞 Ω)) ^ n → ∑ s : K →+* ℂ_[p] with ‖s y‖ = 1, b s * lg (s y) = 0
def EquivariantFamilyStatement : Prop := ForallPermutationRep fun p _ Ω X _ _ _ Φ ρ => ∀ (A : Submodule ℚ (X → ℚ)) (u : X → Ω) (n : X → ℤ) (k : ℕ), (∀ g x, u (ρ g x) = g (u x)) →
  (∀ x, IsIntegral ℤ (p ^ k * u x) ∧ IsIntegral ℤ (p ^ k * (u x)⁻¹) ∧ ‖Φ.τ (u x) / p ^ n x‖ = 1) → (fun x => (n x : ℚ)) ∈ pp A → ∀ v ∈ Φ.H ρ A, ∑ x, v x * Φ.lg (Φ.τ (u x) / p ^ n x) = 0
def LocalImageLeAnnihilator : Prop := ForallPermutationRep fun p _ _ X _ _ _ Φ ρ => ∀ A, IsStableUnderSet ρ Φ.D A → ∃ W, IsFiniteDimLogarithmVectorSpace Φ.lg W ∧ Φ.H ρ A ≤ pp (Submodule.span ℂ_[p] (W : Set (X → ℂ_[p]))) ∧
  ∀ P ≤ A, gs ρ P = gs ρ A → an W P + fx ρ {Φ.c} (gs ρ A) + fx ρ Φ.D (gs ρ A) ≤ finrank ℚ W + fx ρ ⊤ (gs ρ A) + fx ρ Φ.D A
def MatrixCommutesWithGroup : Prop := ForallFiniteGroupWeightData fun p _ _ _ _ _ _ _ _ Φ π => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ φ, Eqv (lm π) (lm π) Φ.D φ → Φ.PreservesUnitAnnihilators (lm π) (lm π) φ → Φ.PreservesLocalImages (lm π) (lm π) φ → ∀ t, t * t ≠ 1 → ∀ f ∈ ConjugationEigenspace ℚ (lm π) Φ.c t,
  (t = 0 → ∀ d ∈ Φ.D, ac ℚ (lm π) d f = f) → Gd (lm π) (lm π) φ f
def OpenSubgroupLocalHomStatement : Prop := ForallLocalHomData fun p _ Ω _ _ Φ H L _ _ J => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ V : Subgroup (RatGaloisGroup Ω), IsOpen (V : Set (RatGaloisGroup Ω)) → H ≤ V → V ≤ L → ∀ f : RatGaloisGroup Ω ⧸ V → ℚ,
  (f ∈ LinearMap.range (meanOfConjugates ℚ (qt V) Φ.c) ∨ ∀ d ∈ Φ.D, ac ℚ (qt V) d f = f) → ∀ g i, f (g * J i : RatGaloisGroup Ω) = f (J (g * i))
def ForallClosedSubgroupPair (T : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω], Fr p Ω → (H L : Subgroup (RatGaloisGroup Ω)) → Prop) : Prop :=
  ForallWeightData fun p _ Ω _ _ Φ => ∀ H L : Subgroup (RatGaloisGroup Ω), IsCharacterClosedSubgroup p H → H ≤ L → IsOpen (L : Set (RatGaloisGroup Ω)) → T p Ω Φ H L
def WeightsSeparateEmbeddings : Prop := ForallClosedSubgroupPair fun p _ Ω _ _ Φ H L => ∀ β β' : RatGaloisGroup Ω, (∀ V : Subgroup (RatGaloisGroup Ω), IsOpen (V : Set (RatGaloisGroup Ω)) → H ≤ V → V ≤ L → ∀ᶠ r in atTop, ∀ z : RatGaloisGroup Ω → ℂ_[p], IsFiniteRankAdditiveMap (V ⊓ (cr p r).ker) z →
  (∀ v ∈ V, cr p r v ∈ UnitsReductionKernel p r → cr p r v ≠ 1 → ∀ x ∈ V ⊓ (cr p r).ker, ∑ i ∈ Finset.range p, z (v ^ i * x * (v ^ i)⁻¹) = 0) →
    ∀ d ∈ Φ.D, Φ.a z (Φ.τ.comp (d * β : RatGaloisGroup Ω)) = Φ.a z (Φ.τ.comp (d * β' : RatGaloisGroup Ω))) → β⁻¹ * β' ∈ H
def InertiaAgreementStatement : Prop := ForallClosedSubgroupPair fun _ _ Ω _ _ Φ H _ => ∀ (β β' : RatGaloisGroup Ω) (J : Subgroup (RatGaloisGroup Ω)), J.relIndex (Φ.w.inertia (RatGaloisGroup Ω)) ≠ 0 → (∀ x ∈ J, (β⁻¹ * x * β)⁻¹ * (β'⁻¹ * x * β') ∈ H) → β⁻¹ * β' ∈ H
def NormalizedSubgroupStatement : Prop := ForallClosedSubgroupPair fun _ _ Ω _ _ _ H L => ∀ N : Subgroup (RatGaloisGroup Ω), (∀ l ∈ L, ∀ x ∈ N, l * x * l⁻¹ ∈ N) → (N ⊓ L ≤ H ∨ N ≤ L ∧ ⁅N, N⁆ ≤ H ∧ ∀ l ∈ L, ∀ x ∈ H, l * x * l⁻¹ ∈ H) → N ≤ H
def ThreePlacesCase : Prop := ForallClosedSubgroupPair fun p _ Ω _ _ Φ H L => (∀ l ∈ L, ∀ x ∈ H, l * x * l⁻¹ ∈ H) → ∀ t : Fin 3 → RatGaloisGroup Ω, (∀ i j, ∀ d ∈ Φ.D, (t j)⁻¹ * d * t i ∈ H → i = j) →
  ∀ n ∈ (cy p ℚ Ω).ker, (∀ s, ∃ d ∈ Φ.D, (s * n)⁻¹ * d * s ∈ H) → n ∈ H
def RealPlaceCase : Prop := ForallClosedSubgroupPair fun _ _ Ω _ _ Φ H L => ∀ L₀ ≥ L, (∀ l ∈ L₀, ∀ x ∈ H, l * x * l⁻¹ ∈ H) → ∀ g, g * Φ.c * g⁻¹ ∈ L₀ → ∀ n, (∀ V : Subgroup (RatGaloisGroup Ω), IsOpen (V : Set (RatGaloisGroup Ω)) → H ≤ V → V ≤ L →
  ∀ f ∈ LinearMap.range (meanOfConjugates ℚ (qt V) Φ.c), ∀ s, f (s * n : RatGaloisGroup Ω) = f s) → n ∈ H
def LocalHomCoreStatement : Prop := ForallLocalHomData fun p _ Ω _ _ Φ H L _ _ J => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ((∃ L₀ ≥ L, (∀ l ∈ L₀, ∀ x ∈ H, l * x * l⁻¹ ∈ H) ∧ ∃ g, g * Φ.c * g⁻¹ ∈ L₀) ∨
  ∃ t : Fin 3 → RatGaloisGroup Ω, ∀ i j, ∀ d ∈ Φ.D, (t j)⁻¹ * d * t i ∈ H → i = j) → ∀ g i, (J (g * i))⁻¹ * (g * J i) ∈ H
def DecompositionActsOnWeights : Prop := ForallWeightData fun p _ _ _ _ Φ => ∀ d ∈ Φ.D, ∃ s : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p], (∀ z, s (Φ.τ z) = Φ.τ (d z)) ∧ ∀ U f, IsFiniteRankAdditiveMap U f → ∀ t, Φ.a (s ∘ f) (s.toRingHom.comp t) = s (Φ.a f t)
def WeightOrInertiaCases : Prop := ForallWeightData fun p _ Ω _ _ Φ => ∀ H L K h, IsContinuousHomToQuotient p H L K h → (∀ V (z : RatGaloisGroup Ω → ℤ_[p]) z', z' = (fun x => algebraMap ℚ_[p] ℂ_[p] (z x)) → H ≤ V → V ≤ L → IsFiniteRankAdditiveMap V z' →
  Set.range (Φ.a (z' ∘ h)) ⊆ Set.range (Φ.a z')) → ∃ J, Φ.Lw H K h J
def LC : Prop := ForallWeightData fun p _ Ω _ _ Φ => ∀ H L K h, IsContinuousHomToQuotient p H L K h → (∀ i, ∃ (β : RatGaloisGroup Ω) (J : Subgroup (RatGaloisGroup Ω)), J.relIndex (Φ.w.inertia (RatGaloisGroup Ω)) ≠ 0 ∧
  ∀ x ∈ J, i⁻¹ * x * i ∈ K ∧ (h (i⁻¹ * x * i))⁻¹ * (β⁻¹ * x * β) ∈ H) → ∃ J, Φ.Lw H K h J
def WeightDataImplications : Prop := CharacterClosedLeCyclotomicKer → (HS → OpenKernelAndEquivariantMaps) ∧ (AnnihilatorLinearAlgebra → DimensionOnNewParts) ∧ (UltrametricSubspaceStatement → SeriesInfiniteZerosStatement → IR) ∧ (IR → UnitCharacterStatement) ∧ (HS → DescentToFiniteLevel) ∧ (AnnihilatorLinearAlgebra → HS → OpenKernelAndEquivariantMaps → UnitCharacterStatement → KummerCharacterStatement → DescentToFiniteLevel → NewPartSubmoduleStatement → ReflectionInequality ∧ CharacterFamilyRankBound) ∧ (AnnihilatorLinearAlgebra → HS → OpenKernelAndEquivariantMaps → DimensionOnNewParts → CharacterFamilyRankBound → LocalImageEqAnnihilator) ∧ (AnnihilatorLinearAlgebra → HS → OpenKernelAndEquivariantMaps → ReflectionInequality → LocalImageEqAnnihilator → PreservationTransfer) ∧
  (SubspaceFunctionBound → R0 → LogarithmVectorsSpanStatement → PermutationRepRankBound) ∧ (WeightDataExists → HS → CharacterFamilyRankBound → GaloisSubgroupFunctionStatement → ClosedSubgroupFixesRootOfP) ∧ (HS → CharacterFamilyRankBound → GaloisSubgroupFunctionStatement → ClosedSubgroupFixesRootOfP → ClosedSubgroupCharacterExists) ∧ (ConjugationEigenspaceDecomposition → MonomialRepresentations₂) ∧ (AnnihilatorLinearAlgebra → HS → OpenKernelAndEquivariantMaps → DimensionOnNewParts → CharacterFamilyRankBound → PermutationRepRankBound → ConjugationEigenspaceDecomposition → GraphOverSimpleModule) ∧ (GaloisSubgroupFunctionStatement → FamilyPullback₂) ∧ (AnnihilatorLinearAlgebra → HS → CharacterFamilyRankBound → GaloisSubgroupFunctionStatement → FamilyPullback₂ → L1) ∧
  (ConjugationEigenspaceDecomposition → ClosedSubgroupCharacterExists → MonomialRepresentations₂ → GraphOverSimpleModule → FamilyPullback₂ → L1 → LA) ∧ (OpenKernelAndEquivariantMaps → PreservationTransfer → DoubleCentralizerTranspose → BB) ∧ (AnnihilatorLinearAlgebra → HS → OpenKernelAndEquivariantMaps → DimensionOnNewParts → ReflectionInequality → PermutationRepRankBound → RankPairStatement) ∧ (AnnihilatorLinearAlgebra → RankEqualityCase) ∧ (HS → SplitPlaceGeneratorReciprocity → EquivariantFamilyStatement) ∧ (LogarithmVectorsSpanStatement → EquivariantFamilyStatement → LocalImageLeAnnihilator) ∧
  (AnnihilatorLinearAlgebra → HS → OpenKernelAndEquivariantMaps → CharacterFamilyRankBound → R0 → ConjugationEigenspaceDecomposition → BB → RankPairStatement → RankEqualityCase → LocalImageLeAnnihilator → MatrixCommutesWithGroup) ∧ (OpenKernelAndEquivariantMaps → PreservationTransfer → ConjugationEigenspaceDecomposition → ClosedSubgroupCharacterExists → MonomialRepresentations₂ → FamilyPullback₂ → LA → MatrixCommutesWithGroup → OpenSubgroupLocalHomStatement) ∧ (AnnihilatorLinearAlgebra → HS → OpenKernelAndEquivariantMaps → GaloisSubgroupFunctionStatement → ReflectionInequality → CharacterFamilyRankBound → LocalImageEqAnnihilator → WeightsSeparateEmbeddings) ∧ (WeightsSeparateEmbeddings → InertiaAgreementStatement ∧ NormalizedSubgroupStatement) ∧
  (AnnihilatorLinearAlgebra → HS → OpenKernelAndEquivariantMaps → GaloisSubgroupFunctionStatement → ReflectionInequality → LocalImageEqAnnihilator → NormalizedSubgroupStatement → ThreePlacesCase) ∧ (NormalizedSubgroupStatement → RealPlaceCase) ∧ (LA → OpenSubgroupLocalHomStatement → ThreePlacesCase → RealPlaceCase → LocalHomCoreStatement) ∧ (WeightsSeparateEmbeddings → DecompositionActsOnWeights → WeightOrInertiaCases) ∧ (InertiaAgreementStatement → LC) ∧
  (WeightDataExists → WeightsExistUnique) ∧ (WeightDataExists → WeightsExistUnique → FamilyPullback₂ → InertiaAgreementStatement → WeightOrInertiaCases → LC → HomFromEmbeddingConverse ∧ (LocalHomCoreStatement → HomFromEmbedding)) ∧ (WeightDataExists → InertiaAgreementStatement → NormalizedSubgroupStatement → GaloisIsomorphismStatement ∧ NoAbelianNormalTrivialInertiaCentraliser) ∧ (HomFromEmbedding → NoAbelianNormalTrivialInertiaCentraliser → SinglePlaceOverP) ∧ (RestrictedRamificationStatement → HomFromEmbeddingConverse → WeightsExistUnique → RationalRestrictionExample)
theorem nu_join (h : WeightDataImplications) (ck : CharacterClosedLeCyclotomicKer) (fr : WeightDataExists) (ln : AnnihilatorLinearAlgebra) (hs : HS) (tr : GaloisSubgroupFunctionStatement) (hb : UltrametricSubspaceStatement) (wz : SeriesInfiniteZerosStatement) (ks : KummerCharacterStatement) (dg : NewPartSubmoduleStatement) (sb : SubspaceFunctionBound) (r0 : R0) (uc : LogarithmVectorsSpanStatement) (zl : ConjugationEigenspaceDecomposition) (dc : DoubleCentralizerTranspose) (rp : SplitPlaceGeneratorReciprocity) (wd : DecompositionActsOnWeights) (ca : RestrictedRamificationStatement) :
    HomFromEmbedding ∧ HomFromEmbeddingConverse ∧ GaloisIsomorphismStatement ∧ WeightsExistUnique ∧ SinglePlaceOverP ∧ NoAbelianNormalTrivialInertiaCentraliser ∧ RestrictedRamificationStatement ∧ RationalRestrictionExample := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, c4, c5, c6, c7, c8, c9, d1, d2, d3, d4, d5, d6, d7, d8⟩ := h ck
  have gm := a1 hs; have dm := a2 ln; obtain ⟨mi, ex⟩ := a6 ln hs gm (a4 (a3 hb wz)) ks (a5 hs) dg
  have dn := a7 ln hs gm dm ex; have kt := a8 ln hs gm mi dn; have rk := a9 sb r0 uc
  have vv := b2 hs ex tr (b1 fr hs ex tr); have mo := b3 zl; have pb := b5 tr
  have la := b7 zl vv mo (b4 ln hs gm dm ex rk zl) pb (b6 ln hs ex tr pb)
  have ga := c4 ln hs gm ex r0 zl (b8 gm kt dc) (b9 ln hs gm dm mi rk) (c1 ln) (c3 uc (c2 hs rp))
  have uq := c6 ln hs gm tr mi ex dn; obtain ⟨cz, fc⟩ := c7 uq
  obtain ⟨cv, th⟩ := d5 fr (d4 fr) pb cz (d2 uq wd) (d3 cz)
  have t := th (d1 la (c5 gm kt zl vv mo pb la ga) (c8 ln hs gm tr mi dn fc) (c9 fc))
  obtain ⟨is, cc⟩ := d6 fr cz fc
  exact ⟨t, cv, is, d4 fr, d7 t cc, cc, ca, d8 ca cv (d4 fr)⟩
theorem nu_mem {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] [Algebra.IsIntegral ℚ Ω] (Φ : Fr p Ω) : IsContinuousHomToQuotient p (⊥ : Subgroup (RatGaloisGroup Ω)) ⊤ ⊤ id ∧ Φ.Lw ⊥ ⊤ id id := by
  refine ⟨⟨⟨by simp, bot_le, fun U z hz _ x hx => ?_⟩, le_top, by simp, by simp, by simp, by simp, fun V hV _ => by simpa using hV⟩, fun d _ x _ i => by simp [mul_assoc]⟩
  have := hz.2.2.1 1 U.one_mem 1 U.one_mem
  rw [Subgroup.mem_bot.1 hx]; simpa using this
end ProPGrothendieck.NumberFieldCase₂
