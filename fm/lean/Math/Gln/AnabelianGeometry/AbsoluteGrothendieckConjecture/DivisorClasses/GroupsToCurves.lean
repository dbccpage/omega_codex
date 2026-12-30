import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Statement

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord formOrder₂ deg Dv IsRiemannGenus WW dm gen IsHyperelliptic₂)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Pre0 IsCyclotomicMarking Geo ClosedCyclicSubgroup₂)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsEmbeddingOverBase A1)
open AbsoluteGrothendieck.PuncturedLineGroup (IsMarkedUnramifiedLineGroup)
open AbsoluteGrothendieck.AdicCharacterTraces (Chr PreservesClassesAndTraces)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section Crv
variable {K : Type} [Field K]
def xx (X : Cv K) : X.F := algebraMap (RatFunc K) X.F RatFunc.X
def Gal {G : Type} [Group G] (X : Cv K) (a : G →* RingAut X.F) : Prop := Function.Injective a ∧
  ∀ f : X.F, (∀ s : G, a s f = f) ↔ f ∈ Set.range (algebraMap (RatFunc K) X.F)
def uN {G : Type} [Group G] [Fintype G] (A B : Subgroup G) (r : ℕ) (t : G) : ℤ := by
  classical exact if t ∈ A then ∑ᶠ s : G ⧸ A, if s.out⁻¹ * t * s.out ∈ B then (r : ℤ) - 1 else -1 else 0
structure CyclicCoverGaloisClosure {G : Type} [Group G] (X Z : Cv K) (i : X.F →ₐ[K] Z.F) (a₁ : G →* RingAut X.F) (a : G →* RingAut Z.F)
    (r : ℕ) (L : J X) (y : Z.F) (B : Subgroup G) : Prop where
  mapCoordinate₂ : i (xx X) = xx Z
  gal : Gal Z a
  eqv : ∀ (s : G) (f : X.F), a s (i f) = i (a₁ s f)
  primeDegree₂ : r.Prime
  odr : addOrderOf L = r
  kummerGenerator : ∃ (f : X.F) (E : Dv K X.F), Rep L E ∧ IsDiv X f (r • E) ∧ y ^ r = i f
  gen : IntermediateField.adjoin K (Set.range i ∪ Set.range fun s : G => a s y) = ⊤
  sep : ∀ (s : G) (n : ℤ), aJ (a₁ s) L = n • L → a₁ s = 1
  memIffStabilizes : ∀ s : G, s ∈ B ↔ a₁ s = 1 ∧ a s y = y
def Rts {n : ℕ} (X : Cv K) (z : Fin n → K) (w : Fin n → X.F) : Prop :=
  Function.Injective z ∧ ∀ c : Fin n, w c ^ 7 = xx X - algebraMap K X.F (z c)
end Crv

def CurveFunctionsStatement : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Cv K) (m : ℕ) (z : Fin (m + 2) → K)
    (w : Fin (m + 2) → X.F), Rts X z w → 2 ≤ gen K X.F ∧ ¬ IsHyperelliptic₂ K X.F ∧ IsRiemannGenus K X.F (gen K X.F)
def Rk_Cut : Prop := Dim → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (G : Type) [Group G] [Fintype G]
    (X Z : Cv K) (i : X.F →ₐ[K] Z.F) (a₁ : G →* RingAut X.F) (a : G →* RingAut Z.F) (r : ℕ) (L : J X) (y : Z.F)
    (B : Subgroup G), CyclicCoverGaloisClosure X Z i a₁ a r L y B → 2 ≤ gen K X.F → 5 ≤ r →
  Idem (uN a₁.ker B r) (Nat.card a₁.ker) ∧ (∃ e : ℕ, Nat.card a₁.ker = r ^ e) ∧
  4 ≤ dm K (NewRegularForms a (uN a₁.ker B r) (Nat.card a₁.ker)) ∧ ∀ q : ℕ, q.Prime → q ≠ r →
    {x : J Z | x ∈ Tor Z q ∧ uJ a (uN a₁.ker B r) x = Nat.card a₁.ker • x}.ncard =
      q ^ (2 * dm K (NewRegularForms a (uN a₁.ker B r) (Nat.card a₁.ker)))
def Bir_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (G : Type) [Group G] [Fintype G]
    (X Z : Cv K) (i : X.F →ₐ[K] Z.F) (a₁ : G →* RingAut X.F) (a : G →* RingAut Z.F) (r : ℕ) (L : J X) (y : Z.F)
    (B : Subgroup G) (m : ℕ) (z : Fin (m + 2) → K) (w : Fin (m + 2) → X.F), CyclicCoverGaloisClosure X Z i a₁ a r L y B → Rts X z w →
  5 ≤ r → (∀ P : Place K Z.F, ∃ f ∈ NewRegularForms a (uN a₁.ker B r) (Nat.card a₁.ker), f ≠ 0 ∧ formOrder₂ P f = 0) ∧
  IntermediateField.adjoin K {t | ∃ f ∈ NewRegularForms a (uN a₁.ker B r) (Nat.card a₁.ker),
    ∃ g ∈ NewRegularForms a (uN a₁.ker B r) (Nat.card a₁.ker), t = f / g} = ⊤
def Ord_Cut : Prop := CyclicUnramifiedCoverGoodReduction → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (q : ℕ) [Fact q.Prime]
    (j : K →+* Qb q) (G : Type) [Group G] [Fintype G] (X Z : Cv K) (i : X.F →ₐ[K] Z.F) (a₁ : G →* RingAut X.F)
    (a : G →* RingAut Z.F) (r : ℕ) (L : J X) (y : Z.F) (B : Subgroup G) (Y : Cv (Fb q)) (R : RankOneReductionValuation X Y)
    (red : Place K X.F → Place (Fb q) Y.F) (ρ : J X →+ J Y), CyclicCoverGaloisClosure X Z i a₁ a r L y B → q ≠ r → R.Good → R.Reg →
  R.Nrm j → R.Red red → IsReductionOfDivisorClasses red ρ → (∀ (s : G) (n : ℤ), ¬ (r : ℤ) ∣ n → ¬ DivisorClassCondition q Y (ρ (n • aJ (a₁ s) L))) →
  ∃ (Y' : Cv (Fb q)) (R' : RankOneReductionValuation Z Y'), R'.Good ∧ R'.Reg ∧ R'.Nrm j ∧
    ∀ ab : G →* RingAut Y'.F, (∀ s : G, R'.Eqv (a s) (ab s)) → ∀ f : Y'.F, IsRegularExactDifferential Y' f →
      ∑ s : G, uN a₁.ker B r s • KaehlerDifferential.D (Fb q) Y'.F (ab s f) =
        Nat.card a₁.ker • KaehlerDifferential.D (Fb q) Y'.F f → KaehlerDifferential.D (Fb q) Y'.F f = 0
def Pick_Cut : Prop := Inputs → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (q : ℕ) [Fact q.Prime]
    (G : Type) [Group G] [Finite G] (X : Cv K) (a₁ : G →* RingAut X.F) (Y : Cv (Fb q)) (R : RankOneReductionValuation X Y)
    (ρ : J X →+ J Y)
    (θ : AddCommGroup.torsion (J X) ≃+ AddCommGroup.torsion (J X)) (b : ℕ),
  (∀ s : G, Semi (X := X) (Y := X) id (a₁ s)) → 2 ≤ gen K X.F → ¬ IsHyperelliptic₂ K X.F → R.Good →
  (∀ n : ℕ, 1 ≤ n → ∀ y ∈ Tor Y n, ∃ x ∈ Tor X n, ρ x = y) →
  ∃ (r : ℕ) (L : AddCommGroup.torsion (J X)), r.Prime ∧ b ≤ r ∧ addOrderOf (L : J X) = r ∧
    (∀ (s : G) (n : ℤ), aJ (a₁ s) L = n • (L : J X) → a₁ s = 1) ∧
    ∀ (s : G) (n : ℤ), ¬ (r : ℤ) ∣ n → ¬ DivisorClassCondition q Y (ρ (n • aJ (a₁ s) L)) ∧ ¬ DivisorClassCondition q Y (ρ (n • aJ (a₁ s) (θ L)))
def End_Cut : Prop := SecAuxiliaryStatement → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (q : ℕ) [Fact q.Prime]
    [Algebra K ℂ_[q]] (j : K →+* Qb q) (G : Type) [Group G] [Fintype G] (S S' : CurveWithActionReduction K q G) (g N : ℕ) (u : G → ℤ)
    (m : ℕ) (z : Fin (m + 2) → K) (w : Fin (m + 2) → S.X.F) (w' : Fin (m + 2) → S'.X.F)
    (A : S.XC.F →ₗ[ℂ_[q]] S'.XC.F), S.Ok j g u N → S'.Ok j g u N → Gal S.X S.a → Gal S'.X S'.a →
  Rts S.X z w → Rts S'.X z w' → (∀ (s : G) (c : Fin (m + 2)), ∃ ζ : K,
    S.a s (w c) = algebraMap K S.X.F ζ * w c ∧ S'.a s (w' c) = algebraMap K S'.X.F ζ * w' c) →
  Scn (NewRegularForms S.aC u N) (NewRegularForms S'.aC u N) A → (∀ (s : G), ∀ f ∈ NewRegularForms S.aC u N, A (formPullbackCoefficient (S.aC s) f) = formPullbackCoefficient (S'.aC s) (A f)) →
  ∃ β : S.X.F ≃ₐ[RatFunc K] S'.X.F, ∀ (s : G) (f : S.X.F), β (S.a s f) = S'.a s (β f)
def BrauerNesbittTheorem₂ : Prop := ∀ (K : Type) [Field K] [CharZero K] (Γ : Type) [Group Γ] (S : Type) [Group S] [Finite S]
    (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Γ →* Module.End K V)
    (a a' : S →* Module.End K V), (∀ (γ : Γ) (s : S), ρ γ * a s = a s * ρ γ ∧ ρ γ * a' s = a' s * ρ γ) →
  (∀ U : Submodule K V, (∀ γ : Γ, ∀ u ∈ U, ρ γ u ∈ U) → ∃ U' : Submodule K V, (∀ γ : Γ, ∀ u ∈ U', ρ γ u ∈ U') ∧ IsCompl U U') →
  (∀ (γ : Γ) (s : S), LinearMap.trace K V (a s * ρ γ) = LinearMap.trace K V (a' s * ρ γ)) →
  ∃ f : Module.End K V, Function.Bijective f ∧ (∀ γ : Γ, f * ρ γ = ρ γ * f) ∧ ∀ s : S, f * a s = a' s * f

section Grp
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (pr : E →* AbsGaloisGroup₂ k)
  {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E)
def Lev (N : Subgroup E) (X : Cv (Kb k)) (e : X.F →+* Ω) : Prop :=
  (∀ c : Kb k, e (algebraMap (Kb k) X.F c) = ι c) ∧ e (xx X) = algebraMap (RatFunc k) Ω RatFunc.X ∧
    ∀ w : Ω, w ∈ Set.range e ↔ ∀ γ : Ω ≃ₐ[RatFunc k] Ω, π γ ∈ N → γ w = w
def IsOpenInKernel (N : Subgroup E) : Prop := N ≤ pr.ker ∧ IsOpen {f : pr.ker | (f : E) ∈ N}
def Ind {X X' : Cv (Kb k)} (e : X.F →+* Ω) (e' : X'.F →+* Ω) (s : E) (σ : X.F → X'.F) : Prop :=
  ∀ γ : Ω ≃ₐ[RatFunc k] Ω, π γ = s → ∀ f : X.F, e' (σ f) = γ (e f)
def IsKummerCharacter₂ (N : Subgroup E) {X : Cv (Kb k)} (e : X.F →+* Ω) (n : ℕ) (x : J X) (χ : E → Kb k) : Prop :=
  ∃ (f : X.F) (D : Dv (Kb k) X.F) (y : Ω), Rep x D ∧ IsDiv X f (n • D) ∧ y ^ n = e f ∧
    ∀ γ : Ω ≃ₐ[RatFunc k] Ω, π γ ∈ N → γ y = ι (χ (π γ)) * y
def Unr {n : ℕ} (x : Fin n → pr.ker) (N : Subgroup E) (χ : E → Kb k) : Prop :=
  IsLocallyConstant (fun u : N => χ u) ∧ χ 1 = 1 ∧ (∀ u ∈ N, ∀ v ∈ N, χ (u * v) = χ u * χ v) ∧
    ∀ (c : Fin n), ∀ f ∈ pr.ker, ∀ u ∈ ClosedCyclicSubgroup₂ (x c : E), f * u * f⁻¹ ∈ N → χ (f * u * f⁻¹) = 1
omit [TopologicalSpace E] [IsTopologicalGroup E] in
def Img (δ : MulAut pr.ker) (N N' : Subgroup E) : Prop := ∀ s : pr.ker, (δ s : E) ∈ N' ↔ (s : E) ∈ N
def TransportsKummerCharacters (δ : MulAut pr.ker) (N N' : Subgroup E) {X X' : Cv (Kb k)} (e : X.F →+* Ω) (e' : X'.F →+* Ω)
    (θ : AddCommGroup.torsion (J X) ≃+ AddCommGroup.torsion (J X')) : Prop :=
  ∀ (n : ℕ) (x : AddCommGroup.torsion (J X)) (χ χ' : E → Kb k), 1 ≤ n → (∀ s : pr.ker, χ' (δ s : E) = χ (s : E)) →
    (IsKummerCharacter₂ ι π N e n (x : J X) χ ↔ IsKummerCharacter₂ ι π N' e' n (θ x : J X') χ')
def HasIntertwiningIsogeniesAtCharLevels (l : ℕ) [Fact l.Prime] (δ : MulAut pr.ker) : Prop := ∀ (N : Subgroup E) (X : Cv (Kb k)) (e : X.F →+* Ω)
    (ρ : E →* RingAut X.F), Chr pr N → Lev ι π N X e → (∀ s : E, Ind π e e s (ρ s)) →
  ∃ φ ψ : J X →+ J X, Cor X X φ ψ ∧ Function.Bijective (RationalTateModuleMap l φ) ∧
    ∀ s : pr.ker, φ.comp (aJ (ρ s)) = (aJ (ρ (δ s))).comp φ
end Grp

structure MarkedCurveSetting where
  k : Type
  [i1 : Field k]
  [i2 : NumberField k]
  ε : ℕ+ → Kb k
  m : ℕ
  z : Fin (m + 2) → k
  Ω : Type
  [i3 : Field Ω]
  [i4 : Algebra k Ω]
  [i5 : Algebra (RatFunc k) Ω]
  [i6 : IsScalarTower k (RatFunc k) Ω]
  [i7 : IsAlgClosure (RatFunc k) Ω]
  ι : Kb k →+* Ω
  E : Type
  [i8 : Group E]
  [i9 : TopologicalSpace E]
  [i10 : IsTopologicalGroup E]
  [i11 : CompactSpace E]
  [i12 : T2Space E]
  [i13 : TotallyDisconnectedSpace E]
  pr : E →* AbsGaloisGroup₂ k
  x : Fin (m + 3) → pr.ker
  π : (Ω ≃ₐ[RatFunc k] Ω) →* E
  eps : Eps ε
  inj : Function.Injective z
  ovr : IsEmbeddingOverBase k ι
  cont : Continuous pr
  onto : Function.Surjective pr
  pre : Pre0 pr.ker (fun c : Fin (m + 3) => (x c : E))
  marking₂ : IsCyclotomicMarking pr (fun c : Fin (m + 3) => (x c : E))
  line : IsMarkedUnramifiedLineGroup pr ε (fun c : Fin (m + 3) => (x c : E)) z ι π
attribute [instance] MarkedCurveSetting.i1 MarkedCurveSetting.i2 MarkedCurveSetting.i3 MarkedCurveSetting.i4 MarkedCurveSetting.i5 MarkedCurveSetting.i6 MarkedCurveSetting.i7 MarkedCurveSetting.i8 MarkedCurveSetting.i9 MarkedCurveSetting.i10 MarkedCurveSetting.i11 MarkedCurveSetting.i12 MarkedCurveSetting.i13

def Lev_Cut : Prop := ∀ (T : MarkedCurveSetting) (N : Subgroup T.E), IsOpenInKernel T.pr N →
  (∃ (X : Cv (Kb T.k)) (e : X.F →+* T.Ω), Lev T.ι T.π N X e) ∧
  ∀ (X : Cv (Kb T.k)) (e : X.F →+* T.Ω), Lev T.ι T.π N X e →
    (∀ γ : T.Ω ≃ₐ[RatFunc T.k] T.Ω, (T.π γ ∈ T.pr.ker ∧ ∀ f : X.F, γ (e f) = e f) ↔ T.π γ ∈ N) ∧
    (∀ (H : Subgroup T.E), H ≤ Subgroup.normalizer (N : Set T.E) → ∃ ρ : H →* RingAut X.F,
      (∀ s : H, Ind T.π e e s (ρ s) ∧ Semi (X := X) (Y := X) (T.pr s) (ρ s) ∧ ρ s (xx X) = xx X) ∧
        ∀ f : X.F, IsOpen {s : H | ρ s f = f}) ∧
    (∀ (Z : Cv (Kb T.k)) (i : X.F →ₐ[Kb T.k] Z.F) (y : Z.F) (n : ℕ) (x : J X), 1 ≤ n → IsKummerCover i n x y →
      ∃ (N' : Subgroup T.E) (e' : Z.F →+* T.Ω), IsOpenInKernel T.pr N' ∧ N' ≤ N ∧ (∀ f : X.F, e' (i f) = e f) ∧
        ∀ w : T.Ω, w ∈ Set.range e' ↔ ∀ γ : T.Ω ≃ₐ[RatFunc T.k] T.Ω, T.π γ ∈ N' → γ w = w) ∧
    ∀ (X' : Cv (Kb T.k)) (e' : X'.F →+* T.Ω) (β : X.F →ₐ[RatFunc (Kb T.k)] X'.F) (N' : Subgroup T.E),
      Lev T.ι T.π N' X' e' → ∃ s ∈ T.pr.ker, ∃ γ : T.Ω ≃ₐ[RatFunc T.k] T.Ω, T.π γ = s ∧ ∀ f : X.F, e' (β f) = γ (e f)
def Dic_Cut : Prop := ∀ (T : MarkedCurveSetting) (N : Subgroup T.E) (X : Cv (Kb T.k)) (e : X.F →+* T.Ω) (n : ℕ), IsOpenInKernel T.pr N →
  Lev T.ι T.π N X e → 1 ≤ n →
  (∀ x ∈ Tor X n, ∃ χ : T.E → Kb T.k, IsKummerCharacter₂ T.ι T.π N e n x χ) ∧
  (∀ (x : J X) (χ : T.E → Kb T.k), IsKummerCharacter₂ T.ι T.π N e n x χ → x ∈ Tor X n ∧ Unr T.pr T.x N χ ∧ (∀ u ∈ N, χ u ^ n = 1) ∧
    (∀ d : ℕ, 1 ≤ d → IsKummerCharacter₂ T.ι T.π N e (n * d) x χ) ∧
    ∀ (x' : J X) (χ' : T.E → Kb T.k), IsKummerCharacter₂ T.ι T.π N e n x' χ' →
      IsKummerCharacter₂ T.ι T.π N e n (x + x') (χ * χ') ∧ (x = x' ↔ ∀ u ∈ N, χ u = χ' u)) ∧
  ∀ χ : T.E → Kb T.k, Unr T.pr T.x N χ → (∀ u ∈ N, χ u ^ n = 1) → ∃ x : J X, IsKummerCharacter₂ T.ι T.π N e n x χ
def Rts_Cut : Prop := ∀ (T : MarkedCurveSetting), ∃ U ∈ nhds (1 : T.pr.ker), ∀ (N : Subgroup T.E) (X : Cv (Kb T.k))
    (e : X.F →+* T.Ω), Lev T.ι T.π N X e → N ≤ T.pr.ker → (∀ f : T.pr.ker, (f : T.E) ∈ N → f ∈ U) →
  (∃ w : Fin (T.m + 2) → X.F, Rts X (fun c : Fin (T.m + 2) => algebraMap T.k (Kb T.k) (T.z c)) w) ∧
  ∀ (δ : MulAut T.pr.ker) (c : Fin (T.m + 2)) (w : T.Ω) (s : T.pr.ker) (γ γ' : T.Ω ≃ₐ[RatFunc T.k] T.Ω), A1 T.x δ →
    w ^ 7 = algebraMap (RatFunc T.k) T.Ω RatFunc.X - algebraMap T.k T.Ω (T.z c) → T.π γ = s → T.π γ' = δ s →
    γ w = γ' w
def Iso_Cut : Prop := Inputs → ∀ (T : MarkedCurveSetting) (l : ℕ) [Fact l.Prime] (δ : MulAut T.pr.ker), PreservesClassesAndTraces l T.pr T.x δ →
  HasIntertwiningIsogeniesAtCharLevels T.pr T.ι T.π l δ
def Mtc_Cut : Prop := Inputs → ∀ (T : MarkedCurveSetting) (l : ℕ) [Fact l.Prime] (δ : MulAut T.pr.ker) (N N' : Subgroup T.E)
    (X X' : Cv (Kb T.k)) (e : X.F →+* T.Ω) (e' : X'.F →+* T.Ω), A1 T.x δ → IsOpenInKernel T.pr N → IsOpenInKernel T.pr N' → Img T.pr δ N N' →
  Lev T.ι T.π N X e → Lev T.ι T.π N' X' e' →
  ∃ θ : AddCommGroup.torsion (J X) ≃+ AddCommGroup.torsion (J X'), TransportsKummerCharacters T.pr T.ι T.π δ N N' e e' θ ∧
    (∀ (s : T.pr.ker) (σ : RingAut X.F) (σ' : RingAut X'.F), Ind T.π e e s σ → Ind T.π e' e' (δ s) σ' →
      ∀ x y : AddCommGroup.torsion (J X), (y : J X) = aJ σ x → (θ y : J X') = aJ σ' (θ x)) ∧
    (HasIntertwiningIsogeniesAtCharLevels T.pr T.ι T.π l δ → ∀ x : AddCommGroup.torsion (J X), CyclicCoversIsogenous l (x : J X) (θ x : J X'))
def Lvl_Cut : Prop := Inputs → CyclicUnramifiedCoverGoodReduction → CoreStatement₂ → ∀ (T : MarkedCurveSetting) (l : ℕ) [Fact l.Prime] (δ : MulAut T.pr.ker)
    (N : Subgroup T.E), PreservesClassesAndTraces l T.pr T.x δ → Chr T.pr N → ∃ g : T.pr.ker, ∀ s : T.pr.ker,
  ((δ s * (g * s * g⁻¹)⁻¹ : T.pr.ker) : T.E) ∈ N

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
