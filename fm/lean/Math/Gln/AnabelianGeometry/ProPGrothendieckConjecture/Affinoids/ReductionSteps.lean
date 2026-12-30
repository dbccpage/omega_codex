import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Affinoids.GroupLawSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Affinoids.GaussNormSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part09
noncomputable section
namespace ProPGrothendieck.AffinoidCountableDescent
open Function Set Filter Topology Finset B AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL IsRiemannGenus)
open ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar (Fn DivisorDivisibleBy)
def IsReductionMap {K E : Type} [NormedField K] [Field E] (r : K → E) : Prop := (∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → r (a + b) = r a + r b ∧ r (a * b) = r a * r b ∧ (r a = 0 ↔ ‖a‖ < 1)) ∧ ∀ z, ∃ a, ‖a‖ ≤ 1 ∧ r a = z
def HasIndependentIdealPowerClasses (A : Type) [CommRing A] (l : ℕ) (P : A → Prop) (m : ℕ) : Prop := ∃ u : Fin m → A, (∀ j, u j ≠ 0 ∧ P (u j) ∧ ∃ J, Ideal.span {u j} = J ^ l) ∧ ∀ a : Fin m → ℕ, (∃ b, ∏ j, u j ^ a j = b ^ l) → ∀ j, l ∣ a j
def HasTorsionClassRankAtLeast {k : Type} [Field k] (X : Fn k) (l m : ℕ) : Prop := ∃ f : Fin m → X.F, AbsoluteGrothendieck.ClassGroupPTorsion.Ind l f ∧ ∀ j, DivisorDivisibleBy k l (f j)
section
variable (p : ℕ) {C K k : Type} [NormedField C] [NormedField K] [Field k] (r₀ : C → k) (κ : C →+* K) {Y : Fn k} (r : K → Y.F)
def IsTypeTwoResidueField : Prop := IsUltrametricDist K ∧ (∃ t δ, IsTypeTwoField p κ ⊤ t δ) ∧ IsReductionMap r ∧ ∀ c, ‖c‖ ≤ 1 → r (κ c) = algebraMap k Y.F (r₀ c)
def og (V : Place k Y.F) (a : K) : ℤ := ord V (r (κ (Classical.epsilon fun c => ‖κ c * a‖ = 1) * a))
def IsPoleDifferentialWeight (T : K) (w : ℤ) : Prop := ∀ t δ (x : Place k Y.F → K), IsTypeTwoField p κ ⊤ t δ → (∀ V, ‖x V‖ ≤ 1 ∧ IsUnif V (r (x V))) → δ T ≠ 0 ∧ w = ∑ᶠ V ∈ {V : Place k Y.F | r T ∉ V.1}, (og κ r V (δ T / δ (x V)) + 1)
end
section
variable (p : ℕ) {C k I : Type} [NormedField C] [IsUltrametricDist C] [Field k] [Fintype I] {K : I → Type} [∀ i, NormedField (K i)] (r₀ : C → k) (κ : ∀ i, C →+* K i) {Y : I → Fn k} (r : ∀ i, K i → (Y i).F) (A : Subring (∀ i, K i))
def IsAffinoidInLocalFields : Prop := Nonempty I ∧ (∀ i, IsTypeTwoResidueField p r₀ (κ i) (r i) ∧ ∀ a ∈ A, a i = 0 → a = 0) ∧ IsIntegrallyClosed A
def Ba {K₀ : Type} [NormedField K₀] [Algebra (TateFractionField C) K₀] (φ : K₀ →+* ∀ i, K i) {d : ℕ} (e : Fin d → ∀ i, K i) : Prop := (∀ i, (∀ a, ‖φ a i‖ = ‖a‖) ∧ ∀ c, φ (co C K₀ c) i = κ i c) ∧
  (Surjective fun a : Fin d → K₀ => ∑ j, φ (a j) * e j) ∧ ∀ a : Fin d → K₀, ‖∑ j, φ (a j) * e j‖ = ‖a‖ ∧ (∑ j, φ (a j) * e j ∈ A ↔ ∀ j, a j ∈ (ja C K₀).range)
def ReductionOfIntegralElements : Set (∀ i, (Y i).F) := {z | ∃ a ∈ A, ‖a‖ ≤ 1 ∧ ∀ i, r i (a i) = z i}
def EndsOfReduction (i : I) : Set (Place k (Y i).F) := {V | ∃ z ∈ ReductionOfIntegralElements r A, z i ∉ V.1}
def HasReductionGenus (g : ℤ) : Prop := ∃ D₀ : ∀ i, Dv k (Y i).F, (∀ i, ↑(D₀ i).support ⊆ EndsOfReduction r A i) ∧ ∀ D ≥ D₀, (∀ i, ↑(D i).support ⊆ EndsOfReduction r A i) →
  (Module.finrank k (Submodule.span k {z ∈ ReductionOfIntegralElements r A | ∀ i, z i ∈ LL (D i)}) : ℤ) = ∑ i, deg (D i) + 1 - g
def C0 (l m : ℕ) : Prop := HasIndependentIdealPowerClasses A l (fun u => ∀ i, ∀ V ∈ EndsOfReduction r A i, (l : ℤ) ∣ og (κ i) (r i) V (u.1 i)) m
def IsWeierstrassDegree (f : TateAlgebraOneVar C) (n : ℕ) : Prop := f ≠ 0 ∧ IsGreatest {j | ‖PowerSeries.coeff j f.1‖ = gn f} n
variable (C) (F : Type) [Field F] [Algebra (TateFractionField C) F]
def TateIntegralClosure : Subring F := .closure {x | (ja C F).IsIntegralElem x}
def HasDiscriminantDegree (n : ℕ) : Prop := ∃ (d : ℕ) (b : Module.Basis (Fin d) (TateFractionField C) F) (f : TateAlgebraOneVar C), (∀ x, x ∈ TateIntegralClosure C F ↔ ∀ j, b.repr x j ∈ (algebraMap (TateAlgebraOneVar C) _).range) ∧ Algebra.discr (TateFractionField C) b = algebraMap _ _ f ∧ IsWeierstrassDegree f n
variable {F}
def IsCompletionFamily (ι : ∀ i, F →+* K i) : Prop := (∀ i, DenseRange (ι i) ∧ ∀ f, ‖ι i (ja C F f)‖ = gn f) ∧ ∀ w : AbsoluteValue F ℝ, IsAboveGaussPoint C w → ∃! i, ∀ x, w x = ‖ι i x‖
end
def ForAllReductionMaps (T : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (k : Type) [Field k], (C → k) → Prop) : Prop :=
  ForAllClosedCompleteFields fun p _ C _ _ => ∀ (k : Type) [Field k] [IsAlgClosed k] r₀, IsReductionMap r₀ → T p C k r₀
def ForAllAffinoidBases (T : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [NormedField C] [IsUltrametricDist C] (k I : Type) [Field k] [Fintype I] (K : I → Type) [∀ i, NormedField (K i)] (Y : I → Fn k) (K₀ : Type) [NormedField K₀] [Algebra (TateFractionField C) K₀] (d : ℕ),
    (∀ i, C →+* K i) → (∀ i, K i → (Y i).F) → Subring (∀ i, K i) → (K₀ →+* ∀ i, K i) → (Fin d → ∀ i, K i) → Prop) : Prop :=
  ForAllReductionMaps fun p _ C _ _ k _ r₀ => ∀ (I : Type) [Fintype I] (K : I → Type) [∀ i, NormedField (K i)] (Y : I → Fn k) (K₀ : Type) [NormedField K₀] [Algebra (TateFractionField C) K₀] d κ r A φ e, IsGaussCompletion C K₀ → IsAffinoidInLocalFields p r₀ κ r A → Ba κ A φ e → T p C k I K Y K₀ d κ r A φ e
def ForAllCompletionFamilies (T : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [NormedField C] [IsUltrametricDist C] (k I : Type) [Field k] [Fintype I] (K : I → Type) [∀ i, NormedField (K i)] (Y : I → Fn k) (F : Type) [Field F] [Algebra (TateFractionField C) F],
    (C → k) → (∀ i, K i → (Y i).F) → (∀ i, F →+* K i) → Prop) : Prop :=
  ForAllReductionMaps fun p _ C _ _ k _ r₀ => ∀ (I : Type) [Fintype I] (K : I → Type) [∀ i, NormedField (K i)] (Y : I → Fn k) (F : Type) [Field F] [Algebra (TateFractionField C) F] [FiniteDimensional (TateFractionField C) F] [Algebra.IsSeparable (TateFractionField C) F] r ι,
    IsCompletionFamily C ι → (∀ i, IsTypeTwoResidueField p r₀ ((ι i).comp (co C F)) (r i)) → T p C k I K Y F r₀ r ι
def ResidueFieldsExist : Prop := (ForAllClosedCompleteFields fun _ _ C _ _ => ∃ (k : Type) (_ : Field k) (r₀ : C → k), IsAlgClosed k ∧ IsReductionMap r₀) ∧ ForAllReductionMaps fun p _ C _ _ k _ r₀ => ∀ (F K : Type) [Field F] [Algebra (TateFractionField C) F] [FiniteDimensional (TateFractionField C) F] [NormedField K] [IsUltrametricDist K] (ι : F →+* K) t δ,
  DenseRange ι → (∀ f, ‖ι (ja C F f)‖ = gn f) → IsTypeTwoField p (ι.comp (co C F)) ⊤ t δ → (Algebra.IsSeparable (TateFractionField C) F → δ (ι (tt C F)) ≠ 0) ∧ ∃ (Y : Fn k) (r : K → Y.F), IsTypeTwoResidueField p r₀ (ι.comp (co C F)) r ∧ Transcendental k (r (ι (tt C F)))
def GaussCompletionMapExists : Prop := ForAllCompletionFamilies fun p _ C _ _ _ _ _ _ K _ _ F _ _ r₀ r ι => ∀ (K₀ : Type) [NormedField K₀] [Algebra (TateFractionField C) K₀], IsGaussCompletion C K₀ → ∃ (φ : K₀ →+* ∀ i, K i) (e : Fin (Module.finrank (TateFractionField C) F) → _), IsAffinoidInLocalFields p r₀ (fun i => (ι i).comp (co C F)) r ((TateIntegralClosure C F).map (RingHom.pi ι)) ∧
  Ba (fun i => (ι i).comp (co C F)) ((TateIntegralClosure C F).map (RingHom.pi ι)) φ e ∧ (∀ i, φ (tt C K₀) i = ι i (tt C F)) ∧ ∀ n, HasDiscriminantDegree C F n → ∃ f, IsWeierstrassDegree f n ∧ (letI := φ.toAlgebra; Algebra.discr K₀ e) = ja C K₀ f
def GenusAndEndsDescription : Prop := ForAllAffinoidBases fun _ _ C _ _ _ _ _ _ _ _ _ K₀ _ _ d _ r A φ _ => (∃ g, HasReductionGenus r A g) ∧ (∀ i V, V ∈ EndsOfReduction r A i ↔ r i (φ (tt C K₀) i) ∉ V.1) ∧ (∀ i, (EndsOfReduction r A i).Finite ∧ (EndsOfReduction r A i).Nonempty) ∧ ∑ i, (EndsOfReduction r A i).ncard ≤ d
def AffinoidRiemannHurwitz : Prop := ForAllAffinoidBases fun p _ C _ _ _ _ _ _ _ _ _ K₀ _ _ _ κ r A φ e => ∀ g f n (w : _ → ℤ), HasReductionGenus r A g → IsWeierstrassDegree f n → (letI := φ.toAlgebra; Algebra.discr K₀ e) = ja C K₀ f → (∀ i, IsPoleDifferentialWeight p (κ i) (r i) (φ (tt C K₀) i) (w i)) →
  2 * g - 2 + ∑ i, ((EndsOfReduction r A i).ncard : ℤ) = n + ∑ i, w i
def BasisOverGaussCompletion : Prop := ForAllAffinoidBases fun p _ C _ _ _ _ _ _ K _ _ K₀ _ _ _ κ r A _ _ => ∃ (φ : K₀ →+* ∀ i, K i) (d : ℕ) (e : Fin d → _), Ba κ A φ e ∧ ∀ i z, z ^ p ≠ r i (φ (tt C K₀) i)
def AffinoidCapping : Prop := ForAllAffinoidBases fun p _ C _ _ _ _ _ _ _ _ _ K₀ _ _ _ κ r A φ _ => (∀ i z, z ^ p ≠ r i (φ (tt C K₀) i)) → ∀ g, HasReductionGenus r A g → ∃ X : Fn C, IsRiemannGenus C X.F g ∧ ∀ l m, l.Prime → l ≠ p → (C0 κ r A l m ↔ HasTorsionClassRankAtLeast X l m)
def IndependentClassesModuloEnds : Prop := ForAllAffinoidBases fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ κ r A _ _ => ∀ l m, l.Prime → HasIndependentIdealPowerClasses A l ⊤ (m + ∑ i, (EndsOfReduction r A i).ncard) → C0 κ r A l m
def ProSigmaGroupStatement (P : ℕ → Prop) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Fn k) g (l m : ℕ), P (ringChar k) → IsRiemannGenus k X.F g → l.Prime → (l : k) ≠ 0 → (HasTorsionClassRankAtLeast X l m ↔ m ≤ 2 * g)
def R0 : Prop := ProSigmaGroupStatement (· = 0)
def FreeGroupsAllCharacteristics : Prop := ProSigmaGroupStatement ⊤
def GoodReductionCase : Prop := ForAllAffinoidBases fun p _ _ _ _ k I _ _ _ _ Y _ _ _ _ κ r A _ _ => ∀ i, Subsingleton I → (∀ z, (∀ V ∉ EndsOfReduction r A i, z i ∈ V.1) → z ∈ ReductionOfIntegralElements r A) → (∀ g, IsRiemannGenus k (Y i).F g → HasReductionGenus r A g) ∧
  ∀ l m, l.Prime → l ≠ p → (C0 κ r A l m → HasTorsionClassRankAtLeast (Y i) l m) ∧ ∀ f : Fin m → (Y i).F, AbsoluteGrothendieck.ClassGroupPTorsion.Ind l f → (∀ j, DivisorDivisibleBy k l (f j) ∧ ∀ V ∉ EndsOfReduction r A i, ord V (f j) = 0) → C0 κ r A l m
def LF : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (Y : Fn k) (S : Finset (Place k Y.F)), ¬ ForAllGaussCompletions fun p' _ C _ _ K₀ _ _ => p' = p → (p : C) ≠ 0 → ∀ (K : Type) [NormedField K] (r₀ : C → k) (κ : C →+* K) (r : K → Y.F) A (φ : K₀ →+* Unit → K) d (e : Fin d → _),
  IsReductionMap r₀ → IsAffinoidInLocalFields p r₀ (fun _ => κ) (Y := fun _ => Y) (fun _ => r) A → Ba (fun _ => κ) A φ e → (∀ z, (∀ V ∉ EndsOfReduction (Y := fun _ => Y) (fun _ => r) A (), z () ∈ V.1) → z ∈ ReductionOfIntegralElements (Y := fun _ => Y) (fun _ => r) A) → ¬ ↑S ⊆ EndsOfReduction (Y := fun _ => Y) (fun _ => r) A ()
def RankDiscriminantEndsBound : Prop := ForAllCompletionFamilies fun p _ C _ _ _ _ _ _ _ _ _ F _ _ _ r ι => ∀ n (w : _ → ℤ), HasDiscriminantDegree C F n → (∀ i, IsPoleDifferentialWeight p ((ι i).comp (co C F)) (r i) (ι i (tt C F)) (w i)) →
  ∃ g m : ℕ, m ≤ Module.finrank (TateFractionField C) F ∧ (2 * g - 2 + m : ℤ) = n + ∑ i, w i ∧ ∀ l, l.Prime → l ≠ p → HasIndependentIdealPowerClasses (TateIntegralClosure C F) l ⊤ (2 * g) ∧ ∀ j, HasIndependentIdealPowerClasses (TateIntegralClosure C F) l ⊤ j → j ≤ 2 * g + m
def KummerClassesIffCharacters : Prop := ForAllTateExtensions fun p C _ _ Ω _ _ F => ∀ l m, l.Prime → l ≠ p → (HasIndependentIdealPowerClasses (TateIntegralClosure C F) l ⊤ m ↔ Nonempty ((Fin m → ZMod l) ↪ ContinuousCharactersMod l (⊤ : Subgroup (Ω ≃ₐ[F] Ω))))
def DiscriminantDegreeStatement : Prop := ForAllTateExtensions fun _ C _ _ Ω _ _ F => ∃ n, HasDiscriminantDegree C F n ∧ ∀ M : IntermediateField (TateFractionField C) Ω, F ≤ M → FiniteDimensional (TateFractionField C) M → HasDiscriminantDegree C M (F.relfinrank M * n)
def BU : Prop := ForAllTateGaloisActions fun p _ C _ _ Ω _ _ G _ _ ρ => (∀ v, IsAboveGaussPoint C v → ∀ ε > 0, ∃ e ∈ SubgroupFixedField₄ ρ ⊤, IsSpectralNormLeOne C e ∧ v e = 1 ∧ (∀ b ∈ SubgroupFixedField₄ ρ ⊤, 1 ≤ v (e - b ^ p)) ∧ ∀ w, IsAboveGaussPoint C w → (∀ x ∈ SubgroupFixedField₄ ρ ⊤, w x = v x) ∨ w e ≤ ε) ∧
  ∀ ζ : Ω, ∑ i ∈ range p, ζ ^ i = 0 → ∀ a ∈ SubgroupFixedField₄ ρ ⊤, (ja C Ω).IsIntegralElem a → (∀ v, IsAboveGaussPoint C v → v ((ζ - 1) ^ p * a) < 1) → ∃ χ ∈ ContinuousCharactersMod p (⊤ : Subgroup G), ∃ y, GroupLawPMultiple p ζ y = a ∧ ∀ v : AbsoluteValue Ω ℝ, IsAboveGaussPoint C v → SolvesCharacter ρ v ⊤ χ ζ y
def SL : Prop := ForAllLocalGaloisActions fun p _ C _ _ _ G _ _ κ ρ => ∀ (k : Type) [Field k] [IsAlgClosed k] (r₀ : C → k) (Y : ContinuousCharactersMod p (⊤ : Subgroup G) → Fn k) (κ₁ : ∀ χ : ContinuousCharactersMod p (⊤ : Subgroup G), C →+* SubgroupFixedField₄ ρ (CharacterKernel₃ ⊤ χ.1)) (r : ∀ χ, _ → (Y χ).F) (T : ∀ χ : ContinuousCharactersMod p (⊤ : Subgroup G), SubgroupFixedField₄ ρ (CharacterKernel₃ ⊤ χ.1)) t δ,
  IsReductionMap r₀ → (∀ χ, IsTypeTwoResidueField p r₀ (κ₁ χ) (r χ) ∧ (∀ c, κ₁ χ c = κ c) ∧ (T χ).1 = T 0) → ‖T 0‖ ≤ 1 → Transcendental k (r 0 (T 0)) → IsTypeTwoField p κ (SubgroupFixedField₄ ρ ⊤) t δ → δ (T 0) ≠ 0 → ∀ lv, lv = (fun χ : ContinuousCharactersMod p (⊤ : Subgroup G) => CharacterLevel ρ norm ⊤ χ.1) →
  ∃ s w : _ → ℤ, (∀ χ, IsPoleDifferentialWeight p (κ₁ χ) (r χ) (T χ) (w χ)) ∧ s 0 = p * w 0 ∧ (∀ χ ≠ 0, s χ = w χ) ∧ (∀ f g, lv g < lv f → s (f + g) = s f) ∧ (∀ f, lv f = 1 → ∃ c, ∀ h, |s (h + f) - s h| ≤ c) ∧
    (∃ n, ∀ x > 1, ∀ f : Fin n → _, (∀ a, lv (f a) = x ∧ ∀ b ≠ a, lv (f a - f b) = x) → ∀ m, ∃ m', ∀ h, lv h = x → (∀ a, lv (h + f a) = x) → m' ≤ s h → ∃ a, m ≤ s (h + f a)) ∧
    ∀ e ∈ SubgroupFixedField₄ ρ ⊤, ‖e‖ = 1 → ‖δ e‖ = 1 → ∀ m, ∃ j, ∀ c (χ : ContinuousCharactersMod p (⊤ : Subgroup G)), 1 < ‖c‖ → ‖(p : C)‖ ^ p * ‖c‖ ^ (p - 1) < 1 → IsCharacterClassOf ρ ⊤ (κ c * e * T 0 ^ (p * j)) χ.1 → lv χ = ‖c‖ ∧ m ≤ s χ
def S1 : Prop := ∀ (H I I' : Type) [AddCommGroup H] [Fintype I] [Fintype I'] (β : H → ℕ) lv tr s lv' tr' s', LevelConductorData (I := I) β lv tr s → LevelConductorData (I := I') β lv' tr' s' →
  ∃ e : I ≃ I', (∀ i i', (∀ f, lv i f = 1 → lv' i' f = 1) ↔ i' = e i) ∧ (∀ i f, lv' (e i) f = 1 → lv i f = 1) ∧ ((∀ i f, tr i f ↔ tr' (e i) f) → ∀ i f g, lv i f < lv i g ↔ lv' (e i) f < lv' (e i) g)
def OfA : Prop := (ST → GaussCompletionMapExists) ∧ (N1 → GenusAndEndsDescription → AffinoidRiemannHurwitz ∧ BasisOverGaussCompletion ∧ AffinoidCapping ∧ IndependentClassesModuloEnds ∧ GoodReductionCase) ∧ (R0 → BasisOverGaussCompletion → AffinoidCapping → GoodReductionCase → LF → FreeGroupsAllCharacteristics) ∧ (GaussCompletionMapExists → GenusAndEndsDescription → AffinoidRiemannHurwitz → BasisOverGaussCompletion → AffinoidCapping → IndependentClassesModuloEnds → FreeGroupsAllCharacteristics → RankDiscriminantEndsBound) ∧ (N0 → MaximumPrincipleAtPoints → BU) ∧ (N0 → N1 → NormalFormsAndLevels → F2 → SL) ∧
  (N0 → N1 → NormalFormsAndLevels → MaximumPrincipleAtPoints → LocalFieldAtPointExists → ResidueFieldsExist → RankDiscriminantEndsBound → KummerClassesIffCharacters → DiscriminantDegreeStatement → BU → SL → PrimeToPCharacterFiniteness) ∧ (F2 → MaximumPrincipleAtPoints → LocalFieldAtPointExists → PrimeToPCharacterFiniteness → S1 → PointsCorrespond)
end ProPGrothendieck.AffinoidCountableDescent
