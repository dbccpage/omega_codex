import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Defs

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
noncomputable section

section Alg
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (X : Cv k)
def BasicStatement : Prop := (∀ (W : Place k X.F) (f : X.F) (c : k), Val W f c ↔ f ∈ W.1 ∧ vl W f = c) ∧
  (∀ W Z : Place k X.F, Rep (cl W Z) (Finsupp.single W 1 - Finsupp.single Z 1)) ∧
  ∀ (τ : k ≃+* k) (σ : RingAut X.F) (W W' Z Z' : Place k X.F), Semi (X := X) (Y := X) τ σ → Tr σ W W' → Tr σ Z Z' →
    aJ σ (cl W Z) = cl W' Z'
def EigenbasisWeightCount : Prop := ∀ (Z : Place k X.F) (u y : X.F), Gd Z u y → ∃ G : k[X][X],
  (derivative G).evalEval 0 0 ≠ 0 ∧ (∀ p : k[X][X], aevalAeval u y p = 0 ↔ G ∣ p) ∧
  (∀ a b : k, G.evalEval a b = 0 → ∃ W : Place k X.F, Val W u a ∧ Val W y b) ∧
  (∀ (W : Place k X.F) (a b : k), Val W u a → Val W y b →
    (∀ p : k[X][X], Val W (aevalAeval u y p) (p.evalEval a b)) ∧ ((derivative G).evalEval a b ≠ 0 →
      (∀ f ∈ W.1, ∃ p q : k[X][X], q.evalEval a b ≠ 0 ∧ f * aevalAeval u y q = aevalAeval u y p) ∧
      ord W (u - algebraMap k X.F a) = 1 ∧ ∀ W' : Place k X.F, Val W' u a → Val W' y b → W' = W))
def PlaceIsSimplePointOfPlaneModel : Prop := ∀ Z : Place k X.F, ∃ u y : X.F, Gd Z u y
def ExistsNonspecialDivisor : Prop := ∀ (g : ℕ) (I : Set (Place k X.F)), IsRiemannGenus k X.F g → I.Infinite → ∃ Z : Fin g → Place k X.F,
  Function.Injective Z ∧ (∀ i : Fin g, Z i ∈ I) ∧ dm k (LL (∑ i : Fin g, Finsupp.single (Z i) (1 : ℤ))) = 1
def ClassIsSumOfGenusPoints : Prop := ∀ (g : ℕ) (P : Place k X.F) (x : J X), IsRiemannGenus k X.F g → ∃ W : Fin g → Place k X.F,
  x = ∑ m : Fin g, cl (W m) P ∧ ∀ (τ : k ≃+* k) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ → Tr σ P P →
    aJ σ x = x → ∀ m : Fin g, ∃ m' : Fin g, Tr σ (W m) (W m')
def TransferStatement : Prop := ∀ (k' : Type) [Field k'] [IsAlgClosed k'] [CharZero k'] [Algebra k k'] (X' : Cv k')
    (ι : X.F →+* X'.F), IsConstExt k k' ι → ∃ up : Place k X.F → Place k' X'.F, Function.Injective up ∧
  (∀ W Z : Place k X.F, pull ι (cl W Z) = cl (up W) (up Z)) ∧
  (∀ (W : Place k X.F) (f : X.F) (c : k), Val W f c → Val (up W) (ι f) (algebraMap k k' c)) ∧
  (∀ (Z : Place k X.F) (u y : X.F), Gd Z u y → Gd (up Z) (ι u) (ι y)) ∧
  ∀ (τ : k ≃+* k) (σ : RingAut X.F) (τ' : k' ≃+* k') (σ' : RingAut X'.F), Semi (X := X) (Y := X) τ σ →
    Semi (X := X') (Y := X') τ' σ' → (∀ f : X.F, σ' (ι f) = ι (σ f)) → ∀ x : J X, aJ σ' (pull ι x) = pull ι (aJ σ x)
end Alg

section An
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  (X : Cv C)
def PlaceChartsExist : Prop := ∀ (Z : Place C X.F) (u y : X.F), Gd Z u y → ∃ pl : C → Place C X.F, pl 0 = Z ∧ IsChartAtPlace u y pl
def NonspecialDivisorReflection : Prop := ∀ (g : ℕ) (A B : Type) [Fintype A] [Fintype B] (uA yA : A → X.F) (uB yB : B → X.F)
    (pA : A → C → Place C X.F) (pB : B → C → Place C X.F), IsRiemannGenus C X.F g → Fintype.card B = g →
  (∀ i : A, IsChartAtPlace (uA i) (yA i) (pA i)) → (∀ j : B, IsChartAtPlace (uB j) (yB j) (pB j)) →
  Function.Injective (fun i : A => pA i 0) → Function.Injective (fun j : B => pB j 0) →
  (∀ (i : A) (j : B), pA i 0 ≠ pB j 0) → dm C (LL (∑ j : B, Finsupp.single (pB j 0) (1 : ℤ))) = 1 →
  ∃ (β : (A → C) → (B → C)) (L : (A → C) →L[C] (B → C)), β 0 = 0 ∧ HasStrictFDerivAt β L 0 ∧
    ∀ᶠ p : (A → C) × (B → C) in 𝓝 0, (cs pA p.1 + cs pB p.2 = 0 ↔ p.2 = β p.1)
def LimitProperties : Prop := ∀ (𝓤 : Ultrafilter ℕ) (W : ℕ → Place C X.F) (s : X.F) (α : C), s ≠ algebraMap C X.F α →
  (∀ᶠ n : ℕ in (𝓤 : Filter ℕ), s ∈ (W n).1) → Tendsto (fun n : ℕ => vl (W n) s) 𝓤 (𝓝 α) →
  ∃ Z : Place C X.F, Cvg 𝓤 W Z
def CoreStatement₂ : Prop := ∀ (l : ℕ) (I : Set (Place C X.F)) (u y : Place C X.F → X.F), ‖(l : C)‖ = 1 → I.Infinite →
  (∀ Z ∈ I, Gd Z (u Z) (y Z)) → ∃ (B : Finset (Place C X.F)) (U : AddSubgroup (J X)), (∀ Z ∈ B, Z ∈ I) ∧
    (∀ x ∈ U, ∃ z ∈ U, l • z = x) ∧ (∀ x ∈ U, l • x = 0 → x = 0) ∧
    (∀ (τ : C ≃+* C) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ → (∀ c : C, ‖τ c‖ = ‖c‖) →
      (∀ Z ∈ B, σ (u Z) = u Z ∧ σ (y Z) = y Z) → ∀ x ∈ U, aJ σ x ∈ U) ∧
    ∀ (𝓕 : Filter ℕ) (W : ℕ → Place C X.F) (Z : Place C X.F), Cvg 𝓕 W Z → ∀ᶠ n : ℕ in 𝓕, cl (W n) Z ∈ U
end An

def GroupProperty : Prop := ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (I : Type) [Fintype I] (G : Type) [AddCommGroup G] (c : (I → C) → G) (s : (I → C) × (I → C) → (I → C))
    (L : (I → C) × (I → C) →L[C] (I → C)) (l : ℕ), ‖(l : C)‖ = 1 → c 0 = 0 → s 0 = 0 → HasStrictFDerivAt s L 0 →
  (∀ᶠ p : (I → C) × (I → C) in 𝓝 0, c (s p) = c p.1 + c p.2) →
  (∀ᶠ p : (I → C) × (I → C) in 𝓝 0, c p.1 = c p.2 → p.1 = p.2) →
  ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ U : AddSubgroup G, (U : Set G) = c '' Metric.closedBall 0 r ∧
    (∀ x ∈ U, ∃ z ∈ U, l • z = x) ∧ ∀ x ∈ U, l • x = 0 → x = 0
def FourthAuxiliaryStatement : Prop := ∀ (Δ M : Type) [Group Δ] [AddCommGroup M] (a : Δ → M →+ M) (Δ' : Subgroup Δ) (l : ℕ),
  l.Prime → Δ'.FiniteIndex → (∀ (δ ε : Δ) (x : M), a (δ * ε) x = a δ (a ε x)) →
  (∀ n : ℕ, {x : M | l ^ n • x = 0}.Finite) → HasFiniteIndexDivisibleFixed (fun δ : Δ' => a δ) l → HasFiniteIndexDivisibleFixed a l
def DescentTheorem : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (C : Type) [NontriviallyNormedField C]
    [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] [Algebra K C] (X : Cv K) (Δ : Type) [Group Δ]
    (τ : Δ → K ≃+* K) (ρ : Δ →* RingAut X.F) (l : ℕ), l.Prime → ‖(l : C)‖ = 1 →
  (∀ δ : Δ, Semi (X := X) (Y := X) (τ δ) (ρ δ)) →
  (∀ δ : Δ, ∃ τ' : C ≃+* C, (∀ z : C, ‖τ' z‖ = ‖z‖) ∧ ∀ c : K, τ' (algebraMap K C c) = algebraMap K C (τ δ c)) →
  (∀ f : X.F, (Set.range fun δ : Δ => ρ δ f).Finite) →
  (∀ (N : ℕ) (𝓤 : Ultrafilter ℕ) (c : ℕ → K), (∀ n : ℕ, ‖algebraMap K C (c n)‖ ≤ 1) →
    (∀ n : ℕ, ∃ T : Finset K, T.card ≤ N ∧ ∀ δ : Δ, τ δ (c n) ∈ T) →
    ∃ α : C, Tendsto (fun n : ℕ => algebraMap K C (c n)) 𝓤 (𝓝 α)) →
  HasFiniteIndexDivisibleFixed (fun δ : Δ => aJ (ρ δ)) l

end
end AbsoluteGrothendieck.CurvePlaceCharts
