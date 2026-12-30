import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Statement
noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial
section
variable (B : Fam) {I J : Type}
def tr (c d p : G (M I)) : G (M I) := d * B I p * c⁻¹
def mv (c p p' : G (M I)) : G (M I) := p' * c * (B I p)⁻¹
def GaugeLiesOver (j : J ↪ I) (a : M I) (c : G (M I)) (c' : G (M J)) : Prop :=
  ∀ g ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg j) (tr B c c g) = tr B c' c' (profinitePathMap (fg j) g)
end
def InverseLimitAuxStatement : Prop := ∀ (I : Type) [Finite I] (a : M I), ∀ z ∈ ProfiniteFundamentalGroup a, (∀ g ∈ ProfiniteFundamentalGroup a, Commute z g) → z = 1
def GaugePushforward : Prop := ∀ m B, Sys m B → ∀ (I J : Type) [Finite I] (j : J ↪ I) (a a' b b' : M I),
  (∀ c ∈ P a a', ∃! c', c' ∈ P (fg j a) (fg j a') ∧ GaugeLiesOver B j a c c') ∧
  (∀ c ∈ P a a', ∀ d ∈ P b b', ∀ c' ∈ P (fg j a) (fg j a'), ∀ d' ∈ P (fg j b) (fg j b'), GaugeLiesOver B j a c c' → GaugeLiesOver B j b d d' →
    ∀ p ∈ P a b, profinitePathMap (fg j) (tr B c d p) = tr B c' d' (profinitePathMap (fg j) p)) ∧
  ∀ c' ∈ P (fg j a) (fg j a'), ∃ c ∈ P a a', GaugeLiesOver B j a c c'
def LambdaIsUnit : Prop := ∀ m B, Sys m B → ∃ k : ProfiniteInt₃, ∀ (H : ProfiniteGrp.{0}) (g : H), zp (lp g m) k = g
section
variable {K : Type} [Field K] (ι σ : K →+* ℂ)
abbrev GaugeType (K : Type) : Type 1 := ∀ I : Type, (I ↪ K) → G (M I)
structure IsCompatibleGauge (B : Fam) (γ : GaugeType K) : Prop where
  mem : ∀ (I : Type) [Finite I] (a : I ↪ K), γ I a ∈ P (pt ι a) (pt σ a)
  aff : ∀ (I : Type) [Finite I] (a b : I ↪ K), pt ι a = pt ι b → γ I a = γ I b
  gaugeLiesOverRestrict : ∀ (I J : Type) [Finite I] (j : J ↪ I) (a : I ↪ K), GaugeLiesOver B j (pt ι a) (γ I a) (γ J (j.trans a))
def IsGaugeBetween (B E : Fam) (γ : GaugeType K) : Prop :=
  ∀ (I : Type) [Finite I] (a b : I ↪ K), ∀ p ∈ P (pt ι a) (pt ι b), E I p = tr B (γ I a) (γ I b) p
def EquivariantOnPolynomialClass (E : Fam) (Cs : Set K[X]) : Prop :=
  ∀ (I J : Type) [Finite I] [Finite J] [Nontrivial I] (S : I ↪ K) (h : J → K[X]), (∀ j, h j ∈ Cs) →
    ∀ (l : C(PuncturedLine (cf ι S), M J)) (l' : C(PuncturedLine (cf σ S), M J)),
      Rep l (fun z j => (h j).eval₂ ι z.1) → Rep l' (fun z j => (h j).eval₂ σ z.1) →
    ∀ (u v : K) (x y : PuncturedLine (cf ι S)) (x' y' : PuncturedLine (cf σ S)),
      x.1 = ι u → y.1 = ι v → x'.1 = σ u → y'.1 = σ v →
    ∀ p ∈ P x y, ∀ p' ∈ P x' y',
      E _ (profinitePathMap (inc _) p) = profinitePathMap (inc _) p' → E J (profinitePathMap l p) = profinitePathMap l' p'
end
def StructureGaugeEquivalence : Prop := ∀ m B, Sys m B → ∀ (K : Type) [Field K] (ι σ : K →+* ℂ),
  (∀ γ, IsCompatibleGauge ι σ B γ → ∃ E, Pre ι σ E B ∧ IsGaugeBetween ι B E γ) ∧ ∀ E, Pre ι σ E B → ∃ γ, IsCompatibleGauge ι σ B γ ∧ IsGaugeBetween ι B E γ
def AdjoinPolynomialClass (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (α : L) : Set L[X] :=
  {h | h = C α * X ∨ ∃ (x : K) (b : L), h = C (algebraMap K L x) * X + C b}
def InverseLimitImplication : Prop := ∀ m B, Sys m B → ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  (ι σ : L →+* ℂ) (E : Fam) (α : L), (minpoly K α).natDegree = Module.finrank K L →
  (∀ p : K[X], Irreducible p → p.natDegree < Module.finrank K L → p.natDegree = 1) →
  Pre ι σ E B → EquivariantOnPolynomialClass ι σ E (AdjoinPolynomialClass K α) → Q ι σ E 1
def IsPairTwist {I : Type} (u : I) (w : Option I) (a : M I) (g : G (M I)) : Prop :=
  IsClusterTwist (w.elim {u}ᶜ fun w => {u, w}) a g
def TowerInjectivityStatement : Prop := ∀ (K : Type) [Finite K] (a : M (Fin 3 ⊕ K)) (β : G (M (Fin 3 ⊕ K)) → G (M (Fin 3 ⊕ K))),
  Set.BijOn β (ProfiniteFundamentalGroup a) (ProfiniteFundamentalGroup a) → ContinuousOn β (ProfiniteFundamentalGroup a) → (∀ g ∈ ProfiniteFundamentalGroup a, ∀ h ∈ ProfiniteFundamentalGroup a, β (g * h) = β g * β h) →
  (∀ g ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg .inl) (β g) = profinitePathMap (fg .inl) g) →
  (∀ u w g, IsPairTwist (.inr u) w a g → ∃ c ∈ ProfiniteFundamentalGroup a, β g = c * g * c⁻¹) → ∃ c ∈ ProfiniteFundamentalGroup a, ∀ g ∈ ProfiniteFundamentalGroup a, β g = c * g * c⁻¹
def RankOrderedLabelCondition : Prop := ∀ (I J : Type) [Finite I] [Nontrivial J] (j : J ↪ I) (rk : I → ℕ) (a : M I) (A : Set (G (M I))), A ⊆ ProfiniteFundamentalGroup a →
  Function.Injective rk → (∀ k u, u ∉ Set.range j → rk (j k) < rk u) →
  (∀ u ∉ Set.range j, ∃ v : Fin 2 → {i // rk i ≤ rk u}, v 0 ≠ v 1 ∧ ∀ n, (v n).1 ≠ u ∧ ∃ g ∈ A, ∃ x, ∃ k : ℕ, 0 < k ∧
    IsClusterTwist {⟨u, le_rfl⟩, v n} (fg (.subtype _) a) x ∧ profinitePathMap (fg (.subtype fun i => rk i ≤ rk u)) g = x ^ k) →
  ∀ z ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg j) z = 1 → (∀ g ∈ A, Commute z g) → z = 1
structure Arc {I : Type} (f : ℂ → Option I → ℂ) (u : I) (k : ℕ) : Prop where
  cont : ContinuousOn f (Metric.closedBall 0 1)
  inj : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 0 → Function.Injective (f z)
  inj0 : Function.Injective fun i => f 0 (some i)
  ord : ∃ v : ℂ → ℂ, ContinuousOn v (Metric.closedBall 0 1) ∧ v 0 ≠ 0 ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
    f z none - f z (some u) = z ^ k * v z
def Cv {I : Type} (h : ℝ → I → ℂ) (g : G (M I)) : Prop :=
  ∃ γ : C(unitInterval, M I), Rep γ (fun s => h s) ∧ g = curveClass₂ γ
def unitCirclePoint₂ (s : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * s)
def GaugeAtArcLimit : Prop := ∀ m B, Sys m B → ∀ (I : Type) [Finite I] (u : I) (k : ℕ) (f f' : ℂ → Option I → ℂ)
  (j : I ↪ Option I) (a a' : PlaneConfiguration (Option I)) (c z z' : G (M (Option I))) (c1 c2 r1 r2 r1' r2' : G (M I)),
  0 < k → Arc f u k → Arc f' u k → j u = none → (∀ i ≠ u, j i = some i) → a.1 = f 1 → a'.1 = f' 1 →
  c ∈ P (mk a) (mk a') → Cv (fun s => f (unitCirclePoint₂ s)) z → Cv (fun s => f' (unitCirclePoint₂ s)) z' → tr B c c z = lp z' m →
  c1 ∈ P (fg .some (mk a)) (fg .some (mk a')) → GaugeLiesOver B .some (mk a) c c1 →
  c2 ∈ P (fg j (mk a)) (fg j (mk a')) → GaugeLiesOver B j (mk a) c c2 →
  Cv (fun s i => f (1 - s) (some i)) r1 → Cv (fun s i => f' (1 - s) (some i)) r1' →
  Cv (fun s i => f (1 - s) (j i)) r2 → Cv (fun s i => f' (1 - s) (j i)) r2' →
  mv B c1 r1 r1' = mv B c2 r2 r2'
end PadicSections.GrothendieckTeichmullerTheory
