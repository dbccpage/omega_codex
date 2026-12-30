import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part12

noncomputable section
open Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.X
section
variable (B : Fam) {I J T : Type}
def LinePathsCarriedTogether {a a' : PlaneConfiguration I} (l : C(PuncturedLine a, M J)) (l' : C(PuncturedLine a', M J)) (x y : PuncturedLine a) (x' y' : PuncturedLine a')
    (e1 e2 : G (M (Option I))) (e3 e4 : G (M J)) : Prop :=
  ∀ p ∈ P x y, ∃ p' ∈ P x' y', tr B e1 e2 (profinitePathMap (inc _) p) = profinitePathMap (inc _) p' ∧ tr B e3 e4 (profinitePathMap l p) = profinitePathMap l' p'

theorem ConfigurationMove.mv {j : J ↪ I} {a b : M I} {c p p' : G (M I)} {c' : G (M J)} (h : GaugeLiesOver B j a c c') (hp : p ∈ P a b) :
    GaugeLiesOver B j b (mv B c p p') (mv B c' (profinitePathMap (fg j) p) (profinitePathMap (fg j) p')) := by
  intro g hg
  have := h (p⁻¹ * g * p) (mem_Pi.2 (P.mul (P.mul (P.inv hp) (mem_Pi.1 hg)) hp))
  simp only [tr, PadicSections.GrothendieckTeichmullerTheory.mv, map_mul, map_inv] at this ⊢
  calc _ = profinitePathMap (fg j) p' * (profinitePathMap (fg j) c * ((profinitePathMap (fg j) (B I p))⁻¹ * profinitePathMap (fg j) (B I g) * profinitePathMap (fg j) (B I p)) *
        (profinitePathMap (fg j) c)⁻¹) * (profinitePathMap (fg j) p')⁻¹ := by group
    _ = _ := by rw [this]; group
end
structure Ac {I T : Type} (k : I ↪ T) (τ : ℂ → T → ℂ) (w : ℂ → ℂ) : Prop where
  ct : Continuous τ ∧ Continuous w
  inj : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 0 → Function.Injective fun o : Option T => o.elim (w z) (τ z)
  inj0 : Function.Injective fun o : Option I => o.elim (w 0) (τ 0 ∘ k)
  rg : ∀ t, ∃ i, τ 0 t = τ 0 (k i)
  ord : ∀ t t', t ≠ t' → τ 0 t = τ 0 t' → ∃ l ≠ 0, HasDerivAt (fun z => τ z t - τ z t') l 0
structure LimitSideData {I T : Type} (k : I ↪ T) (J : Type) where
  τ : ℂ → T → ℂ
  w : ℂ → ℂ
  v : ℂ → ℂ
  φ : ℂ × ℂ → J → ℂ
  a1 : PlaneConfiguration T
  a0 : PlaneConfiguration I
  (x1 y1 : PuncturedLine a1)
  (x0 y0 : PuncturedLine a0)
  l1 : C(PuncturedLine a1, M J)
  l0 : C(PuncturedLine a0, M J)
  (z1 z2 : G (M (Option T)))
  (ρ1 ρ2 : G (M (Option I)))
  (ρ3 ρ4 : G (M J))
  ac : Ac k τ w ∧ Ac k τ v
  cφ : Continuous φ ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ s ∉ Set.range (τ z), Function.Injective (φ (z, s))
  ha : a1.1 = τ 1 ∧ a0.1 = τ 0 ∘ k ∧ x1.1 = w 1 ∧ y1.1 = v 1 ∧ x0.1 = w 0 ∧ y0.1 = v 0
  hl : Rep l1 (fun s => φ (1, s.1)) ∧ Rep l0 (fun s => φ (0, s.1))
  hz : Cv (fun s o => o.elim (w (unitCirclePoint₂ s)) (τ (unitCirclePoint₂ s))) z1 ∧ Cv (fun s o => o.elim (v (unitCirclePoint₂ s)) (τ (unitCirclePoint₂ s))) z2
  hρ : Cv (fun s o => o.elim (w (1 - s)) (τ (1 - s) ∘ k)) ρ1 ∧ Cv (fun s o => o.elim (v (1 - s)) (τ (1 - s) ∘ k)) ρ2 ∧
    Cv (fun s => φ (1 - s, w (1 - s))) ρ3 ∧ Cv (fun s => φ (1 - s, v (1 - s))) ρ4
namespace D
def TransportedSquare : Prop := Base → EquivariantTuples.PartnerSquare → ∀ (B : Fam) (Z Z' T J : Type) [TopologicalSpace Z] [TopologicalSpace Z'] [Finite T]
  [Nontrivial T] (τ : C(Z, PlaneConfiguration T)) (τ' : C(Z', PlaneConfiguration T)) (w v : C(Z, PuncturedLineFamily τ)) (w' v' : C(Z', PuncturedLineFamily τ'))
  (φ : C(PuncturedLineFamily τ, M J)) (φ' : C(PuncturedLineFamily τ', M J)), (∀ z, PuncturedLineFamily.pr τ (w z) = z ∧ PuncturedLineFamily.pr τ (v z) = z) →
  (∀ z, PuncturedLineFamily.pr τ' (w' z) = z ∧ PuncturedLineFamily.pr τ' (v' z) = z) → ∀ (y b : Z) (y' b' : Z'), ∀ π ∈ P y b, ∀ π' ∈ P y' b', ∀ c1 c2 c3 c4,
  ∀ x1 x2 x1' x2' u1 u2 u1' u2', PuncturedLineFamily.fib τ y x1 = w y → PuncturedLineFamily.fib τ y x2 = v y → PuncturedLineFamily.fib τ' y' x1' = w' y' →
    PuncturedLineFamily.fib τ' y' x2' = v' y' → PuncturedLineFamily.fib τ b u1 = w b → PuncturedLineFamily.fib τ b u2 = v b → PuncturedLineFamily.fib τ' b' u1' = w' b' →
    PuncturedLineFamily.fib τ' b' u2' = v' b' → LinePathsCarriedTogether B (φ.comp (PuncturedLineFamily.fib τ y)) (φ'.comp (PuncturedLineFamily.fib τ' y')) x1 x2 x1' x2' c1 c2 c3 c4 →
    LinePathsCarriedTogether B (φ.comp (PuncturedLineFamily.fib τ b)) (φ'.comp (PuncturedLineFamily.fib τ' b')) u1 u2 u1' u2'
      (mv B c1 (profinitePathMap ((PuncturedLineFamily.up τ).comp w) π) (profinitePathMap ((PuncturedLineFamily.up τ').comp w') π'))
      (mv B c2 (profinitePathMap ((PuncturedLineFamily.up τ).comp v) π) (profinitePathMap ((PuncturedLineFamily.up τ').comp v') π'))
      (mv B c3 (profinitePathMap (φ.comp w) π) (profinitePathMap (φ'.comp w') π')) (mv B c4 (profinitePathMap (φ.comp v) π) (profinitePathMap (φ'.comp v') π'))
def FamilyLoopConjugation : Prop := ModuliFrameLemmas.All → ∀ (I T : Type) [Finite T] [Nontrivial I] (k : I ↪ T) τ w, Ac k τ w →
  ∀ (a : PlaneConfiguration (Option T)) z, a.1 = (fun o => o.elim (w 1) (τ 1)) → Cv (fun s o => o.elim (w (unitCirclePoint₂ s)) (τ (unitCirclePoint₂ s))) z →
  ∀ y ∈ ProfiniteFundamentalGroup (mk a), Commute y z → profinitePathMap (fg .some) y = 1 → profinitePathMap (fg k.optionMap) y = 1 → y = 1
def L0 : Prop := Base → EquivariantTuples.PartnerSquare → ∀ (I T J : Type) [Finite T] [Nontrivial I] (k : I ↪ T) (s : LimitSideData k J), ∀ q0 ∈ P s.x0 s.y0,
  ∃ q ∈ P s.x1 s.y1, s.z2 * profinitePathMap (inc _) q = profinitePathMap (inc _) q * s.z1 ∧
    profinitePathMap (inc _) q0 * s.ρ1 = s.ρ2 * profinitePathMap (fg k.optionMap) (profinitePathMap (inc _) q) ∧ profinitePathMap s.l0 q0 * s.ρ3 = s.ρ4 * profinitePathMap s.l1 q
def L1 : Prop := Base → ModuliFrameLemmas.All → EquivariantTuples.PartnerSquare → GaugePushforward → LambdaIsUnit → FamilyLoopConjugation → L0 → ∀ m B, Sys m B → ∀ (I T J : Type) [Finite T] [Nontrivial I]
  (k : I ↪ T) (s s' : LimitSideData k J), ∀ c1 ∈ P (inc _ s.x1) (inc _ s'.x1), ∀ c2 ∈ P (inc _ s.y1) (inc _ s'.y1), ∀ c3 c4,
  ∀ d1 ∈ P (fg k.optionMap (inc _ s.x1)) (fg k.optionMap (inc _ s'.x1)),
  ∀ d2 ∈ P (fg k.optionMap (inc _ s.y1)) (fg k.optionMap (inc _ s'.y1)),
  GaugeLiesOver B k.optionMap (inc _ s.x1) c1 d1 → GaugeLiesOver B k.optionMap (inc _ s.y1) c2 d2 →
  tr B c1 c1 s.z1 = lp s'.z1 m → tr B c2 c2 s.z2 = lp s'.z2 m → LinePathsCarriedTogether B s.l1 s'.l1 s.x1 s.y1 s'.x1 s'.y1 c1 c2 c3 c4 →
  LinePathsCarriedTogether B s.l0 s'.l0 s.x0 s.y0 s'.x0 s'.y0 (mv B d1 s.ρ1 s'.ρ1) (mv B d2 s.ρ2 s'.ρ2) (mv B c3 s.ρ3 s'.ρ3) (mv B c4 s.ρ4 s'.ρ4)
variable {m : ProfiniteInt₃} {B : Fam} {K L : Type} [Field K] [Field L] [Algebra K L]
def val (s : InductionStepSetting m B K L) (g : SurfaceForm₂ K) : L := fv (algebraMap K L) g (s.α, s.α ^ s.d)
def StandardLiftsSimpleZeros : Prop := All fun _ _ K L _ _ _ s =>
  (∀ b : L, ∃! g : SurfaceForm₂ K, (g.1 = 0 ∧ g.2.2.degree < s.d) ∧ val s g = b) ∧
  (∀ g : SurfaceForm₂ K, g ≠ 0 → g.2.2.natDegree ≤ s.d → val s g = 0 →
    algebraMap K L g.1 * s.α ^ s.d + aeval s.α (derivative g.2.2) ≠ 0) ∧
  ∀ b : L, ∃ (c : K) (x : List K), b = algebraMap K L c * (x.map fun x => s.α - algebraMap K L x).prod
def MoveExistenceAndForgetting : Prop := All fun _ B K L _ _ _ s => ∀ Fo (a : At s Fo) (I : Type) [Finite I] (g : I → SurfaceForm₂ K), IsFormTuple s.d Fo g →
  (∃! c, s.IsMovedFormGauge a.y a.π a.π' g c) ∧
  (∀ c (n n' : PlaneConfiguration I), s.IsMovedFormGauge a.y a.π a.π' g c → n.1 = (fun i => fv s.i (g i) a.b.1) → n'.1 = (fun i => fv s.σ (g i) a.b'.1) →
    c ∈ P (mk n) (mk n') ∧ ∀ (J : Type) (j : J ↪ I) c', s.IsMovedFormGauge a.y a.π a.π' (g ∘ j) c' → GaugeLiesOver B j (mk n) c c') ∧
  ∀ b : I ↪ L, (∀ i, b i = val s (g i)) → (∃! e, a.IsGaugeAtValues g b e) ∧ ∀ e, a.IsGaugeAtValues g b e → e ∈ P (pt s.ι b) (pt a.σ' b) ∧
    ∀ (J : Type) (j : J ↪ I) e', a.IsGaugeAtValues (g ∘ j) (j.trans b) e' → GaugeLiesOver B j (pt s.ι b) e e'
def SingleEntryChange : Prop := GaugeAtArcLimit → StandardLiftsSimpleZeros → MoveExistenceAndForgetting → All fun _ _ K L _ _ _ s => ∀ Fo (a : At s Fo) (I : Type) [Finite I]
  (g : Option I → SurfaceForm₂ K) (u : I) (j : I ↪ Option I) (b : I ↪ L), IsFormTuple s.d Fo g → j u = none → (∀ i ≠ u, j i = some i) →
  ∀ e e', a.IsGaugeAtValues (g ∘ some) b e → a.IsGaugeAtValues (g ∘ j) b e' → e = e'
def H1 : Prop := GaugeAtArcLimit → StandardLiftsSimpleZeros → MoveExistenceAndForgetting → SingleEntryChange → D1
def TuplesGivingSameMap : Prop := All fun _ _ K L _ _ _ s => ∀ Fo (a : At s Fo) (I : Type) [Finite I] (g g' : I → SurfaceForm₂ K) (c : K[X])
  (δ : SurfaceForm₂ K) (b b' : I ↪ L), (∀ (ι : K →+* ℂ) z i, fv ι (g' i) z = c.eval₂ ι z.1 * fv ι (g i) z + fv ι δ z) →
  ∀ e e', a.IsGaugeAtValues g b e → a.IsGaugeAtValues g' b' e' → e = e'
def H2 : Prop := StandardLiftsSimpleZeros → MoveExistenceAndForgetting → TuplesGivingSameMap → D1 → D2
def FamilyOfForms : Prop := StandardLiftsSimpleZeros → All fun _ _ K L _ _ _ s => ∀ (I J : Type) [Finite I] [Finite J] (S : I ↪ L) (h : J → L[X])
  (u : Bool → L), (∀ j, h j ∈ AdjoinPolynomialClass K s.α) → Col S h → (∀ n, u n ∉ Set.range S) →
  ∃ (T : Type) (_ : Finite T) (k : I ↪ T) (τ : T → SurfaceForm₂ K) (A : J → K[X]) (β : J → SurfaceForm₂ K) (c : Bool → SurfaceForm₂ K)
    (ν : Bool → J → SurfaceForm₂ K) (F0 : Set (SurfaceForm₂ K)), IsFiniteFormSet s.d F0 ∧
    (∀ n, IsFormTuple s.d F0 (fun o : Option T => o.elim (c n) τ) ∧ IsFormTuple s.d F0 (ν n) ∧ val s (c n) = u n) ∧
    (∀ i, val s (τ (k i)) = S i) ∧ (∀ t, val s (τ t) ∈ Set.range S) ∧
    (∀ j, h j = C (aeval s.α (A j)) * X + C (val s (β j))) ∧
    ∀ (R : Type) [Field R] (ι : K →+* R) (z : R × R),
      (∀ n j, fv ι (ν n j) z = (A j).eval₂ ι z.1 * fv ι (c n) z + fv ι (β j) z) ∧
      ((∀ g ∈ F0, fv ι g z ≠ 0) → ∀ r, (∀ t, r ≠ fv ι (τ t) z) →
        Function.Injective fun j => (A j).eval₂ ι z.1 * r + fv ι (β j) z)
def H3 : Prop := Base → ModuliFrameLemmas.All → EquivariantTuples.EquivarianceFacts → GaugePushforward → LambdaIsUnit → TransportedSquare → FamilyLoopConjugation → L0 → L1 → StandardLiftsSimpleZeros → MoveExistenceAndForgetting → FamilyOfForms → D1 → D3
def LimitOverFiniteFormSets : Prop := All fun _ B K L _ _ _ s => ∃ (σ' : L →+* ℂ) (γ : GaugeType L), σ'.comp (algebraMap K L) = s.σ ∧
  IsCompatibleGauge s.ι σ' B γ ∧ (∀ (I : Type) [Finite I] (b0 : I ↪ K) (b : I ↪ L), (∀ i, b i = algebraMap K L (b0 i)) →
    γ I b = s.γ I b0) ∧ ∀ E, IsGaugeBetween s.ι B E γ → EquivariantOnPolynomialClass s.ι σ' E (AdjoinPolynomialClass K s.α)
def H4 : Prop := Base → AtomicCaseStatement → D1 → D2 → D3 → LimitOverFiniteFormSets
def H5 : Prop := ProfiniteEndomorphisms.RestrictionAlongFieldMap → LimitOverFiniteFormSets → StructureGaugeEquivalence → InverseLimitImplication → TeichmullerClauseB → InductionStep₂
theorem d4_of (b : Base) (z : ProfiniteEndomorphisms.RestrictionAlongFieldMap) (h4 : H4) (h5 : H5) : D4 :=
  fun a d1 d2 d3 => h5 z (h4 b a d1 d2 d3)
end D
end PadicSections.GrothendieckTeichmullerTheory.X
