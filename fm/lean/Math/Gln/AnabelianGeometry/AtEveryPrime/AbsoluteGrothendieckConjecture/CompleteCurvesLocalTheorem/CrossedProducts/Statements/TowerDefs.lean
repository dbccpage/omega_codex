import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.TowerDefs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.GaussPointClasses

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
export _root_.AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W77 (scAtEveryPrime scSAtEveryPrime cHAtEveryPrime)
export _root_.AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.W77 (cjAtEveryPrime glAtEveryPrime)

structure ScAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) where
  M : ℕ → ModAtEveryPrime X
  z : ∀ l, PtAtEveryPrime (M l)
  s : ∀ l, StepAtEveryPrime (z l) (z (l + 1))
  full : ∀ l, (M l).IsFull
  kpos : ∀ l, 1 ≤ (s l).k
  alg : ∀ l, (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime (z l)) A
  lev0 : (z 0).Level
  E0 : Subgroup (CrossedProductAtEveryPrime A)
  U0 : Subgroup (padicAbsGaloisGroup p)
  U0_open : IsOpen (U0 : Set (padicAbsGaloisGroup p))
  mem0 : ∀ e : CrossedProductAtEveryPrime A, e ∈ E0 ↔ e.left ∈ (M 0).V ∧ glAtEveryPrime e ∈ U0
  N : ∀ l, CrossedProductAtEveryPrime A → Matrix (Fin ((M l).d + 1)) (Fin ((M l).d + 1)) ℂ_[p]
  N_int : ∀ l, ∀ e ∈ E0, ∀ i j, ‖N l e i j‖ ≤ 1
  N_eq : ∀ l, ∀ e ∈ E0, ∀ v ∈ (M l).V, cjAtEveryPrime e v ∈ (M l).V ∧ ∀ i, form ((z l).c i) ((M l).ab (cjAtEveryPrime e v)) =
    chi p (glAtEveryPrime e) * ∑ j, N l e i j * glAtEveryPrime e • form ((z l).c j) ((M l).ab v)
  N_zero : ∀ e ∈ E0, N 0 e = 1
  N_blk : ∀ l, ∀ e ∈ E0, (s l).Blk (s l) (N (l + 1) e)
  n3 : ∀ l, L1.N3AtEveryPrime X (M l).V

namespace ScAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Sc
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (S : ScAtEveryPrime A)

abbrev V (l : ℕ) : Subgroup X.F := (S.M l).V

abbrev J (l : ℕ) : Type := Fin ((S.M l).d + 1)

abbrev C (l : ℕ) : Type := (S.z l).G.CC

abbrev k (l : ℕ) : ℕ := (S.s l).k

def ι0 : ∀ l, S.J 0 → S.J l
  | 0 => id
  | l + 1 => fun j => (S.s l).ι (ι0 l j)

def φ0 : ∀ l, S.C 0 →+* S.C l
  | 0 => RingHom.id _
  | l + 1 => (S.s l).φ.comp (φ0 l)

def nv (l : ℕ) (e : CrossedProductAtEveryPrime A) (y : S.J l → S.C 0) : S.J l → S.C 0 := ((S.N l e).map (S.z 0).G.io) *ᵥ y

abbrev nF (l : ℕ) (v : X.F) (y : S.J l → S.C 0) : S.J l → S.C 0 := S.nv l (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl v) y

def Big (κ : (M0 : ModAtEveryPrime X) → PtAtEveryPrime M0 → ModAtEveryPrime X → ℕ) : Prop := ∀ l, κ (S.M 0) (S.z 0) (S.M l) ≤ S.k l

end ScAtEveryPrime

structure ApAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) extends ScAtEveryPrime A where
  e : ℕ → ∀ l, Fin ((M l).d + 1) → ℕ
  e0 : ∀ t j, e t 0 j = 0
  eι : ∀ t l j, e t (l + 1) ((s l).ι j) = e t l j
  big : ∀ t l j, j ∉ Set.range (s l).ι → t ≤ e t (l + 1) j
  same : ∀ t l j j', j ∉ Set.range (s l).ι → j' ∉ Set.range (s l).ι → e t (l + 1) j = e t (l + 1) j'

namespace ApAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Ap
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : ApAtEveryPrime A)

abbrev zt (t l : ℕ) : PtAtEveryPrime (Φ.M l) := scAtEveryPrime (Φ.z l) (Φ.e t l)

abbrev st (t l : ℕ) : StepAtEveryPrime (Φ.zt t l) (Φ.zt t (l + 1)) := scSAtEveryPrime (Φ.s l) (Φ.e t l) (Φ.e t (l + 1)) (Φ.eι t l)

end ApAtEveryPrime

open Classical in
structure FamAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) extends ApAtEveryPrime A where
  lev : ∀ t l, (toApAtEveryPrime.zt t l).Level
  fine : ∀ t l : ℕ, ∃ μ C : ℝ, μ ≤ (p : ℝ) ^ (-(t : ℝ)) ∧ (toApAtEveryPrime.st t l).Fine μ C
  hi : ∀ t l x', (toApAtEveryPrime.zt t (l + 1)).Cl x' → ∀ i j,
    ‖(toApAtEveryPrime.zt t (l + 1)).eta x' i ((s l).ι j)‖ ≤ (p : ℝ) ^ (((s l).k : ℝ) + cHAtEveryPrime (M l))
  pair : ∀ t l (T : TrAtEveryPrime (toApAtEveryPrime.zt t l) (toApAtEveryPrime.zt t l)) (T' : TrAtEveryPrime (toApAtEveryPrime.zt t (l + 1)) (toApAtEveryPrime.zt t (l + 1))) (v : X.F),
    T'.y.Conj v → (toApAtEveryPrime.st t l).Compat (toApAtEveryPrime.st t l) T T' → ∀ x' κ, (toApAtEveryPrime.zt t (l + 1)).Cl x' →
      (toApAtEveryPrime.st t l).Clu x' κ → (toApAtEveryPrime.st t l).Clu (T'.map x') (T.map κ)
  n : ℕ → ℕ
  rep : ∀ l, Fin (n l) → ℕ → (z l).G.CC
  reps : ∀ l, ∀ᶠ t in NonprincipalUltrafilter, Function.Injective (fun x => rep l x t) ∧
    (toApAtEveryPrime.zt t l).Reps (Finset.univ.image fun x => rep l x t)
  rep0 : ∀ x t, rep 0 x t = rep 0 x 0
  m : ∀ l, Fin (n l) → ℕ
  hm : ∀ l x, ∀ᶠ t in NonprincipalUltrafilter, (toApAtEveryPrime.zt t l).m (rep l x t) = m l x
  par : ∀ l, Fin (n (l + 1)) → Fin (n l)
  clu : ∀ l, Fin (n (l + 1)) → (M l).B
  limitVector_eventually : ∀ l x', ∀ᶠ t in NonprincipalUltrafilter,
    (toApAtEveryPrime.st t l).Clu (rep (l + 1) x' t) (rep l (par l x') t + show (z l).G.CC from (toApAtEveryPrime.zt t l).β (clu l x'))

namespace FamAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Fam
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A)

abbrev I (l : ℕ) : Type := Fin (Φ.n l)

def x0 (x : Φ.I 0) : Φ.C 0 := Φ.rep 0 x 0

def ancestorZero : ∀ l, Φ.I l → Φ.I 0
  | 0 => id
  | l + 1 => fun x => ancestorZero l (Φ.par l x)

inductive IsCrossedAncestor {m : ℕ} (x : Φ.I m) : ∀ l, Φ.I l → Prop
  | refl : IsCrossedAncestor x m x
  | step (l : ℕ) (x' : Φ.I (l + 1)) : IsCrossedAncestor x (l + 1) x' → IsCrossedAncestor x l (Φ.par l x')

def et (l : ℕ) (x : Φ.I l) (t : ℕ) (i : Fin (Φ.M l).h) (b : Φ.J 0) : Φ.C l :=
  (Φ.zt t l).eta (Φ.rep l x t) i (Φ.ι0 l b)

def Y (l : ℕ) (x : Φ.I l) (t : ℕ) (j : Φ.J l) (b : Φ.J 0) : Φ.C l :=
  (Φ.z l).G.frm ((Φ.z l).c j) fun i => Φ.et l x t i b

def CrossedLevelZeroEtaCoordinate (x : Φ.I 0) (a b : Φ.J 0) : Φ.C 0 := (Φ.z 0).E (Φ.x0 x) a b

def CrossedPointTendsTo (l : ℕ) (x : Φ.I l) (y : Φ.J l → Φ.C 0) : Prop :=
  ∀ b j j', Tendsto (fun t => Φ.Y l x t j b * Φ.φ0 l (y j') - Φ.Y l x t j' b * Φ.φ0 l (y j)) NonprincipalUltrafilter (𝓝 0)

def IsCrossedEventuallyVisible (l : ℕ) (x : Φ.I l) (a : Φ.J 0) : Prop :=
  ∀ᶠ t in NonprincipalUltrafilter, (Φ.zt t l).IsVisiblePoint₂ fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)

def CrossedVisiblePointLimits (a : Φ.J 0) (l : ℕ) : Set (Φ.J l → Φ.C 0) := {y | y (Φ.ι0 l a) = 1 ∧ ∃ x, Φ.IsCrossedEventuallyVisible l x a ∧ Φ.CrossedPointTendsTo l x y}

def Chain (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0) : Prop :=
  ∀ l, y l ∈ Φ.CrossedVisiblePointLimits a l ∧ ∀ j, y (l + 1) ((Φ.s l).ι j) = y l j

def CrossedCongruentAtLevel (l : ℕ) (b b' : (Φ.M l).B) : Prop := ∀ i, (p : ℤ_[p]) ^ Φ.k l ∣ b i - b' i

def IsPair (i : ℕ) (v : X.F) (δ : ℕ → (Φ.z i).G.De) (T : ∀ l, Φ.I l → Φ.I l) : Prop :=
  (∀ l, i ≤ l → Function.Bijective (T l) ∧ (∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x')) ∧
    ∀ (x : Φ.I l) (y y' : Φ.J l → Φ.C 0), Φ.CrossedPointTendsTo l x y →
      (∀ᶠ t in NonprincipalUltrafilter, ∀ j, (δ t).1 (Φ.φ0 i (y j)) = Φ.φ0 i (y' j)) → Φ.CrossedPointTendsTo l (T l x) (Φ.nF l v y')) ∧
  ∀ (x : Φ.I i) (b : (Φ.M i).B), (∀ᶠ t in NonprincipalUltrafilter, Eqv (Φ.zt t i).β (Φ.rep i x t) ((δ t).1 (Φ.rep i x t)) ∧
      Φ.CrossedCongruentAtLevel i ((Φ.zt t i).P (Φ.rep i x t) (δ t)) b) →
    T i x = x ∧ ∀ x', Φ.par i x' = x → Φ.CrossedCongruentAtLevel i (Φ.clu i (T (i + 1) x')) (Φ.clu i x' + b + (Φ.M i).ab v)

def IsEmbeddingOverAlgClosure {K : Type} [Field K] [Algebra (Qb p) K] (τ : K →+* Φ.C 0) : Prop :=
  ∀ s : Qb p, τ (algebraMap (Qb p) K s) = (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] s)

def IsGeneratedByEquivariantFamily (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) : Prop :=
  IntermediateField.adjoin (Qb p) {u : T.KK | ∃ l j, u = f l j} = ⊤ ∧ T.E ≤ Φ.E0 ∧
  (∀ l j, f (l + 1) ((Φ.s l).ι j) = f l j) ∧ (∃ j, T.x = f 0 j) ∧
  (∀ τ : T.KK →+* Φ.C 0, Φ.IsEmbeddingOverAlgClosure τ → ∀ (e : T.E) (l : ℕ),
    Φ.nv l e (fun j => τ (T.act e (f l j))) = fun j => τ (f l j)) ∧
  ∀ v ∈ Φ.V 0, ∀ τ τ' : T.KK →+* Φ.C 0, Φ.IsEmbeddingOverAlgClosure τ → Φ.IsEmbeddingOverAlgClosure τ' →
    (∀ l, Φ.nF l v (fun j => τ' (f l j)) = fun j => τ (f l j)) → v ∈ T.D ∧ ∀ u, τ' u = τ (T.a v u)

def CrossedMapsGeneratorsToChain (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) : Prop :=
  Φ.IsEmbeddingOverAlgClosure τ ∧ τ T.x ∉ (Φ.z 0).G.C' ∧ Φ.Chain a fun l j => τ (f l j)

def Cov (T : Pre0AtEveryPrime A) (τ : T.KK →+* Φ.C 0) (σ : (Φ.z 0).G.De) (d : X.F) : Prop :=
  d ∈ T.D ∧ ∀ u, σ.1 (τ u) = τ (T.a d u)

def IsCrossedDecompositionLift (T : Pre0AtEveryPrime A) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) : Prop :=
  ∀ σ, (∃ d, Φ.Cov T τ σ d) → Φ.Cov T τ σ (q σ)

end FamAtEveryPrime

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedTowerAuxiliary
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

abbrev glAtEveryPrime (e : CrossedProductAtEveryPrime A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

def TrnAtEveryPrime (f : CrossedProductAtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) : Prop :=
  ∀ v v', AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl v' = f * AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl v * f⁻¹ →
    (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (glAtEveryPrime f) * glAtEveryPrime f • w v

def GoodAtEveryPrime (T : Pre0AtEveryPrime A) (f : CrossedProductAtEveryPrime A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (glAtEveryPrime f s)) ∧
  ∀ (V V' : Subgroup X.F) (w1 w2 w1' w2' : X.F → ℂ_[p]) (g1 g2 g1' g2' : T.KK), IsOpen (V : Set X.F) →
    w1 ∈ WeightOneHoms₂AtEveryPrime A V → w2 ∈ WeightOneHoms₂AtEveryPrime A V → TrnAtEveryPrime f V V' w1 w1' → TrnAtEveryPrime f V V' w2 w2' → T.IsFormOfHom₂ V w1 g1 → T.IsFormOfHom₂ V w2 g2 →
    T.IsFormOfHom₂ V' w1' g1' → T.IsFormOfHom₂ V' w2' g2' → ψ (g1 / g2) = g1' / g2'

def MxAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Prop :=
  ∀ s ∈ V, ∀ ψ : T.KK →+* T.KK, GoodAtEveryPrime T (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl s) ψ → s ∈ T.D

end
variable (p)

def VisibleClassFromTowerAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X.toBaseAtEveryPrime), NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.V ≤ N → M.IsFull → z.Level → (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime z) A →
      ∀ y, z.IsVisiblePoint₂ y → ∃ x, z.Cl x ∧ z.BlockHasPointAt x y ∧ ∃ T : PreAtEveryPrime A, T.Tower ∧ MxAtEveryPrime T.toPre0AtEveryPrime M.V ∧
        ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
          z.eta x = - z.G.hy fun δ => M.ab (q δ)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedTowerAuxiliary

end
