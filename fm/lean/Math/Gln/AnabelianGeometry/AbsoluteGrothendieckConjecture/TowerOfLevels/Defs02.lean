import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.PencilStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AnyGenus.Statements

namespace AbsoluteGrothendieck.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

export AbsoluteGrothendieck.W77 (NonprincipalUltrafilter form_smul sc scS cH cj gl)

structure Sc {X : Ctx p} (A : Arith X) where
  M : ℕ → Mod X
  z : ∀ l, Pt (M l)
  s : ∀ l, Step (z l) (z (l + 1))
  full : ∀ l, (M l).IsFull
  kpos : ∀ l, 1 ≤ (s l).k
  alg : ∀ l, (z l).Alg A
  lev0 : (z 0).Level
  E0 : Subgroup (ArithSemidirectProduct₂ A)
  U0 : Subgroup (padicAbsGaloisGroup p)
  U0_open : IsOpen (U0 : Set (padicAbsGaloisGroup p))
  mem0 : ∀ e : ArithSemidirectProduct₂ A, e ∈ E0 ↔ e.left ∈ (M 0).V ∧ gl e ∈ U0
  N : ∀ l, ArithSemidirectProduct₂ A → Matrix (Fin ((M l).d + 1)) (Fin ((M l).d + 1)) ℂ_[p]
  N_int : ∀ l, ∀ e ∈ E0, ∀ i j, ‖N l e i j‖ ≤ 1
  N_eq : ∀ l, ∀ e ∈ E0, ∀ v ∈ (M l).V, cj e v ∈ (M l).V ∧ ∀ i, form ((z l).c i) ((M l).ab (cj e v)) =
    chi p (gl e) * ∑ j, N l e i j * gl e • form ((z l).c j) ((M l).ab v)
  N_zero : ∀ e ∈ E0, N 0 e = 1
  N_blk : ∀ l, ∀ e ∈ E0, (s l).Blk (s l) (N (l + 1) e)
  n3 : ∀ l, L1.N3 X (M l).V

namespace Sc
variable {X : Ctx p} {A : Arith X} (S : Sc A)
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
def nv (l : ℕ) (e : ArithSemidirectProduct₂ A) (y : S.J l → S.C 0) : S.J l → S.C 0 := ((S.N l e).map (S.z 0).G.io) *ᵥ y
abbrev nF (l : ℕ) (v : X.F) (y : S.J l → S.C 0) : S.J l → S.C 0 := S.nv l (SemidirectProduct.inl v) y
def Big (κ : (M0 : Mod X) → Pt M0 → Mod X → ℕ) : Prop := ∀ l, κ (S.M 0) (S.z 0) (S.M l) ≤ S.k l
end Sc

structure Ap {X : Ctx p} (A : Arith X) extends Sc A where
  e : ℕ → ∀ l, Fin ((M l).d + 1) → ℕ
  e0 : ∀ t j, e t 0 j = 0
  eι : ∀ t l j, e t (l + 1) ((s l).ι j) = e t l j
  big : ∀ t l j, j ∉ Set.range (s l).ι → t ≤ e t (l + 1) j
  same : ∀ t l j j', j ∉ Set.range (s l).ι → j' ∉ Set.range (s l).ι → e t (l + 1) j = e t (l + 1) j'

namespace Ap
variable {X : Ctx p} {A : Arith X} (Φ : Ap A)
abbrev zt (t l : ℕ) : Pt (Φ.M l) := sc (Φ.z l) (Φ.e t l)
abbrev st (t l : ℕ) : Step (Φ.zt t l) (Φ.zt t (l + 1)) := scS (Φ.s l) (Φ.e t l) (Φ.e t (l + 1)) (Φ.eι t l)
end Ap

open Classical in
structure Fam {X : Ctx p} (A : Arith X) extends Ap A where
  lev : ∀ t l, (toAp.zt t l).Level
  fine : ∀ t l : ℕ, ∃ μ C : ℝ, μ ≤ (p : ℝ) ^ (-(t : ℝ)) ∧ (toAp.st t l).Fine μ C
  hi : ∀ t l x', (toAp.zt t (l + 1)).Cl x' → ∀ i j,
    ‖(toAp.zt t (l + 1)).eta x' i ((s l).ι j)‖ ≤ (p : ℝ) ^ (((s l).k : ℝ) + cH (M l))
  pair : ∀ t l (T : Tr (toAp.zt t l) (toAp.zt t l)) (T' : Tr (toAp.zt t (l + 1)) (toAp.zt t (l + 1))) (v : X.F),
    T'.y.Conj v → (toAp.st t l).Compat (toAp.st t l) T T' → ∀ x' κ, (toAp.zt t (l + 1)).Cl x' →
      (toAp.st t l).Clu x' κ → (toAp.st t l).Clu (T'.map x') (T.map κ)
  n : ℕ → ℕ
  rep : ∀ l, Fin (n l) → ℕ → (z l).G.CC
  reps : ∀ l, ∀ᶠ t in NonprincipalUltrafilter, Function.Injective (fun x => rep l x t) ∧
    (toAp.zt t l).Reps (Finset.univ.image fun x => rep l x t)
  rep0 : ∀ x t, rep 0 x t = rep 0 x 0
  m : ∀ l, Fin (n l) → ℕ
  hm : ∀ l x, ∀ᶠ t in NonprincipalUltrafilter, (toAp.zt t l).m (rep l x t) = m l x
  par : ∀ l, Fin (n (l + 1)) → Fin (n l)
  clu : ∀ l, Fin (n (l + 1)) → (M l).B
  limitVector_eventually : ∀ l x', ∀ᶠ t in NonprincipalUltrafilter,
    (toAp.st t l).Clu (rep (l + 1) x' t) (rep l (par l x') t + show (z l).G.CC from (toAp.zt t l).β (clu l x'))

namespace Fam
variable {X : Ctx p} {A : Arith X} (Φ : Fam A)
abbrev I (l : ℕ) : Type := Fin (Φ.n l)
def x0 (x : Φ.I 0) : Φ.C 0 := Φ.rep 0 x 0
def ancestorZero : ∀ l, Φ.I l → Φ.I 0
  | 0 => id
  | l + 1 => fun x => ancestorZero l (Φ.par l x)
inductive IsAncestorOf {m : ℕ} (x : Φ.I m) : ∀ l, Φ.I l → Prop
  | refl : IsAncestorOf x m x
  | step (l : ℕ) (x' : Φ.I (l + 1)) : IsAncestorOf x (l + 1) x' → IsAncestorOf x l (Φ.par l x')
def et (l : ℕ) (x : Φ.I l) (t : ℕ) (i : Fin (Φ.M l).h) (b : Φ.J 0) : Φ.C l :=
  (Φ.zt t l).eta (Φ.rep l x t) i (Φ.ι0 l b)
def Y (l : ℕ) (x : Φ.I l) (t : ℕ) (j : Φ.J l) (b : Φ.J 0) : Φ.C l :=
  (Φ.z l).G.frm ((Φ.z l).c j) fun i => Φ.et l x t i b
def EtaCoordinatesAtLevelZero (x : Φ.I 0) (a b : Φ.J 0) : Φ.C 0 := (Φ.z 0).E (Φ.x0 x) a b
def PointTendsToClass (l : ℕ) (x : Φ.I l) (y : Φ.J l → Φ.C 0) : Prop :=
  ∀ b j j', Tendsto (fun t => Φ.Y l x t j b * Φ.φ0 l (y j') - Φ.Y l x t j' b * Φ.φ0 l (y j)) NonprincipalUltrafilter (𝓝 0)
def IsEventuallyVisiblePoint (l : ℕ) (x : Φ.I l) (a : Φ.J 0) : Prop :=
  ∀ᶠ t in NonprincipalUltrafilter, (Φ.zt t l).IsVisible₂ fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)
def LimitsOfVisiblePoints (a : Φ.J 0) (l : ℕ) : Set (Φ.J l → Φ.C 0) := {y | y (Φ.ι0 l a) = 1 ∧ ∃ x, Φ.IsEventuallyVisiblePoint l x a ∧ Φ.PointTendsToClass l x y}
def Chain (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0) : Prop :=
  ∀ l, y l ∈ Φ.LimitsOfVisiblePoints a l ∧ ∀ j, y (l + 1) ((Φ.s l).ι j) = y l j
def CongruentModLevel₂ (l : ℕ) (b b' : (Φ.M l).B) : Prop := ∀ i, (p : ℤ_[p]) ^ Φ.k l ∣ b i - b' i
def IsPair (i : ℕ) (v : X.F) (δ : ℕ → (Φ.z i).G.De) (T : ∀ l, Φ.I l → Φ.I l) : Prop :=
  (∀ l, i ≤ l → Function.Bijective (T l) ∧ (∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x')) ∧
    ∀ (x : Φ.I l) (y y' : Φ.J l → Φ.C 0), Φ.PointTendsToClass l x y →
      (∀ᶠ t in NonprincipalUltrafilter, ∀ j, (δ t).1 (Φ.φ0 i (y j)) = Φ.φ0 i (y' j)) → Φ.PointTendsToClass l (T l x) (Φ.nF l v y')) ∧
  ∀ (x : Φ.I i) (b : (Φ.M i).B), (∀ᶠ t in NonprincipalUltrafilter, Eqv (Φ.zt t i).β (Φ.rep i x t) ((δ t).1 (Φ.rep i x t)) ∧
      Φ.CongruentModLevel₂ i ((Φ.zt t i).P (Φ.rep i x t) (δ t)) b) →
    T i x = x ∧ ∀ x', Φ.par i x' = x → Φ.CongruentModLevel₂ i (Φ.clu i (T (i + 1) x')) (Φ.clu i x' + b + (Φ.M i).ab v)

def IsOverPadicAlgClosure {K : Type} [Field K] [Algebra (Qb p) K] (τ : K →+* Φ.C 0) : Prop :=
  ∀ s : Qb p, τ (algebraMap (Qb p) K s) = (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] s)
def GeneratedWithMatrixAction (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) : Prop :=
  IntermediateField.adjoin (Qb p) {u : T.KK | ∃ l j, u = f l j} = ⊤ ∧ T.E ≤ Φ.E0 ∧
  (∀ l j, f (l + 1) ((Φ.s l).ι j) = f l j) ∧ (∃ j, T.x = f 0 j) ∧
  (∀ τ : T.KK →+* Φ.C 0, Φ.IsOverPadicAlgClosure τ → ∀ (e : T.E) (l : ℕ),
    Φ.nv l e (fun j => τ (T.act e (f l j))) = fun j => τ (f l j)) ∧
  ∀ v ∈ Φ.V 0, ∀ τ τ' : T.KK →+* Φ.C 0, Φ.IsOverPadicAlgClosure τ → Φ.IsOverPadicAlgClosure τ' →
    (∀ l, Φ.nF l v (fun j => τ' (f l j)) = fun j => τ (f l j)) → v ∈ T.D ∧ ∀ u, τ' u = τ (T.a v u)
def SendsGeneratorsToChain (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) : Prop :=
  Φ.IsOverPadicAlgClosure τ ∧ τ T.x ∉ (Φ.z 0).G.C' ∧ Φ.Chain a fun l j => τ (f l j)
def Cov (T : Pre0 A) (τ : T.KK →+* Φ.C 0) (σ : (Φ.z 0).G.De) (d : X.F) : Prop :=
  d ∈ T.D ∧ ∀ u, σ.1 (τ u) = τ (T.a d u)
def IsLiftingSection (T : Pre0 A) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) : Prop :=
  ∀ σ, (∃ d, Φ.Cov T τ σ d) → Φ.Cov T τ σ (q σ)
end Fam

end
end AbsoluteGrothendieck.LevelTower
