import Gln.AutomorphicForms.GeneralLinear.SpinorDefinitions.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.SpinorGroup
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

structure Rel (R : Type) [CommRing R] (n : ℕ) : Prop where
  ff : ∀ i j : Fin n, fM R i * fM R j + fM R j * fM R i = 0 ∧ fM R i * fM R i = 0
  ee : ∀ i j : Fin n, eM R i * eM R j + eM R j * eM R i = 0 ∧ eM R i * eM R i = 0
  ef : ∀ i j : Fin n, eM R i * fM R j + fM R j * eM R i = if i = j then 1 else 0
  pm : pM R n * pM R n = 1 ∧ ∀ i, pM R n * eM R i = -(eM R i * pM R n) ∧ pM R n * fM R i = -(fM R i * pM R n)
  vacuumVectorRelations : (∀ i, eM R i (oo n) = 0) ∧ pM R n (oo n) = Pi.single (oo n) 1 ∧ ∀ I, pr (fM R) I (oo n) = Pi.single (ix n I) 1
  co : ∀ x y (t : R) A, A = lc (eM R) x + lc (fM R) y + t • pM R n → A (oo n) (oo n) = t ∧
    ∀ i, A (oo n) (ix n {i}) = y i ∧ A (ix n {i}) (oo n) = x i
def St_rel : Prop := ∀ (R : Type) [CommRing R] (n : ℕ), Rel R n
def St_row : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (γ : Fin n → SpinorMatrix R n),
  (∀ A B : SpinorMatrix R n, A (oo n) = B (oo n) → (∀ i, fM R i * A = A * γ i) → (∀ i, fM R i * B = B * γ i) → A = B) ∧
  ((∀ i j, γ i * γ j + γ j * γ i = 0 ∧ γ i * γ i = 0) → cliffordProductRowMatrix γ (oo n) = Pi.single (oo n) 1 ∧ (∀ i, fM R i * cliffordProductRowMatrix γ = cliffordProductRowMatrix γ * γ i) ∧
    ∀ h : Matrix (Fin n) (Fin n) R, pr (fun i => lc γ (h i)) Finset.univ = h.det • pr γ Finset.univ)
structure LeviEmbeddingProperties (R : Type) [CommRing R] (n : ℕ) : Prop where
  val : ∀ h : GL (Fin n) R, (lv h).val = cliffordProductRowMatrix fun i => lc (fM R) (h.val i)
  mul : lv (1 : GL (Fin n) R) = 1 ∧ ∀ h h' : GL (Fin n) R, lv (h * h') = lv h * lv h'
  cj : ∀ (h : GL (Fin n) R) x, (lv h).val * lc (eM R) x = lc (eM R) (h.val *ᵥ x) * (lv h).val ∧
    lc (fM R) x * (lv h).val = (lv h).val * lc (fM R) (x ᵥ* h.val) ∧ (lv h).val * pM R n = pM R n * (lv h).val
  leviVacuumVector : ∀ h : GL (Fin n) R, (lv h).val (oo n) = Pi.single (oo n) 1
  deg : ∀ (h : GL (Fin n) R) I J, I.card ≠ J.card → (lv h).val (ix n I) (ix n J) = 0
  one : ∀ (h : GL (Fin n) R) i j, (lv h).val (ix n {i}) (ix n {j}) = h.val i j
  dg : ∀ t : Fin n → Rˣ, (lv (dg t)).val = diagonal fun A => ∏ i ∈ (ix n).symm A, (t i).val
  el : ∀ (h : GL (Fin n) R) i j y, i ≠ j → h.val = 1 + single i j y → (lv h).val = 1 + y • (eM R i * fM R j)
  tr : ∀ h : GL (Fin n) R, lv (transposeInverse₃ h) = transposeInverse₃ (lv h)
  mem : ∀ d (h : GL (Fin n) R) (z : Rˣ), lv h ∈ SpinorNormaliser R n d ∧ blockScalarDiagonal (2 ^ n) z ∈ SpinorNormaliser R n d ∧
    (blockScalarDiagonal (2 ^ n) z : SpinorGL R n).val = z.val • 1 ∧ (∀ g : SpinorGL R n, blockScalarDiagonal (2 ^ n) z * g = g * blockScalarDiagonal (2 ^ n) z) ∧
    ∀ z', (blockScalarDiagonal (2 ^ n) (z * z') : SpinorGL R n) = blockScalarDiagonal (2 ^ n) z * blockScalarDiagonal (2 ^ n) z'
def AllLeviEmbeddingProperties : Prop := ∀ (R : Type) [CommRing R] (n : ℕ), LeviEmbeddingProperties R n
structure WeylElementProperties (R : Type) [CommRing R] (n : ℕ) : Prop where
  val : ∀ I : Finset (Fin n), (wI R I).val = pr (eM R + fM R) I ∧ ((wI R I)⁻¹).val = (wI R I).valᵀ
  cj : ∀ (I : Finset (Fin n)) i, (wI R I).val * eM R i = (-1 : R) ^ I.card • ((if i ∈ I then -fM R i else eM R i) * (wI R I).val) ∧
    (wI R I).val * fM R i = (-1 : R) ^ I.card • ((if i ∈ I then -eM R i else fM R i) * (wI R I).val) ∧
    (wI R I).val * pM R n = (-1 : R) ^ I.card • (pM R n * (wI R I).val)
  ent : ∀ I A B : Finset (Fin n), ∃ s : R, (s = 1 ∨ s = -1) ∧ (wI R I).val (ix n A) (ix n B) = if B = A ∆ I then s else 0
  weylVacuumVector : ∀ I : Finset (Fin n), (wI R I).val (oo n) = Pi.single (ix n I) 1
  mem : ∀ d (I : Finset (Fin n)), wI R I ∈ SpinorNormaliser R n d
  lv : ∀ h : GL (Fin n) R, ww R n * lv h = blockScalarDiagonal (2 ^ n) (GeneralLinearGroup.det h) * lv (transposeInverse₃ h) * ww R n
  det : ∀ h : GL (Fin n) R, GeneralLinearGroup.det (SpinorDefinitions.lv h) ^ 2 = GeneralLinearGroup.det h ^ 2 ^ n
def AllWeylElementProperties : Prop := ∀ (R : Type) [CommRing R] (n : ℕ), WeylElementProperties R n
structure UnipotentElementProperties (R : Type) [CommRing R] (n : ℕ) (d : Bool) : Prop where
  val : ∀ x : RadicalRoot d n → R, (nn x).val = nM x ∧ (nn x)⁻¹ = nn (-x)
  mul : nn (0 : RadicalRoot d n → R) = 1 ∧ ∀ x y : RadicalRoot d n → R, nn x * nn y = nn (x + y + br x y)
  cj : ∀ (x : RadicalRoot d n → R) y, nM x * lc (eM R) y = lc (eM R) y * nM x ∧ lc (fM R) y * nM x =
    nM x * (lc (fM R) y + (y ⬝ᵥ sh x) • pM R n + lc (eM R) (y ᵥ* sk x - (y ⬝ᵥ sh x) • sh x))
  tri : ∀ (x : RadicalRoot d n → R) I J, I.card ≤ J.card → nM x (ix n I) (ix n J) = if I = J then 1 else 0
  det : ∀ x : RadicalRoot d n → R, GeneralLinearGroup.det (nn x) = 1
  mem : ∀ x : RadicalRoot d n → R, nn x ∈ SpinorNormaliser R n d ∧ nb x ∈ SpinorNormaliser R n d
  act : ∀ h (x : RadicalRoot d n → R), lv h * nn x = nn (act h x) * lv h
  nb : ∀ x : RadicalRoot d n → R, (nb x).val = (1 - lc (fM R) (sh x) * pM R n) *
      (Finset.univ.toList.map fun α => 1 + x α • (fM R α.1.1 * fM R α.1.2)).prod ∧
    (nb x).val (oo n) (oo n) = 1 ∧ ∀ α, (nb x).val (oo n) (ix n {α.1.1, α.1.2}) = x α
def St_nn : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (d : Bool), UnipotentElementProperties R n d
def St_act : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (d : Bool), (∀ h : GL (Fin n) R, IsLinearMap R (act (d := d) h)) ∧
  (∀ x : RadicalRoot d n → R, act 1 x = x ∧ (∀ h h', act (h * h') x = act h (act h' x)) ∧ (∀ h, sh (act h x) = h.val *ᵥ sh x) ∧
    (∀ t α, act (dg t) x α = (if α.1.1 = α.1.2 then t α.1.1 else t α.1.1 * t α.1.2).val * x α) ∧
    ∀ y, sh (br x y) = 0 ∧ sh (x + y) = sh x + sh y ∧ (sh x = 0 → br x y = 0 ∧ br y x = 0)) ∧
  ∀ i (x : Blk n i → R), sh (bx x : RadicalRoot d n → R) = 0 ∧ wr R n i * nn (bx x : RadicalRoot d n → R) = lv (uni x) * wr R n i
structure ParabolicSubgroupProperties (R : Type) [CommRing R] (n : ℕ) (d : Bool) : Prop where
  mul : pp ((0, 1, 1) : ParabolicCoordinates d n R) = 1 ∧ ∀ a b : ParabolicCoordinates d n R, pp (parabolicCoordinatesMul a b) = pp a * pp b
  inv : ∀ a : ParabolicCoordinates d n R, (pp a)⁻¹ = pp ((-act a.2.2⁻¹ a.1, a.2.1⁻¹, a.2.2⁻¹) : ParabolicCoordinates d n R)
  inj : Function.Injective (pp : ParabolicCoordinates d n R → _)
  mem : ∀ a : ParabolicCoordinates d n R, pp a ∈ SpinorNormaliser R n d
  row : ∀ (a : ParabolicCoordinates d n R) (g : SpinorMatrix R n), ((pp a).val * g) (oo n) = a.2.1.val • g (oo n)
  par : ∀ g ∈ SpinorNormaliser R n d, (∀ B ≠ oo n, g.val (oo n) B = 0) → ∃ a : ParabolicCoordinates d n R, g = pp a
  ent : ∀ (a : ParabolicCoordinates d n R) (x : RadicalRoot d n → R) y, y = (pp a)⁻¹ * nb x → y.val (oo n) (oo n) = (a.2.1⁻¹).val ∧
    ∀ i j, (y.val * fM R i * (y⁻¹).val) (oo n) (ix n {j}) = a.2.2.val i j
  det : ∀ a : ParabolicCoordinates d n R, GeneralLinearGroup.det (pp a) ^ 2 = (a.2.1 ^ 2 * GeneralLinearGroup.det a.2.2) ^ 2 ^ n
def AllParabolicSubgroupProperties : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (d : Bool), ParabolicSubgroupProperties R n d
def St_cell : Prop := ∀ (K : Type) [Field K] (n : ℕ) (d : Bool), ∀ g ∈ SpinorNormaliser K n d, g.val (oo n) (oo n) ≠ 0 → ∃ (a : ParabolicCoordinates d n K) (x : RadicalRoot d n → K), g = pp a * nb x
def St_cont : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (d : Bool) [TopologicalSpace R] [IsTopologicalRing R] [T2Space R],
  Continuous (lv : GL (Fin n) R → _) ∧ Continuous (nn : (RadicalRoot d n → R) → _) ∧ Continuous (pp : ParabolicCoordinates d n R → _) ∧
  Continuous (fun p : GL (Fin n) R × (RadicalRoot d n → R) => act p.1 p.2) ∧ Continuous (fun p : ParabolicCoordinates d n R × ParabolicCoordinates d n R => parabolicCoordinatesMul p.1 p.2) ∧
  IsClosed (SpinorNormaliser R n d : Set (SpinorGL R n)) ∧ Topology.IsClosedEmbedding (pp : ParabolicCoordinates d n R → _)
structure Rot (R : Type) [CommRing R] (n : ℕ) (d : Bool) : Prop where
  val : ∀ a b (y : R), IsRoot₂ (n := n) d a b → (ro a b y).val = 1 + y • (ga R a * gb R b) ∧ ro a b y ∈ SpinorNormaliser R n d
  swap : ∀ (a c : Fin n × Bool) (y : R), c.1 ≠ a.1 → ro a (some c) y = ro c (some a) (-y)
  nn : ∀ (α : RadicalRoot d n) (y : R), nn (Pi.single α y) = ro (α.1.1, false) (if α.1.1 = α.1.2 then none else some (α.1.2, false)) y ∧
    nb (Pi.single α y) = ro (α.1.1, true) (if α.1.1 = α.1.2 then none else some (α.1.2, true)) (sg α y)
  tor : ∀ (t : Fin n → Rˣ) (α : RadicalRoot d n) y, nb (Pi.single α y) * lv (dg t) =
    lv (dg t) * nb (Pi.single α ((if α.1.1 = α.1.2 then t α.1.1 else t α.1.1 * t α.1.2).val * y))
  mm : ∀ (α : RadicalRoot d n) (c y : Rˣ), mm α (c * y) = SpinorDefinitions.tor α c * mm α y
  m1 : ∀ α : RadicalRoot d n, α.1.1 = α.1.2 → (SpinorDefinitions.mm α (1 : Rˣ)).val = -((wI R {α.1.1}).val * pM R n)
def St_rot : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (d : Bool), Rot R n d
def St_comm : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (d : Bool) (α : RadicalRoot d n) (x : R) a b y, IsPositiveRoot d (wall α) a b →
  nb (Pi.single α x) * ro a b y * (nb (Pi.single α x))⁻¹ ∈ Submonoid.closure {g | ∃ a' b' y', IsPositiveRoot d (wall α) a' b' ∧ g = ro a' b' y'}
def St_wall : Prop := ∀ (n : ℕ) (d : Bool), Function.Injective (wall : RadicalRoot d n → ℤ) ∧
  (∀ τ τ' (a : Fin n × Bool) b, τ ≤ τ' → IsPositiveRoot d τ' a b → IsPositiveRoot d τ a b ∨ ∃ α : RadicalRoot d n, τ ≤ wall α ∧ wall α < τ' ∧ a.2 = true ∧
    ((a.1 = α.1.1 ∧ b = if α.1.1 = α.1.2 then none else some (α.1.2, true)) ∨ (a.1 = α.1.2 ∧ b = some (α.1.1, true)))) ∧
  (∀ (a : Fin n × Bool) b, IsPositiveRoot d 0 a b → (a.2 = false ∧ ∀ c ∈ b, c.2 = true → a.1 < c.1) ∨ (a.2 = true ∧ ∃ j < a.1, b = some (j, false))) ∧
  (∀ α : RadicalRoot d n, 0 < wall α ∧ wall α ≤ 2 * 3 ^ n ∧ Even (wall α) ∧
    IsPositiveRoot d (wall α - 1) (α.1.1, false) (if α.1.1 = α.1.2 then none else some (α.1.2, false)) ∧
    (cN d (wall α) α.1.1 : ℤ) + cN d (wall α) α.1.2 + 1 + α.1.1.val + α.1.2.val = 2 * n - 2 + d.toNat) ∧
  ∀ i : Fin n, (cN d (2 * 3 ^ n + 1) i : ℤ) = n - 1 + d.toNat

end GeneralLinearForms.SpinorGroup
