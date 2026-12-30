import Gln.AutomorphicForms.GeneralLinear.SymmetricFunctions.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions

section matrices
variable {R : Type} [CommRing R] {n m : ℕ}
def IsUnipotentFromRow (p : ℕ) (g : GL (Fin n) R) : Prop := ∀ a b : Fin n, p ≤ a.val → b ≤ a → g.val a b = if a = b then 1 else 0
def IsUnipotentTrivialColumns₂ (l : ℕ) (y : GL (Fin n) R) : Prop := Uni y ∧ ∀ a b : Fin n, b.val < l → a ≠ b → y.val a b = 0
def col (l : ℕ) (x : Fin l → R) : GL (Fin n) R := uni (i := l) fun p => if p.1.2.val = l then x ⟨p.1.1, p.2.1⟩ else 0
def lastEntry {α : Type} [AddCommMonoid α] (x : Fin m → α) : α := ∑ a, if a.val + 1 = m then x a else 0
def lastRow₄ (g : GL (Fin m) R) : Fin m → R := lastEntry fun a => g.val a
def inc (R : Type) [CommRing R] (n m : ℕ) : Matrix (Fin n) (Fin m) R := of fun a b => if a.val = b.val then 1 else 0
theorem inc_mul (h : m ≤ n) : (inc R n m)ᵀ * inc R n m = 1 := by
  ext a b
  rw [mul_apply, Finset.sum_eq_single (Fin.castLE h a)]
  · simp [inc, one_apply, Fin.ext_iff]
  · intro c _ hc
    have : c.val ≠ a.val := fun e => hc (Fin.ext e)
    simp [inc, this]
  · simp
def up (h : m ≤ n) : GL (Fin m) R →* GL (Fin n) R := Units.map
  { toFun := fun g : Matrix (Fin m) (Fin m) R => (1 + inc R n m * (g - 1) * (inc R n m)ᵀ : Matrix (Fin n) (Fin n) R)
    map_one' := by simp
    map_mul' := fun g g' => by
      have e : inc R n m * (g - 1) * (inc R n m)ᵀ * (inc R n m * (g' - 1) * (inc R n m)ᵀ) =
          inc R n m * ((g - 1) * (g' - 1)) * (inc R n m)ᵀ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (inc R n m)ᵀ, inc_mul h, Matrix.one_mul]
      have : g * g' - 1 = (g - 1) + (g' - 1) + (g - 1) * (g' - 1) := by noncomm_ring
      rw [this, add_mul, mul_add, mul_add, e]; simp only [Matrix.mul_add, Matrix.add_mul, one_mul, mul_one]; abel }
def rt (t : Fin n → Rˣ) (i : Fin n) : Rˣ := t i * (if h : i.val + 1 < n then t ⟨i.val + 1, h⟩ else 1)⁻¹
def transposeInverse₃ (g : GL (Fin n) R) : GL (Fin n) R :=
  ⟨g.invᵀ, g.valᵀ, by rw [← transpose_mul, g.val_inv, transpose_one], by rw [← transpose_mul, g.inv_val, transpose_one]⟩
def rep (ξ : Fin m → R) : GL (Fin m) R := if h : ∃ γ, lastRow₄ γ = ξ then h.choose else 1
end matrices

def fd {H : Type} [Group H] [MeasurableSpace H] (Γ : Subgroup H) : Set H :=
  if h : ∃ D : Set H, MeasurableSet D ∧ ∀ g, ∃! γ : Γ, γ.1 * g ∈ D then h.choose else ∅

variable (k : Type) [Field k] [NumberField k]
abbrev EE : Type := mixedEmbedding.mixedSpace k
abbrev NonzeroVector (p : ℕ) : Type := {ξ : Fin p → k // ξ ≠ 0}
class AdeleTopologyProperties : Prop where
  lc : LocallyCompactSpace (Ad k)
  sc : SecondCountableTopology (Ad k)
  t2 : T2Space (Ad k)
attribute [instance] AdeleTopologyProperties.lc AdeleTopologyProperties.sc AdeleTopologyProperties.t2
instance : MeasurableSpace (Ad k) := borel _
instance : BorelSpace (Ad k) := ⟨rfl⟩
instance : MeasurableSpace (Ad k)ˣ := borel _
instance : BorelSpace (Ad k)ˣ := ⟨rfl⟩
instance (n : ℕ) : MeasurableSpace (G k n) := borel _
instance (n : ℕ) : BorelSpace (G k n) := ⟨rfl⟩
theorem sc_units (M : Type) [Monoid M] [TopologicalSpace M] [SecondCountableTopology M] : SecondCountableTopology Mˣ :=
  haveI : SecondCountableTopology Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology
instance [AdeleTopologyProperties k] (n : ℕ) : LocallyCompactSpace (Matrix (Fin n) (Fin n) (Ad k)) := inferInstanceAs (LocallyCompactSpace (_ → _ → _))
instance [AdeleTopologyProperties k] (n : ℕ) : SecondCountableTopology (Matrix (Fin n) (Fin n) (Ad k)) :=
  inferInstanceAs (SecondCountableTopology (_ → _ → _))
instance [AdeleTopologyProperties k] : SecondCountableTopology (Ad k)ˣ := sc_units _
instance [AdeleTopologyProperties k] (n : ℕ) : SecondCountableTopology (G k n) := sc_units _
abbrev AdelicBoundedContinuous (n : ℕ) : Type := G k n →ᵇ ℂ

variable {k} {n m : ℕ}
def pinf : Ad k →+* EE k := (InfiniteAdeleRing.ringEquiv_mixedSpace k).toRingHom.comp (RingHom.fst _ _)
def infiniteInclusion : EE k →ₙ+* Ad k where
  toFun x := ((InfiniteAdeleRing.ringEquiv_mixedSpace k).symm x, 0)
  map_zero' := Prod.ext (map_zero _) rfl
  map_add' x y := Prod.ext (map_add _ x y) (add_zero _).symm
  map_mul' x y := Prod.ext (map_mul _ x y) (mul_zero _).symm
def pv (v : Pl k) : Ad k →+* v.adicCompletion k where
  toFun x := x.2 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def ev (v : Pl k) (x : v.adicCompletion k) : Ad k := (0, RestrictedProduct.single (fun w : Pl k => w.adicCompletionIntegers k) v x)
def IsIntegralAdele₂ (x : Ad k) : Prop := ∀ v, ‖pv v x‖ ≤ 1
def box (R : ℝ) : Set (Ad k) := {x | ‖pinf x‖ ≤ R ∧ IsIntegralAdele₂ x}
def ln (a : (Ad k)ˣ) : ℝ := Real.log (mixedEmbedding.norm (pinf a.val) * ∏ᶠ v, ‖pv v a.val‖)
def lnd (g : G k n) : ℝ := ln (GeneralLinearGroup.det g)
def rat : GL (Fin n) k →* G k n := GeneralLinearGroup.map (algebraMap k (Ad k))
def jE : GL (Fin n) (EE k) →* G k n := emb infiniteInclusion
def glInfiniteComponent : G k n →* GL (Fin n) (EE k) := GeneralLinearGroup.map pinf
def gv (v : Pl k) : G k n →* GL (Fin n) (v.adicCompletion k) := GeneralLinearGroup.map (pv v)
variable (k) in
def zr (x : ℝ) : (Ad k)ˣ := GeneralLinearGroup.det (jE (blockScalarDiagonal 1 (Units.map (algebraMap ℝ (EE k)).toMonoidHom
  (Units.mk0 (Real.exp (x / Module.finrank ℚ k)) (Real.exp_ne_zero _)))) : G k 1)
def ee (x : EE k) : ℂ := exp (2 * Real.pi * I * Algebra.trace ℝ (EE k) x)
def psi (x : Ad k) : ℂ := if h : ∃ ξ : k, IsIntegralAdele₂ (x - algebraMap k _ ξ) then ee (pinf (x - algebraMap k _ h.choose)) else 1
def IsDif (D : (Ad k)ˣ) : Prop := pinf D.val = 1 ∧ IsIntegralAdele₂ (D⁻¹).val ∧
  ∀ (v : Pl k) (y : v.adicCompletion k), (∀ x, ‖x‖ ≤ 1 → psi (D.val * ev v (y * x)) = 1) ↔ ‖y‖ ≤ 1
variable (k) in
def D0 : Set (Ad k) := {x | pinf x ∈ ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis k) ∧ IsIntegralAdele₂ x}
def BoundedEntriesSet₂ (C : ℝ) : Set (G k n) := {o | ∀ a b, o.val a b ∈ box C ∧ o.inv a b ∈ box C}
def gz (N : ℕ) (M : (Ad k)ˣ) (a : Ad k) : ℝ := if IsIntegralAdele₂ (M.val * a) then ((1 + ‖pinf a‖) ^ N)⁻¹ else 0
def Gauge (p l : ℕ) (C : ℝ) (N : ℕ) (M : (Ad k)ˣ) (K : ℝ) (A : G k n → ℂ) : Prop := ∀ y t o, Uni y → o ∈ BoundedEntriesSet₂ C →
  ‖A (y * dg t * o)‖ ≤ K * ∏ i : Fin n with p ≤ i.val ∧ i.val < l, gz N M (rt t i).val
def IsInvariantRationalUnipotentFromRow {α : Type} (p : ℕ) (F : G k n → α) : Prop := ∀ γ g, IsUnipotentFromRow p γ → F (rat γ * g) = F g
def IsInvariantUnipotentTrivialColumns {α : Type} (l : ℕ) (F : G k n → α) : Prop := ∀ y g, IsUnipotentTrivialColumns₂ l y → F (y * g) = F g
def IsTrivialOff (S : Set (Pl k)) (y : G k n) : Prop := ∀ v ∉ S, gv v y = 1
def IsModulus₂ (S : Set (Pl k)) (M : (Ad k)ˣ) : Prop := pinf M.val = 1 ∧ IsIntegralAdele₂ M.val ∧ ∀ v ∉ S, ‖pv v M.val‖ = 1
def Near (S : Set (Pl k)) (ε : ℝ) (M : (Ad k)ˣ) (y : G k n) : Prop := ‖(glInfiniteComponent y).val - 1‖ ≤ ε ∧ IsTrivialOff S y ∧
  ∀ v, gv v y ∈ KO v n ∧ ∀ a b, ‖((gv v y).val - 1) a b‖ ≤ ‖pv v M.val‖
def Lev (S : Set (Pl k)) (M : (Ad k)ˣ) (φ : G k n → ℂ) : Prop := ∀ y g, Near S 0 M y → φ (g * y) = φ g
structure IsChar (χ : (Ad k)ˣ →* ℂ) : Prop where
  cont : Continuous χ
  abs : ∀ z, ‖χ z‖ = 1
  triv : ∀ x : kˣ, χ (Units.map (algebraMap k (Ad k)).toMonoidHom x) = 1
def IsUnramifiedWithValueAt (χ : (Ad k)ˣ →* ℂ) (v : Pl k) (e : ℂ) : Prop := ∀ (t : (v.adicCompletion k)ˣ) (j : ℤ), Valued.v t.val = WithZero.exp (-j) →
  χ (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1)) = e ^ j
def RightTranslationOperator₂ (y : G k n) : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n := BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨(· * y), continuous_mul_const y⟩
def orb (w : AdelicBoundedContinuous k n) (y : Matrix (Fin n) (Fin n) (EE k)) : AdelicBoundedContinuous k n := if h : IsUnit y then RightTranslationOperator₂ (jE h.unit) w else 0
def IsSmoothVector₃ (w : AdelicBoundedContinuous k n) : Prop := ContDiffOn ℝ ∞ (orb w) {y | IsUnit y}
def pN (N : ℕ) (w : AdelicBoundedContinuous k n) : ℝ := ⨆ y : GL (Fin n) (EE k), ‖((RightTranslationOperator₂ (jE y) - 1) ^ N) w‖ / ‖y.val - 1‖ ^ N

variable [AdeleTopologyProperties k]
variable (k) in
def muA : Measure (Ad k) := ((Measure.addHaar : Measure (Ad k)) (D0 k))⁻¹ • Measure.addHaar
variable (k) in
def muP (ι : Type) [Fintype ι] : Measure (ι → Ad k) := Measure.pi fun _ => muA k
def avg {ι : Type} [Fintype ι] (F : (ι → Ad k) → ℂ) : ℂ := ∫ x in Set.univ.pi fun _ => D0 k, F x ∂muP k ι
variable (k) in
def qm (n p : ℕ) : Measure (G k n) := (Measure.haar : Measure (G k n)).restrict (fd ((Subgroup.closure {γ | IsUnipotentFromRow p γ}).map rat))
def step (c : k) (p : ℕ) (φ : G k n → ℂ) (g : G k n) : ℂ :=
  avg fun x : Fin p → Ad k => φ (col p x * g) * conj (psi (algebraMap k _ c * lastEntry x))
def coF (c : k) (φ : G k n → ℂ) : ℕ → G k n → ℂ
  | 0 => φ
  | j + 1 => step c (n - 1 - j) (coF c φ j)
def co (c : k) (p : ℕ) (φ : G k n → ℂ) : G k n → ℂ := coF c φ (n - 1 - p)
def IsCuspidalFunction₂ (φ : G k n → ℂ) : Prop := IsInvariantRationalUnipotentFromRow n φ ∧ ∀ i, 0 < i → i < n → ∀ g, avg (fun x : Blk n i → Ad k => φ (uni x * g)) = 0
def In (η : (Ad k)ˣ →* ℂ) (S : Set (Pl k)) (a : Sys k) (φ : G k n → ℂ) : Prop :=
  IsCuspidalFunction₂ φ ∧ (∀ z g, φ (blockScalarDiagonal n z * g) = η z * φ g) ∧ ∀ v ∉ S, Sat v φ (a v)
def per (u : ℝ) (F : G k n → ℂ) : ℂ := ∫ g in {g | lnd g ∈ Set.Icc (0 : ℝ) 1}, F g * exp (u * lnd g * I) ∂qm k n n
def Rel (p : ℕ) (h : p ≤ n) (A B : G k n → ℂ) : Prop := ∀ g, Summable (fun ξ : NonzeroVector k p => ‖B (rat (up h (rep ξ.1)) * g)‖) →
  HasSum (fun ξ : NonzeroVector k p => B (rat (up h (rep ξ.1)) * g)) (A g)

variable (k) (k' : Type) [Field k'] [NumberField k'] [Algebra k k']
structure Ext where
  ι : Ad k →+* Ad k'
  ιE : EE k →ₐ[ℝ] EE k'
  loc : ∀ (w : Pl k') (v : Pl k), w.under (𝓞 k) = v → (v.adicCompletion k →+* w.adicCompletion k')
  cont : Continuous ι
  alg : ∀ x : k, ι (algebraMap k _ x) = algebraMap k' _ (algebraMap k k' x)
  inf : ∀ x, pinf (ι x) = ιE (pinf x)
  iso : ∀ x, ‖ιE x‖ = ‖x‖
  fin : ∀ w v h x, pv w (ι x) = loc w v h (pv v x)
  val : ∀ w v h x, Valued.v (loc w v h x) = Valued.v x ^ w.asIdeal.ramificationIdx (𝓞 k)
structure Dat extends Ext k k' where
  θ : k'
  c : k'
  hψ : ∀ x, psi (algebraMap k' _ (c * θ) * ι x) = psi x
variable {k k'}
def Ext.j (X : Ext k k') (h : m ≤ n) : G k m →* G k' n := (up h).comp (GeneralLinearGroup.map X.ι)
def Ext.ιu (X : Ext k k') : (Ad k)ˣ →* (Ad k')ˣ := Units.map X.ι.toMonoidHom
def placesOver₉ (k' : Type) [Field k'] [NumberField k'] [Algebra k k'] (S : Set (Pl k)) : Set (Pl k') := {w | w.under (𝓞 k) ∈ S}

end GeneralLinearForms.RankinSelbergDefinitions
