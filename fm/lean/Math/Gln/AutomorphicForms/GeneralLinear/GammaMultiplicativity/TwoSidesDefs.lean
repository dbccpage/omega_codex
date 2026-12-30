import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def IsLocalWhittakerType (u : Pl k) (c : k) (w : GL (Fin n) (u.adicCompletion k) → ℂ) : Prop := ∀ y g, Uni y → w (y * g) = psi (algebraMap k _ c * ev u (sup 0 y)) * w g
def IsCongruenceRightInvariant (u : Pl k) (t : u.adicCompletion k) (w : GL (Fin n) (u.adicCompletion k) → ℂ) : Prop := ∀ κ ∈ KO u n, (∀ a b, ‖(κ.val - 1) a b‖ ≤ ‖t‖) → ∀ g, w (g * κ) = w g
def th {R : Type} [CommRing R] (g : GL (Fin n) R) : GL (Fin n) R := dg (fun i => (-1) ^ i.val) * wl n * transposeInverse₃ g
def cu (χ : (Ad k)ˣ →* ℂ) (u : Pl k) (t : (u.adicCompletion k)ˣ) : ℂ := χ (GeneralLinearGroup.det (finitePlaceEmbedding u (blockScalarDiagonal 1 t) : G k 1))
def lf (u : Pl k) (w : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (w' : GL (Fin m) (u.adicCompletion k) → ℂ) (ξ : (u.adicCompletion k)ˣ → ℂ) (s : ℂ) :
    GL (Fin m) (u.adicCompletion k) → ℂ := fun h => w (up m.le_succ h) * w' h * ξ (GeneralLinearGroup.det h) * (‖(GeneralLinearGroup.det h).val‖ : ℂ) ^ (s - 1 / 2)
def IsTrivialAtInfinityAndOn₂ (S₀ : Finset (Pl k)) (χ : (Ad k)ˣ →* ℂ) : Prop := ∀ z : (Ad k)ˣ, (∀ u ∉ S₀, pv u z.val = 1) → χ z = 1

section
variable [AdeleTopologyProperties k]
def WhittakerFactorsAtPlace₂ (v : Pl k) (c : k) (Φ : G k n → ℂ) (w : GL (Fin n) (v.adicCompletion k) → ℂ) (κ : G k n → ℂ) : Prop := (∀ h, co c 0 Φ h = w (gv v h) * κ h) ∧ ∀ x h, κ (h * finitePlaceEmbedding v x) = κ h
def RamifiedPartIntegral (S₀ : Finset (Pl k)) (κ : G k (m + 1) → ℂ) (κ' : G k m → ℂ) (s : ℂ) : ℂ :=
  ∫ h in {h | ∀ u ∉ S₀, NK u h}, κ (up m.le_succ h) * κ' h * exp ((s - 1 / 2) * lnd h) ∂qm k m 0
def LocalPairPowerSeries (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (w : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (w' : GL (Fin m) (u.adicCompletion k) → ℂ) (ξ : (u.adicCompletion k)ˣ → ℂ) (x : ℂ) : ℂ :=
  ∑' j : ℤ, Lc u ϖ (fun h => w (up m.le_succ h) * w' h * ξ (GeneralLinearGroup.det h)) j * x ^ j
structure IsPreparedAutomorphicVector (c : k) (S : Finset (Pl k)) (a : Sys k) (r : ℕ) (Φ : G k (m + 1) → ℂ) : Prop where
  mg : HasModerateGrowthOfOrder r Φ
  inv : IsInvariantRationalUnipotentFromRow (m + 1) Φ
  lev : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M Φ
  sat : ∀ u ∉ S, Sat u Φ (a u) ∧ (0 : ℂ) ∉ a u
  gg : ∀ y, glInfiniteComponent y = 1 → IsGaugeDominated (fun h => co c 0 Φ (up m.le_succ h * y)) ∧ IsGaugeDominated fun h => co c 0 (Φ ∘ transposeInverse₃) (up m.le_succ h * y)
def LocalIntegralIsConstantMultiple (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (c : k) (t₀ : u.adicCompletion k) (μ : GL (Fin (m + 1)) (u.adicCompletion k) →₀ ℂ) (V : ℂ) : Prop := V ≠ 0 ∧
  ∀ w w' ξ s, IsLocalWhittakerType u c w → IsCongruenceRightInvariant u t₀ w → IsLocalWhittakerType u (-c) w' → IsCongruenceRightInvariant u t₀ w' → (∀ x : (u.adicCompletion k)ˣ, ‖x.val‖ = 1 → ‖x.val - 1‖ ≤ ‖t₀‖ → ξ x = 1) → LocalTorusSeries u ϖ (lf u (act μ w) w' ξ s) = V * w 1 * w' 1
end

def iteratedLocalOperators (P : Finset (Pl k)) (ν : ∀ u : Pl k, GL (Fin n) (u.adicCompletion k) →₀ ℂ) (Φ : G k n → ℂ) : G k n → ℂ :=
  P.toList.foldr (fun u F => act ((ν u).mapDomain (finitePlaceEmbedding u)) F) Φ
def Ram (l : Pl k) (m : ℕ) (χ : (Ad k)ˣ →* ℂ) : Prop := ∀ i, 0 < i → i ≤ m → ∃ x : (l.adicCompletion k)ˣ, ‖x.val‖ = 1 ∧ cu χ l x ^ i ≠ 1
structure IsTwistingIdeleClassCharacter (v : Pl k) (S T : Finset (Pl k)) (m : ℕ) (χ : (Ad k)ˣ →* ℂ) (e : Pl k → ℂ) (ζ : ℂ) : Prop where
  ch : IsChar χ
  dj : Disjoint S T
  ne : T.Nonempty
  atv : IsUnramifiedWithValueAt χ v ζ
  tr : IsTrivialAtInfinityAndOn₂ (S.erase v) χ
  un : ∀ u ∉ S ∪ T, IsUnramifiedWithValueAt χ u (e u)
  ram : ∀ l ∈ T, Ram l m χ
  sm : ∀ l ∈ T, ∃ t : l.adicCompletion k, t ≠ 0 ∧ ∀ x : (l.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ l x = 1

end GeneralLinearForms.GammaMultiplicativity
