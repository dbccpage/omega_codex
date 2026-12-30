import Gln.AutomorphicForms.GeneralLinear.RankinSelbergDefinitions.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

def AdelesLocallyCompact : Prop := ∀ (k : Type) [Field k] [NumberField k], AdeleTopologyProperties k
structure AdeleComponentProperties (k : Type) [Field k] [NumberField k] : Prop where
  cont : Continuous (pinf (k := k)) ∧ Continuous (infiniteInclusion (k := k)) ∧ ∀ v : Pl k, Continuous (pv v) ∧ Continuous (ev v)
  ext : ∀ x y : Ad k, pinf x = pinf y → (∀ v, pv v x = pv v y) → x = y
  infiniteEmbeddingComponents : ∀ x : EE k, pinf (infiniteInclusion x) = x ∧ ∀ v, pv v (infiniteInclusion x) = 0
  ev : ∀ (v : Pl k) x, pinf (ev v x) = 0 ∧ pv v (ev v x) = x ∧ ∀ w ≠ v, pv w (ev v x) = 0
  alg : ∀ x : k, pinf (algebraMap k (Ad k) x) = mixedEmbedding k x ∧ (∀ v, pv v (algebraMap k (Ad k) x) = algebraMap k _ x) ∧
    (IsIntegralAdele₂ (algebraMap k (Ad k) x) ↔ ∃ o : 𝓞 k, (o : k) = x)
  nrm : ∀ (v : Pl k) (x : v.adicCompletion k), (‖x‖ ≤ 1 ↔ x ∈ v.adicCompletionIntegers k) ∧
    (∀ j : ℤ, Valued.v x = WithZero.exp (-j) ↔ ‖x‖ = q v ^ (-j)) ∧
    ∀ y : v.adicCompletion k, (‖x‖ ≤ ‖y‖ ↔ Valued.v x ≤ Valued.v y) ∧ ‖x + y‖ ≤ max ‖x‖ ‖y‖
  ae : ∀ x : Ad k, ∀ᶠ v in cofinite, ‖pv v x‖ ≤ 1
  ex : ∀ (e : EE k) (f : ∀ v : Pl k, v.adicCompletion k), (∀ᶠ v in cofinite, ‖f v‖ ≤ 1) → ∃ x, pinf x = e ∧ ∀ v, pv v x = f v
  den : ∀ x : Ad k, ∃ N : ℕ, N ≠ 0 ∧ IsIntegralAdele₂ ((N : Ad k) * x)
  opn : IsClopen {x : Ad k | IsIntegralAdele₂ x}
  nhd : ∀ U ∈ 𝓝 (0 : Ad k), ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ N ≠ 0 ∧ ∀ x ∈ box ε, (N : Ad k) * x ∈ U
def St_bas : Prop := ∀ (k : Type) [Field k] [NumberField k], AdeleComponentProperties k
def St_box : Prop := ∀ (k : Type) [Field k] [NumberField k] (R : ℝ), IsCompact (box (k := k) R)
structure AdelicGLComponentProperties (k : Type) [Field k] [NumberField k] (n : ℕ) : Prop where
  cont : Continuous (glInfiniteComponent (k := k) (n := n)) ∧ Continuous (jE (k := k) (n := n)) ∧ ∀ v : Pl k, Continuous (gv (n := n) v)
  ext : ∀ g h : G k n, glInfiniteComponent g = glInfiniteComponent h → (∀ v, gv v g = gv v h) → g = h
  jE : ∀ y : GL (Fin n) (EE k), glInfiniteComponent (jE y) = y ∧ ∀ v, gv v (jE y) = 1
  jF : ∀ (v : Pl k) (y : GL (Fin n) (v.adicCompletion k)), glInfiniteComponent (finitePlaceEmbedding v y) = 1 ∧ gv v (finitePlaceEmbedding v y) = y ∧ ∀ w ≠ v, gv w (finitePlaceEmbedding v y) = 1
  ae : ∀ g : G k n, ∀ᶠ v in cofinite, gv v g ∈ KO v n
  ex : ∀ (e : GL (Fin n) (EE k)) (f : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k)), (∀ᶠ v in cofinite, f v ∈ KO v n) →
    ∃ g : G k n, glInfiniteComponent g = e ∧ ∀ v, gv v g = f v
  ko : ∀ (v : Pl k) (y : GL (Fin n) (v.adicCompletion k)), y ∈ KO v n ↔ ∀ a b, ‖y.val a b‖ ≤ 1 ∧ ‖y.inv a b‖ ≤ 1
  lev : ∀ (S : Set (Pl k)) M (φ : G k n → ℂ), Continuous φ → (∀ v ∈ S, Lev {v} M φ) → Lev S M φ
  nhd : ∀ U ∈ 𝓝 (1 : G k n), ∀ S : Finset (Pl k), ∃ ε M, 0 < ε ∧ IsModulus₂ S M ∧ ∀ y, Near S ε M y → y ∈ U
  nhd' : ∀ U ∈ 𝓝 (1 : G k n), ∃ ε M, 0 < ε ∧ IsModulus₂ Set.univ M ∧ ∀ y, Near Set.univ ε M y → y ∈ U
  opn : ∀ ε M, 0 < ε → {y : G k n | Near Set.univ ε M y} ∈ 𝓝 1
def St_cmp : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), AdelicGLComponentProperties k n
def St_sa : Prop := ∀ (k : Type) [Field k] [NumberField k], (∀ x : Ad k, ∃! ξ : k, algebraMap k _ ξ + x ∈ D0 k) ∧ MeasurableSet (D0 k) ∧
  (∃ R, D0 k ⊆ box R) ∧ (interior (D0 k)).Nonempty ∧ DenseRange (fun x : k × EE k => algebraMap k (Ad k) x.1 + infiniteInclusion x.2) ∧
  ∀ K : Set (Ad k), IsCompact K → {ξ : k | algebraMap k _ ξ ∈ K}.Finite
def St_mu : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k], (muA k).IsAddHaarMeasure ∧ muA k (D0 k) = 1 ∧ ∃ c : ℝ, 0 < c ∧
  ((muA k).restrict {x | IsIntegralAdele₂ x}).map pinf = ENNReal.ofReal c • (volume : Measure (EE k))
structure IdeleLogNormProperties (k : Type) [Field k] [NumberField k] : Prop where
  mul : ∀ a b : (Ad k)ˣ, ln (a * b) = ln a + ln b
  cont : Continuous (ln (k := k))
  rat : ∀ x : kˣ, ln (Units.map (algebraMap k (Ad k)).toMonoidHom x) = 0
  zr : ∀ x : ℝ, ln (zr k x) = x ∧ pinf (zr k x).val = algebraMap ℝ _ (Real.exp (x / Module.finrank ℚ k)) ∧ ∀ v, pv v (zr k x).val = 1
  zr' : Continuous (RankinSelbergDefinitions.zr k) ∧ ∀ x y, RankinSelbergDefinitions.zr k (x + y) = RankinSelbergDefinitions.zr k x * RankinSelbergDefinitions.zr k y
  fin : ∀ (a : (Ad k)ˣ) (S : Finset (Pl k)), pinf a.val = 1 → (∀ v ∉ S, ‖pv v a.val‖ = 1) → ln a = ∑ v ∈ S, Real.log ‖pv v a.val‖
  le : ∀ (a : (Ad k)ˣ) C, a.val ∈ box C → ln a ≤ Module.finrank ℚ k * Real.log C
def AllIdeleLogNormProperties : Prop := ∀ (k : Type) [Field k] [NumberField k], IdeleLogNormProperties k
def St_cpt : Prop := ∀ (k : Type) [Field k] [NumberField k] (C c : ℝ), IsCompact {a : (Ad k)ˣ | a.val ∈ box C ∧ c ≤ ln a}
def St_scal : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (a : (Ad k)ˣ), (muA k).map (a.val * ·) = ENNReal.ofReal (Real.exp (-ln a)) • muA k
def St_psi : Prop := ∀ (k : Type) [Field k] [NumberField k], (∀ x y : Ad k, psi (x + y) = psi x * psi y) ∧ (∀ x : Ad k, ‖psi x‖ = 1) ∧
  Continuous (psi (k := k)) ∧ (∀ ξ : k, psi (algebraMap k (Ad k) ξ) = 1) ∧ ∀ x : Ad k, IsIntegralAdele₂ x → psi x = ee (pinf x)
def St_dif : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ D : (Ad k)ˣ, IsDif D
def St_sep : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : Ad k), (∀ ξ : k, psi (algebraMap k _ ξ * x) = 1) → ∃ ξ : k, algebraMap k _ ξ = x

section
variable {k : Type} [Field k] [NumberField k] {ι : Type}
def ra (ξ : ι → k) : ι → Ad k := fun i => algebraMap k _ (ξ i)
def Per (F : (ι → Ad k) → ℂ) : Prop := ∀ (ξ : ι → k) x, F (ra ξ + x) = F x
variable [AdeleTopologyProperties k] [Fintype ι]
def cf (F : (ι → Ad k) → ℂ) (ξ : ι → k) : ℂ := avg fun x => F x * conj (psi (ra ξ ⬝ᵥ x))
def ft (F : (ι → Ad k) → ℂ) (y : ι → Ad k) : ℂ := ∫ x, F x * conj (psi (x ⬝ᵥ y)) ∂muP k ι
end
structure AdelicAverageProperties (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (ι : Type) [Fintype ι] : Prop where
  haar : (muP k ι).IsAddHaarMeasure
  prob : IsProbabilityMeasure ((muP k ι).restrict (Set.univ.pi fun _ => D0 k))
  dom : IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : ι => AdeleRing.principalSubgroup (𝓞 k) k)
    (Set.univ.pi fun _ => D0 k) (muP k ι)
  int : ∀ F : (ι → Ad k) → ℂ, Continuous F → IntegrableOn F (Set.univ.pi fun _ => D0 k) (muP k ι)
  le : ∀ (F : (ι → Ad k) → ℂ) C, (∀ x, ‖F x‖ ≤ C) → ‖avg F‖ ≤ C
  shift : ∀ (F : (ι → Ad k) → ℂ) y, Continuous F → Per F → avg (fun x => F (x + y)) = avg F
  lin : ∀ (F : (ι → Ad k) → ℂ) (γ : GL ι k), Continuous F → Per F → avg (fun x => F (γ.val.map (algebraMap k _) *ᵥ x)) = avg F
  cont : ∀ (X : Type) [TopologicalSpace X] [FirstCountableTopology X] (F : X → (ι → Ad k) → ℂ), Continuous F.uncurry →
    Continuous fun a => avg (F a)
  swap : ∀ (κ : Type) [Fintype κ] (F : (ι → Ad k) → (κ → Ad k) → ℂ), Continuous F.uncurry →
    avg (fun x => avg (F x)) = avg fun y => avg fun x => F x y
  sum : ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (e : ι ≃ κ ⊕ κ') (F : (ι → Ad k) → ℂ), Continuous F →
    avg F = avg fun x => avg fun y => F (Sum.elim x y ∘ e)
def St_avg : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (ι : Type) [Fintype ι], AdelicAverageProperties k ι
def St_four : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (ι : Type) [Fintype ι] (F : (ι → Ad k) → ℂ), Continuous F → Per F →
  Summable (fun ξ => ‖cf F ξ‖) → ∀ x, HasSum (fun ξ => cf F ξ * psi (ra ξ ⬝ᵥ x)) (F x)
def St_cusp : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (φ : G k n → ℂ), (IsCuspForm φ → IsCuspidalFunction₂ φ) ∧ (Continuous φ → IsCuspidalFunction₂ φ →
  (∀ z : (Ad k)ˣ, ∃ c : ℂ, ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g) → (∃ C, ∀ g, ‖φ g‖ ≤ C) → φ ≠ 0 → IsCuspForm φ)
def St_z1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (σ : ℝ), 1 < σ → ∃ N : ℕ, ∀ M : (Ad k)ˣ,
  ∫⁻ a : (Ad k)ˣ, ENNReal.ofReal (gz N M a.val * Real.exp (σ * ln a)) ∂Measure.haar < ⊤
def ArchimedeanFourierTransform : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ), ∃ c : ℝ, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (v : (Fin m → EE k) → V), ContDiff ℝ ∞ v → HasCompactSupport v → ∀ v' : (Fin m → EE k) → V,
  (∀ u, v' u = ∫ x, conj (ee (x ⬝ᵥ u)) • v x) → Continuous v' ∧ (∀ N : ℕ, ∃ C, ∀ u, ‖v' u‖ * (1 + ‖u‖) ^ N ≤ C) ∧
    ∀ x, v x = c • ∫ u, ee (x ⬝ᵥ u) • v' u
def CongruenceIndicatorFourierTransform : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ), ∃ c : ℝ, 0 < c ∧ ∀ (D M : (Ad k)ˣ) (e y : Fin m → Ad k) (f : (Fin m → EE k) → ℂ), IsDif D →
  pinf M.val = 1 → (∀ i, pinf (e i) = 0) → Continuous f → HasCompactSupport f →
  ft (fun x => if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) then f (pinf ∘ x) else 0) y = if ∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * y i) then
    c * Real.exp (m * ln M) * conj (psi (e ⬝ᵥ y)) * ∫ x, conj (ee (x ⬝ᵥ (pinf ∘ y))) * f x else 0
def CharacterWeakApproximation : Prop := ∀ (k : Type) [Field k] [NumberField k] (χ : (Ad k)ˣ →* ℂ) (S : Finset (Pl k)), IsChar χ → (∀ v ∉ S, IsUnramifiedWithValueAt χ v 1) → χ = 1
def St_char : Prop := ∀ (k : Type) [Field k] [NumberField k], (∀ f : Form k, ∃ η, IsChar η ∧ (∀ z g, f.φ (blockScalarDiagonal f.n z * g) = η z * f.φ g) ∧
    ∀ v a, Sat v f.φ a → IsUnramifiedWithValueAt η v a.prod ∧ ‖a.prod‖ = 1) ∧ ∀ χ : (Ad k)ˣ →* ℂ, IsChar χ → ∃ u : ℝ, ∀ x, χ (zr k x) = exp (-(u * x) * I)
def St_pow : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ), 0 < r → ∀ a : (Ad k)ˣ, ‖pinf a.val - 1‖ < 1 →
  (∀ v, pv v a.val = 1 ∨ ‖pv v a.val - 1‖ < ‖(r : v.adicCompletion k)‖ ^ 2) → ∃ b, a = b ^ r
def St_ext : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'], Nonempty (Ext k k')
def TrivialExtensionDatumExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k], ∃ X : Dat k k, X.ι = RingHom.id _ ∧ X.c = 1 ∧ X.θ = 1
def QuadraticExtensionDatumExists : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'], Module.finrank k k' = 2 → ∃ X : Dat k k', (∀ x, psi (algebraMap k' _ X.c * X.ι x) = 1) ∧
  ∀ (ι : Type) [Fintype ι] (F : (ι → Ad k') → ℂ), Continuous F → Per F →
    avg F = avg fun y : ι → Ad k => avg fun x : ι → Ad k => F fun i => X.ι (x i) + algebraMap k' _ X.θ * X.ι (y i)

end GeneralLinearForms.AdelicAnalysis
