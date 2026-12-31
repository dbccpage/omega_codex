import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerSumBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {K : Type} [NormedField K] {n : ℕ}
def hgt (t : Fin n → Kˣ) : ℝ := ∏ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹
def HasEntriesBoundedBy (C : ℝ) (g : GL (Fin n) K) : Prop := ∀ a b, ‖g.val a b‖ ≤ C ∧ ‖g.inv a b‖ ≤ C
def Mod (χ : ℕ → Kˣ → ℂ) : Prop := ∃ c : ℕ, ∀ i t, ‖χ i t‖ ≤ max ‖t.val‖ ‖t.val‖⁻¹ ^ c
def wd (w : List (Fin n × Fin n)) (f : GL (Fin n) ℝ → ℂ) : GL (Fin n) ℝ → ℂ := w.foldr (fun p h => elementaryLieDerivative (MonoidHom.id _) p.1 p.2 h) f
def HasOrthogonalDerivativeBound (N : ℕ) (f : GL (Fin n) ℝ → ℂ) (B : ℝ) : Prop := ∀ w : List (Fin n × Fin n), w.length ≤ N → ∀ x, transposeInverse₃ x = x → ‖wd w f x‖ ≤ B
abbrev IsSmoothOnRealGroup (f : GL (Fin n) ℝ → ℂ) : Prop := SmoothAt (MonoidHom.id _) f
variable {k : Type} [Field k] [NumberField k]
def IsLocallyGaugeBounded (v : Pl k) (W : GL (Fin n) (v.adicCompletion k) → ℂ) (r : ℕ) (c B : ℝ) : Prop :=
  ∀ (y : GL (Fin n) (v.adicCompletion k)) (t : Fin n → (v.adicCompletion k)ˣ) (o : GL (Fin n) (v.adicCompletion k)), Uni y → o ∈ KO v n →
  ‖W (y * dg t * o)‖ ≤ B * hgt t ^ r ∧ (W (y * dg t * o) ≠ 0 → ∀ i : Fin n, i.val + 1 < n → ‖(rt t i).val‖ ≤ c)
def IsCongruentOneWithin (v : Pl k) (ε : ℝ) (x : GL (Fin n) (v.adicCompletion k)) : Prop := ∀ a b, ‖(x.val - 1) a b‖ ≤ ε
def IsDominatedByGauge (T : Finset (Pl k)) (W : G k n → ℂ) : Prop := Continuous W ∧ ∃ r : ℝ, ∀ (C : ℝ) (N : ℕ), ∃ (M : (Ad k)ˣ) (B : ℝ),
  ∀ (y : G k n) (t : Fin n → (Ad k)ˣ) (o : G k n), Uni y → o ∈ BoundedEntriesSet₂ C → (∃ j, t j = 1) → (∀ j, ∀ v ∈ T, pv v (t j).val = 1) →
    ‖W (y * dg t * o)‖ ≤ B * ∏ i : Fin n with i.val + 1 < n, gz N M (rt t i).val * Real.exp (-r * ln (rt t i))
end

def St_r1 : Prop := ∀ (n : ℕ) (f : GL (Fin n) ℝ → ℂ), IsSmoothOnRealGroup f → Continuous f ∧ (∀ g : GL (Fin n) ℝ, IsSmoothOnRealGroup fun x : GL (Fin n) ℝ => f (x * g)) ∧
  (∀ f' (c : ℂ), IsSmoothOnRealGroup f' → IsSmoothOnRealGroup (c • f + f') ∧ ∀ w, wd w (c • f + f') = c • wd w f + wd w f') ∧
  (∀ p, IsSmoothOnRealGroup (wd [p] f) ∧ (∀ χ, Ind χ f → Ind χ (wd [p] f)) ∧ ∀ g x : GL (Fin n) ℝ, wd [p] (fun x => f (x * g)) x =
    ∑ c, ∑ d, ((g.inv c p.1 * g.val p.2 d : ℝ) : ℂ) * wd [(c, d)] f (x * g)) ∧
  ∀ (z : ℝ → GL (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) (s : ℝ), (∀ᶠ u in 𝓝 s, (z u).val = (z s).val + (u - s) • Y) →
    HasDerivAt (fun u => f (z u)) (∑ c, ∑ d, ((((z s).inv * Y) c d : ℝ) : ℂ) * wd [(c, d)] f (z s)) s
def St_r2 : Prop := ∀ n : ℕ, IsCompact {x : GL (Fin n) ℝ | transposeInverse₃ x = x} ∧ (∀ x : GL (Fin n) ℝ, transposeInverse₃ x = x → HasEntriesBoundedBy 1 x) ∧
  ∀ (g : GL (Fin n) ℝ) C, HasEntriesBoundedBy C g → ∃ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (x : GL (Fin n) ℝ), Uni y ∧ transposeInverse₃ x = x ∧ g = y * dg t * x ∧ ∀ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ n * C
def InducedDerivativeBounds : Prop := ∀ (n : ℕ) (χ : ℕ → ℝˣ → ℂ) (N : ℕ), Mod χ → ∃ (A : ℝ) (r : ℕ), ∀ (f : GL (Fin n) ℝ → ℂ), Ind χ f → IsSmoothOnRealGroup f →
  (∃ B, HasOrthogonalDerivativeBound N f B) ∧ ∀ (B : ℝ) (g : GL (Fin n) ℝ) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → HasOrthogonalDerivativeBound N f B → HasOrthogonalDerivativeBound N (fun x : GL (Fin n) ℝ => f (x * g)) (A * C ^ r * B)
def InducedDerivativeTranslateBounds : Prop := ∀ (n : ℕ) (χ : ℕ → ℝˣ → ℂ) (N : ℕ), Mod χ → ∃ A δ : ℝ, 0 < δ ∧ ∀ (f : GL (Fin n) ℝ → ℂ) B (y : GL (Fin n) ℝ) (ε : ℝ),
  Ind χ f → IsSmoothOnRealGroup f → 0 ≤ ε → ε ≤ δ → (∀ a b, ‖(y.val - 1) a b‖ ≤ ε) → HasOrthogonalDerivativeBound (N + 1) f B → HasOrthogonalDerivativeBound N (fun x : GL (Fin n) ℝ => f (x * y) - f x) (A * ε * B)
def St_f1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ), (∀ U ∈ 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), ∃ ε, 0 < ε ∧ ε < 1 ∧ ∀ x, IsCongruentOneWithin v ε x → x ∈ U) ∧
  IsCompact (KO v n : Set (GL (Fin n) (v.adicCompletion k))) ∧ ∀ ε, 0 < ε → ε < 1 → ∃ J : Subgroup (GL (Fin n) (v.adicCompletion k)),
    (∀ x, x ∈ J ↔ IsCongruentOneWithin v ε x) ∧ IsOpen (J : Set (GL (Fin n) (v.adicCompletion k))) ∧ J ≤ KO v n ∧ (∀ o ∈ KO v n, ∀ x ∈ J, o * x * o⁻¹ ∈ J) ∧
    ∀ x ∈ J, ∃ u ∈ J, ∃ b ∈ J, Uni u ∧ x = u * b ∧ ∀ a c : Fin n, a < c → b.val a c = 0
def PieriSolutionBound : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (Q : ℝ) (a : Multiset ℂ) (s : (Fin n → ℤ) → ℂ), 2 ≤ Q → (∀ z ∈ a, Q⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ Q) →
  Pieri a s → s 0 = 1 → ∀ l, ‖s l‖ ≤ Q ^ (c * ∑ j, (l j).natAbs)
def GaugeBoundPassesToDual : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) T (W : G k n → ℂ), IsDominatedByGauge T W → IsDominatedByGauge T (du W)
def RankinSelbergUniformGauge : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) T (c c' : k) (W : G k (m + 1) → ℂ) (a : G k m → ℂ), IsDominatedByGauge T W → Fam T c W → IsWhittakerTypeWeight T c' a →
  Continuous a ∧ GgU fun o' => rs (fun g => W (g * o')) a

end GeneralLinearForms.ConverseTheoremPreliminaries
