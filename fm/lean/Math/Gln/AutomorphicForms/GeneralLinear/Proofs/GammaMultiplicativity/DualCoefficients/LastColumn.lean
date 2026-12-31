import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.DualCoefficients.Involution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.DualFourierCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ GeneralLinearForms.Proofs₂.FourierCoefficientContinuity GeneralLinearForms.Proofs₂.MatrixBlockEmbedding

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem continuous_transposeInv₄ : Continuous (transposeInverse₃ : G k n → G k n) :=
  Units.continuous_iff.2 ⟨(Units.continuous_val.comp continuous_inv).matrix_transpose, Units.continuous_val.matrix_transpose⟩

theorem th_cont : Continuous (th : G k n → G k n) := (continuous_const.mul continuous_transposeInv₄).mul continuous_const

theorem uni_cont {i : ℕ} : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have hb : Continuous fun X : Blk n i → Ad k => blk X := continuous_matrix fun a b => by
    simp only [blk, Matrix.of_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  exact Units.continuous_iff.2 ⟨continuous_const.add hb, continuous_const.sub hb⟩

theorem sup_cont (p : ℕ) : Continuous fun y : G k n => sup p y :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => by
    split_ifs
    · exact Units.continuous_val.matrix_elem a b
    · exact continuous_const

theorem up_cont : Continuous (up m.le_succ : G k m → G k (m + 1)) := Continuous.units_map _ (by
  show Continuous fun g : Matrix (Fin m) (Fin m) (Ad k) =>
    (1 + inc (Ad k) (m + 1) m * (g - 1) * (inc (Ad k) (m + 1) m)ᵀ : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ad k))
  fun_prop)

theorem uni_uni {R : Type} [CommRing R] {i : ℕ} (X : Blk n i → R) : Uni (uni X : GL (Fin n) R) := fun a b hab => by
  show (1 + blk X : Matrix (Fin n) (Fin n) R) a b = _
  have : b.val ≤ a.val := hab
  rw [Matrix.add_apply, blk, Matrix.of_apply, dif_neg (by omega), add_zero, Matrix.one_apply]

variable [AdeleTopologyProperties k]

theorem avg_const (ha : St_avg) (ι : Type) [Fintype ι] (z : ℂ) : avg (fun _ : ι → Ad k => z) = z := by
  have := (ha k ι).prob
  unfold avg
  rw [integral_const]
  simp

theorem avg_re (ha : St_avg) {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (F : (ι → Ad k) → ℂ) (cF : Continuous F) :
    avg F = avg fun x : κ → Ad k => F (x ∘ e) := by
  rw [(ha k ι).sum κ Empty (e.trans (Equiv.sumEmpty κ Empty).symm) F cF]
  congr 1
  funext x
  have : ∀ y : Empty → Ad k, Sum.elim x y ∘ (e.trans (Equiv.sumEmpty κ Empty).symm) = x ∘ e := fun y => funext fun a => by simp
  simp only [this]
  exact avg_const ha _ _

theorem lastc (h1 : St_co1) (c : k) (φ : G k (m + 1) → ℂ) :
    ∀ j p, p + j + 1 = m → ∀ d : G k m, co c p φ (up m.le_succ d) = co c p (fun d' => step c m φ (up m.le_succ d')) d := by
  intro j
  induction j with
  | zero =>
    intro p hp d
    have s := (h1 k (m + 1) c).step m φ (by omega) (by omega)
    rw [(h1 k (m + 1) c).top m φ le_rfl, show m - 1 = p by omega] at s
    rw [s, (h1 k m c).top p _ (by omega)]
  | succ j ih =>
    intro p hp d
    have s1 := (h1 k (m + 1) c).step (p + 1) φ (Nat.succ_pos p) (by omega)
    have s2 := (h1 k m c).step (p + 1) (fun d' => step c m φ (up m.le_succ d')) (Nat.succ_pos p) (by omega)
    rw [Nat.add_sub_cancel] at s1 s2
    rw [s1, s2]
    show avg _ = avg _
    congr 1
    funext x
    rw [← up_col (show p + 1 < m by omega) m.le_succ x, ← map_mul, ih (p + 1) (by omega)]

end GeneralLinearForms.Proofs₂.DualFourierCoefficients
