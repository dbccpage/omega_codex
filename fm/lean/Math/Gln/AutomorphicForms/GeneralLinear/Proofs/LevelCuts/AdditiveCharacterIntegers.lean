import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalCutoff.DeterminantNearOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistedLevelCut
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem um (hb : AdeleComponentProperties k) (v : Pl k) (x y : v.adicCompletion k) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := ((hb.nrm v x).2.2 y).2

theorem nat_le (hb : AdeleComponentProperties k) (v : Pl k) (i : ℕ) : ‖(i : v.adicCompletion k)‖ ≤ 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ]; exact (um hb v _ _).trans (max_le ih (by simp))

theorem binom (hb : AdeleComponentProperties k) (v : Pl k) {x : v.adicCompletion k} (hx : ‖x‖ ≤ 1) (i : ℕ) :
    ∃ r : v.adicCompletion k, ‖r‖ ≤ 1 ∧ (1 + x) ^ i = 1 + i * x + x ^ 2 * r := by
  induction i with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨r, hr, e⟩ := ih
    refine ⟨i + r + x * r, ?_, by rw [pow_succ, e]; push_cast; ring⟩
    refine (um hb v _ _).trans (max_le ((um hb v _ _).trans (max_le (nat_le hb v i) hr)) ?_)
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hr

theorem norm_one_of (hb : AdeleComponentProperties k) (v : Pl k) {d : v.adicCompletion k} (h : ‖d - 1‖ < 1) : ‖d‖ = 1 := by
  refine le_antisymm ?_ ?_
  · have := um hb v (d - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  · have := um hb v d (-(d - 1))
    rw [show d + -(d - 1) = 1 by ring, norm_one, norm_neg] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (not_le.2 h)

theorem additiveCharacter_eq_one_of_integral (hψ : St_psi) {w : Ad k} (hw : IsIntegralAdele₂ w) (hw0 : pinf w = 0) : psi w = 1 := by
  rw [(hψ k).2.2.2.2 w hw, hw0]; simp [ee]

theorem component_det (v : Pl k) (y : G k n) : pv v (GeneralLinearGroup.det y).val = (gv v y).val.det := by
  show pv v y.val.det = ((pv v).mapMatrix y.val).det
  rw [RingHom.map_det]

theorem infiniteComponent_finitePart (hb : AdeleComponentProperties k) (a : Ad k) : pinf (MatrixZetaIntegrals.fn a) = 0 := by
  unfold MatrixZetaIntegrals.fn; rw [map_sub, (hb.infiniteEmbeddingComponents _).1, sub_self]

theorem component_finitePart₂ (hb : AdeleComponentProperties k) (a : Ad k) (v : Pl k) : pv v (MatrixZetaIntegrals.fn a) = pv v a := by
  unfold MatrixZetaIntegrals.fn; rw [map_sub, (hb.infiniteEmbeddingComponents _).2, sub_zero]

theorem det_val (hb : AdeleComponentProperties k) {S : Finset (Pl k)} {N : (Ad k)ˣ} (hN : IsModulus₂ S N) (lt : ∀ v ∈ S, ‖pv v N.val‖ < 1) {y : G k n} (hy : Near S 0 N y) (v : Pl k) :
    ‖pv v (GeneralLinearGroup.det y).val‖ = 1 ∧ ‖pv v ((GeneralLinearGroup.det y).val - 1)‖ ≤ ‖pv v N.val‖ := by
  have h1 : ‖pv v ((GeneralLinearGroup.det y).val - 1)‖ ≤ ‖pv v N.val‖ := by
    rw [map_sub, map_one, component_det]
    exact GeneralLinearForms.Proofs₂.CutoffVectorConstruction.det_near hb _ (norm_nonneg _) (hN.2.1 v) (hy.2.2 v).2
  refine ⟨?_, h1⟩
  by_cases hv : v ∈ S
  · refine norm_one_of hb v ?_
    rw [map_sub, map_one] at h1
    exact lt_of_le_of_lt h1 (lt v hv)
  · rw [component_det, hy.2.1 v (by simpa using hv)]; simp

theorem uni_det {R : Type} [CommRing R] {y : GL (Fin n) R} (h : Uni y) : GeneralLinearGroup.det y = 1 := by
  refine Units.ext ?_
  show y.val.det = 1
  rw [Matrix.det_of_upperTriangular (fun a b (hab : b < a) => by rw [h a b hab.le, if_neg hab.ne'])]
  exact Finset.prod_eq_one fun a _ => by rw [h a a le_rfl, if_pos rfl]

theorem ev_add (hb : AdeleComponentProperties k) (v : Pl k) (x y : v.adicCompletion k) : ev v (x + y) = ev v x + ev v y := by
  refine hb.ext _ _ ?_ fun w => ?_
  · rw [map_add, (hb.ev v _).1, (hb.ev v _).1, (hb.ev v _).1, add_zero]
  · by_cases e : w = v
    · subst e; rw [map_add, (hb.ev w _).2.1, (hb.ev w _).2.1, (hb.ev w _).2.1]
    · rw [map_add, (hb.ev v _).2.2 w e, (hb.ev v _).2.2 w e, (hb.ev v _).2.2 w e, add_zero]

theorem mul_ev (hb : AdeleComponentProperties k) (v : Pl k) (D : Ad k) (x : v.adicCompletion k) : D * ev v x = ev v (pv v D * x) := by
  refine hb.ext _ _ ?_ fun w => ?_
  · rw [map_mul, (hb.ev v _).1, (hb.ev v _).1, mul_zero]
  · by_cases e : w = v
    · subst e; rw [map_mul, (hb.ev w _).2.1, (hb.ev w _).2.1]
    · rw [map_mul, (hb.ev v _).2.2 w e, (hb.ev v _).2.2 w e, mul_zero]

theorem psi_ev (hb : AdeleComponentProperties k) (hψ : St_psi) (v : Pl k) {x : v.adicCompletion k} (hx : ‖x‖ ≤ 1) : psi (ev v x) = 1 := by
  refine additiveCharacter_eq_one_of_integral hψ (fun w => ?_) (hb.ev v x).1
  by_cases e : w = v
  · subst e; rw [(hb.ev w _).2.1]; exact hx
  · rw [(hb.ev v _).2.2 w e]; simp

end GeneralLinearForms.Proofs₂.TwistedLevelCut
