import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.PureFormTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem cont_uni {n i : ℕ} : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have : Continuous (blk : (Blk n i → Ad k) → _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩

theorem comm_fin (C : AdelicGLComponentProperties k m) {v w : Pl k} (h : w ≠ v) (x : GL (Fin m) (v.adicCompletion k))
    (y : GL (Fin m) (w.adicCompletion k)) : finitePlaceEmbedding w y * finitePlaceEmbedding v x = finitePlaceEmbedding v x * finitePlaceEmbedding w y := by
  apply C.ext
  · simp only [map_mul, (C.jF _ _).1]
  · intro u
    simp only [map_mul]
    by_cases hu : u = v
    · rw [hu, (C.jF v x).2.1, (C.jF w y).2.2 v (Ne.symm h), one_mul, mul_one]
    · by_cases hw : u = w
      · rw [hw, (C.jF w y).2.1, (C.jF v x).2.2 w h, one_mul, mul_one]
      · rw [(C.jF v x).2.2 u hu, (C.jF w y).2.2 u hw]

theorem comm_inf (C : AdelicGLComponentProperties k m) {v : Pl k} (x : GL (Fin m) (v.adicCompletion k)) (o : GL (Fin m) (EE k)) :
    jE o * finitePlaceEmbedding v x = finitePlaceEmbedding v x * jE o := by
  apply C.ext
  · simp only [map_mul, (C.jF _ _).1, (C.jE _).1, one_mul, mul_one]
  · intro u
    simp only [map_mul, (C.jE _).2 u, one_mul, mul_one]

theorem one_le {K : Type} [NormedField K] (a b : Fin m) : ‖(1 : Matrix (Fin m) (Fin m) K) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem near_jFin (C : AdelicGLComponentProperties k m) (B : AdeleComponentProperties k) (v : Pl k) (M : (Ad k)ˣ) :
    ∀ᶠ y in 𝓝 (1 : GL (Fin m) (v.adicCompletion k)), Near Set.univ 0 M (finitePlaceEmbedding v y) := by
  have hpos : 0 < ‖pv v M.val‖ := norm_pos_iff.2 fun h0 => by
    have := congrArg (pv v) M.mul_inv
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have e1 : ∀ a b, ∀ᶠ y in 𝓝 (1 : GL (Fin m) (v.adicCompletion k)), ‖(y.val - 1) a b‖ < min 1 ‖pv v M.val‖ := by
    intro a b
    have hc : Continuous fun y : GL (Fin m) (v.adicCompletion k) => ‖(y.val - 1) a b‖ :=
      ((Units.continuous_val.sub continuous_const).matrix_elem a b).norm
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp [hpos])
  have e2 : ∀ a b, ∀ᶠ y in 𝓝 (1 : GL (Fin m) (v.adicCompletion k)), ‖(y.inv - 1) a b‖ < 1 := by
    intro a b
    have hc : Continuous fun y : GL (Fin m) (v.adicCompletion k) => ‖(y.inv - 1) a b‖ :=
      ((Units.continuous_coe_inv.sub continuous_const).matrix_elem a b).norm
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
  have := Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => (e1 a b).and (e2 a b)
  filter_upwards [this] with y hy
  refine ⟨?_, fun _ h => absurd (Set.mem_univ _) h, fun u => ?_⟩
  · rw [(C.jF v y).1]; simp
  · by_cases hu : u = v
    · rw [hu, (C.jF v y).2.1]
      refine ⟨(C.ko v y).2 fun a b => ⟨?_, ?_⟩, fun a b => (hy a b).1.le.trans (min_le_right _ _)⟩
      · have e : y.val a b = (y.val - 1) a b + (1 : Matrix (Fin m) (Fin m) _) a b := by simp
        rw [e]
        exact ((B.nrm v _).2.2 _).2.trans (max_le ((hy a b).1.le.trans (min_le_left _ _)) (one_le a b))
      · have e : y.inv a b = (y.inv - 1) a b + (1 : Matrix (Fin m) (Fin m) _) a b := by simp
        rw [e]
        exact ((B.nrm v _).2.2 _).2.trans (max_le (hy a b).2.le (one_le a b))
    · rw [(C.jF v y).2.2 u hu]
      exact ⟨one_mem _, fun a b => by simp⟩

def stab (v : Pl k) (φ : G k m → ℂ) : Subgroup (GL (Fin m) (v.adicCompletion k)) where
  carrier := {y | ∀ g, φ (g * finitePlaceEmbedding v y) = φ g}
  mul_mem' := fun {a b} ha hb g => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, ← mul_assoc, hb, ha]
  one_mem' := fun g => by simp
  inv_mem' := fun {a} ha g => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [← ha (g * finitePlaceEmbedding v a⁻¹), mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem open_stab (C : AdelicGLComponentProperties k m) (B : AdeleComponentProperties k) (v : Pl k) (M : (Ad k)ˣ) (φ : G k m → ℂ) (hL : Lev Set.univ M φ) :
    IsOpen {y : GL (Fin m) (v.adicCompletion k) | ∀ g, φ (g * finitePlaceEmbedding v y) = φ g} := by
  show IsOpen ((stab v φ : Subgroup _) : Set (GL (Fin m) (v.adicCompletion k)))
  refine (stab v φ).isOpen_of_mem_nhds (g := 1) ?_
  filter_upwards [near_jFin C B v M] with y hy
  exact fun g => hL _ g hy

end GeneralLinearForms.Proofs₂.PureFormTranslates
