import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealInducedVectors.CutoffIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.ConvolutionRealPlace (un toUnit_val_of_isUnit continuousOn_toUnit isOpen_U ent_le exists_one_le_entryBound₂ smooth_zero_function wd_cons wd_smul smooth_smul_function smooth_wordDeriv_forall cont_wd)

variable {n : ℕ}

theorem smo_left_translate {Φ : GL (Fin n) ℝ → ℂ} (hΦ : IsSmoothOnRealGroup Φ) (k : GL (Fin n) ℝ) : IsSmoothOnRealGroup fun g => Φ (k * g) := fun g => by
  obtain ⟨P, hP, hP'⟩ := hΦ (k * g)
  exact ⟨P, hP, fun h => by simpa only [mul_assoc] using hP' h⟩

theorem dE_left_translate (a b : Fin n) (Φ : GL (Fin n) ℝ → ℂ) (k : GL (Fin n) ℝ) :
    elementaryLieDerivative (MonoidHom.id _) a b (fun g => Φ (k * g)) = fun g => elementaryLieDerivative (MonoidHom.id _) a b Φ (k * g) := by
  funext g; simp only [elementaryLieDerivative, lie, mul_assoc]

theorem wd_lt (Φ : GL (Fin n) ℝ → ℂ) (k : GL (Fin n) ℝ) :
    ∀ w : List (Fin n × Fin n), wd w (fun g => Φ (k * g)) = fun g => wd w Φ (k * g)
  | [] => rfl
  | p :: w => by
    rw [wd_cons, wd_lt Φ k w]
    show elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (fun g => wd w Φ (k * g)) = _
    rw [dE_left_translate]; rfl

theorem wd_append (w' w : List (Fin n × Fin n)) (Φ : GL (Fin n) ℝ → ℂ) : wd (w' ++ w) Φ = wd w' (wd w Φ) := by
  simp only [wd, List.foldr_append]

theorem continuous_smul_of_tsupport_subset {X E' : Type} [TopologicalSpace X] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {β : X → ℂ}
    (hβ : Continuous β) {U : Set X} (hU : IsOpen U) (hs : tsupport β ⊆ U) {G : X → E'} (hG : ContinuousOn G U) :
    Continuous fun x => β x • G x := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ tsupport β
  · exact hβ.continuousAt.smul (hG.continuousAt (hU.mem_nhds (hs hx)))
  · have h0 : β =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    have : (fun x => β x • G x) =ᶠ[𝓝 x] fun _ => (0 : E') := h0.mono fun y hy => by simp [hy]
    exact (continuousAt_const (y := (0 : E'))).congr this.symm

theorem bn_real_of_le {C C' : ℝ} {g : GL (Fin n) ℝ} (h : HasEntriesBoundedBy C g) (hC : C ≤ C') : HasEntriesBoundedBy C' g :=
  fun a b => ⟨(h a b).1.trans hC, (h a b).2.trans hC⟩

theorem ent_mul {A B : Matrix (Fin n) (Fin n) ℝ} {C₁ C₂ : ℝ} (hA : ∀ a b, ‖A a b‖ ≤ C₁) (hB : ∀ a b, ‖B a b‖ ≤ C₂)
    (a b : Fin n) : ‖(A * B) a b‖ ≤ n * C₁ * C₂ := by
  rw [Matrix.mul_apply]
  calc ‖∑ j, A a j * B j b‖ ≤ ∑ j, ‖A a j * B j b‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, C₁ * C₂ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul (hA a j) (hB j b) (norm_nonneg _) ((norm_nonneg _).trans (hA a j))
    _ = n * C₁ * C₂ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem bn_mul_of_bn_of_bn {C₁ C₂ : ℝ} {g h : GL (Fin n) ℝ} (hg : HasEntriesBoundedBy C₁ g) (hh : HasEntriesBoundedBy C₂ h) : HasEntriesBoundedBy (n * C₁ * C₂) (g * h) := by
  intro a b
  constructor
  · exact ent_mul (fun a b => (hg a b).1) (fun a b => (hh a b).1) a b
  · have : (g * h).inv = h.inv * g.inv := by
      rw [Units.inv_eq_val_inv, Units.inv_eq_val_inv, Units.inv_eq_val_inv, _root_.mul_inv_rev, Units.val_mul]
    rw [this]
    have := ent_mul (fun a b => (hh a b).2) (fun a b => (hg a b).2) a b
    linarith

theorem exists_bn_of_isCompact {S : Set (GL (Fin n) ℝ)} (hS : IsCompact S) : ∃ C, 1 ≤ C ∧ ∀ g ∈ S, HasEntriesBoundedBy C g := by
  set f : GL (Fin n) ℝ → ℝ := fun g => ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)
  have hf : Continuous f := by
    have h1 : Continuous fun g : GL (Fin n) ℝ => g.val := Units.continuous_val
    have h2 : Continuous fun g : GL (Fin n) ℝ => g.inv := Units.continuous_coe_inv
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (h1.matrix_elem a b).norm.add (h2.matrix_elem a b).norm
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨1 + max M 0, by linarith [le_max_right M 0], fun g hg a b => ?_⟩
  · have hfg : f g ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hM g hg)
    have := ent_le (fun a b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) a b
    constructor <;> linarith [norm_nonneg (g.val a b), norm_nonneg (g.inv a b), le_max_left M 0]

theorem col_cont (p : ℕ) : Continuous fun x : Fin p → ℝ => (col p x : GL (Fin n) ℝ) := by
  have hb : Continuous fun x : Fin p → ℝ => (blk (n := n) (i := p) fun q => if q.1.2.val = p then x ⟨q.1.1, q.2.1⟩ else 0 :
      Matrix (Fin n) (Fin n) ℝ) := by
    refine continuous_matrix fun a b => ?_
    simp only [blk, of_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
    · exact continuous_const
  rw [Units.continuous_iff]
  exact ⟨continuous_const.add hb, continuous_const.sub hb⟩

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
