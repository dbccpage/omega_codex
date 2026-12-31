import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.FiniteBox
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.CellIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.Adelic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorisationAtPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.EulerProductOnePlace GeneralLinearForms.GodementJacquet.AdelicHeight

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem ent_le (A : Matrix (Fin m) (Fin m) (EE k)) (i j : Fin m) : ‖A i j‖ ≤ ‖A‖ := by
  rw [linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ j, ‖A i j‖₊ := Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h2 : ∑ j, ‖A i j‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ := Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

theorem baseSet_subset_omega_two (hc : AdelicGLComponentProperties k m) : B0 k m ⊆ BoundedEntriesSet₂ 2 := fun y hy a b => by
  have h1 : ‖(glInfiniteComponent y).val‖ ≤ 2 := by
    have := norm_add_le ((glInfiniteComponent y).val - 1) 1
    rw [sub_add_cancel] at this
    linarith [hy.1, norm_one_matrix_mixedSpace_le (k := k) (n := m)]
  have h2 : ‖(glInfiniteComponent y).inv‖ ≤ 2 := by
    have e : (glInfiniteComponent y).inv = 1 - ((glInfiniteComponent y).val - 1) * (glInfiniteComponent y).inv := by rw [sub_mul, (glInfiniteComponent y).val_inv, one_mul]; abel
    have := norm_sub_le (1 : Matrix (Fin m) (Fin m) (EE k)) (((glInfiniteComponent y).val - 1) * (glInfiniteComponent y).inv)
    rw [← e] at this
    have h3 := norm_mul_le ((glInfiniteComponent y).val - 1) (glInfiniteComponent y).inv
    nlinarith [hy.1, norm_one_matrix_mixedSpace_le (k := k) (n := m), norm_nonneg (glInfiniteComponent y).inv, norm_nonneg ((glInfiniteComponent y).val - 1)]
  exact ⟨⟨(ent_le (glInfiniteComponent y).val a b).trans h1, fun v => ((hc.ko v _).1 (hy.2 v) a b).1⟩,
    ⟨(ent_le (glInfiniteComponent y).inv a b).trans h2, fun v => ((hc.ko v _).1 (hy.2 v) a b).2⟩⟩

theorem B0_nhd (hc : AdelicGLComponentProperties k m) : B0 k m ∈ 𝓝 (1 : G k m) :=
  mem_of_superset (hc.opn (1 / 2) 1 (by norm_num)) fun y hy => ⟨hy.1, fun u => (hy.2.2 u).1⟩

variable [AdeleTopologyProperties k]

theorem B0_fin (ho : OmApi k m) (hc : AdelicGLComponentProperties k m) : (Measure.haar : Measure (G k m)) (B0 k m) < ⊤ :=
  (measure_mono (baseSet_subset_omega_two hc)).trans_lt (ho.cpt 2).measure_lt_top

theorem B0_pos (hc : AdelicGLComponentProperties k m) : 0 < (Measure.haar : Measure (G k m)) (B0 k m) :=
  Measure.measure_pos_of_mem_nhds _ (B0_nhd hc)

theorem lc1 {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {F : H → ℂ} {U : Set H} (hU : U ∈ 𝓝 (1 : H)) (h : ∀ y ∈ U, ∀ g, F (g * y) = F g) :
    Continuous F := by
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_).continuous
  have T : Tendsto (fun y => g⁻¹ * y) (𝓝 g) (𝓝 (g⁻¹ * g)) := (continuous_const.mul continuous_id).tendsto g
  rw [inv_mul_cancel] at T
  filter_upwards [T hU] with y hy
  have := h _ hy g
  rwa [mul_inv_cancel_left] at this

theorem lc0 (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (u : Pl k) {f : GL (Fin m) (u.adicCompletion k) → ℂ} (hf : SmN u f) :
    ∃ a : (Ad k)ˣ, ∀ y : G k m, Near Set.univ 1 a y → ∀ g : G k m, f (gv u (g * y)) = f (gv u g) := by
  obtain ⟨t, t0, ht⟩ := hf.2
  obtain ⟨a, -, a2, -⟩ := cell_integral_lemma hb u (Units.mk0 t t0)
  refine ⟨a, fun y hy g => ?_⟩
  rw [map_mul]
  refine ht (gv u y) (hy.2.2 u).1 (fun a' b' => ?_) (gv u g)
  have := (hy.2.2 u).2 a' b'
  rw [a2] at this
  exact this

theorem lc (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (u : Pl k) {f : GL (Fin m) (u.adicCompletion k) → ℂ} (hf : SmN u f) : Continuous fun h : G k m => f (gv u h) := by
  obtain ⟨a, ha⟩ := lc0 hb hc u hf
  exact lc1 (hc.opn 1 a one_pos) ha

end GeneralLinearForms.Proofs₂.FactorisationAtPlaces
