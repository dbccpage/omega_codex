import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformAdelic
import Gln.AutomorphicForms.GeneralLinear.Proofs.KernelsHeckeCharacters.KernelNonvanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Pointwise Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassFormLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassicalMaassForms

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem mv (C : AdelicGLComponentProperties k n) (T : Finset (Pl k)) {F : G k n → ℂ} (hF : FxT T F) (g : G k n) :
    ∀ T' : Finset (Pl k), T' ⊆ T → ∀ y y' : G k n, glInfiniteComponent y = glInfiniteComponent y' → (∀ v ∉ T', gv v y = gv v y') →
      (∀ v ∈ T', gv v y ∈ KO v n ∧ gv v y' ∈ KO v n) → F (g * y) = F (g * y') := by
  intro T'
  induction T' using Finset.induction_on with
  | empty =>
    intro _ y y' h1 h2 _
    rw [C.ext y y' h1 fun v => h2 v (Finset.notMem_empty v)]
  | insert a s ha ih =>
    intro hs y y' h1 h2 h3
    have haT : a ∈ T := hs (Finset.mem_insert_self a s)
    obtain ⟨k1, k2⟩ := h3 a (Finset.mem_insert_self a s)
    have hx : (gv a y)⁻¹ * gv a y' ∈ KO a n := mul_mem (inv_mem k1) k2
    obtain ⟨j1, j2, j3⟩ := C.jF a ((gv a y)⁻¹ * gv a y')
    have e := hF a haT _ hx (g * y)
    rw [← e, mul_assoc]
    refine ih (fun v hv => hs (Finset.mem_insert_of_mem hv)) _ y' ?_ ?_ ?_
    · rw [map_mul, j1, mul_one, h1]
    · intro v hv
      by_cases hva : v = a
      · subst hva
        rw [map_mul, j2, mul_inv_cancel_left]
      · rw [map_mul, j3 v hva, mul_one]
        exact h2 v fun h => (Finset.mem_insert.1 h).elim hva hv
    · intro v hv
      have hva : v ≠ a := fun h => ha (h ▸ hv)
      rw [map_mul, j3 v hva, mul_one]
      exact h3 v (Finset.mem_insert_of_mem hv)

theorem exists_modulus_trivial_on_finset (B : AdeleComponentProperties k) (T : Finset (Pl k)) (M₀ : (Ad k)ˣ) (h : IsModulus₂ Set.univ M₀) :
    ∃ M : (Ad k)ˣ, IsModulus₂ Set.univ M ∧ (∀ v ∈ T, pv v M.val = 1) ∧ ∀ v ∉ T, pv v M.val = pv v M₀.val := by
  obtain ⟨x, x1, x2⟩ := B.ex 1 (fun v => if v ∈ T then 1 else pv v M₀.val) (by
    refine Filter.Eventually.of_forall fun v => ?_
    by_cases hv : v ∈ T
    · simp [hv]
    · simpa [hv] using h.2.1 v)
  obtain ⟨x', x1', x2'⟩ := B.ex 1 (fun v => if v ∈ T then 1 else pv v M₀.inv) (by
    filter_upwards [B.ae M₀.inv] with v hv'
    by_cases hv : v ∈ T
    · simp [hv]
    · simpa [hv] using hv')
  have hxx : x * x' = 1 := by
    refine B.ext _ _ (by rw [map_mul, x1, x1', mul_one, map_one]) fun v => ?_
    rw [map_mul, x2, x2', map_one]
    by_cases hv : v ∈ T
    · simp [hv]
    · simp only [hv, if_false]
      rw [← map_mul, M₀.val_inv, map_one]
  refine ⟨⟨x, x', hxx, by rw [mul_comm]; exact hxx⟩, ⟨x1, fun v => ?_, fun v hv => absurd (Set.mem_univ v) hv⟩,
    fun v hv => ?_, fun v hv => ?_⟩
  · show ‖pv v x‖ ≤ 1
    rw [x2]
    by_cases hv : v ∈ T
    · simp [hv]
    · simpa [hv] using h.2.1 v
  · show pv v x = 1
    rw [x2]; simp [hv]
  · show pv v x = _
    rw [x2]; simp [hv]

theorem nearJ (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (v : Pl k) (hv : ‖pv v M.val‖ = 1)
    (x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) : Near Set.univ 0 M (finitePlaceEmbedding v x) := by
  obtain ⟨j1, j2, j3⟩ := C.jF v x
  refine ⟨by rw [j1, Units.val_one, sub_self, norm_zero], fun u hu => absurd (Set.mem_univ u) hu, fun u => ?_⟩
  by_cases hu : u = v
  · subst hu
    rw [j2]
    refine ⟨hx, fun a b => ?_⟩
    rw [hv, Matrix.sub_apply, sub_eq_add_neg]
    refine (((B.nrm u (x.val a b)).2.2 (-(1 : Matrix (Fin n) (Fin n) (u.adicCompletion k)) a b)).2).trans (max_le (((C.ko u x).1 hx a b).1) ?_)
    rw [norm_neg]
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  · rw [j3 u hu]
    exact ⟨one_mem _, fun a b => by simp⟩

end GeneralLinearForms.Proofs₂.MaassFormLevel
