import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.LevelSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaClassNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

structure IsSmoothingKernel₂ (M : (Ad k)ˣ) (α : G k n → ℝ) : Prop where
  cont : Continuous α
  cpt : HasCompactSupport α
  nn : ∀ y, 0 ≤ α y
  pos : 0 < α 1
  lev : ∀ z y, Near Set.univ 0 M z → α (z * y) = α y
  fin : ∀ y, α y ≠ 0 → ∀ v, gv v y ∈ KO v n
  cj : ∀ (u : Pl k), ∀ κ ∈ KO u n, ∀ y, α ((finitePlaceEmbedding u κ)⁻¹ * y * finitePlaceEmbedding u κ) = α y

def TT (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) : Subgroup (G k n) := ⨅ v, (KlS Bs C v (pv v M.val)).comap (gv v)

theorem mem_TT (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (y : G k n) : y ∈ TT Bs C M ↔ ∀ v, gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) := by
  simp only [TT, Subgroup.mem_iInf, Subgroup.mem_comap, mem_congruenceSubgroup_iff₂]

theorem TT_clopen (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) : IsClopen (TT Bs C M : Set (G k n)) := by
  have h : IsOpen (TT Bs C M : Set (G k n)) := Subgroup.isOpen_of_mem_nhds _
    (Filter.mem_of_superset (C.opn 1 M one_pos) fun y hy => (mem_TT Bs C M y).2 fun v => hy.2.2 v)
  exact ⟨Subgroup.isClosed_of_isOpen _ h, h⟩

def al (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (ε : ℝ) : G k n → ℝ :=
  (TT Bs C M : Set (G k n)).indicator fun y => max 0 (ε - ‖(glInfiniteComponent y).val - 1‖)

theorem continuous_smoothingKernel (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (ε : ℝ) : Continuous (al Bs C M ε) := by
  have c : Continuous fun y : G k n => max 0 (ε - ‖(glInfiniteComponent y).val - 1‖) :=
    continuous_const.max (continuous_const.sub (continuous_norm.comp ((Units.continuous_val.comp C.cont.1).sub continuous_const)))
  exact continuous_indicator (by rw [(TT_clopen Bs C M).frontier_eq]; simp) c.continuousOn

theorem Near_univ_of_al_ne_zero (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (ε : ℝ) (y : G k n) (h : al Bs C M ε y ≠ 0) : Near Set.univ ε M y := by
  have hy : y ∈ TT Bs C M := by
    by_contra h'
    exact h (Set.indicator_of_notMem h' _)
  rw [al, Set.indicator_of_mem (show y ∈ (TT Bs C M : Set (G k n)) from hy)] at h
  refine ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => (mem_TT Bs C M y).1 hy v⟩
  by_contra h'
  exact h (max_eq_left (by linarith))

theorem conj_TT (hb : St_bas) (hc : St_cmp) (M : (Ad k)ˣ) (hM : IsIntegralAdele₂ M.val) (u : Pl k) {κ : GL (Fin n) (u.adicCompletion k)} (hκ : κ ∈ KO u n)
    {y : G k n} (hy : y ∈ TT (hb k) (hc k n) M) : (finitePlaceEmbedding u κ)⁻¹ * y * finitePlaceEmbedding u κ ∈ TT (hb k) (hc k n) M := by
  rw [mem_TT] at hy ⊢
  intro v
  rw [map_mul, map_mul, map_inv]
  by_cases h : v = u
  · subst h
    rw [((hc k n).jF v κ).2.1]
    have hk := ((hc k n).ko v κ).1 hκ
    exact GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.Kl_conj hb hc v (hy v) κ zero_le_one (fun a b => (hk a b).1) (fun a b => (hk a b).2) (by simp) (hM v)
  · rw [((hc k n).jF u κ).2.2 v h, inv_one, one_mul, mul_one]
    exact hy v

theorem Kr_al [AdeleTopologyProperties k] (hb : St_bas) (hc : St_cmp) (M : (Ad k)ˣ) (hM : IsIntegralAdele₂ M.val) (ε : ℝ) (hε : 0 < ε) (U : Set (G k n)) (hU : IsCompact U)
    (hUn : ∀ y, Near Set.univ ε M y → y ∈ U) : IsSmoothingKernel₂ M (al (hb k) (hc k n) M ε) := by
  have C := hc k n
  refine ⟨continuous_smoothingKernel _ _ M ε, HasCompactSupport.intro hU fun y hy => ?_, fun y => ?_, ?_, fun z y hz => ?_, fun y hy v => ?_, fun u κ hκ y => ?_⟩
  · by_contra h
    exact hy (hUn y (Near_univ_of_al_ne_zero _ _ M ε y h))
  · exact Set.indicator_nonneg (fun _ _ => le_max_left _ _) y
  · rw [al, Set.indicator_of_mem (show (1 : G k n) ∈ (TT (hb k) (hc k n) M : Set (G k n)) from one_mem _)]
    simp [hε]
  · have hz1 : z ∈ TT (hb k) (hc k n) M := (mem_TT _ _ M z).2 fun v => hz.2.2 v
    have hz2 : glInfiniteComponent z = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hz.1))
    by_cases hy : y ∈ TT (hb k) (hc k n) M
    · rw [al, Set.indicator_of_mem (show z * y ∈ (TT (hb k) (hc k n) M : Set (G k n)) from mul_mem hz1 hy),
        Set.indicator_of_mem (show y ∈ (TT (hb k) (hc k n) M : Set (G k n)) from hy), map_mul, hz2, one_mul]
    · rw [al, Set.indicator_of_notMem (show z * y ∉ (TT (hb k) (hc k n) M : Set (G k n)) from fun h => hy ((Subgroup.mul_mem_cancel_left _ hz1).1 h)),
        Set.indicator_of_notMem (show y ∉ (TT (hb k) (hc k n) M : Set (G k n)) from hy)]
  · exact ((Near_univ_of_al_ne_zero _ _ M ε y hy).2.2 v).1
  · have hg : glInfiniteComponent ((finitePlaceEmbedding u κ)⁻¹ * y * finitePlaceEmbedding u κ) = glInfiniteComponent y := by
      rw [map_mul, map_mul, map_inv, (C.jF u κ).1, inv_one, one_mul, mul_one]
    by_cases hy : y ∈ TT (hb k) (hc k n) M
    · rw [al, Set.indicator_of_mem (show _ ∈ (TT (hb k) (hc k n) M : Set (G k n)) from conj_TT hb hc M hM u hκ hy),
        Set.indicator_of_mem (show y ∈ (TT (hb k) (hc k n) M : Set (G k n)) from hy), hg]
    · have h' : (finitePlaceEmbedding u κ)⁻¹ * y * finitePlaceEmbedding u κ ∉ TT (hb k) (hc k n) M := fun h => hy (by
        have := conj_TT hb hc M hM u (inv_mem hκ) h
        rw [map_inv] at this
        simpa [mul_assoc] using this)
      rw [al, Set.indicator_of_notMem (show _ ∉ (TT (hb k) (hc k n) M : Set (G k n)) from h'),
        Set.indicator_of_notMem (show y ∉ (TT (hb k) (hc k n) M : Set (G k n)) from hy)]

end GeneralLinearForms.Proofs₂.LocalZetaClassNonvanishing
