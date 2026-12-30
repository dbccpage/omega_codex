import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.FiniteLevelStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.Orthonormality

open scoped BigOperators Topology

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Finset Filter

universe u

variable {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC] {p : ℕ} [Fact p.Prime]

theorem rootMonomialDecompositionAt_holds [CompleteSpace CC] (S : gaussFieldSetting p CC) : rootMonomialDecompositionAt S := by
  intro r hr m k c hc
  have hp := (Fact.out : p.Prime)
  set K : Subfield CC :=
    (Subfield.closure ((S.C' : Set CC) ∪ Set.range (fun i => r i m))).topologicalClosure with hK
  set mono : (Fin S.g → Fin (p ^ k)) → CC := fun b => rootMonomial r (m + k) (fun i => (b i : ℕ))
    with hmono
  set V : Submodule K CC := Submodule.span K (Set.range mono) with hV
  have hrm : ∀ i, r i m ∈ K := fun i =>
    Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  have hM : ∀ e : Fin S.g → ℕ, (∏ i, r i (m + k) ^ e i) ∈ V := by
    intro e
    let b : Fin S.g → Fin (p ^ k) := fun i => ⟨e i % p ^ k, Nat.mod_lt _ (pow_pos hp.pos k)⟩
    let a : CC := ∏ i, r i m ^ (e i / p ^ k)
    have ha : a ∈ K := prod_mem (fun i _ => pow_mem (hrm i) _)
    have e1 : ∏ i, r i (m + k) ^ e i = a * mono b := by
      simp only [hmono, rootMonomial, a, b, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← gaussVariableRoot_add_pow S hr i m k, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [e1]
    have e2 : (⟨a, ha⟩ : K) • mono b = a * mono b := rfl
    rw [← e2]
    exact V.smul_mem _ (Submodule.subset_span ⟨b, rfl⟩)
  have hadj : ∀ x ∈ Algebra.adjoin K (Set.range fun i => r i (m + k)), x ∈ V := by
    intro x hx
    have hx' : x ∈ Subalgebra.toSubmodule (Algebra.adjoin K (Set.range fun i => r i (m + k))) := hx
    rw [Algebra.adjoin_eq_span] at hx'
    refine (Submodule.span_le.mpr ?_) hx'
    intro y hy
    obtain ⟨e, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.mp hy
    exact hM e
  have halg : ∀ x ∈ Set.range (fun i => r i (m + k)), IsAlgebraic K x := by
    rintro _ ⟨i, rfl⟩
    refine IsIntegral.isAlgebraic ⟨Polynomial.X ^ (p ^ k) - Polynomial.C ⟨r i m, hrm i⟩,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hp.ne_zero), ?_⟩
    simp [gaussVariableRoot_add_pow S hr i m k]
    rw [Algebra.algebraMap_eq_smul_one]
    exact sub_eq_zero.mpr (mul_one (r i m)).symm
  set A := IntermediateField.adjoin K (Set.range fun i => r i (m + k)) with hAdef
  have hA : ∀ x ∈ A, x ∈ V := by
    intro x hx
    apply hadj
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    exact hx
  have hcl : ∀ x ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range (fun i => r i (m + k))), x ∈ A := by
    intro x hx
    have hle : Subfield.closure ((S.C' : Set CC) ∪ Set.range (fun i => r i (m + k))) ≤ A.toSubfield := by
      rw [Subfield.closure_le]
      rintro y (hy | ⟨i, rfl⟩)
      · have hyK : y ∈ K := Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl hy))
        exact A.algebraMap_mem ⟨y, hyK⟩
      · exact IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    exact hle hx
  have hOrth := rootMonomialOrthonormalAt_thm S r hr m k
  have hcoef : ∀ w : (Fin S.g → Fin (p ^ k)) → K, ∀ b, ‖(w b : CC)‖ ≤ ‖∑ b', mono b' * (w b' : CC)‖ := by
    intro w b
    rw [hOrth (fun b => (w b : CC)) (fun b => (w b).2)]
    exact_mod_cast (Finset.le_sup (f := fun b => ‖(w b : CC)‖₊) (mem_univ b))
  have hVeq : ∀ x, x ∈ V ↔ ∃ w : (Fin S.g → Fin (p ^ k)) → K, x = ∑ b, mono b * (w b : CC) := by
    intro x
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨w, sum_congr rfl fun b _ => by rw [mul_comm]; rfl⟩
    · rintro ⟨w, rfl⟩; exact ⟨w, sum_congr rfl fun b _ => by rw [mul_comm]; rfl⟩
  have hVc : IsClosed (V : Set CC) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hx
    choose w hw using fun n => (hVeq (u n)).mp (hu n)
    have hcauchy : ∀ b, CauchySeq (fun n => (w n b : CC)) := by
      intro b
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
      refine ⟨N, fun n1 h1 n2 h2 => ?_⟩
      have hb := hcoef (fun b'' => w n1 b'' - w n2 b'') b
      have hu12 : u n1 - u n2 = ∑ b'', mono b'' * ((w n1 b'' - w n2 b'' : K) : CC) := by
        rw [hw n1, hw n2, ← sum_sub_distrib]
        refine sum_congr rfl fun b'' _ => ?_
        push_cast; ring
      rw [dist_eq_norm]
      calc ‖(w n1 b : CC) - w n2 b‖ = ‖((w n1 b - w n2 b : K) : CC)‖ := by push_cast; rfl
        _ ≤ ‖∑ b'', mono b'' * ((w n1 b'' - w n2 b'' : K) : CC)‖ := hb
        _ = dist (u n1) (u n2) := by rw [dist_eq_norm, hu12]
        _ < ε := hN n1 h1 n2 h2
    choose z hz using fun b => cauchySeq_tendsto_of_complete (hcauchy b)
    have hzK : ∀ b, z b ∈ K := fun b =>
      (Subfield.isClosed_topologicalClosure _).mem_of_tendsto (hz b)
        (Eventually.of_forall fun n => (w n b).2)
    have hlim2 : Tendsto u atTop (𝓝 (∑ b, mono b * z b)) := by
      have hu' : u = fun n => ∑ b, mono b * (w n b : CC) := funext hw
      rw [hu']
      exact tendsto_finsetSum _ fun b _ => (hz b).const_mul _
    have hx' := tendsto_nhds_unique hlim hlim2
    exact (hVeq x).mpr ⟨fun b => ⟨z b, hzK b⟩, hx'⟩
  have hcV : c ∈ V := hVc.closure_subset (closure_mono (fun x hx => hA x (hcl x hx)) hc)
  obtain ⟨w, hw⟩ := (hVeq c).mp hcV
  exact ⟨fun b => (w b : CC), fun b => (w b).2, hw⟩

theorem rootMonomialDecomposition_holds : rootMonomialDecomposition.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact rootMonomialDecompositionAt_holds S

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
