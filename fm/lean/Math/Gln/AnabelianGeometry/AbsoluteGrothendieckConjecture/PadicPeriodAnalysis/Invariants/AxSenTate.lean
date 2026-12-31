import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.FixedFieldStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open Polynomial AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem continuous_galois_smul (S : W4Base p Cp G) (σ : G) : Continuous fun x : Cp => σ • x := by
  have : Isometry (MulSemiringAction.toRingHom G Cp σ) :=
    AddMonoidHomClass.isometry_of_norm _ (fun x => S.isom σ x)
  exact this.continuous

theorem exists_mem_baseField_one_lt_norm (S : W4Base p Cp G) : ∃ x ∈ S.F', 1 < ‖x‖ := by
  refine ⟨(p : Cp)⁻¹, inv_mem (natCast_mem _ p), ?_⟩
  rw [norm_inv, S.norm_p, inv_inv]
  exact_mod_cast (Fact.out : p.Prime).one_lt

abbrev baseNontriviallyNormedField (S : W4Base p Cp G) : NontriviallyNormedField S.F' :=
  { (inferInstance : NormedField S.F') with
    non_trivial := by
      obtain ⟨x, hx, h1⟩ := exists_mem_baseField_one_lt_norm S
      exact ⟨⟨x, hx⟩, h1⟩ }

theorem isClosed_fix (S : W4Base p Cp G) (H : Subgroup G) :
    IsClosed (S.fix H : Set Cp) := by
  have : (S.fix H : Set Cp) = ⋂ σ ∈ H ⊓ S.De, {x | σ • x = x} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]
    rfl
  rw [this]
  exact isClosed_biInter fun σ _ => isClosed_eq (continuous_galois_smul S σ) continuous_id

theorem F'_le_fix (S : W4Base p Cp G) (H : Subgroup G) : S.F' ≤ S.fix H := by
  intro x hx σ hσ
  exact (Subgroup.mem_inf.mp hσ).2 x hx

theorem axSenTateForBase_thm (S : W4Base p Cp G) : axSenTateForBase S := by
  intro x hx
  letI : NontriviallyNormedField S.F' := baseNontriviallyNormedField S
  haveI : CompleteSpace S.F' := S.F'_closed.completeSpace_coe
  have hp : p.Prime := Fact.out
  have hpF : ‖(p : S.F')‖ = (p : ℝ)⁻¹ := by
    show ‖((p : S.F') : Cp)‖ = _
    push_cast
    exact S.norm_p
  rw [← SetLike.mem_coe, ← S.F'_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  set ε' := ε / (2 * (p : ℝ) ^ 2) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨y, hyalg, hy⟩ := S.dense_alg x ε' hε'0
  have hyi : IsIntegral S.F' y := hyalg.isIntegral
  set L : IntermediateField S.F' Cp :=
    IntermediateField.adjoin S.F' ((minpoly S.F' y).rootSet Cp) with hL
  haveI hspl : (minpoly S.F' y).IsSplittingField S.F' L :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional S.F' L := Polynomial.IsSplittingField.finiteDimensional L (minpoly S.F' y)
  haveI : Normal S.F' L := Normal.of_isSplittingField (minpoly S.F' y)
  haveI : IsGalois S.F' L := IsGalois.mk
  have hyL : y ∈ L := IntermediateField.subset_adjoin _ _ (by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hyi, minpoly.aeval _ _⟩)
  letI : NormedAlgebra S.F' L :=
    { (inferInstance : Algebra S.F' L) with
      norm_smul_le := fun c z => by
        show ‖((c • z : L) : Cp)‖ ≤ ‖((c : S.F') : Cp)‖ * ‖(z : Cp)‖
        rw [IntermediateField.coe_smul, Algebra.smul_def, norm_mul]
        rfl }
  have hAx := AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma.axLemmaFiniteNormal_normed (F := S.F') (E := L) hp hpF ⟨y, hyL⟩ ε' (by
    intro e
    obtain ⟨τ, hτF, hτ⟩ := S.galois L inferInstance inferInstance e
    have h1 : ((e ⟨y, hyL⟩ : L) : Cp) = τ • y := (hτ ⟨y, hyL⟩).symm
    show ‖((e ⟨y, hyL⟩ : L) : Cp) - y‖ ≤ ε'
    rw [h1]
    have hτx : τ • x = x := hx τ hτF
    have : τ • y - y = τ • (y - x) + (x - y) := by rw [smul_sub, hτx]; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [S.isom, norm_sub_rev]; exact hy.le
    · exact hy.le)
  obtain ⟨z, hz⟩ := hAx
  refine ⟨z, z.2, ?_⟩
  have hz' : ‖y - (z : Cp)‖ ≤ (p : ℝ) ^ 2 * ε' := hz
  rw [dist_eq_norm]
  have : x - (z : Cp) = (x - y) + (y - z) := by ring
  rw [this]
  calc ‖(x - y) + (y - (z : Cp))‖ ≤ max ‖x - y‖ ‖y - (z : Cp)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ ε / 2 := by
        refine max_le ?_ ?_
        · refine hy.le.trans ?_
          rw [hε']
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
            nlinarith
          nlinarith
        · refine hz'.trans (le_of_eq ?_)
          rw [hε']
          have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
          field_simp
    _ < ε := by linarith

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
