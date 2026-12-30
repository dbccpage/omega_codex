import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModules
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
section
open scoped NumberField TensorProduct Topology
open NumberField Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ConjugationProperness
def MatrixCentralizerProper : Prop := SimpleTraceFormula.AdelicGroupProperties → Soft → AllF fun E _ _ _ n 𝔅 _ _ _ _ _ A Z =>
  Nonempty (MatFr A Z) → ConjugationProperModCentralizer (E := E) (𝔅 := 𝔅) (N := 2 * n + 1)
def MatrixTorusProper : Prop := Soft → AllF fun _ _ _ _ _ _ _ _ _ _ _ A Z => Nonempty (MatFr A Z) → TorusOrbitProper A
def MatrixEllipticClassesFinite : Prop := SimpleTraceFormula.AdelicGroupProperties → Soft → AllF fun _ _ _ _ _ _ _ _ _ _ _ A Z => Nonempty (MatFr A Z) → FinAt A
def DefiniteDivisionProper : Prop := SimpleTraceFormula.DivisionIdeleGroupProperties → Soft → AllF fun _ _ _ _ _ 𝔅 _ _ _ _ _ A Z =>
  ((∀ x : 𝔅, x ≠ 0 → IsUnit x) ∧ ∀ i p, A.sg i p = 1) → EllipticOrbitsProperAt A ∧ FinAt A

theorem ellipticOrbitsProper_of_cases (h0 : SimpleTraceFormula.AdelicGroupProperties) (h1 : SimpleTraceFormula.DivisionIdeleGroupProperties) (hc : MatrixCentralizerProper) (ht : MatrixTorusProper) (hf : MatrixEllipticClassesFinite) (hd : DefiniteDivisionProper) : EllipticOrbitsProper := by
  intro hS E _ _ _ n 𝔅 _ _ _ _ _ A Z hU hn hcase
  rcases hcase with hM | hD
  · have sa := hS E 𝔅 (2 * n + 1) A (by omega)
    haveI := sa.2.2.1
    exact ⟨ellipticOrbitsProperAt_of A sa.2.1 (hc h0 hS E n 𝔅 A Z hU hn hM) (ht hS E n 𝔅 A Z hU hn hM), hf h0 hS E n 𝔅 A Z hU hn hM⟩
  · exact hd h1 hS E n 𝔅 A Z hU hn hD

end UnitaryBaseChange.ConjugationProperness
end
end
section
open scoped NumberField TensorProduct Topology Pointwise SimpleTraceFormula
open NumberField SimpleTraceFormula Classical MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ConjugationProperness
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [DivisionRing 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)

def archDataWithoutInvolution : SimpleTraceFormula.Arch N (E := E) 𝔅 := { I := A.I, φ := A.φ, bij := A.bij, ψ := A.ψ, scal := A.scal }

theorem hsH (hs : Continuous (star : FiniteAdelicAlgebra E 𝔅 → FiniteAdelicAlgebra E 𝔅)) : Continuous (star : FiniteAdelicUnits₃ E 𝔅 → FiniteAdelicUnits₃ E 𝔅) :=
  Units.continuous_iff.2 ⟨hs.comp Units.continuous_val, hs.comp Units.continuous_coe_inv⟩

theorem psi_star (hd : ∀ i p, A.sg i p = 1) (i : A.I) (b : 𝔅) : A.ψ i (star b) = star (A.ψ i b) := by
  rw [A.adj]; simp [hd, Matrix.star_eq_conjTranspose]

theorem rationalEmbedding_star_of_definite (hd : ∀ i p, A.sg i p = 1) (b : 𝔅ˣ) : rationalUnits (archDataWithoutInvolution A) (star b) = star (rationalUnits (archDataWithoutInvolution A) b) :=
  Prod.ext (funext fun i => Units.ext (psi_star A hd i b.val)) (rat_star b)

theorem isDiscreteCocompactExtension_rationalEmbedding (hs : Continuous (star : FiniteAdelicAlgebra E 𝔅 → FiniteAdelicAlgebra E 𝔅)) (hd : ∀ i p, A.sg i p = 1) [LG (DivisionAlgebraAdelicUnits (archDataWithoutInvolution A))]
    (hdisc : ∀ Q, IsCompact Q → (Q ∩ RationalUnitsLattice (archDataWithoutInvolution A) : Set (DivisionAlgebraAdelicUnits (archDataWithoutInvolution A))).Finite)
    (huniq : ∀ g, g ∈ RationalUnitsLattice (archDataWithoutInvolution A) ↔ ∃! p : 𝔅ˣ × ℤ, g = rationalUnits (archDataWithoutInvolution A) p.1 * two (archDataWithoutInvolution A) ^ p.2)
    (hfd : ∃ D : Set (DivisionAlgebraAdelicUnits (archDataWithoutInvolution A)), MeasurableSet D ∧ (∃ Q, IsCompact Q ∧ D ⊆ Q) ∧
      ∀ μ, IsFundamentalDomain (RationalUnitsLattice (archDataWithoutInvolution A)) D μ) :
    IsDiscreteCocompactExtension (rationalUnits (archDataWithoutInvolution A)) (two (archDataWithoutInvolution A)) (MonoidHom.inr _ _) (MonoidHom.snd _ _) (rat (E := E) (𝔅 := 𝔅)) where
  hs := ((continuous_pi fun i => gl_star_cont.comp ((continuous_apply i).comp continuous_fst))).prodMk
    ((hsH hs).comp continuous_snd)
  hr := rationalEmbedding_star_of_definite A hd
  sτ := Prod.ext (funext fun i => Units.ext (by simp [two, Matrix.star_eq_conjTranspose])) (star_one _)
  cτ y := Prod.ext (funext fun i => Units.ext (by
    simp only [two]; ext a b; simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm])) (by simp [two])
  cov := by
    obtain ⟨D, -, ⟨Q, hQ, hDQ⟩, fd⟩ := hfd
    refine ⟨Q, hQ, fun y => ?_⟩
    have h := (fd (Measure.dirac y)).ae_covers
    rw [ae_dirac_eq] at h
    obtain ⟨g, hg⟩ := Filter.eventually_pure.1 h
    obtain ⟨⟨b, k⟩, e, -⟩ := (huniq _).1 (g⁻¹).2
    refine ⟨b, k, _, hDQ hg, ?_⟩
    rw [Subgroup.smul_def, smul_eq_mul, ← mul_assoc, ← e]; simp
  fin Q hQ := by
    let π : DivisionAlgebraAdelicUnits (archDataWithoutInvolution A) → 𝔅ˣ := fun g => if h : g ∈ RationalUnitsLattice (archDataWithoutInvolution A) then ((huniq g).1 h).exists.choose.1 else 1
    refine ((hdisc Q hQ).image π).subset fun b ⟨k, hk⟩ => ⟨_, ⟨hk, ?_⟩, ?_⟩
    · exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨b, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ k))
    · have hg : rationalUnits (archDataWithoutInvolution A) b * two (archDataWithoutInvolution A) ^ k ∈ RationalUnitsLattice (archDataWithoutInvolution A) :=
        Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨b, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ k))
      simp only [π, dif_pos hg]
      have := ((huniq _).1 hg).unique ((huniq _).1 hg).exists.choose_spec (y₂ := (b, k)) rfl
      rw [this]
  ιc := continuous_const.prodMk continuous_id
  pc := continuous_snd
  pι _ := rfl
  pτ := rfl
  pr _ := rfl

end UnitaryBaseChange.ConjugationProperness
end
end
