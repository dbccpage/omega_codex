import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.AutomorphicForms.FiniteMultiplicity.ShellOperatorMatrix
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Norm
open MeasureTheory Filter Topology
open AdelicSymplecticBasics (Pl Fv)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [Nontrivial D] [TopologicalSpace D] [IsTopologicalRing D] [IsTopologicalGroup Dˣ] [MeasurableSpace Dˣ] [BorelSpace Dˣ] [SecondCountableTopology Dˣ]
  {Kt V : Type} [Group Kt] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (act : Representation ℂ Kt V) (emb : Dˣ →* Kt)
  (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)) (cont : Continuous (nm v : D → ℝ))

include cont in
omit [IsTopologicalGroup Dˣ] [MeasurableSpace Dˣ] [BorelSpace Dˣ] [SecondCountableTopology Dˣ] in
theorem isOpen_Uu (j : ℕ) (hj : 1 ≤ j) : IsOpen (DivisionAlgebraNormShell.PrincipalUnitSubgroup um j hj : Set Dˣ) := by
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ (Filter.mem_of_superset (IsOpen.mem_nhds (x := (1 : Dˣ)) (s := {g : Dˣ | nm v ((g : D) - 1) < (SymplecticTransfer.qv v ^ j)⁻¹})
    (isOpen_lt (cont.comp (Units.continuous_val.sub continuous_const)) continuous_const) ?_) fun g (hg : nm v ((g : D) - 1) < _) => show nm v ((g : D) - 1) ≤ _ from le_of_lt hg)
  show nm v ((1 : D) - 1) < _
  rw [sub_self, DivisionAlgebraNormShell.nm_zero]; have := SymplecticTransfer.residueCard_pos₃ v; positivity

def FixAt (r : Submodule ℂ V) (j : ℕ) (hj : 1 ≤ j) : Prop :=
  ∀ x ∈ DivisionAlgebraNormShell.PrincipalUnitSubgroup um j hj, ∀ T ∈ r, act (emb x) T = T

theorem map_normal (c : Kt →* Dˣ) (hgrp : ∀ k x, k * emb x = emb (c k * x * (c k)⁻¹) * k) (j : ℕ) (hj : 1 ≤ j) :
    ((DivisionAlgebraNormShell.PrincipalUnitSubgroup um j hj).map emb).Normal := ⟨by
  rintro _ ⟨x, hx, rfl⟩ k
  refine ⟨c k * x * (c k)⁻¹, (DivisionAlgebraNormShell.normal_Uu um j hj).conj_mem x hx (c k), ?_⟩
  rw [← mul_inv_eq_iff_eq_mul.2 (hgrp k x)]⟩

theorem fix_or (c : Kt →* Dˣ) (hgrp : ∀ k x, k * emb x = emb (c k * x * (c k)⁻¹) * k) {r : Submodule ℂ V}
    (hr : Irr act r) (j : ℕ) (hj : 1 ≤ j) :
    (∀ T ∈ r, (∀ x ∈ DivisionAlgebraNormShell.PrincipalUnitSubgroup um j hj, act (emb x) T = T) → T = 0) ∨ FixAt act emb um r j hj := by
  have := map_normal emb um c hgrp j hj
  rcases normal_fixed_vectors_trivial_or_all act hr ((DivisionAlgebraNormShell.PrincipalUnitSubgroup um j hj).map emb) with h | h
  · left; intro T hT hf
    exact h T hT (by rintro _ ⟨x, hx, rfl⟩; exact hf x hx)
  · right; intro x hx T hT
    exact h T hT _ ⟨x, hx, rfl⟩

variable [MeasurableSpace D] {ψ : AddChar D ℂ} {μ : Measure D} {ν : Measure Dˣ}

include um cont in
theorem vol_pos [ν.IsHaarMeasure] [LocallyCompactSpace Dˣ] [T2Space Dˣ] (hS0 : IsCompact (DivisionAlgebraNormShell.Sh v D 0)) (m : ℕ)
    (hm : 1 ≤ m) : 0 < ν.real {g : Dˣ | (g : D) ∈ PrincipalUnitSet v m} := by
  have e : {g : Dˣ | (g : D) ∈ PrincipalUnitSet v m} = (DivisionAlgebraNormShell.PrincipalUnitSubgroup um m hm : Set Dˣ) := rfl
  rw [e, measureReal_def]
  refine ENNReal.toReal_pos ((isOpen_Uu um cont m hm).measure_pos ν ⟨1, (DivisionAlgebraNormShell.PrincipalUnitSubgroup um m hm).one_mem⟩).ne' ?_
  refine (lt_of_le_of_lt (measure_mono fun g hg => ?_) hS0.measure_lt_top).ne
  show nm v (g : D) = SymplecticTransfer.qv v ^ (0 : ℤ)
  rw [zpow_zero]; exact DivisionAlgebraNormShell.nm1 um hm hg

omit [MeasurableSpace D] in
theorem norm_shellOperator_le (hiso : ∀ k T, ‖act k T‖ = ‖T‖) {φ : Dˣ → ℂ} (hφ : Integrable φ ν) (T : V) :
    ‖shellOperator act emb ν φ T‖ ≤ (∫ x, ‖φ x‖ ∂ν) * ‖T‖ := by
  rw [shellOperator, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hφ.norm.mul_const _) (.of_forall fun x => by rw [norm_smul, hiso])

include cont in
theorem place (c : Kt →* Dˣ) (hgrp : ∀ k x, k * emb x = emb (c k * x * (c k)⁻¹) * k)
    (hiso : ∀ k T, ‖act k T‖ = ‖T‖) [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (hφ : ∀ m k, Integrable (auxiliaryTransform v ψ μ m k) ν) {e : ℕ} {cS : ℤ}
    (hS : ∀ (d : ℕ) (r : Dˣ →* Mat d ℂ) (m : ℕ), IsIrreducibleSmoothDivisionRep r → 1 ≤ m →
      (∀ g : Dˣ, (g : D) ∈ PrincipalUnitSet v m → r g = 1) → (2 ≤ m → ∃ g : Dˣ, (g : D) ∈ PrincipalUnitSet v (m - 1) ∧ r g ≠ 1) →
      (∀ k (g x : Dˣ), auxiliaryTransform v ψ μ m k (g * x * g⁻¹) = auxiliaryTransform v ψ μ m k x) ∧
      (∀ k, ∃ b : ℂ, shellCoefficient v ψ μ ν r m k = b • (1 : Mat d ℂ)) ∧
      (∀ k, shellCoefficient v ψ μ ν r m k ≠ 0 → -((e * m : ℕ) : ℤ) - cS ≤ k) ∧
      (∀ k, shellCoefficient v ψ μ ν r m k ≠ 0 → ∃ k', k' ≤ -((e * (m - 1) : ℕ) : ℤ) + cS ∧ shellCoefficient v ψ μ ν r m k' ≠ 0))
    {r : Submodule ℂ V} [FiniteDimensional ℂ r] (hr : Irr act r) (m : ℕ) (hm : 1 ≤ m)
    (hfix : FixAt act emb um r m hm) (hmin : ∀ h2 : 2 ≤ m, ¬ FixAt act emb um r (m - 1) (by omega)) :
    ∃ b : ℤ → ℂ, (∀ k, ∀ T ∈ r, shellOperator act emb ν (auxiliaryTransform v ψ μ m k) T = b k • T) ∧
      (∀ k, b k ≠ 0 → -((e * m : ℕ) : ℤ) - cS ≤ k) ∧
      (∀ k, b k ≠ 0 → ∃ k', k' ≤ -((e * (m - 1) : ℕ) : ℤ) + cS ∧ b k' ≠ 0) := by
  set act' : Representation ℂ Dˣ V := act.comp emb
  have hinv : Inv act' r := fun x T hT => hr.1 (emb x) T hT
  obtain ⟨rw', hle, hrw⟩ := exists_irr act' hinv hr.2.1
  have : FiniteDimensional ℂ rw' := Submodule.finiteDimensional_of_le hle
  set M := restrictedActionMatrix act' hrw.1
  have hfixw : ∀ j (hj : 1 ≤ j), (∀ g : Dˣ, (g : D) ∈ PrincipalUnitSet v j → M g = 1) ↔ ∀ x ∈ DivisionAlgebraNormShell.PrincipalUnitSubgroup um j hj, ∀ T ∈ rw', act' x T = T :=
    fun j hj => ⟨fun h x hx => (restrictedActionMatrix_eq_one_iff act' hrw.1 x).1 (h x hx),
      fun h g hg => (restrictedActionMatrix_eq_one_iff act' hrw.1 g).2 (h g hg)⟩
  have triv : ∀ g : Dˣ, (g : D) ∈ PrincipalUnitSet v m → M g = 1 :=
    (hfixw m hm).2 fun x hx T hT => hfix x hx T (hle hT)
  have hirr : IsIrreducibleSmoothDivisionRep M := by
    refine ⟨?_, matR_irred act' hrw.1 hrw⟩
    have : {g | M g = 1} = (M.ker : Set Dˣ) := by ext; simp [MonoidHom.mem_ker]
    rw [this]
    exact Subgroup.isOpen_mono (fun x hx => MonoidHom.mem_ker.2 (triv x hx))
      (isOpen_Uu um cont m hm)
  have ntriv : 2 ≤ m → ∃ g : Dˣ, (g : D) ∈ PrincipalUnitSet v (m - 1) ∧ M g ≠ 1 := by
    intro h2
    by_contra hc
    push Not at hc
    have hf := (hfixw (m - 1) (by omega)).1 hc
    obtain ⟨T, hT, hT0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrw.2.1
    rcases fix_or act emb um c hgrp hr (m - 1) (by omega) with h | h
    · exact hT0 (h T (hle hT) fun x hx => hf x hx T hT)
    · exact hmin h2 h
  obtain ⟨hconj, hsc, hlow, hlowest⟩ := hS _ M m hirr hm triv ntriv
  have hsh : ∀ k, ∃ b : ℂ, ∀ T ∈ r, shellOperator act emb ν (auxiliaryTransform v ψ μ m k) T = b • T := fun k =>
    shellOperator_scalar (hφ m k) (hconj k) hiso c hgrp hr (isOpen_Uu um cont m hm) hfix
  choose b hb using hsh
  choose b' hb' using hsc
  have hd : 0 < Module.finrank ℂ rw' := Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 hrw.2.1)
  have eq : ∀ k, b k = b' k := fun k => by
    set j : Fin (Module.finrank ℂ rw') := ⟨0, hd⟩
    have hT0 : ((Module.finBasis ℂ rw' j : rw') : V) ≠ 0 := fun h =>
      (Module.finBasis ℂ rw').ne_zero j (Subtype.ext h)
    have e1 := hb k _ (hle (Module.finBasis ℂ rw' j).2)
    have e2 := shellOperator_basis_scalar act' hrw.1
      (int_M act' hrw.1 (hφ m k) (fun x T => hiso _ T) (isOpen_Uu um cont m hm)
        (fun x hx T hT => hfix x hx T (hle hT))) (hb' k) j
    have : shellOperator act emb ν (auxiliaryTransform v ψ μ m k) (Module.finBasis ℂ rw' j) = b' k • ((Module.finBasis ℂ rw' j : rw') : V) := e2
    rw [e1] at this
    exact smul_left_injective ℂ hT0 this
  have ne : ∀ k, shellCoefficient v ψ μ ν M m k ≠ 0 ↔ b k ≠ 0 := fun k => by
    rw [hb' k, eq k]
    constructor
    · intro h h0; rw [h0, zero_smul] at h; exact h rfl
    · intro h h0
      have := congrFun (congrFun h0 ⟨0, hd⟩) ⟨0, hd⟩
      simp [Matrix.smul_apply] at this
      exact h this
  refine ⟨b, hb, fun k hk => hlow k ((ne k).2 hk), fun k hk => ?_⟩
  obtain ⟨k', h1, h2⟩ := hlowest k ((ne k).2 hk)
  exact ⟨k', h1, (ne k').1 h2⟩
end BoundedConductorFiniteness
end SimpleTraceFormula
