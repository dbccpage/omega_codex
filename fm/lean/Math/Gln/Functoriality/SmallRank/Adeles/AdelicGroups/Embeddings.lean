import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
@[simp] theorem rationalEmbeddingHom_apply (γ : Sp n F) : ιGH S0 γ = ιG S0 γ := rfl
@[simp] theorem ιG_one : ιG S0 (1 : Sp n F) = 1 := (ιGH S0).map_one
theorem ιG_mul (γ γ' : Sp n F) : ιG S0 (γ * γ') = ιG S0 γ * ιG S0 γ' := (ιGH S0).map_mul γ γ'
theorem ιG_inv (γ : Sp n F) : ιG S0 γ⁻¹ = (ιG S0 γ)⁻¹ := (ιGH S0).map_inv γ
theorem ιG_injective : Function.Injective (ιG S0 : Sp n F → _) := rationalSpEmbedding_injective
theorem mem_ΓG {g : GA F S0 n} : g ∈ ΓG S0 n ↔ ∃ γ, ιG S0 γ = g := by rw [ΓG_eq]; rfl
theorem rationalEmbedding_mem_adelicUnipotentRadicalSp {wt : Fin n ⊕ Fin n → ℤ} {γ : Sp n F} : ιG S0 γ ∈ adelicUnipotentRadicalSp S0 wt ↔ γ ∈ unipotentRadicalSp wt F :=
  rationalSp_mem_adelicRadicalSp_iff
theorem mem_unipotentRadicalGL_wt {A : Type} [CommRing A] {β : Blocks n} {p : GL (Fin n) A} :
    p ∈ unipotentRadicalGL β.wt A ↔ β.HasLeviComponent (fun _ => 1) p := Blocks.hasLeviComponent_one_iff.symm
theorem mem_Kf {g : FiniteAdelicSymplecticGroup F S0 n} : g ∈ Kf S0 n ↔ ∀ v, spMap (finiteAdeleEval v) g ∈ Kv n v.1 := by
  have : Kf S0 n = ⨅ v : Pf F S0, (Kv n v.1).comap (symplecticMapHom (finiteAdeleEval v)) := by
    rw [← Subgroup.closure_eq (⨅ v : Pf F S0, (Kv n v.1).comap (symplecticMapHom (finiteAdeleEval v))), Kf]
    congr 1; ext g; simp [mem_integralSp_iff]
  simp [this]
theorem exists_reps_left {H : Type} [Group H] (N : Subgroup H) :
    ∃ Rp : Set H, ∀ γ, ∃! r, r ∈ Rp ∧ ∃ x ∈ N, γ = x * r := by
  refine ⟨Set.range fun q : Quotient (QuotientGroup.rightRel N) => q.out, fun γ => ?_⟩
  refine ⟨(Quotient.mk (QuotientGroup.rightRel N) γ).out, ⟨⟨_, rfl⟩, _,
    QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel N) γ), by simp⟩, ?_⟩
  rintro _ ⟨⟨q, rfl⟩, x, hx, e⟩
  have : q = Quotient.mk (QuotientGroup.rightRel N) γ := by
    rw [← q.out_eq]
    exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by rw [e]; simpa using hx))
  exact congrArg Quotient.out this
theorem exists_isRepsN : ∃ Rp : Set (Sp n F), IsRepsN Rp := exists_reps_left _
theorem exists_isReps : ∃ Rep : (Fin n → F) → Set (GL (Fin n) F), IsReps Rep := by
  obtain ⟨Rp, h⟩ := exists_reps_left (unitriangularSubgroup (Fin n) F)
  refine ⟨fun y => {a | a ∈ Rp ∧ lastBasisVector n F ᵥ* a.val = y}, fun y => ⟨fun a ha => ha.2, fun a ha => ?_⟩⟩
  obtain ⟨r, ⟨hr, x, hx, e⟩, hu⟩ := h a
  refine ⟨r, ⟨⟨hr, ?_⟩, x.val, upperUni_iff.2 hx, congrArg Units.val e⟩, ?_⟩
  · rw [← ha, e, Units.val_mul, ← vecMul_vecMul, eVec_eq, lastBasisVector_vecMul hx]
  · rintro r' ⟨⟨hr', -⟩, ν, hν, e'⟩
    have : (a * r'⁻¹).val = ν := by rw [Units.val_mul, e', Units.mul_inv_cancel_right]
    exact hu r' ⟨hr', a * r'⁻¹, upperUni_iff.1 (this ▸ hν), by simp⟩
theorem mem_span_inducedFunctions [IsTopologicalRing (Af F S0)] {β : Blocks n} {ρ : ∀ i, CuspFin F S0 (β.B i)}
    {z : Fin β.r → ℂ} {x} : x ∈ Submodule.span ℂ (IndF β ρ z) ↔ x ∈ IndF β ρ z := mem_span_Ind
theorem realDiagonal_add (H H' : Fin n → ℝ) : dgR (H + H') = dgR H * dgR H' := by
  rw [dgR, dgR, dgR, ← siegelLevi_mul, ← diagonalGL_mul₂]; congr 2; ext i; simp [Real.exp_add]
@[simp] theorem realDiagonal_zero : dgR (0 : Fin n → ℝ) = 1 := by
  rw [dgR, ← siegelLevi_one₂, ← diagonalGL_one₃]; congr 2; ext i; simp
end SymplecticTransfer
