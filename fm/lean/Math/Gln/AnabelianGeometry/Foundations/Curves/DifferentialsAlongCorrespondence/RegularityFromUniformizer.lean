import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.ValuesOfForms
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.KernelSubfield
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.KillsAlgebraicElements
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.RelationDescent
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.AlgebraicDependence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsRationalUniformizerUpToConstant : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ V : C.CurvePlace₂, ∃ t ∈ C.FunctionSubfieldOver (k0 K k Ω), ∃ a : Ω, B.IsUnif V (t - algebraMap Ω C.F a)

namespace DerivationKillsBaseField

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem der_pow {S : Subfield Ω} {D : Ω → Ω} (hD : DerOn S D) {b : Ω} (hb : b ∈ S) :
    ∀ n : ℕ, D (b ^ (n + 1)) = ((n + 1 : ℕ) : Ω) * b ^ n * D b := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, (hD _ (pow_mem hb _) b hb).2.2, ih]
    push_cast
    ring

theorem kill_k0 {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {E : IntermediateField K Ω}
    (hE : k0 K k Ω ≤ E) {D : Ω → Ω} (hD : DerOn E.toSubfield D) : ∀ c ∈ k0 K k Ω, D c = 0 := by
  intro c hc
  obtain ⟨hchar, hcl, -, -⟩ := hU
  have : IsAlgClosed k := hcl.isAlgClosed
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨c', rfl⟩ := (AlgHom.mem_fieldRange).mp hc
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c' hp.pos
  have hb : (IsScalarTower.toAlgHom K k Ω) z ∈ E := hE ((AlgHom.mem_fieldRange).mpr ⟨z, rfl⟩)
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
  rw [← hz, map_pow, hm, der_pow hD hb m, ← hm, CharP.cast_eq_zero, zero_mul, zero_mul]

theorem kill {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    {E : IntermediateField K Ω} (hE : k0 K k Ω ≤ E) {D : Ω → Ω} (hD : DerOn E.toSubfield D)
    {δ : C.F → C.F} (hL : IsDerivationLiftToFunctions C E D δ) (ht : δ Δ.t₀ = 0) : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), δ f = 0 := by
  have hk := kill_k0 hp hU hE hD
  obtain ⟨hchar, -, hac, -⟩ := hU
  have hlin := hC.2.2.2.2.2.1
  have hmemE : ∀ a ∈ E, algebraMap Ω C.F a ∈ C.FunctionSubfieldOver E := fun a ha =>
    Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  have hK : ∀ c : K, algebraMap K C.F c ∈ C.FunctionSubfieldOver E ∧ δ (algebraMap K C.F c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply K Ω C.F]
    have hc : algebraMap K Ω c ∈ k0 K k Ω :=
      (AlgHom.mem_fieldRange).mpr ⟨algebraMap K k c, AlgHom.commutes _ c⟩
    exact ⟨hmemE _ (hE hc), by rw [hL.2 _ (hE hc), hk _ hc, map_zero]⟩
  have hF₀ : ∀ g ∈ C.F₀, g ∈ C.FunctionSubfieldOver E := fun g hg => Subfield.subset_closure (Or.inl hg)
  have hkill : ∀ g ∈ C.F₀, δ g = 0 := by
    intro g hg
    obtain ⟨Q, hQ0, hQv⟩ := exists_mvPolynomial_aeval_pair_eq_zero hC.1 Δ.t₀ g
    have hv : ∀ j, ![Δ.t₀, g] j ∈ C.F₀ := fun j => by fin_cases j <;> simp [Δ.h₀, hg]
    obtain ⟨P, hP0, -, hPv⟩ := exists_relation_descent_of_linearDisjoint C.F₀ hlin ![Δ.t₀, g] hv Q hQ0 hQv
    exact derivation_eq_zero_of_algebraic_relation p hp C.F₀ hlin (C.FunctionSubfieldOver E) δ hL.1 hK Δ.dr Δ.t₀ g Δ.h₀ hg (hF₀ _ Δ.h₀)
      (hF₀ g hg) ht Δ.h₁ _ P le_rfl hP0 hPv
  have hle : C.FunctionSubfieldOver (k0 K k Ω) ≤ DerivationKernelSubfield (C.FunctionSubfieldOver E) δ hL.1 := by
    refine Subfield.closure_le.mpr ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact ⟨hF₀ x hx, hkill x hx⟩
    · exact ⟨hmemE a (hE ha), by rw [hL.2 a (hE ha), hk a ha, map_zero]⟩
  exact fun f hf => (hle hf).2

end DerivationKillsBaseField

theorem liftedDerivationRegular_of_existsRationalUniformizer (hKa0 : KodairaSpencerStatement) (hUn : ExistsRationalUniformizerUpToConstant) : LiftedDerivationRegular := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ E D δ hE hD hL ht V f hf hfV
  have hk := DerivationKillsBaseField.kill hp hU hC Δ hE hD hL ht
  obtain ⟨t, htk, a, hta⟩ := hUn p K k Ω hp hU C hC V
  have h4 := (hKa0 p K k Ω hp hU C hC Δ E D hD).2.2.2.1 δ t V a hL
    (FormValueLinearity.functionsOver_mono₅ hE htk) hta (by rw [hk t htk]; exact V.1.zero_mem) f hf hfV
  simpa using h4

end PadicSections.G.Mv
