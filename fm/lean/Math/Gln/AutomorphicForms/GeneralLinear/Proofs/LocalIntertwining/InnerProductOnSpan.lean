import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.IntertwiningOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.Admissibility
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.IwahoriVectors.FixedVectorExistence
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.SpectralTheory.Riesz

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSpanRieszRepresentation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ClassAdmissibility
open GeneralLinearForms.Proofs₂.ClassAdmissibilityAction (exists_eq_act_of_mem_spn)
open GeneralLinearForms.Proofs₂.AdjointIdempotent (ad_ad translate_mem_span act_mem_spn)

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {v : Pl k} {f : Form k} {φ : G k f.n → ℂ}

theorem cl_of (clA : ClassAdmissibility.ClassFiniteTranslateCombination) (hφ : InCuspidalClass f φ) {u : G k f.n → ℂ} (hu : u ∈ spn {v} φ) (h0 : u ≠ 0) : InCuspidalClass f u := by
  obtain ⟨ν, hν, rfl⟩ := exists_eq_act_of_mem_spn hu
  exact clA k f φ {v} ν hφ hν h0

theorem intg (ipT : ClassAdmissibility.ClassInnerProductProperties) (clA : ClassAdmissibility.ClassFiniteTranslateCombination) (hφ : InCuspidalClass f φ) {u p : G k f.n → ℂ} (hu : u ∈ spn {v} φ)
    (hp : p ∈ spn {v} φ) : Integrable (fun g => u g * conj (p g)) (mu0 k f.n) := by
  by_cases h0 : u = 0
  · subst h0; simp
  by_cases h1 : p = 0
  · subst h1; simp
  simpa using (ipT k f u p (cl_of clA hφ hu h0) (cl_of clA hφ hp h1)).1 1

theorem innerProduct_add_left₃ {u u' p : G k f.n → ℂ} (h : Integrable (fun g => u g * conj (p g)) (mu0 k f.n))
    (h' : Integrable (fun g => u' g * conj (p g)) (mu0 k f.n)) : ip (u + u') p = ip u p + ip u' p := by
  unfold ip
  rw [← integral_add h h']
  exact integral_congr_ae (Eventually.of_forall fun g => by simp [add_mul])

theorem innerProduct_add_right₃ {u p p' : G k f.n → ℂ} (h : Integrable (fun g => u g * conj (p g)) (mu0 k f.n))
    (h' : Integrable (fun g => u g * conj (p' g)) (mu0 k f.n)) : ip u (p + p') = ip u p + ip u p' := by
  unfold ip
  rw [← integral_add h h']
  exact integral_congr_ae (Eventually.of_forall fun g => by simp [mul_add])

theorem innerProduct_smul_left (a : ℂ) (u p : G k f.n → ℂ) : ip (a • u) p = a * ip u p := by
  unfold ip
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun g => by simp [mul_assoc])

theorem innerProduct_smul_right₂ (a : ℂ) (u p : G k f.n → ℂ) : ip u (a • p) = conj a * ip u p := by
  unfold ip
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun g => by simp; ring)

def W (v : Pl k) (φ : G k f.n → ℂ) (M : (Ad k)ˣ) : Submodule ℂ (G k f.n → ℂ) :=
  Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) M ψ}

theorem mem_W {M : (Ad k)ˣ} {ψ : G k f.n → ℂ} (h : ψ ∈ W v φ M) :
    ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) M ψ := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun _ _ _ => rfl⟩
  | add x y _ _ hx hy =>
    exact ⟨add_mem hx.1 hy.1, fun z g hz => by simp only [Pi.add_apply]; rw [hx.2 z g hz, hy.2 z g hz]⟩
  | smul a x _ hx =>
    exact ⟨Submodule.smul_mem _ _ hx.1, fun z g hz => by simp only [Pi.smul_apply]; rw [hx.2 z g hz]⟩

def bf (ipT : ClassAdmissibility.ClassInnerProductProperties) (clA : ClassAdmissibility.ClassFiniteTranslateCombination) (hφ : InCuspidalClass f φ) (M : (Ad k)ˣ) : W v φ M →ₗ[ℂ] W v φ M →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun u p => ip u.1 p.1)
    (fun u u' p => innerProduct_add_left₃ (intg ipT clA hφ (mem_W u.2).1 (mem_W p.2).1) (intg ipT clA hφ (mem_W u'.2).1 (mem_W p.2).1))
    (fun a u p => innerProduct_smul_left a u.1 p.1)
    (fun u p p' => innerProduct_add_right₃ (intg ipT clA hφ (mem_W u.2).1 (mem_W p.2).1) (intg ipT clA hφ (mem_W u.2).1 (mem_W p'.2).1))
    (fun a u p => innerProduct_smul_right₂ a u.1 p.1)

theorem eq_zero_of_bf_self_eq_zero (ipT : ClassAdmissibility.ClassInnerProductProperties) (clA : ClassAdmissibility.ClassFiniteTranslateCombination) (hφ : InCuspidalClass f φ) (M : (Ad k)ˣ) (y : W v φ M)
    (h : bf ipT clA hφ M y y = 0) : y = 0 := by
  by_contra h0
  have h1 : y.1 ≠ 0 := fun e => h0 (Subtype.ext e)
  have c := cl_of clA hφ (mem_W y.2).1 h1
  exact (ipT k f y.1 y.1 c c).2.2 h

variable {ℓ : (G k f.n → ℂ) → ℂ}

theorem l_zero (hl : ∀ u ∈ spn {v} φ, ∀ u' ∈ spn {v} φ, ∀ a : ℂ, ℓ (a • u + u') = a * ℓ u + ℓ u') : ℓ 0 = 0 := by
  have := hl 0 (zero_mem _) 0 (zero_mem _) (-1)
  simpa using this

def lf (hl : ∀ u ∈ spn {v} φ, ∀ u' ∈ spn {v} φ, ∀ a : ℂ, ℓ (a • u + u') = a * ℓ u + ℓ u') (M : (Ad k)ˣ) :
    W v φ M →ₗ[ℂ] ℂ where
  toFun u := ℓ u.1
  map_add' u u' := by
    have := hl u.1 (mem_W u.2).1 u'.1 (mem_W u'.2).1 1
    simpa using this
  map_smul' a u := by
    have := hl u.1 (mem_W u.2).1 0 (zero_mem _) a
    simpa [l_zero hl] using this

theorem l_sum (hl : ∀ u ∈ spn {v} φ, ∀ u' ∈ spn {v} φ, ∀ a : ℂ, ℓ (a • u + u') = a * ℓ u + ℓ u') {ι : Type}
    (s : Finset ι) (c : ι → ℂ) (F : ι → G k f.n → ℂ) : (∀ i ∈ s, F i ∈ spn {v} φ) →
    (∑ i ∈ s, c i • F i) ∈ spn {v} φ ∧ ℓ (∑ i ∈ s, c i • F i) = ∑ i ∈ s, c i * ℓ (F i) := by
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨by simp, by simpa using l_zero hl⟩
  | insert i s hi ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hi' := h i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem (Submodule.smul_mem _ _ hi') h1, by rw [hl _ hi' _ h1, h2]⟩

end GeneralLinearForms.Proofs₂.LocalSpanRieszRepresentation
