import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.PadicGroups.ParabolicInduction.SphericalLine
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Admissibility
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.CompactSubgroupAverage
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac InducedModule.IsotypicModuleQuotient
variable {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  {X X' : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
theorem invariant_smoothVectors (τ : Representation ℂ G X) : Inv τ (SmV τ) := fun h x hx => by
  have c : Tendsto (fun g : G => h⁻¹ * g * h) (𝓝 1) (𝓝 1) :=
    Continuous.tendsto' (by fun_prop) 1 1 (by simp)
  exact (c.eventually hx).mono fun g e => by
    have : τ g (τ h x) = τ h (τ (h⁻¹ * g * h) x) := by simp only [← pi_mul]; congr 2; group
    rw [this, e]
theorem smS (τ : Representation ℂ G X) : Smooth (sub τ _ (invariant_smoothVectors τ)) := smooth_of (invariant_smoothVectors τ) le_rfl
def pS (τ : Representation ℂ G X) : X →ₗ[ℂ] SmV τ := (LinearMap.exists_extend (LinearMap.id : SmV τ →ₗ[ℂ] SmV τ)).choose
theorem pS_ap (τ : Representation ℂ G X) {y} (h : y ∈ SmV τ) : pS τ y = ⟨y, h⟩ :=
  LinearMap.congr_fun (LinearMap.exists_extend (LinearMap.id : SmV τ →ₗ[ℂ] SmV τ)).choose_spec ⟨y, h⟩
def av (τ : Representation ℂ G X) {C : Subgroup G} (hC : IsCompact (C : Set G)) : X →ₗ[ℂ] X :=
  (SmV τ).subtype ∘ₗ ej (smS τ) hC ∘ₗ pS τ
variable {τ : Representation ℂ G X} {τ' : Representation ℂ G' X'} {C : Subgroup G} {C' : Subgroup G'}
  (hC : IsCompact (C : Set G)) (hC' : IsCompact (C' : Set G')) {A : Submodule ℂ X} {y : X}
theorem compactAverage_mem_smoothVectors (y) : av τ hC y ∈ SmV τ := (ej (smS τ) hC (pS τ y)).2
theorem apply_av_of_mem (y) {c} (hc : c ∈ C) : τ c (av τ hC y) = av τ hC y :=
  congrArg Subtype.val (ej_mem_fx (smS τ) hC (pS τ y) c hc)
theorem compactAverage_eq_self_of_fixed (hy : y ∈ SmV τ) (h : ∀ c ∈ C, τ c y = y) : av τ hC y = y := by
  show (ej (smS τ) hC (pS τ y)).1 = y
  rw [pS_ap τ hy, ej_eq_self_of_mem_fx (smS τ) hC (x := ⟨y, hy⟩) fun c hc => Subtype.ext (h c hc)]
theorem av_apply_of_mem (hy : y ∈ SmV τ) {c} (hc : c ∈ C) : av τ hC (τ c y) = av τ hC y := by
  show (ej (smS τ) hC (pS τ _)).1 = (ej (smS τ) hC (pS τ y)).1
  rw [pS_ap τ hy, pS_ap τ (invariant_smoothVectors τ c y hy), ← ej_apply_translate (smS τ) hC hc ⟨y, hy⟩]; rfl
theorem exists_compactAverage_eq_finite_average (hy : y ∈ SmV τ) : ∃ (l : ℕ) (t : Fin (l + 1) → C), av τ hC y = ((l + 1 : ℕ) : ℂ)⁻¹ • ∑ a, τ (t a).1 y := by
  have := isCompact_iff_compactSpace.1 hC
  obtain ⟨l, t, h⟩ := InducedModule.SphericalLine₃.avg_fam C (smS τ) fun _ : Fin 1 => (⟨y, hy⟩ : SmV τ)
  refine ⟨l, t, ?_⟩
  have f : ∀ c ∈ C, τ c (∑ a, τ (t a).1 y) = ∑ a, τ (t a).1 y := fun c hc => by
    have := congrArg Subtype.val (h 0 c hc)
    simp only [Submodule.coe_sum, map_sum] at this ⊢
    exact this
  have e := compactAverage_eq_self_of_fixed hC (Submodule.sum_mem _ fun a _ => invariant_smoothVectors τ (t a).1 y hy) f
  rw [map_sum] at e
  simp only [av_apply_of_mem hC hy (t _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast l.succ_ne_zero), one_smul]
theorem compactAverage_mem (hy : y ∈ SmV τ) (h : ∀ c ∈ C, τ c y ∈ A) : av τ hC y ∈ A := by
  obtain ⟨l, t, e⟩ := exists_compactAverage_eq_finite_average hC hy
  rw [e]; exact A.smul_mem _ (A.sum_mem fun a _ => h _ (t a).2)
theorem compactAverage_sub_mem (hy : y ∈ SmV τ) (h : ∀ c ∈ C, τ c y - y ∈ A) : av τ hC y - y ∈ A := by
  obtain ⟨l, t, e⟩ := exists_compactAverage_eq_finite_average hC hy
  have : av τ hC y - y = ((l + 1 : ℕ) : ℂ)⁻¹ • ∑ a, (τ (t a).1 y - y) := by
    rw [e, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast l.succ_ne_zero), one_smul]
  rw [this]; exact A.smul_mem _ (A.sum_mem fun a _ => h _ (t a).2)
def LinOn (A : Submodule ℂ X) (D : X → X') : Prop := (∀ a ∈ A, ∀ b ∈ A, D (a + b) = D a + D b) ∧ ∀ (c : ℂ), ∀ a ∈ A, D (c • a) = c • D a
theorem linOn_lin (A : Submodule ℂ X) (D : X →ₗ[ℂ] X') : LinOn A D := ⟨fun a _ b _ => map_add D a b, fun c a _ => map_smul D c a⟩
theorem LinOn.ext {D : X → X'} (h : LinOn A D) : ∃ L : X →ₗ[ℂ] X', ∀ a ∈ A, L a = D a := by
  let f : A →ₗ[ℂ] X' := ⟨⟨fun a => D a, fun a b => h.1 _ a.2 _ b.2⟩, fun c a => h.2 c _ a.2⟩
  obtain ⟨L, e⟩ := LinearMap.exists_extend f
  exact ⟨L, fun a ha => LinearMap.congr_fun e ⟨a, ha⟩⟩
theorem map_compactAverage_of_compatible {D : X → X'} (hD : LinOn A D) (hA : ∀ c ∈ C, ∀ a ∈ A, τ c a ∈ A) (hs : A ≤ SmV τ) (hs' : ∀ a ∈ A, D a ∈ SmV τ')
    (h1 : ∀ c ∈ C, ∃ c' ∈ C', ∀ a ∈ A, D (τ c a) = τ' c' (D a)) (h2 : ∀ c' ∈ C', ∃ c ∈ C, ∀ a ∈ A, D (τ c a) = τ' c' (D a))
    (hy : y ∈ A) : D (av τ hC y) = av τ' hC' (D y) := by
  obtain ⟨L, hL⟩ := hD.ext
  have m : av τ hC y ∈ A := compactAverage_mem hC (hs hy) fun c hc => hA c hc y hy
  rw [← compactAverage_eq_self_of_fixed hC' (hs' _ m) fun c' hc' => by
    obtain ⟨c, hc, e⟩ := h2 c' hc'
    rw [← e _ m, apply_av_of_mem hC y hc], ← sub_eq_zero, ← hL _ m, ← hL _ hy, ← map_sub, ← map_sub]
  refine compactAverage_sub_mem (A := LinearMap.ker (av τ' hC' ∘ₗ L)) hC (hs hy) fun c hc => ?_
  obtain ⟨c', hc', e⟩ := h1 c hc
  rw [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_sub, hL _ hy, hL _ (hA c hc y hy), e y hy, av_apply_of_mem hC' (hs' y hy) hc', sub_self]
theorem map_compactAverage_of_equivariant {τ' : Representation ℂ G X'} {D : X → X'} (hD : LinOn A D) (hA : ∀ c ∈ C, ∀ a ∈ A, τ c a ∈ A) (hs : A ≤ SmV τ)
    (hs' : ∀ a ∈ A, D a ∈ SmV τ') (h : ∀ c ∈ C, ∀ a ∈ A, D (τ c a) = τ' c (D a)) (hy : y ∈ A) :
    D (av τ hC y) = av τ' hC (D y) :=
  map_compactAverage_of_compatible hC hC hD hA hs hs' (fun c hc => ⟨c, hc, h c hc⟩) (fun c hc => ⟨c, hc, h c hc⟩) hy
end FontaineMazurTheory.CompactSubgroupAverage
