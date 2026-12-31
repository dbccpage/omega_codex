import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.CuspidalVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.CongruenceCorrection
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.RightTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.MirabolicDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.TranslateFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.InnerProductTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspidalLevelSubspace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ClosurePreservation (comm)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_mono)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem lvN (Bs : AdeleComponentProperties k) (M : (Ad k)ˣ) : ∃ N : (Ad k)ˣ, IsModulus₂ Set.univ N ∧ ∀ v, ‖pv v N.val‖ ≤ ‖pv v M.val‖ := by
  have hf : {v : Pl k | ¬ ‖pv v M.val‖ = 1}.Finite := GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation.norm_unit_ae Bs M
  have hpos : ∀ v : Pl k, 0 < ‖pv v M.val‖ := fun v => norm_pos_iff.2 (M.isUnit.map (pv v)).ne_zero
  obtain ⟨ε, hε, hle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ hf.toFinset, ε ≤ ‖pv v M.val‖ := by
    by_cases hne : hf.toFinset.Nonempty
    · obtain ⟨v₀, _, h⟩ := Finset.exists_min_image hf.toFinset (fun v => ‖pv v M.val‖) hne
      exact ⟨_, hpos v₀, h⟩
    · exact ⟨1, one_pos, fun v hv => absurd ⟨v, hv⟩ hne⟩
  obtain ⟨N, hN, hN2⟩ := GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.exists_modulus_norm_le Bs hf.toFinset ε hε
  refine ⟨N, ⟨hN.1, hN.2.1, fun v hv => absurd (Set.mem_univ v) hv⟩, fun v => ?_⟩
  by_cases hv : v ∈ hf.toFinset
  · exact (hN2 v hv).trans (hle v hv)
  · rw [hN.2.2 v (fun h => hv (Finset.mem_coe.1 h))]
    have : ‖pv v M.val‖ = 1 := by
      by_contra h; exact hv (hf.mem_toFinset.2 h)
    rw [this]

theorem sat_swap {u : Pl k} {φ₀ v : G k n → ℂ} {a β : Multiset ℂ} (h0 : φ₀ ≠ 0) (ha : Sat u φ₀ a) (hβ : Sat u φ₀ β)
    (hv : Sat u v β) : Sat u v a := by
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h0
  refine ⟨ha.1, hv.2.1, fun ϖ hϖ i hi g => ?_⟩
  rw [hv.2.2 ϖ hϖ i hi g]
  have := (ha.2.2 ϖ hϖ i hi g₀).symm.trans (hβ.2.2 ϖ hϖ i hi g₀)
  rw [mul_right_cancel₀ hg this]

theorem invariant_maximalCompact_of_level (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} {u : Pl k} (hu : ‖pv u M.val‖ = 1) {v : G k n → ℂ}
    (h : Lev Set.univ M v) : ∀ x ∈ KO u n, ∀ g, v (g * finitePlaceEmbedding u x) = v g := by
  intro x hx g
  obtain ⟨j1, j2, j3⟩ := C.jF u x
  refine h _ g (GeneralLinearForms.Proofs₂.TestMeasureVanishing.near_mk _ _ _ j1 fun w => ?_)
  by_cases hw : w = u
  · subst hw
    refine Or.inr ⟨Set.mem_univ _, by rw [j2]; exact hx, fun a b => ?_⟩
    rw [j2, hu]; exact GeneralLinearForms.Proofs₂.LevelAveraging.norm_sub_one_le_of_mem_maximalCompact₂ Bs C w x hx a b
  · exact Or.inl (j3 w hw)

theorem lev_tr (hc : St_cmp) {S : Set (Pl k)} {M : (Ad k)ˣ} {φ : G k n → ℂ} (h : Lev S M φ) (x : GL (Fin n) (EE k)) :
    Lev S M fun g => φ (g * jE x) := by
  intro y g hy
  show φ (g * y * jE x) = φ (g * jE x)
  rw [mul_assoc, comm hc (Or.inl (archComponent_eq_one_of_near_zero₃ hy)) (fun v => Or.inr (((hc k n).jE x).2 v)), ← mul_assoc, h y _ hy]

theorem cl_tr (hc : St_cmp) {f : Form k} {φ : G k f.n → ℂ} (h : InCuspidalClass f φ) (x : GL (Fin f.n) (EE k)) :
    InCuspidalClass f fun g => φ (g * jE x) := by
  obtain ⟨hφ, hS, M, hM, hL⟩ := h
  obtain ⟨C, hC⟩ := hφ.bdd
  refine ⟨⟨hφ.cont.comp (continuous_id.mul continuous_const), fun γ g => ?_, fun z => ?_, ⟨C, fun g => hC _⟩,
    fun i h0 hi μ _ D hD g => ?_, fun e => hφ.ne (funext fun g => ?_)⟩, ?_, M, hM, lev_tr hc hL x⟩
  · show φ (_ * g * jE x) = φ (g * jE x)
    rw [mul_assoc]; exact hφ.inv γ _
  · obtain ⟨c, hc'⟩ := hφ.cen z
    exact ⟨c, fun g => by show φ (_ * g * jE x) = _; rw [mul_assoc]; exact hc' _⟩
  · simpa only [mul_assoc] using hφ.cusp i h0 hi μ D hD (g * jE x)
  · have := congrFun e (g * (jE x)⁻¹)
    simpa using this
  · exact hS.mono fun u ⟨a, h1, h2⟩ => ⟨a, h1, GeneralLinearForms.Proofs₂.CuspFormAdmissibility₂.sat_tr (hc k f.n) u (jE x) (((hc k f.n).jE x).2 u) φ a h2⟩

end GeneralLinearForms.Proofs₂.CuspidalLevelSubspace
