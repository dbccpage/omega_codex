import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.DualZetaIntegral.CongruenceMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.UnramifiedInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.ZonalFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelIndex₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem reps (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (l : Pl k) (t s : l.adicCompletion k) (hs0 : s ≠ 0)
    (hK : IsCompact (KO l n : Set (GL (Fin n) (l.adicCompletion k)))) :
    ∃ R : Finset (GL (Fin n) (l.adicCompletion k)), R.Nonempty ∧ (∀ r ∈ R, r ∈ PrincipalCongruenceSubgroup₉ l n t) ∧ ∀ y ∈ PrincipalCongruenceSubgroup₉ l n t, ∃! r, r ∈ R ∧ y * r⁻¹ ∈ PrincipalCongruenceSubgroup₉ l n s := by
  have hle : KlS Bs C l t ≤ KO l n := fun x hx => hx.1
  have hrel : (KlS Bs C l s).relIndex (KlS Bs C l t) ≠ 0 := fun h => congruenceSubgroup_relIndex_ne_zero Bs C l hs0 hK (Subgroup.relIndex_eq_zero_of_le_right hle h)
  have fi : ((KlS Bs C l s).subgroupOf (KlS Bs C l t)).FiniteIndex := ⟨hrel⟩
  obtain ⟨R', hc, h1⟩ := ((KlS Bs C l s).subgroupOf (KlS Bs C l t)).exists_isComplement_right 1
  have fR : Finite R' := hc.finite_right_iff.2 fi
  have fR' : R'.Finite := Set.toFinite R'
  refine ⟨fR'.toFinset.image Subtype.val, ⟨_, Finset.mem_image.2 ⟨1, fR'.mem_toFinset.2 h1, rfl⟩⟩, fun r hr => ?_, fun y hy => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hr
    exact x.2
  · obtain ⟨⟨r, hr⟩, h2, h3⟩ := (Subgroup.isComplement_iff_existsUnique_mul_inv_mem.1 hc) ⟨y, hy⟩
    refine ⟨r.val, ⟨Finset.mem_image.2 ⟨r, fR'.mem_toFinset.2 hr, rfl⟩, h2⟩, fun r' hr' => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr'.1
    have := h3 ⟨x, fR'.mem_toFinset.1 hx⟩ hr'.2
    exact congrArg (fun z : R' => (z.val.val : GL (Fin n) (l.adicCompletion k))) this

theorem step [AdeleTopologyProperties k] (C : AdelicGLComponentProperties k n) (ri : (Measure.haar : Measure (G k n)).IsMulRightInvariant) (l : Pl k) (H H₁ : Set (GL (Fin n) (l.adicCompletion k)))
    (hinv : ∀ h ∈ H, h⁻¹ ∈ H) (R : Finset (GL (Fin n) (l.adicCompletion k))) (hR0 : R.Nonempty) (hR : ∀ r ∈ R, r ∈ H)
    (hdec : ∀ y ∈ H, ∃! r, r ∈ R ∧ y * r⁻¹ ∈ H₁) (E : Set (G k n)) (hE1 : ∀ y ∈ E, gv l y ∈ H) (hE2 : ∀ y ∈ E, ∀ h ∈ H, y * finitePlaceEmbedding l h ∈ E)
    (mE : MeasurableSet {y | y ∈ E ∧ gv l y ∈ H₁}) (F : G k n → ℂ) (hF : ∀ x ∈ H, ∀ y, F (y * finitePlaceEmbedding l x) = F y) :
    ∫ y in {y | y ∈ E ∧ gv l y ∈ H₁}, F y ∂Measure.haar = ((R.card : ℝ)⁻¹ : ℝ) * ∫ y in E, F y ∂Measure.haar := by
  obtain ⟨E', hE'⟩ : ∃ E' : Set (G k n), E' = {y | y ∈ E ∧ gv l y ∈ H₁} := ⟨_, rfl⟩
  rw [← hE'] at mE ⊢
  have sub : E' ⊆ E := fun y hy => by rw [hE'] at hy; exact hy.1
  have gj : ∀ (y : G k n) (r : GL (Fin n) (l.adicCompletion k)), gv l (y * finitePlaceEmbedding l r) = gv l y * r := fun y r => by rw [map_mul, (C.jF l r).2.1]
  have cov : E = ⋃ r ∈ R, (fun y => y * finitePlaceEmbedding l r⁻¹) ⁻¹' E' := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
    constructor
    · intro hy
      obtain ⟨r, ⟨hr, h1⟩, -⟩ := hdec _ (hE1 y hy)
      exact ⟨r, hr, by rw [hE']; exact ⟨hE2 y hy _ (hinv r (hR r hr)), by rw [gj]; exact h1⟩⟩
    · rintro ⟨r, hr, h1⟩
      have := hE2 _ (sub h1) r (hR r hr)
      rwa [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
  have dis : Set.PairwiseDisjoint (R : Set (GL (Fin n) (l.adicCompletion k))) fun r => (fun y : G k n => y * finitePlaceEmbedding l r⁻¹) ⁻¹' E' := by
    intro r hr r' hr' hne
    refine Set.disjoint_left.2 fun y h1 h2 => hne ?_
    have m1 : y * finitePlaceEmbedding l r⁻¹ ∈ E' := h1
    have m2 : y * finitePlaceEmbedding l r'⁻¹ ∈ E' := h2
    have hyE : y ∈ E := by
      have := hE2 _ (sub m1) r (hR r hr)
      rwa [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    rw [hE'] at m1 m2
    have a1 := m1.2
    have a2 := m2.2
    rw [gj] at a1 a2
    exact (hdec _ (hE1 y hyE)).unique ⟨hr, a1⟩ ⟨hr', a2⟩
  have mp := fun r : GL (Fin n) (l.adicCompletion k) => measurePreserving_mul_right (Measure.haar : Measure (G k n)) (finitePlaceEmbedding l r⁻¹)
  have me := fun r : GL (Fin n) (l.adicCompletion k) => measurableEmbedding_mulRight (finitePlaceEmbedding l r⁻¹ : G k n)
  have cF : ∀ r ∈ R, (fun y => F (y * finitePlaceEmbedding l r⁻¹)) = F := fun r hr => funext fun y => hF _ (hinv r (hR r hr)) y
  have hc0 : (R.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hR0).ne'
  by_cases hi : IntegrableOn F E' Measure.haar
  · have e1 : ∀ r ∈ R, ∫ y in (fun y => y * finitePlaceEmbedding l r⁻¹) ⁻¹' E', F y ∂Measure.haar = ∫ y in E', F y ∂Measure.haar := fun r hr => by
      have := (mp r).setIntegral_preimage_emb (me r) F E'
      rwa [cF r hr] at this
    have i1 : ∀ r ∈ R, IntegrableOn F ((fun y => y * finitePlaceEmbedding l r⁻¹) ⁻¹' E') Measure.haar := fun r hr => by
      have := ((mp r).integrableOn_comp_preimage (me r) (f := F) (s := E')).2 hi
      rwa [show F ∘ (fun y => y * finitePlaceEmbedding l r⁻¹) = F from cF r hr] at this
    rw [cov, integral_biUnion_finset R (fun r _ => (me r).measurable mE) dis i1, Finset.sum_congr rfl e1, Finset.sum_const, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  · have hi2 : ¬ IntegrableOn F E Measure.haar := fun h => hi (h.mono_set sub)
    rw [integral_undef hi, integral_undef hi2, mul_zero]

end GeneralLinearForms.Proofs₂.LevelIndex₂
