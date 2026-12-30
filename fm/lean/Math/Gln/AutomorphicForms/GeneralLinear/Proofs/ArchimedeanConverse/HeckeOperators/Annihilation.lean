import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.HeckeOperators.StableClass
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.IteratedAnnihilation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOperatorAnnihilation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.AnnihilationStep (PairingShiftProperty abs fo l2_prod l2_sum sq_pow)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem lin {U : Set (Pl k)} {φ : G k m → ℂ} (cφ : Continuous φ) (bφ : ∃ C, ∀ h, ‖φ h‖ ≤ C) {σ : Type} (s : Finset σ) (c : σ → ℂ)
    (Gs : σ → G k m → ℂ) (hG : ∀ n ∈ s, HeckeStableClass U (Gs n)) (a b : ℝ) :
    bd (fun h => (∑ n ∈ s, c n * Gs n h) * φ h) a b = ∑ n ∈ s, c n * bd (fun h => Gs n h * φ h) a b := by
  obtain ⟨C, hC⟩ := bφ
  unfold bd
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun n _ => integral_const_mul _ _
  · intro n hn
    exact (Integrable.mul_bdd (c := C) ((hG n hn).l a b) cφ.aestronglyMeasurable (.of_forall hC)).const_mul _

theorem step (kit : St_base) (hcos : SymmetricFunctions.St_cos) (hR : St_right) (hT : St_trans) (U : Set (Pl k))
    {u : Pl k} (hu : u ∈ U) (hq0 : 0 < q u) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {i : ℕ} (hi : i ≤ m) {φ : G k m → ℂ}
    (cφ : Continuous φ) (qφ : IsInvariantRationalUnipotentFromRow m φ) (bφ : ∃ C, ∀ h, ‖φ h‖ ≤ C) {β : Multiset ℂ} (hS : Sat u φ β) (F : G k m → ℂ) (hF : HeckeStableClass U F) :
    HeckeStableClass U (eH u ϖ i F) ∧ ∀ a b, bd (fun h => eH u ϖ i F h * φ h) a b =
      (√(q u) ^ i : ℂ)⁻¹ * β.esymm i * bd (fun h => F h * φ h) (a + i * Real.log (q u)) (b + i * Real.log (q u)) := by
  obtain ⟨fi, P⟩ := pairing_band_hecke_eq_esymm_mul kit hcos hR hT u ϖ i F φ β hϖ hi ⟨hF.c, hF.q, hF.K u hu⟩ hF.l cφ qφ bφ hS
  refine ⟨cl_smul (heckeStableClass_hecke kit hR hT hF hu _ fi) _, fun a b => ?_⟩
  have e2 : bd (fun h => eH u ϖ i F h * φ h) a b = ((√(q u) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ *
      bd (fun h => hecke u (blockScalarDiagonal i ϖ)⁻¹ F h * φ h) a b := by
    unfold bd eH
    simp only [mul_assoc]
    exact integral_const_mul _ _
  rw [e2, P]
  have hq : (√(q u) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq0).ne'
  push_cast
  rw [pow_add]
  field_simp

theorem main : ConverseTheoremPreliminaries.St_base → SymmetricFunctions.St_cos → ReductionTheory.St_right → ReductionTheory.St_trans → GodementJacquet.BandVolumeFinite → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → EigenvectorFromZeros.HeckeSumPairingEigenvalue → HeckePolynomialKillsBandIntegrals := by
  intro kit hcos hR hT _ _ _ k _ _ _ _ m S u u' ϖ ϖ' p f f' P d D v β β' _ W cD qD lD KD KD' cv bv qv hS hS' _ _
  obtain ⟨hp, _, _, hq, hq'⟩ := W.q
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : ∀ {w : Pl k} {e : ℕ}, q w = (p : ℝ) ^ e → Real.log (q w) = e * Real.log p := fun h => by rw [h, Real.log_pow]
  have hD : HeckeStableClass ({u, u'} : Set (Pl k)) D := ⟨cD, qD, lD, by rintro w (rfl | rfl); exacts [KD, KD']⟩
  have st : PairingShiftProperty (Sum.elim (fun i : Fin m => eH u ϖ (i.val + 1)) fun i : Fin m => eH u' ϖ' (i.val + 1)) (HeckeStableClass ({u, u'} : Set (Pl k)))
      (fun G a b => bd (fun h => G h * v h) a b) (Sum.elim (fun i : Fin m => (i.val + 1) * f) fun i : Fin m => (i.val + 1) * f')
      (Sum.elim (fun i : Fin m => β.esymm (i.val + 1)) fun i : Fin m => β'.esymm (i.val + 1)) ((√(p : ℝ) : ℝ) : ℂ)⁻¹ (Real.log p) := by
    rintro (i | i) G hG
    · have := step kit hcos hR hT {u, u'} (Or.inl rfl) (by rw [hq]; positivity) W.unif.1 (Nat.succ_le_of_lt i.isLt) cv qv bv hS G hG
      refine ⟨this.1, fun a b => ?_⟩
      have e := this.2 a b
      rw [sq_pow hq, hl hq] at e
      simp only [Sum.elim_inl, inv_pow]
      rw [e]; push_cast; simp only [mul_assoc]
    · have := step kit hcos hR hT {u, u'} (Or.inr rfl) (by rw [hq']; positivity) W.unif.2 (Nat.succ_le_of_lt i.isLt) cv qv bv hS' G hG
      refine ⟨this.1, fun a b => ?_⟩
      have e := this.2 a b
      rw [sq_pow hq', hl hq'] at e
      simp only [Sum.elim_inr, inv_pow]
      rw [e]; push_cast; simp only [mul_assoc]
  have cl : HeckeStableClass ({u, u'} : Set (Pl k)) (oH u u' ϖ ϖ' P D) :=
    cl_sum P.support _ fun n _ => cl_smul (fo st n D hD (L2 m)).1 (P.coeff n)
  refine ⟨cl.c, cl.q, cl.l, fun a b => ?_⟩
  have := abs st (L2 m) (l2_prod m) (l2_sum m) (fun s c Gs hG a b => lin cv bv s c Gs hG a b) P d W.hom D hD a b
  rw [inv_pow] at this
  exact this

end GeneralLinearForms.Proofs₂.HeckeOperatorAnnihilation
