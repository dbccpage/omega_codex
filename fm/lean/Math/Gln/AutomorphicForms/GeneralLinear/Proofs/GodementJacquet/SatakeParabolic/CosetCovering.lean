import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SatakeParabolic.UnipotentRadical
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.SphericalUniqueness.PermutationMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.HeckeCosets
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.Commutativity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SatakeParabolic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.HeckeDoubleCosetCommutation

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n i l : ℕ}

def dI (ϖ : (v.adicCompletion k)ˣ) (I : Finset (Fin n)) : GL (Fin n) (v.adicCompletion k) := dg fun j => if j ∈ I then ϖ else 1

theorem dI_eq_dg_zpow_ite (ϖ : (v.adicCompletion k)ˣ) (I : Finset (Fin n)) : dI ϖ I = dg fun j => ϖ ^ (if j ∈ I then 1 else 0 : ℤ) := by
  unfold dI; congr 1; ext j; split_ifs <;> simp

theorem dI_inv_eq_dg (ϖ : (v.adicCompletion k)ˣ) (I : Finset (Fin n)) : (dI ϖ I)⁻¹ = dg fun j => ϖ ^ (-(if j ∈ I then 1 else 0) : ℤ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [dI_eq_dg_zpow_ite, ← ((GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main _ n).dg).1]
  apply Units.ext
  ext a b
  simp [dg, Matrix.diagonal_apply, Matrix.one_apply]

theorem mem_orb (hq : 0 < q v) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (I : Finset (Fin n)) :
    ((dI ϖ I : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n) ∈ O (KO v n) (blockScalarDiagonal I.card ϖ) := by
  obtain ⟨U, hU, hb⟩ := GeneralLinearForms.Proofs₂.SymmetricHeckeCosets.main k v n I.card ϖ hϖ (by simpa using I.card_le_univ)
  have hne : (U I).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < ((U I).card : ℝ) := by rw [(hU I).1]; exact pow_pos hq _
    exact_mod_cast this
  obtain ⟨u, hu⟩ := hne
  have hm := hb.mapsTo (show (I, u) ∈ {x : Finset (Fin n) × GL (Fin n) (v.adicCompletion k) |
    x.1.card = I.card ∧ x.2 ∈ U x.1} from ⟨rfl, hu⟩)
  have := O_mul (KO v n) hm ((KO v n).inv_mem ((hU I).2 u hu).1) (KO v n).one_mem
  simpa [dI] using this

theorem eq_of_mul_dI_coset_eq_via_iwasawa (hiwa : SymmetricFunctions.LocalIwasawaDecomposition₃) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {u u' : GL (Fin n) (v.adicCompletion k)} (hu : Uni u)
    (hu' : Uni u') {I I' : Finset (Fin n)}
    (h : ((u * dI ϖ I : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n) = ((u' * dI ϖ I' : GL (Fin n) _) : _ ⧸ KO v n)) : I = I' := by
  rw [QuotientGroup.eq] at h
  have hun := (hiwa k v n ϖ hϖ (u' * dI ϖ I')).unique
    (y₁ := fun j => if j ∈ I then 1 else 0) (y₂ := fun j => if j ∈ I' then 1 else 0)
    ⟨u, _, hu, h, by rw [← dI_eq_dg_zpow_ite]; group⟩ ⟨u', 1, hu', (KO v n).one_mem, by rw [← dI_eq_dg_zpow_ite, mul_one]⟩
  ext j
  have := congrFun hun j
  by_cases h1 : j ∈ I <;> by_cases h2 : j ∈ I' <;> simp_all

theorem orb_card (hiwa : SymmetricFunctions.LocalIwasawaDecomposition₃) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {a a' : ℕ} (ha : a ≤ n) (ha' : a' ≤ n)
    {α : GL (Fin n) (v.adicCompletion k) ⧸ KO v n} (h : α ∈ O (KO v n) (blockScalarDiagonal a ϖ)) (h' : α ∈ O (KO v n) (blockScalarDiagonal a' ϖ)) : a = a' := by
  obtain ⟨U, hU, hb⟩ := GeneralLinearForms.Proofs₂.SymmetricHeckeCosets.main k v n a ϖ hϖ ha
  obtain ⟨U', hU', hb'⟩ := GeneralLinearForms.Proofs₂.SymmetricHeckeCosets.main k v n a' ϖ hϖ ha'
  obtain ⟨⟨I, u⟩, ⟨h1, h2⟩, rfl⟩ := hb.surjOn h
  obtain ⟨⟨I', u'⟩, ⟨h1', h2'⟩, e⟩ := hb'.surjOn h'
  have := eq_of_mul_dI_coset_eq_via_iwasawa hiwa hϖ ((hU' I').2 u' h2').2 ((hU I).2 u h2).2 (I := I') (I' := I) e
  simp only at h1 h1'
  rw [← h1, ← h1', this]

def p1 (I : Finset (Fin (i + l))) : Finset (Fin i) := Finset.univ.filter fun a => Fin.castAdd l a ∈ I
def p2 (I : Finset (Fin (i + l))) : Finset (Fin l) := Finset.univ.filter fun a => Fin.natAdd i a ∈ I

theorem card_parts (I : Finset (Fin (i + l))) : (p1 I).card + (p2 I).card = I.card := by
  have h : I.card = ∑ x : Fin (i + l), if x ∈ I then 1 else 0 := by simp
  rw [h, Fin.sum_univ_add, p1, p2, Finset.card_filter, Finset.card_filter]

theorem parts_inj {I I' : Finset (Fin (i + l))} (h1 : p1 I = p1 I') (h2 : p2 I = p2 I') : I = I' := by
  ext x
  refine Fin.addCases (fun a => ?_) (fun a => ?_) x
  · have := Finset.ext_iff.1 h1 a; simpa [p1] using this
  · have := Finset.ext_iff.1 h2 a; simpa [p2] using this

theorem dI_eq_bl_dI (hbl : AllBlockMatrixIdentities) (ϖ : (v.adicCompletion k)ˣ) (I : Finset (Fin (i + l))) : dI ϖ I = bl (dI ϖ (p1 I)) (dI ϖ (p2 I)) := by
  unfold dI
  rw [(hbl _ i l).dg]
  simp [p1, p2]

theorem cov (hb : ConverseTheoremPreliminaries.St_base) (hbl : AllBlockMatrixIdentities) (ϖ : (v.adicCompletion k)ˣ) (I : Finset (Fin (i + l))) {u : GL (Fin (i + l)) (v.adicCompletion k)}
    (hu : Uni u) (huK : u ∈ KO v (i + l)) : ∃ u1 u2, Uni u1 ∧ Uni u2 ∧ u1 ∈ KO v i ∧ u2 ∈ KO v l ∧
      Rel (KO v (i + l)) (NN (hbl (v.adicCompletion k) i l)) (KO v i) (KO v l) bl ((u * dI ϖ I : GL (Fin (i + l)) _) : _ ⧸ KO v (i + l))
        ((u1 * dI ϖ (p1 I) : GL (Fin i) _) : _ ⧸ KO v i) ((u2 * dI ϖ (p2 I) : GL (Fin l) _) : _ ⧸ KO v l) := by
  obtain ⟨x, u1, u2, h1, h2, rfl⟩ := ((hbl _ i l).uni u).1 hu
  obtain ⟨k1, k2⟩ := wd hb x u1 u2 huK
  refine ⟨u1, u2, h1, h2, k1, k2, RamanujanSelberg.uni x, ⟨x, rfl⟩, _, _, rfl, rfl, ?_⟩
  rw [dI_eq_bl_dI hbl, (hbl _ i l).mul.2, mul_assoc]

end GeneralLinearForms.GodementJacquet.SatakeParabolic
