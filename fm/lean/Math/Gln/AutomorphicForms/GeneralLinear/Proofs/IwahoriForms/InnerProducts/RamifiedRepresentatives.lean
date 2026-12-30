import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.DeepIwahoriSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Iwasawa.CompactSets
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.CompactBoxes
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.LogNorm
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RamifiedCosetRepresentatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.IwahoriForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey (IwahoriCarrier isCompact_maximalCompact₁₀)
open GeneralLinearForms.Proofs₂.PureFormTranslates (stab)
open GeneralLinearForms.Proofs₂.BigCellSupportInduction (kl_nhd)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem chi_norm (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} (hCh : IsUnitaryCharactersOfLevel v t ξ) (κ : DeepIwahoriSubgroup Bs C v t hCh.2.1) :
    ((chi Bs C hCh κ : ℂˣ) : ℂ) * conj ((chi Bs C hCh κ : ℂˣ) : ℂ) = 1 := by
  have h1 : ‖((chi Bs C hCh κ : ℂˣ) : ℂ)‖ = 1 := by
    show ‖((∏ a : Fin n, ξ a (dd κ.1 a) : ℂˣ) : ℂ)‖ = 1
    rw [Units.coe_prod, norm_prod]
    refine Finset.prod_eq_one fun a _ => hCh.2.2.2 a _ ?_
    rw [diagonalEntryUnit_val Bs C (mem_IwS_of_mem_ItS hCh.2.1 κ.2), dg1 Bs C (mem_IwS_of_mem_ItS hCh.2.1 κ.2)]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp

theorem rep (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hO : OmApi k n) {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} (hCh : IsUnitaryCharactersOfLevel v t ξ) (x : G k n → ℂ)
    (t' : v.adicCompletion k) (ht' : t' ≠ 0) (hL : HasLevelAlong v (finitePlaceEmbedding v) t' x) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (τ : ι → GL (Fin n) (v.adicCompletion k)) (d : ι → Fin n → (v.adicCompletion k)ˣ),
    (∀ c, τ c ∈ KO v n ∧ (∀ a, (τ c).val a a = d c a ∧ ‖(d c a).val‖ = 1) ∧ ∀ a b, b < a → ‖(τ c).val a b‖ ≤ ‖t‖) ∧
    IwX v t ξ fun g => ∑ c, conj ((∏ a : Fin n, ξ a (d c a) : ℂˣ) : ℂ) * x (g * finitePlaceEmbedding v (τ c)) := by
  have ht1 := hCh.2.1
  have hsub : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, κ ∈ ItS v n t := fun κ hκ => ⟨hκ.1, fun a b hab => by
    have := hκ.2 a b
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero] at this⟩
  have hIo : IsOpen ((DeepIwahoriSubgroup Bs C v t ht1 : Subgroup _) : Set (GL (Fin n) (v.adicCompletion k))) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (kl_nhd Bs t hCh.1) hsub)
  have hIc : IsCompact ((DeepIwahoriSubgroup Bs C v t ht1 : Subgroup _) : Set (GL (Fin n) (v.adicCompletion k))) :=
    (isCompact_maximalCompact₁₀ C hO v).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hIo) fun κ hκ => hκ.1
  have : CompactSpace (DeepIwahoriSubgroup Bs C v t ht1) := isCompact_iff_compactSpace.1 hIc
  have hSo : IsOpen ((stab v x : Subgroup _) : Set (GL (Fin n) (v.adicCompletion k))) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (kl_nhd Bs t' ht') fun κ hκ g => hL κ hκ g)
  have hKo : IsOpen (((chi Bs C hCh).ker : Subgroup _) : Set (DeepIwahoriSubgroup Bs C v t ht1)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (kl_nhd Bs t hCh.1)) fun κ hκ => ?_)
    show (∏ a : Fin n, ξ a (dd κ.1 a) : ℂˣ) = 1
    refine Finset.prod_eq_one fun a _ => hCh.2.2.1 a _ ?_
    have := (show κ.1 ∈ PrincipalCongruenceSubgroup₉ v n t from hκ).2 a a
    rwa [Matrix.sub_apply, Matrix.one_apply_eq, ← diagonalEntryUnit_val Bs C (mem_IwS_of_mem_ItS ht1 κ.2)] at this
  obtain ⟨N, hN⟩ : ∃ N : Subgroup (DeepIwahoriSubgroup Bs C v t ht1), N = (stab v x).subgroupOf (DeepIwahoriSubgroup Bs C v t ht1) ⊓ (chi Bs C hCh).ker := ⟨_, rfl⟩
  have hNo : IsOpen (N : Set (DeepIwahoriSubgroup Bs C v t ht1)) := by
    rw [hN, Subgroup.coe_inf]; exact (hSo.preimage continuous_subtype_val).inter hKo
  have hfin : Finite (DeepIwahoriSubgroup Bs C v t ht1 ⧸ N) := Subgroup.quotient_finite_of_isOpen _ hNo
  refine ⟨DeepIwahoriSubgroup Bs C v t ht1 ⧸ N, Fintype.ofFinite _, ⟨((1 : DeepIwahoriSubgroup Bs C v t ht1) : _ ⧸ _)⟩, fun c => (c.out : DeepIwahoriSubgroup Bs C v t ht1).1,
    fun c => dd (c.out : DeepIwahoriSubgroup Bs C v t ht1).1, fun c => ⟨(c.out : DeepIwahoriSubgroup Bs C v t ht1).2.1, fun a => ?_, (c.out : DeepIwahoriSubgroup Bs C v t ht1).2.2⟩, fun κ₀ hκ₀ d hd hl y => ?_⟩
  · have h := diagonalEntryUnit_val Bs C (mem_IwS_of_mem_ItS ht1 (c.out : DeepIwahoriSubgroup Bs C v t ht1).2) a
    exact ⟨h.symm, by rw [h, dg1 Bs C (mem_IwS_of_mem_ItS ht1 (c.out : DeepIwahoriSubgroup Bs C v t ht1).2)]⟩
  letI := Fintype.ofFinite (DeepIwahoriSubgroup Bs C v t ht1 ⧸ N)
  obtain ⟨m, hm⟩ : ∃ m : DeepIwahoriSubgroup Bs C v t ht1, m.1 = κ₀ := ⟨⟨κ₀, hκ₀, hl⟩, rfl⟩
  have hd' : (∏ a : Fin n, ξ a (d a) : ℂˣ) = chi Bs C hCh m := by
    refine Finset.prod_congr rfl fun a _ => ?_
    congr 1
    exact Units.ext (by rw [diagonalEntryUnit_val Bs C (mem_IwS_of_mem_ItS ht1 m.2), hm, hd])
  rw [hd']
  show ∑ c : DeepIwahoriSubgroup Bs C v t ht1 ⧸ N, conj ((chi Bs C hCh c.out : ℂˣ) : ℂ) * x (y * finitePlaceEmbedding v κ₀ * finitePlaceEmbedding v (c.out : DeepIwahoriSubgroup Bs C v t ht1).1) =
    ((chi Bs C hCh m : ℂˣ) : ℂ) * ∑ c : DeepIwahoriSubgroup Bs C v t ht1 ⧸ N, conj ((chi Bs C hCh c.out : ℂˣ) : ℂ) * x (y * finitePlaceEmbedding v (c.out : DeepIwahoriSubgroup Bs C v t ht1).1)
  rw [← Equiv.sum_comp (MulAction.toPerm m) fun c : DeepIwahoriSubgroup Bs C v t ht1 ⧸ N => conj ((chi Bs C hCh c.out : ℂˣ) : ℂ) * x (y * finitePlaceEmbedding v (c.out : DeepIwahoriSubgroup Bs C v t ht1).1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul N (m * c.out)
  have e1 : MulAction.toPerm m c = ((m * c.out : DeepIwahoriSubgroup Bs C v t ht1) : _ ⧸ N) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  have hνN : ν.1 ∈ (stab v x).subgroupOf (DeepIwahoriSubgroup Bs C v t ht1) ⊓ (chi Bs C hCh).ker := hN ▸ ν.2
  have hν' : ∀ g, x (g * finitePlaceEmbedding v ν.1.1) = x g := hνN.1
  have hν2 : chi Bs C hCh ν.1 = 1 := hνN.2
  rw [e1, hν, map_mul, map_mul, hν2, mul_one]
  have e2 : x (y * finitePlaceEmbedding v ((m * c.out * ν.1 : DeepIwahoriSubgroup Bs C v t ht1)).1) = x (y * finitePlaceEmbedding v κ₀ * finitePlaceEmbedding v (c.out : DeepIwahoriSubgroup Bs C v t ht1).1) := by
    show x (y * finitePlaceEmbedding v (m.1 * (c.out : DeepIwahoriSubgroup Bs C v t ht1).1 * ν.1.1)) = _
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, hν', hm]
  rw [e2, Units.val_mul, map_mul, ← mul_assoc, ← mul_assoc, chi_norm, one_mul]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → IwahoriForms.ExistsCharacterAveragingFamily := by
  intro hq1 _ _ hb hc _ _ _ hmat _ _ _ _ _ _ _ _ _ _ _ _ _ k _ _ v n t ξ x t' hCh ht' hL
  exact rep (hb k) (hc k n) (GeneralLinearForms.Proofs₂.IwasawaCompactSets.main hb (GeneralLinearForms.Proofs₂.AdeleCompactBoxes.main hb) hc (GeneralLinearForms.Proofs₂.IdeleLogNorm.main hq1 hb) hmat k n) hCh x t' ht' hL

end GeneralLinearForms.Proofs₂.RamifiedCosetRepresentatives
