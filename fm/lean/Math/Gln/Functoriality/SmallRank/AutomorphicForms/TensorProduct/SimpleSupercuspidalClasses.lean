import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Datum
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
open NumberField IsDedekindDomain Filter Matrix MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section typ
theorem nu_one {x : Pt} {z : ℂ} (h : ((SymplecticTransfer.qv x.v : ℝ)⁻¹ : ℂ) ^ z = 1) : nu x z = 1 := by
  have hq : (0 : ℝ) < SymplecticTransfer.qv x.v := SymplecticTransfer.residueCard_pos₃ _
  have hc : (SymplecticTransfer.qv x.v : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : Complex.exp (-(Complex.log (SymplecticTransfer.qv x.v : ℂ) * z)) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hc), ← Complex.ofReal_inv, ← Complex.ofReal_log (inv_nonneg.2 hq.le),
      Real.log_inv, Complex.ofReal_neg, Complex.ofReal_log hq.le, neg_mul] at h
    exact h
  ext u
  rw [E.coe_normQuasicharacter, TensorLocalData.qq, Complex.cpow_def_of_ne_zero hc]
  have : Complex.log (SymplecticTransfer.qv x.v : ℂ) * (-(E.F.od u : ℂ) * z) = (E.F.od u : ℂ) * (-(Complex.log (SymplecticTransfer.qv x.v : ℂ) * z)) := by ring
  rw [this, Complex.exp_int_mul, e, _root_.one_zpow]
  rfl
theorem types : ExistsCuspidalNoSelfTwist := fun k _ u N hN => by
  have sf := SimpleTraceFormula.soft k N
  have lv := sf.hasCompactOpenSubgroupBasis_local
  obtain ⟨μ, uμ⟩ : ∃ μ : Measure (GLv (Fin N) u), SimpleTraceFormula.IsTwoSidedHaarMeasure μ := ⟨Measure.haar, sf.localHaarTwoSided u _ inferInstance⟩
  obtain ⟨⟨t⟩, h⟩ := SimpleTraceFormula.simpleSupercuspidal_types k u N μ hN
  obtain ⟨a, -, b⟩ := h t
  obtain ⟨ρ, g, i, -⟩ := a 1 one_ne_zero
  obtain ⟨-, sc, un, -⟩ := (b ρ g).2 1 i
  refine ⟨cl (x := ptV k u) ρ, ⟨N, ρ, sc, rfl⟩, by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV k u) g, Fintype.card_fin], fun z e => ?_⟩
  have e2 : cl (x := ptV k u) (ρ.tw z) = cl (x := ptV k u) ρ := (tw_nu (x := ptV k u) z ρ).symm.trans e
  have g1 : (ρ.tw z).Good := AutomorphicRepresentationsGL.Lc.good_tw (x := ptV k u) g z
  have i1 := Ai.simpleSupercuspidal_In_of_RIso (LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ (x := ptV k u) g1 g e2) (Ai.in_tw i z)
  have := un _ i1
  rw [mul_one, t.det] at this
  have h2 : ((SymplecticTransfer.qv u : ℝ)⁻¹ : ℂ) ^ z = 1 := by simpa using this
  exact nu_one (x := ptV k u) h2
end typ
section ps
variable {x : Pt}
theorem ps_chars {S : Multiset (Cl x)} (h : PS S) : (∀ χ ∈ S.map cc, Continuous χ) ∧ S = (S.map cc).map ch := by
  refine ⟨fun χ m => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨χ, k, rfl⟩ := exists_charClass_of_dim_eq_one (h a ha)
    rwa [centralChar_charClass k]
  · rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id S]
    refine Multiset.map_congr rfl fun a ha => ?_
    obtain ⟨χ, k, rfl⟩ := exists_charClass_of_dim_eq_one (h a ha)
    simp [centralChar_charClass k]
theorem prC_map_eq_bind_twist {S T : Multiset (Cl x)} (hT : PS T) :
    prC (S.map cc) (T.map cc) = S.bind fun c => T.map (tw (cc c)) := by
  unfold prC
  rw [Multiset.bind_map]
  refine Multiset.bind_congr fun c _ => ?_
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun b hb => ?_
  obtain ⟨χ, k, rfl⟩ := exists_charClass_of_dim_eq_one (hT b hb)
  simp [centralChar_charClass k, twist_charClass]
end ps
theorem ps_sup {k : Fld} [NumberField k] (I : In) {X Z A : Isob k} (uX : Unit X) (uZ : Unit Z) (h : IsWeakTensorProduct₂ X Z A) {v : Pl k}
    (pX : PS (isobaricSupport X v)) (pZ : PS (isobaricSupport Z v)) :
    isobaricSupport A v = (isobaricSupport X v).bind fun c => (isobaricSupport Z v).map (tw (cc c)) := by
  rw [← prC_map_eq_bind_twist pZ]
  exact sup_core I uX uZ h v (ps_chars pX).1 (ps_chars pZ).1 (ps_chars pX).2 (ps_chars pZ).2
end AutomorphicTensorProduct
