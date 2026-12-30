import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.LocalAlgebra
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.LocalDataStatements
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.LocalPadding
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeilCharactersSupports
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.S.TripleLFunctionLocal
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
section loc
variable {x : Pt} {ψ : AddChar x.K Circle} {a b : Cl x} {S T : Multiset (Cl x)}
theorem lp_nz (G : GoodPsi x ψ) (ha : 0 < dm a) (hb : 0 < dm b) (ga : IsGenericClass ψ a) (gb : IsGenericClass ψ b) {M M'} (h : IsUnlinkedSegmentProduct a M) (h' : IsUnlinkedSegmentProduct b M')
    (e : ∀ p ∈ M, nx p.1 = 0) (e' : ∀ p ∈ M', nx p.1 = 0) {s : ℂ} (hs : 0 < s.re) : evq x.v (InverseLocalLPolynomial ψ a b) s ≠ 0 := fun z => by
  have r := (rootMultiplicity_pos (AutomorphicTensorProduct.TensorLocalData.lp_ne G ha hb ga gb)).2 z
  rw [segmentPairLFactors_holds x ψ a b M M' G ha hb ga gb h h' s] at r
  refine r.ne' (Multiset.sum_eq_zero fun _ m => ?_)
  obtain ⟨p, mp, rfl⟩ := Multiset.mem_map.1 m
  refine Multiset.sum_eq_zero fun _ m => ?_
  obtain ⟨q, mq, rfl⟩ := Multiset.mem_map.1 m
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [twistDualCount_singleton, if_neg]
  intro E
  have := congrArg nx E
  rw [BaseChangeAndInduction.Cv.exponent_twist_nu (h.cu p mp), nx_thc_eq_neg (h'.cu q mq), e p mp, e' q mq] at this
  have i1 : (i : ℝ) ≤ p.2 := by exact_mod_cast (by have := Finset.mem_range.1 hi; omega : i ≤ p.2)
  have i2 : (i : ℝ) ≤ q.2 := by exact_mod_cast (by have := Finset.mem_range.1 hi; omega : i ≤ q.2)
  simp at this
  linarith
theorem evq_ne_zero_of_re_pos (G : GoodPsi x ψ) {P Pd ε} (d : BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b P Pd ε) {M M'} (h : IsUnlinkedSegmentProduct a M) (h' : IsUnlinkedSegmentProduct b M')
    (e : ∀ p ∈ M, AutomorphicTensorProduct.Ex p.1 0) (e' : ∀ p ∈ M', AutomorphicTensorProduct.Ex p.1 0) {s : ℂ} (hs : 0 < s.re) : evq x.v P s ≠ 0 ∧ evq x.v Pd s ≠ 0 := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := d.pos
  have n1 : ∀ p ∈ M, nx p.1 = 0 := fun p m => (e p m).nx (h.cu p m).pos
  have n2 : ∀ p ∈ M', nx p.1 = 0 := fun p m => (e' p m).nx (h'.cu p m).pos
  rw [← AutomorphicTensorProduct.TensorLocalData.lp_eq G d, ← lp_dual G d]
  refine ⟨lp_nz G a1 b1 a2 b2 h h' n1 n2 hs, lp_nz G (by rwa [rank_classDual]) (by rwa [rank_classDual]) (a2.dualClass_generic G) (b2.dualClass_generic G) (h.isUnlinkedSegmentProduct_dual_class a1) (h'.isUnlinkedSegmentProduct_dual_class b1) ?_ ?_ hs⟩
  · exact Multiset.forall_mem_map_iff.2 fun p m => by rw [nx_thc_eq_neg (h.cu p m), n1 p m, neg_zero]
  · exact Multiset.forall_mem_map_iff.2 fun p m => by rw [nx_thc_eq_neg (h'.cu p m), n2 p m, neg_zero]
theorem ord_mono {q c : ℂ} (q0 : q ≠ 0) (c0 : c ≠ 0) (j s : ℂ) : meromorphicOrderAt (fun s => c * q ^ (-(j * s))) s = 0 := by
  have d : Differentiable ℂ fun s => c * q ^ (-(j * s)) :=
    (Differentiable.const_cpow (by fun_prop) (.inl q0)).const_mul c
  rw [(d.analyticAt s).meromorphicOrderAt_eq, (d.analyticAt s).analyticOrderAt_eq_zero.2]
  · rfl
  · exact mul_ne_zero c0 fun h => q0 ((Complex.cpow_eq_zero_iff _ _).1 h).1
theorem ff0 (G : GoodPsi x ψ) (c : AllCuspidal S) (c' : AllCuspidal T) {z₁ z₂ C : ℂ} {j : ℤ} (C0 : C ≠ 0)
    (e : MeromorphicEq (fun s => multisetGammaFactor S T ψ (s + z₁) * multisetGammaFactor S T ψ (s + z₂)) fun s => C * (SymplecticTransfer.qv x.v : ℂ) ^ (-(j * s))) (s) : FF S T s = 0 := by
  have c1 := c.tw (nu_cont (x := x) z₁)
  have c2 := c.tw (nu_cont (x := x) z₂)
  obtain ⟨o, B, -⟩ := divLoc x ψ _ T G (c1.add c2) c'
  rw [multisetGamma_add_left, multisetGamma_twist_absValuePow G z₁ c c', multisetGamma_twist_absValuePow G z₂ c c'] at o
  have := eq_of_sub_shift_eq_of_bounded_support (g := fun _ => 0) B ⟨0, by simp⟩ fun s => by
    have := o s
    rw [e.order, ord_mono (BaseChangeAndInduction.SupportCharacterSeparation.qne _) C0] at this
    simpa using (WithTop.coe_eq_zero.1 this.symm)
  have := congrFun this (s - z₁)
  rw [twistDualCount_add_left, twistDualCount_map_twist_nu, sub_add_cancel] at this
  omega
theorem gamma_halfShift_monomialEquality (G : GoodPsi x ψ) (c : AllCuspidal S) (c' : AllCuspidal T) (h : ∀ s, FF S T s = 0) (z : ℂ) :
    MeromorphicEq (fun s => multisetGammaFactor S T ψ (s + (z + 1 / 2)) * multisetGammaFactor S T ψ (s + (z - 1 / 2))) fun s => multisetGammaFactor S T ψ (s + z) * multisetGammaFactor S T ψ (s + z) := by
  obtain ⟨f, C, -, e⟩ := (divLoc x ψ S T G c c').2.2.1 h
  refine ((e.shift _).mul (e.shift _)).trans ((MeromorphicEq.of_eq fun s => ?_).trans ((e.shift z).mul (e.shift z)).symm)
  have q := BaseChangeAndInduction.SupportCharacterSeparation.qne x.v
  rw [mul_mul_mul_comm, mul_mul_mul_comm C _ C, ← Complex.cpow_add _ _ q, ← Complex.cpow_add _ _ q]
  congr 2
  ring
end loc
variable {k : Fld} [NumberField k]
theorem cuspidalSupport_tensor₂ (Z : SupercuspidalCorrespondenceExists) (gl : Glob) (t3 : TotallyRealFunctoriality.T3F) (tr : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) {X Y B : Isob k} (uX : AutomorphicTensorProduct.Unit X) (uY : AutomorphicTensorProduct.Unit Y) (w : IsWeakTensorProduct₂ X Y B)
    (v : AutomorphicTensorProduct.Pl k) {z₁ z₂ : ℂ} (e : isobaricSupport X v = {ch (nu _ z₁), ch (nu _ z₂)}) :
    isobaricSupport B v = (isobaricSupport Y v).map (tw (nu _ z₁)) + (isobaricSupport Y v).map (tw (nu _ z₂)) := by
  have h := (t3 (ptV k v) X Y B tr uX uY w).1
  have r : ∀ A : Isob k, LocalLanglandsCorrespondence.wI (ptV k v) A = LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum (ptV k v) (isobaricSupport A v) := fun A =>
    LocalLanglandsCorrespondence.rect.isobaricChar_eq_sum_isobaricSupport Z gl (LocalLanglandsCorrespondence.recS LocalLanglandsCorrespondence.galA) (ptV k v) A
  obtain ⟨s, hs⟩ := Z (ptV k v)
  have cY := BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl Y v
  refine CMBaseChange.weilCharacter_injective LocalLanglandsCorrespondence.galA Z (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl B v) ((cY.tw (nu_cont z₁)).add (cY.tw (nu_cont z₂))) ?_
  rw [← r, h, r, r, e]
  have a : ∀ S T : Multiset (Cl (ptV k v)), LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum _ (S + T) = LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum _ S + LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum _ T := fun S T => by simp [LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum]
  rw [a, LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.W_tw Z hs cY (nu_cont z₁), LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.W_tw Z hs cY (nu_cont z₂)]
  have b : LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum _ ({ch (nu _ z₁), ch (nu _ z₂)} : Multiset (Cl (ptV k v))) = chQ (ptV k v) (nu _ z₁) + chQ (ptV k v) (nu _ z₂) := by
    simp [LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum, LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs (nu_cont z₁), LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs (nu_cont z₂)]
  rw [b]
  ring
theorem exists_FF_ne_zero_of_du (gl : Glob) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {ρ : Cusp k (Fin n)} {τ : Cusp k (Fin m)} (u : AutomorphicTensorProduct.Pl k) {t : ℝ}
    (h : RankinSelbergTheory.Du ρ τ t) : ∃ s, FF (supp (localComponentClass ρ u)) (supp (localComponentClass τ u)) s ≠ 0 := by
  obtain ⟨e, d⟩ := h
  subst e
  have d' : τ.twAbs (t * Complex.I) = ρ.dual := d
  obtain ⟨-, -, -, d1, -, e1, -⟩ := gl k n ρ u hn
  obtain ⟨-, -, -, d2, -, -, e2, -⟩ := gl k n τ u hm
  have e3 : tw (nu _ (t * Complex.I)) (localComponentClass τ u) = mirrorClass (localComponentClass ρ u) := by rw [← e2, d', e1]
  exact AutomorphicTensorProduct.TensorLocalData.exists_pole_of_twist_eq_dual (hn.trans_eq d1.symm) (hm.trans_eq d2.symm) e3
theorem not_dual_twist_of_local_vanishing (gl : Glob) {B : Isob k} {ρ τ : CF k} (m : ρ ∈ B) {u : AutomorphicTensorProduct.Pl k} (h : ∀ s, FF (isobaricSupport B u) (isobaricSupport {τ} u) s = 0) (t : ℝ) :
    ¬ RankinSelbergTheory.Du ρ.f τ.f t := fun d => by
  obtain ⟨s, hs⟩ := exists_FF_ne_zero_of_du gl ρ.2 τ.2 u d
  exact hs (AutomorphicTensorProduct.TensorLocalData.poleCount_eq_zero_of_le (AutomorphicTensorProduct.TensorLocalData.support_le_isobaric_support m u) (AutomorphicTensorProduct.TensorLocalData.support_le_isobaric_support (Multiset.mem_singleton_self _) u) (h s))
end CyclicBaseChange.E.S.TripleLFunctionLocal
