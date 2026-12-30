import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.InfinitesimalCharacterSpace
import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.MaximalParameters
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.FixedVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.EigenformUntwisting

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_rep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.Proofs₂.InfinitesimalCharacterSpace GeneralLinearForms.Proofs₂.TemperedEverywhere_core

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem ipA (slz : ConverseTheoremPreliminaries.SliceMeasureIntegration) (sa2 : KernelsHeckeCharacters.St_sa2) {n : ℕ} (hn : 0 < n) (F W : AdelicBoundedContinuous k n) (hF : IsBoundedAutomorphicScalarFixed F) (hW : IsBoundedAutomorphicScalarFixed W) (ε : G k n →₀ ℂ) (h1 : act ε (fun _ => 1) = fun _ => 1)
    (h2 : ∀ y ∈ ε.support, ∀ g, F (g * y) = F g) : ip F (act ε W) = ip F W := by
  have fin := (slz k n hn).1
  have e1 : ∑ y ∈ ε.support, conj (ε y) = 1 := by
    have := congrArg conj (congrFun h1 1)
    simpa [act, Finsupp.sum] using this
  have e2 : ∀ y ∈ ε.support, ∫ g, conj (ε y) * (F g * conj (W (g * y))) ∂mu0 k n = conj (ε y) * ip F W := fun y hy => by
    rw [integral_const_mul]
    have := (sa2 k n F (star W) hn hF.1 hF.2.2.1 hF.2.2.2 (F.integrable _) (fun γ g h => congrArg conj (hW.2.2.1 γ g h)) fun x g => congrArg conj (hW.2.2.2 x g)).1 y
    simp only [h2 y hy] at this
    exact congrArg _ this
  rw [← one_mul (ip F W), ← e1, Finset.sum_mul, ← Finset.sum_congr rfl e2, ← integral_finsetSum _ fun y _ => Integrable.const_mul (show Integrable (fun g => F g * conj (W (g * y))) _ from (F * star (RankinSelbergDefinitions.RightTranslationOperator₂ y W)).integrable _) _]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [act, Finsupp.sum, map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem loc (B : St_base) (K : EigenvectorFromZeros.AdelicBasicFactsHold) (tw : ClassicalMaassForms.St_Etw) (orth : GodementJacquet.St_orth) (slz : ConverseTheoremPreliminaries.SliceMeasureIntegration) (sa2 : KernelsHeckeCharacters.St_sa2) (eM : ClassAdmissibility.St_eM) (levj : LocalZetaFunction.LevelIffLocalLevel) (clA : ClassAdmissibility.ClassFiniteTranslateCombination) (sp : ArchimedeanConverse.SphericalSatakeParametersAgree)
    {n : ℕ} {hn : 0 < n} {φ w : G k n → ℂ} (hφ : IsCuspForm φ) {h : IsCuspForm w} (hc : InCuspidalClass ⟨n, hn, w, h⟩ w) {u : ℝ} (z1 : IsPositiveScalarInvariant (ClassicalMaassForms.tw u φ)) (z2 : IsPositiveScalarInvariant (ClassicalMaassForms.tw u w))
    (hip : ip (ClassicalMaassForms.tw u φ) (ClassicalMaassForms.tw u w) ≠ 0) {v a} (ha : Sat v φ a) : ∃ g : Form k, Same ⟨n, hn, w, h⟩ g ∧ Sat v g.φ a := by
  obtain ⟨_, hs, M, hM, hL⟩ := hc
  have b1 := bz B tw hφ z1
  have b2 := bz B tw h z2
  have c2 := (tw k n u w).2.2.2.1 h
  have s1 := (tw k n u φ).2.2.2.2.2.2 v a ha
  have L2 := (tw k n u w).2.2.2.2.2.1 M hL
  have hC : InCuspidalClass ⟨n, hn, _, c2⟩ (ClassicalMaassForms.tw u w) := ⟨c2, hs.mono fun v ⟨r, r1, _⟩ => ⟨_, (tw k n u w).2.2.2.2.2.2 v r r1, (tw k n u w).2.2.2.2.2.2 v r r1⟩, M, hM, L2⟩
  have back := (tw k n u w).2.2.1
  obtain ⟨F, hF⟩ := exists_boundedContinuous_of_cuspForm ((tw k n u φ).2.2.2.1 hφ)
  obtain ⟨W, hW⟩ := exists_boundedContinuous_of_cuspForm c2
  obtain ⟨ε, e1, e2, e3⟩ := eM k n {v} 1 M
  simp only [Finset.coe_singleton] at e1 e2 e3
  have hi : ip F (act ε W) = ip F W := ipA slz sa2 hn F W (hF ▸ b1) (hW ▸ b2) ε (e3 _ fun _ _ _ => rfl) fun y hy g =>
    (SphericalHeckeEigenvector.lev_iff K levj v F).2 (hF ▸ s1.2.1) y g (e1 y hy)
  rw [hF, hW] at hi
  have hA := clA k _ _ {v} ε hC (fun y hy => ⟨NearIdentityTestVectors.infinite_component_eq_one_of_near_zero (e1 y hy), by simpa using (e1 y hy).2.1⟩) fun e => hip (by
    rw [← hi]; erw [e]; simp [ip])
  obtain ⟨β, -, hβ⟩ := sp k v ⟨n, hn, _, c2⟩
  have s2 := hβ _ hA ((SphericalHeckeEigenvector.lev_iff K levj v _).1 (e2 _ fun y g hy => L2 y g ⟨hy.1, fun v hv => absurd (Set.mem_univ v) hv, hy.2.2⟩).1)
  have e : _ = β := by_contra fun ne => hip (hi ▸ orth k n _ _ v _ _ hn b1 ⟨hA.1.cont, hA.1.bdd, ((B.cusp k n _).1 hA.1).1, fun x g => by
    simp only [act, mul_assoc, z2 x]⟩ s1 s2 ne)
  have t := tw k n (-u) (act ε (ClassicalMaassForms.tw u w))
  refine ⟨⟨n, hn, _, t.2.2.2.1 hA.1⟩, hA.2.1.mono fun x ⟨r, r1, r2⟩ => ⟨_, ?_, t.2.2.2.2.2.2 x r r2⟩, ?_⟩
  · have := (tw k n (-u) _).2.2.2.2.2.2 x r r1
    rwa [back] at this
  · have := t.2.2.2.2.2.2 v β s2
    rwa [← e, EigenformUntwisting.map_mul_cpow_untwist (q v) (by linarith [(K.q1 k).1 v]) u a] at this

theorem main : ConverseTheoremPreliminaries.St_base → EigenvectorFromZeros.AdelicBasicFactsHold → ClassicalMaassForms.St_Etw → ClassicalMaassForms.GoodSpaceContainsEigenform → GodementJacquet.St_orth → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.St_sa2 → ClassAdmissibility.St_eM → LocalZetaFunction.LevelIffLocalLevel → ClassAdmissibility.ClassFiniteTranslateCombination → ArchimedeanConverse.SphericalSatakeParametersAgree → LocalZetaFunction.SatakeParametersUnique → CayleyRelation.CompletionRealOrComplex → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.InfinitePlaceFactorExists → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → ArchimedeanBounds.WeakInfinitesimalCharacterTranslates → GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer → ExactTransfers.St_max → ExactTransfers.St_rep := by
  intro B K tw e0 orth slz sa2 eM levj clA sp sU exE pc pcI hm wk kil mx k _ _ f
  have := B.adl k
  choose Q q1 q2 q3 using fun p : {p : (k →+* ℂ) × Multiset ℂ // HasInfinitesimalCharacter p.1 f.φ p.2} => spc exE pc pcI hm wk kil f p.2
  have gd : ClassicalMaassForms.Good (⨅ p, Q p) := by
    refine ⟨?_, fun w hw y => ?_, fun w hw β a b w' e => ?_⟩
    · rw [Submodule.coe_iInf]; exact isClosed_iInter fun p => (q1 p).1
    · exact (Submodule.mem_iInf _).2 fun p => (q1 p).2.1 w ((Submodule.mem_iInf _).1 hw p) y
    · exact (Submodule.mem_iInf _).2 fun p => (q1 p).2.2 w ((Submodule.mem_iInf _).1 hw p) β a b w' e
  obtain ⟨w, h, u, hQ, hc, -, -, z1, z2, hip⟩ := out2 B K.q1 tw e0 orth f ∅ (fun _ => 0) (fun _ h => absurd h (Finset.notMem_empty _)) _ gd
    fun w e => (Submodule.mem_iInf _).2 fun p => q2 p w e
  obtain ⟨g, g1, g2, g3⟩ := mx k ⟨f.n, f.pos, w, h⟩ (hc.2.1.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩)
  refine ⟨g, g1, g2.mono fun _ ⟨r, _, r2⟩ => ⟨r, r2⟩, fun v a ha => ?_, fun τ => ⟨g3.2.1 τ, fun l hl => ?_⟩⟩
  · obtain ⟨g', h1, h2⟩ := loc B K tw orth slz sa2 eM levj clA sp f.cusp hc z1 z2 hip ha
    refine (g3.2.2 g' ?_).1 v a h2
    filter_upwards [g2, h1] with x ⟨r, r1, r2⟩ ⟨s, s1, s2⟩ using ⟨r, r2, by rwa [sU k x _ _ _ _ h.ne r1 s1]⟩
  · obtain ⟨l', hl'⟩ := g3.2.1 τ
    exact (show l' = l from q3 ⟨(τ, l), hl⟩ w h ((Submodule.mem_iInf _).1 hQ _) hc g l' g2 hl') ▸ hl'

end GeneralLinearForms.Proofs₂.ExactTransfers_rep
