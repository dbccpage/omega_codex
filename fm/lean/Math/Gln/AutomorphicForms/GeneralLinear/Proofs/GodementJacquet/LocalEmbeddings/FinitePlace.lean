import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.UniformlyLocallyConstant
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.LocalEmbedding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.SlabLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.InverseTransposeOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GlobalEmbeddingFinitePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

def io (v : Pl k) : v.adicCompletion k →ₙ+* Ad k :=
  { toFun := fun x => (0, RestrictedProduct.single (fun w : Pl k => w.adicCompletionIntegers k) v x)
    map_zero' := Prod.ext rfl (RestrictedProduct.single_zero ..)
    map_add' := fun x y => Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)
    map_mul' := fun x y => Prod.ext (mul_zero _).symm (by
      refine Eq.trans ?_ (RestrictedProduct.single_mul ..); rw [RestrictedProduct.single_eq_same]) }

theorem embedding_eq_finitePlaceEmbedding (v : Pl k) (n : ℕ) : (emb (io v) : GL (Fin n) _ →* G k n) = finitePlaceEmbedding v := rfl

theorem comm {n : ℕ} (hc : AdelicGLComponentProperties k n) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) (y : G k n) (hy : gv v y = 1) :
    y * finitePlaceEmbedding v x = finitePlaceEmbedding v x * y := by
  obtain ⟨h1, h2, h3⟩ := hc.jF v x
  apply hc.ext
  · rw [map_mul, map_mul, h1, mul_one, one_mul]
  · intro w
    by_cases hw : w = v
    · subst hw; rw [map_mul, map_mul, h2, hy, mul_one, one_mul]
    · rw [map_mul, map_mul, h3 w hw, mul_one, one_mul]

theorem hm {n : ℕ} (B : ConverseTheoremPreliminaries.St_base) (hh' : AdelicHeightRules k n) (v : Pl k) : IsPolynomialHeightHom (finitePlaceEmbedding v : GL (Fin n) _ →* G k n) := by
  refine ⟨GeneralLinearForms.Proofs₂.LocalWhittakerTest.jFin_cont B v, 3, 1, fun x D hD hx => (hh'.jF v x).trans ?_⟩
  rw [pow_one]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h0 : 0 ≤ D := zero_le_one.trans hD
  exact max_le hD (max_le ((pi_norm_le_iff_of_nonneg h0).2 fun p => (hx p.1 p.2).1)
    ((pi_norm_le_iff_of_nonneg h0).2 fun p => (hx p.1 p.2).2))

theorem exists_level_leftTranslate_eq {n : ℕ} (hc : AdelicGLComponentProperties k n) (hF : ConverseTheoremPreliminaries.St_f1) (v : Pl k) (Ψ : Mx n (v.adicCompletion k) → ℂ) (hΨ : Ψ ∈ TsF _ n) :
    ∃ M, IsModulus₂ Set.univ M ∧ ∀ y : G k n, Near Set.univ 0 M y → lt (gv v y)⁻¹ Ψ = Ψ := by
  obtain ⟨ε, h0, h1, hε⟩ := FinitePlaceTestFunctionBounds.exists_lt_eq_self_near_one_of_ul (FinitePlaceTestFunctionBounds.uniformlyLocallyConstant_of_aux hΨ.1 hΨ.2)
  obtain ⟨J, hJ, hJo, hJK, -⟩ := (hF k v n).2.2 ε h0 h1
  have hU : (gv v : G k n →* _) ⁻¹' (J : Set _) ∈ 𝓝 (1 : G k n) :=
    (hc.cont.2.2 v).continuousAt.preimage_mem_nhds (by rw [map_one]; exact hJo.mem_nhds J.one_mem)
  obtain ⟨ε', M, hε', hM, hN⟩ := hc.nhd' _ hU
  refine ⟨M, hM, fun y hy => ?_⟩
  have hy' : gv v y ∈ J := hN y ⟨hy.1.trans hε'.le, hy.2⟩
  have hi : (gv v y)⁻¹ ∈ J := J.inv_mem hy'
  exact hε _ (fun a b => (hc.ko v _).1 (hJK hi) a b) ((hJ _).1 hi)

theorem near_finitePlaceEmbedding_inv_mul {n : ℕ} (hc : AdelicGLComponentProperties k n) (v : Pl k) (M : (Ad k)ˣ) (y : G k n) (hy : Near Set.univ 0 M y) :
    Near Set.univ 0 M ((finitePlaceEmbedding v (gv v y))⁻¹ * y) := by
  obtain ⟨h1, h2, h3⟩ := hc.jF v (gv v y)
  refine ⟨by rw [map_mul, map_inv, h1, inv_one, one_mul]; exact hy.1, fun w hw => absurd (Set.mem_univ w) hw, fun w => ?_⟩
  by_cases hw : w = v
  · subst hw
    rw [map_mul, map_inv, h2, inv_mul_cancel]
    exact ⟨Subgroup.one_mem _, fun a b => by simp⟩
  · rw [map_mul, map_inv, h3 w hw, inv_one, one_mul]; exact hy.2.2 w

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_ht → ConverseTheoremPreliminaries.St_f1 → AdicCompletionProperMeasure → FinitePlaceAdelicEmbedding := by
  intro B _ hH hF _ k _ _ _ v
  refine ⟨io v, fun n => embedding_eq_finitePlaceEmbedding v n, ?_⟩
  have hc : ∀ n, AdelicGLComponentProperties k n := fun n => B.cmp k n
  refine ⟨⟨((B.bas k).cont.2.2 v).1, fun n x => ?_⟩, fun n => hm B (hH k n) v, fun n => ⟨fun κ hκ => ?_, fun κ hκ => hκ.2 v⟩,
    fun n w hw x => ?_, fun n => ⟨fun Ψ hΨ => exists_level_leftTranslate_eq (hc n) hF v Ψ hΨ, fun M y hy => near_finitePlaceEmbedding_inv_mul (hc n) v M y hy⟩, fun n o ho => ?_⟩
  · rw [embedding_eq_finitePlaceEmbedding]
    obtain ⟨h1, h2, h3⟩ := (hc n).jF v x
    refine ⟨h2, fun w hw => h3 w (by simpa using hw), ?_, fun y hy => comm (hc n) v x y hy⟩
    rw [GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.logNormDet_finEmbed (hc n) (B.ln k), Matrix.GeneralLinearGroup.val_det_apply]
  · rw [embedding_eq_finitePlaceEmbedding]
    obtain ⟨h1, h2, h3⟩ := (hc n).jF v κ
    refine ⟨by rw [h1, GeneralLinearForms.Proofs₂.InverseTransposeOne.invTranspose_one₅], fun w => ?_⟩
    by_cases hw : w = v
    · subst hw; rw [h2]; exact hκ
    · rw [h3 w hw]; exact Subgroup.one_mem _
  · exact ((hc n).jF w x).2.2 v (fun h => hw (by simp [h]))
  · refine ⟨o, ho, ?_⟩
    rw [embedding_eq_finitePlaceEmbedding]
    have : GeneralLinearGroup.map (pv v) (jE o : G k n) = 1 := ((hc n).jE o).2 v
    rw [this, map_one, one_mul]

end GeneralLinearForms.GodementJacquet.GlobalEmbeddingFinitePlace
