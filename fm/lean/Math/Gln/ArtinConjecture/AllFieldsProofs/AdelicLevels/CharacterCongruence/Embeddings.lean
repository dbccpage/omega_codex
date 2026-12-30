import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CharacterDefs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CoefficientSystem.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharCongruenceEmbeddings
open NumberField IsDedekindDomain
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArtinAllFieldsProofs.ResidualEigenfunction
open ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem (modelCompletionExtension continuous_modelCompletionExtension modelCompletionExtension_algebraMap valued_le_one_iff_norm_modelCompletionExtension_le_one modelPadicEmbeddingOfComplex modelComplexConjRingHom mem_placeOfEmbedding_asIdeal_iff conj_conj)
open ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel (cj)
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

section ql
variable {p : ℕ} [hp : Fact p.Prime]

abbrev G (p : ℕ) [Fact p.Prime] := AutomorphyLiftingStatement.Ql p ≃ₐ[ℚ_[p]] AutomorphyLiftingStatement.Ql p

theorem norm_aut (θ : G p) (x : AutomorphyLiftingStatement.Ql p) : ‖θ x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv θ x).symm

def IsNearOne₂ (y : AutomorphyLiftingStatement.Ql p) : Prop := ‖y - 1‖ < 1

theorem IsNearOne₂.norm_eq {y : AutomorphyLiftingStatement.Ql p} (h : IsNearOne₂ y) : ‖y‖ = 1 := by
  have e : y = 1 + (y - 1) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact (ne_of_lt h).symm), norm_one]
  exact max_eq_left (le_of_lt h)

theorem IsNearOne₂.one : IsNearOne₂ (1 : AutomorphyLiftingStatement.Ql p) := by simp [IsNearOne₂]

theorem IsNearOne₂.mul {a b : AutomorphyLiftingStatement.Ql p} (ha : IsNearOne₂ a) (hb : IsNearOne₂ b) : IsNearOne₂ (a * b) := by
  have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  unfold IsNearOne₂
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ha)
  rw [norm_mul, ha.norm_eq, one_mul]
  exact hb

theorem IsNearOne₂.inv {a : AutomorphyLiftingStatement.Ql p} (ha : IsNearOne₂ a) : IsNearOne₂ a⁻¹ := by
  have h0 : a ≠ 0 := fun h => by have := ha.norm_eq; rw [h, norm_zero] at this; exact zero_ne_one this
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by field_simp; ring
  unfold IsNearOne₂
  rw [e, norm_mul, norm_neg, norm_inv, ha.norm_eq, inv_one, mul_one]
  exact ha

theorem IsNearOne₂.pow {a : AutomorphyLiftingStatement.Ql p} (ha : IsNearOne₂ a) (m : ℕ) : IsNearOne₂ (a ^ m) := by
  induction m with
  | zero => simpa using IsNearOne₂.one
  | succ m ih => rw [pow_succ]; exact ih.mul ha

theorem IsNearOne₂.zpow {a : AutomorphyLiftingStatement.Ql p} (ha : IsNearOne₂ a) (m : ℤ) : IsNearOne₂ (a ^ m) := by
  rcases Int.eq_nat_or_neg m with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact ha.pow m
  · rw [zpow_neg, zpow_natCast]; exact (ha.pow m).inv

theorem IsNearOne₂.prod {ι : Type} (s : Finset ι) (f : ι → AutomorphyLiftingStatement.Ql p) (h : ∀ i ∈ s, IsNearOne₂ (f i)) : IsNearOne₂ (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsNearOne₂ (fun _ _ ha hb => ha.mul hb) IsNearOne₂.one h

theorem IsNearOne₂.of_near {a b : AutomorphyLiftingStatement.Ql p} (hb : IsNearOne₂ b) (h : ‖a - b‖ < 1) : IsNearOne₂ a := by
  have e : a - 1 = (a - b) + (b - 1) := by ring
  unfold IsNearOne₂
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h hb)

end ql

section emb
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {p : ℕ} [hp : Fact p.Prime]

def completionEmbedding₂ (w : Pl k) (σ : k →+* AutomorphyLiftingStatement.Ql p) (h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w) : Fv k w →+* AutomorphyLiftingStatement.Ql p := h ▸ modelCompletionExtension σ

theorem continuous_completionEmbedding (w : Pl k) (σ : k →+* AutomorphyLiftingStatement.Ql p) (h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w) : Continuous (completionEmbedding₂ w σ h) := by
  subst h; exact continuous_modelCompletionExtension σ

theorem completionEmbedding_algebraMap (w : Pl k) (σ : k →+* AutomorphyLiftingStatement.Ql p) (h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w) (x : k) :
    completionEmbedding₂ w σ h (algebraMap k (Fv k w) x) = σ x := by
  subst h; exact modelCompletionExtension_algebraMap σ x

theorem valuation_le_one_iff_norm_completionEmbedding (w : Pl k) (σ : k →+* AutomorphyLiftingStatement.Ql p) (h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w) (y : Fv k w) :
    Valued.v y ≤ 1 ↔ ‖completionEmbedding₂ w σ h y‖ ≤ 1 := by
  subst h; exact valued_le_one_iff_norm_modelCompletionExtension_le_one σ y

theorem norm_completionEmbedding_lt_one (w : Pl k) (σ : k →+* AutomorphyLiftingStatement.Ql p) (h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w) {y : Fv k w} (hy : Valued.v y < 1) :
    ‖completionEmbedding₂ w σ h y‖ < 1 := by
  rcases eq_or_ne y 0 with rfl | h0
  · simp
  have hv : Valued.v y ≠ 0 := by simpa using h0
  have h1 : ¬ Valued.v y⁻¹ ≤ 1 := by
    rw [map_inv₀, not_le]
    exact one_lt_inv₀ (zero_lt_iff.2 hv) |>.2 hy
  rw [valuation_le_one_iff_norm_completionEmbedding w σ h, map_inv₀, norm_inv, not_le] at h1
  have hn : 0 < ‖completionEmbedding₂ w σ h y‖ := norm_pos_iff.2 ((map_ne_zero _).2 h0)
  exact (one_lt_inv₀ hn).1 h1

theorem norm_completionEmbedding_eq_one (w : Pl k) (σ : k →+* AutomorphyLiftingStatement.Ql p) (h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w) {y : Fv k w} (hy : Valued.v y = 1) :
    ‖completionEmbedding₂ w σ h y‖ = 1 := by
  have h0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
  have n1 := (valuation_le_one_iff_norm_completionEmbedding w σ h y).1 hy.le
  have n2 := (valuation_le_one_iff_norm_completionEmbedding w σ h y⁻¹).1 (by rw [map_inv₀, hy, inv_one])
  rw [map_inv₀, norm_inv] at n2
  have hn : 0 < ‖completionEmbedding₂ w σ h y‖ := norm_pos_iff.2 ((map_ne_zero _).2 h0)
  exact le_antisymm n1 ((inv_le_one₀ hn).1 n2)

theorem placeOf_aut_comp (θ : G p) (σ : k →+* AutomorphyLiftingStatement.Ql p) :
    DefiniteUnitaryGroup.placeOfEmbedding₄ (θ.toRingEquiv.toRingHom.comp σ) = DefiniteUnitaryGroup.placeOfEmbedding₄ σ := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [mem_placeOfEmbedding_asIdeal_iff, mem_placeOfEmbedding_asIdeal_iff]
  show ‖θ (σ x)‖ < 1 ↔ _
  rw [norm_aut]

theorem completionEmbedding_aut_comp (w : Pl k) (θ : G p) (σ : k →+* AutomorphyLiftingStatement.Ql p) (h : DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w)
    (h' : DefiniteUnitaryGroup.placeOfEmbedding₄ (θ.toRingEquiv.toRingHom.comp σ) = w) (y : Fv k w) :
    completionEmbedding₂ w (θ.toRingEquiv.toRingHom.comp σ) h' y = θ (completionEmbedding₂ w σ h y) := by
  have hθ : Continuous θ := (AddMonoidHomClass.isometry_of_norm θ (norm_aut θ)).continuous
  refine congrFun (DenseRange.equalizer (HeightOneSpectrum.denseRange_algebraMap k w) (continuous_completionEmbedding w _ h')
    (hθ.comp (continuous_completionEmbedding w σ h)) (funext fun x => ?_)) y
  show completionEmbedding₂ w _ h' (algebraMap k (Fv k w) x) = θ (completionEmbedding₂ w σ h (algebraMap k (Fv k w) x))
  rw [completionEmbedding_algebraMap, completionEmbedding_algebraMap]
  rfl

theorem p_mem (σ : k →+* AutomorphyLiftingStatement.Ql p) : (p : 𝓞 k) ∈ (DefiniteUnitaryGroup.placeOfEmbedding₄ σ).asIdeal := by
  rw [mem_placeOfEmbedding_asIdeal_iff]
  simpa using (DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p))

abbrev Emb (p : ℕ) [Fact p.Prime] (w : Pl k) := {σ : k →+* AutomorphyLiftingStatement.Ql p // DefiniteUnitaryGroup.placeOfEmbedding₄ σ = w}

def ext {w : Pl k} (σ : Emb p w) : Fv k w →+* AutomorphyLiftingStatement.Ql p := completionEmbedding₂ w σ.1 σ.2

def EmbeddingProductAbove (p : ℕ) [Fact p.Prime] (w : Pl k) (d : Fv k w) : AutomorphyLiftingStatement.Ql p := ∏ σ : Emb p w, ext σ d

def embeddingPermutation (θ : G p) (w : Pl k) : Emb p w ≃ Emb p w where
  toFun σ := ⟨θ.toRingEquiv.toRingHom.comp σ.1, (placeOf_aut_comp θ σ.1).trans σ.2⟩
  invFun σ := ⟨θ.symm.toRingEquiv.toRingHom.comp σ.1, (placeOf_aut_comp θ.symm σ.1).trans σ.2⟩
  left_inv σ := Subtype.ext (RingHom.ext fun x => by simp)
  right_inv σ := Subtype.ext (RingHom.ext fun x => by simp)

theorem embeddingPermutation_val (θ : G p) (w : Pl k) (σ : Emb p w) :
    (embeddingPermutation θ w σ).1 = θ.toRingEquiv.toRingHom.comp σ.1 := rfl

theorem ext_embeddingPermutation (θ : G p) (w : Pl k) (σ : Emb p w) (d : Fv k w) : ext (embeddingPermutation θ w σ) d = θ (ext σ d) :=
  completionEmbedding_aut_comp w θ σ.1 σ.2 _ d

theorem ext_norm_one {w : Pl k} (σ : Emb p w) {d : Fv k w} (hd : Valued.v d = 1) : ‖ext σ d‖ = 1 :=
  norm_completionEmbedding_eq_one w σ.1 σ.2 hd

theorem ext_lt {w : Pl k} (σ : Emb p w) {d : Fv k w} (hd : Valued.v d < 1) : ‖ext σ d‖ < 1 :=
  norm_completionEmbedding_lt_one w σ.1 σ.2 hd

theorem ext_alg {w : Pl k} (σ : Emb p w) (x : k) : ext σ (algebraMap k (Fv k w) x) = σ.1 x :=
  completionEmbedding_algebraMap w σ.1 σ.2 x

end emb

section sg
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n p : ℕ} [hp : Fact p.Prime]

theorem placeOf_comp_conj (σ : k →+* AutomorphyLiftingStatement.Ql p) : DefiniteUnitaryGroup.placeOfEmbedding₄ (σ.comp (modelComplexConjRingHom k)) = cP (DefiniteUnitaryGroup.placeOfEmbedding₄ σ) := by
  rw [show modelComplexConjRingHom k = (IsCMField.complexConj k).toRingEquiv.toRingHom from rfl, ArtinGaloisProofs.CoefficientPlaceEmbedding.placeOf_comp_complexConj]

variable (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {W₀ P : Finset (Pl k)}

theorem auxElement_mem (hP : IsHalf p W₀ P) (j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I) : DefiniteUnitaryGroup.placeOfEmbedding₄ (IntegralHighestWeightModel.sg n ι P j) ∈ P := by
  unfold IntegralHighestWeightModel.sg
  split_ifs with h
  · exact h
  · rw [show cj k = modelComplexConjRingHom k from rfl, placeOf_comp_conj]
    exact (hP.tot _ (p_mem _)).resolve_left h

theorem infinitePlace_mk_padicEmbedding (j : InfinitePlace k) : InfinitePlace.mk (ι.toRingHom.comp (IntegralHighestWeightModel.sg n ι P j)) = j := by
  have h0 : ι.toRingHom.comp (modelPadicEmbeddingOfComplex ι j.embedding) = j.embedding := RingHom.ext fun x => by simp [modelPadicEmbeddingOfComplex]
  unfold IntegralHighestWeightModel.sg
  split_ifs
  · exact h0.symm ▸ InfinitePlace.mk_embedding j
  · have h1 : ι.toRingHom.comp ((modelPadicEmbeddingOfComplex ι j.embedding).comp (cj k)) = ComplexEmbedding.conjugate j.embedding :=
      RingHom.ext fun x => by simp [modelPadicEmbeddingOfComplex, cj, modelComplexConjRingHom, IsCMField.complexEmbedding_complexConj]
    exact h1.symm ▸ (InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding j)

theorem exists_padicEmbedding_eq (hP : IsHalf p W₀ P) (σ : k →+* AutomorphyLiftingStatement.Ql p) (hσ : DefiniteUnitaryGroup.placeOfEmbedding₄ σ ∈ P) :
    ∃ j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I, IntegralHighestWeightModel.sg n ι P j = σ := by
  refine ⟨InfinitePlace.mk (ι.toRingHom.comp σ), ?_⟩
  unfold IntegralHighestWeightModel.sg
  rcases InfinitePlace.embedding_mk_eq (ι.toRingHom.comp σ) with h | h
  · have e : modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ (InfinitePlace.mk (ι.toRingHom.comp σ))) = σ :=
      RingHom.ext fun x => by
        show ι.symm ((InfinitePlace.mk (ι.toRingHom.comp σ)).embedding x) = σ x
        rw [h]; simp
    rw [e, if_pos hσ]
  · have e : modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ (InfinitePlace.mk (ι.toRingHom.comp σ))) = σ.comp (modelComplexConjRingHom k) :=
      RingHom.ext fun x => by
        show ι.symm ((InfinitePlace.mk (ι.toRingHom.comp σ)).embedding x) = σ (modelComplexConjRingHom k x)
        rw [h, ComplexEmbedding.conjugate_coe_eq]
        show ι.symm ((starRingEnd ℂ) ((ι.toRingHom.comp σ) x)) = σ (IsCMField.complexConj k x)
        rw [← IsCMField.complexEmbedding_complexConj]
        exact ι.symm_apply_apply _
    have hn : DefiniteUnitaryGroup.placeOfEmbedding₄ (σ.comp (modelComplexConjRingHom k)) ∉ P := by
      rw [placeOf_comp_conj]
      exact (hP.mem _ hσ).2
    rw [e, if_neg hn, show cj k = modelComplexConjRingHom k from rfl, conj_conj]

theorem padicEmbedding_injective : Function.Injective (IntegralHighestWeightModel.sg n ι P) := fun j j' h => by
  rw [← infinitePlace_mk_padicEmbedding (n := n) (P := P) ι j, ← infinitePlace_mk_padicEmbedding (n := n) (P := P) ι j', h]

theorem prod_padicEmbedding (hP : IsHalf p W₀ P) (F : (k →+* AutomorphyLiftingStatement.Ql p) → AutomorphyLiftingStatement.Ql p) :
    ∏ j, F (IntegralHighestWeightModel.sg n ι P j) = ∏ w ∈ P, ∏ σ : Emb p w, F σ.1 := by
  have h1 : ∏ j, F (IntegralHighestWeightModel.sg n ι P j) = ∏ σ ∈ Finset.univ.filter (fun σ : k →+* AutomorphyLiftingStatement.Ql p => DefiniteUnitaryGroup.placeOfEmbedding₄ σ ∈ P), F σ := by
    refine Finset.prod_nbij (IntegralHighestWeightModel.sg n ι P) (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, auxElement_mem ι hP j⟩)
      (fun j _ j' _ h => padicEmbedding_injective ι h) (fun σ hσ => ?_) (fun _ _ => rfl)
    obtain ⟨j, hj⟩ := exists_padicEmbedding_eq (n := n) ι hP σ (Finset.mem_filter.1 hσ).2
    exact ⟨j, Finset.mem_coe.2 (Finset.mem_univ _), hj⟩
  rw [h1, ← Finset.prod_fiberwise_of_maps_to (g := DefiniteUnitaryGroup.placeOfEmbedding₄) (t := P) (fun σ hσ => (Finset.mem_filter.1 hσ).2)]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [Finset.filter_filter]
  exact Finset.prod_subtype _ (fun σ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩) _

end sg
end ArtinAllFieldsProofs.CharCongruenceEmbeddings
