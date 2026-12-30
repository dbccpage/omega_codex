import Gln.Functoriality.SmallRank.LFunctions.Asai.FiniteAdeles
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
section
open NumberField Module Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.InfiniteEmbeddingTrace
open AutomorphicRepresentationsGL CMBaseChange
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK trI archimedeanTrace_rational archimedeanTrace_add χK_ap χK_rat χK_cont finiteAdeleAddChar psi finiteAdelicChar_update)
open BaseChangeAndInduction.QuadraticCharacterInduction
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
abbrev res (w : InfinitePlace L) : InfinitePlace K := w.comap (algebraMap K L)
theorem res_real (w : RP L) : (res w.1 : InfinitePlace K).IsReal := w.2.comap _
open Classical in
def eP (u : InfinitePlace K) : ArchimedeanCompletionProduct K →+* ℂ :=
  if h : u.IsReal then Complex.ofRealHom.comp ((Pi.evalRingHom (fun _ : RP K => ℝ) ⟨u, h⟩).comp (RingHom.fst _ _))
  else (Pi.evalRingHom (fun _ : CP K => ℂ) ⟨u, InfinitePlace.not_isReal_iff_isComplex.1 h⟩).comp (RingHom.snd _ _)
theorem eP_real_place (u : RP K) (x : ArchimedeanCompletionProduct K) : eP u.1 x = (x.1 u : ℂ) := by
  unfold eP; rw [dif_pos u.2]; rfl
theorem placeEmbedding_complex (u : CP K) (x : ArchimedeanCompletionProduct K) : eP u.1 x = x.2 u := by
  unfold eP; rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 u.2)]; rfl
theorem norm_eP_le (u : InfinitePlace K) (x : ArchimedeanCompletionProduct K) : ‖eP u x‖ ≤ ‖x‖ := by
  by_cases h : u.IsReal
  · rw [eP_real_place ⟨u, h⟩, Complex.norm_real]
    exact (norm_le_pi_norm x.1 _).trans (norm_fst_le x)
  · have h' := InfinitePlace.not_isReal_iff_isComplex.1 h
    rw [placeEmbedding_complex ⟨u, h'⟩]
    exact (norm_le_pi_norm x.2 _).trans (norm_snd_le x)
theorem norm_le_of_placeEmbedding_le (x : ArchimedeanCompletionProduct K) (C : ℝ) (hC : 0 ≤ C) (h : ∀ u, ‖eP u x‖ ≤ C) : ‖x‖ ≤ C := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hC).2 fun u => ?_) ((pi_norm_le_iff_of_nonneg hC).2 fun u => ?_)
  · have := h u.1
    rwa [eP_real_place, Complex.norm_real] at this
  · have := h u.1
    rwa [placeEmbedding_complex] at this
theorem eP_real_smul (u : InfinitePlace K) (r : ℝ) (x : ArchimedeanCompletionProduct K) : eP u (r • x) = r • eP u x := by
  by_cases h : u.IsReal
  · rw [eP_real_place ⟨u, h⟩, eP_real_place ⟨u, h⟩]; simp
  · have h' := InfinitePlace.not_isReal_iff_isComplex.1 h
    rw [placeEmbedding_complex ⟨u, h'⟩, placeEmbedding_complex ⟨u, h'⟩]; rfl
theorem eP_eq_embedding (u : InfinitePlace K) (a : K) : eP u (φK K a).1 = u.embedding a := by
  by_cases h : u.IsReal
  · rw [eP_real_place ⟨u, h⟩]
    exact InfinitePlace.embedding_of_isReal_apply h a
  · rw [placeEmbedding_complex ⟨u, InfinitePlace.not_isReal_iff_isComplex.1 h⟩]; rfl
open Classical in
def cj (w : InfinitePlace L) : ℂ →+* ℂ :=
  if w.embedding.comp (algebraMap K L) = (res w : InfinitePlace K).embedding then RingHom.id ℂ else starRingEnd ℂ
theorem idOrConj_norm (w : InfinitePlace L) (z : ℂ) : ‖cj (K := K) w z‖ = ‖z‖ := by
  unfold cj; split_ifs <;> simp
theorem idOrConj_smul (w : InfinitePlace L) (r : ℝ) (z : ℂ) : cj (K := K) w (r • z) = r • cj (K := K) w z := by
  unfold cj; split_ifs <;> simp
theorem cj_ofReal (w : InfinitePlace L) (r : ℝ) : cj (K := K) w (r : ℂ) = r := by
  unfold cj; split_ifs <;> simp
theorem idOrConj_spec (w : InfinitePlace L) (a : K) :
    cj (K := K) w ((res w : InfinitePlace K).embedding a) = w.embedding (algebraMap K L a) := by
  have e : (res w : InfinitePlace K) = InfinitePlace.mk (w.embedding.comp (algebraMap K L)) := by
    show w.comap _ = _
    rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  unfold cj
  split_ifs with c
  · rw [← c]; rfl
  · rcases InfinitePlace.embedding_mk_eq (w.embedding.comp (algebraMap K L)) with g | g
    · rw [← e] at g; exact absurd g.symm c
    · rw [← e] at g; rw [g]; simp [ComplexEmbedding.conjugate_coe_eq]
variable (K L) in
def ArchimedeanAlgebraMap : ArchimedeanCompletionProduct K →+* ArchimedeanCompletionProduct L :=
  (RingHom.pi fun w : RP L => (Pi.evalRingHom (fun _ : RP K => ℝ) ⟨res w.1, res_real w⟩).comp (RingHom.fst _ _)).prod
    (RingHom.pi fun w : CP L => (cj (K := K) w.1).comp (eP (res w.1)))
theorem archimedeanMap_fst (x : ArchimedeanCompletionProduct K) (w : RP L) : (ArchimedeanAlgebraMap K L x).1 w = x.1 ⟨res w.1, res_real w⟩ := rfl
theorem archimedeanMap_snd (x : ArchimedeanCompletionProduct K) (w : CP L) : (ArchimedeanAlgebraMap K L x).2 w = cj (K := K) w.1 (eP (res w.1) x) := rfl
theorem norm_eP_Rm (w : InfinitePlace L) (x : ArchimedeanCompletionProduct K) : ‖eP w (ArchimedeanAlgebraMap K L x)‖ = ‖eP (res w : InfinitePlace K) x‖ := by
  by_cases h : w.IsReal
  · rw [eP_real_place ⟨w, h⟩, archimedeanMap_fst, eP_real_place ⟨res w, res_real ⟨w, h⟩⟩]
  · have h' := InfinitePlace.not_isReal_iff_isComplex.1 h
    rw [placeEmbedding_complex ⟨w, h'⟩, archimedeanMap_snd, idOrConj_norm]
theorem norm_archimedeanMap (x : ArchimedeanCompletionProduct K) : ‖ArchimedeanAlgebraMap K L x‖ = ‖x‖ := by
  refine le_antisymm (norm_le_of_placeEmbedding_le _ _ (norm_nonneg _) fun w => ?_) (norm_le_of_placeEmbedding_le _ _ (norm_nonneg _) fun u => ?_)
  · rw [norm_eP_Rm]; exact norm_eP_le _ _
  · obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (k := K) (K := L) u
    rw [← norm_eP_Rm]; exact norm_eP_le _ _
theorem archimedeanMap_smul (r : ℝ) (x : ArchimedeanCompletionProduct K) : ArchimedeanAlgebraMap K L (r • x) = r • ArchimedeanAlgebraMap K L x := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · rfl
  · show cj (K := K) w.1 (eP (res w.1) (r • x)) = r • cj (K := K) w.1 (eP (res w.1) x)
    rw [eP_real_smul, idOrConj_smul]
theorem archimedeanMap_algebraMap (a : K) : ArchimedeanAlgebraMap K L (φK K a).1 = (φK L (algebraMap K L a)).1 := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · show (φK K a).1.1 ⟨res w.1, res_real w⟩ = (φK L (algebraMap K L a)).1.1 w
    have h1 := eP_eq_embedding (res w.1 : InfinitePlace K) a
    rw [eP_real_place ⟨res w.1, res_real w⟩] at h1
    have h2 := eP_eq_embedding w.1 (algebraMap K L a)
    rw [eP_real_place w] at h2
    have := idOrConj_spec (K := K) w.1 a
    rw [← h1, ← h2, cj_ofReal] at this
    exact_mod_cast this
  · show cj (K := K) w.1 (eP (res w.1) (φK K a).1) = (φK L (algebraMap K L a)).1.2 w
    rw [eP_eq_embedding, idOrConj_spec, ← placeEmbedding_complex w, eP_eq_embedding]
theorem tr_key (z : L) (x : ArchimedeanCompletionProduct K) :
    trI ((φK L z).1 * ArchimedeanAlgebraMap K L x) = trI ((φK K (Algebra.trace K L z)).1 * x) := by
  let Rl : ArchimedeanCompletionProduct K →ₗ[ℝ] ArchimedeanCompletionProduct L := { toFun := ArchimedeanAlgebraMap K L, map_add' := map_add _, map_smul' := archimedeanMap_smul }
  let T₁ : ArchimedeanCompletionProduct K →ₗ[ℝ] ℝ := (trL L).comp ((LinearMap.mulLeft ℝ (φK L z).1).comp Rl)
  let T₂ : ArchimedeanCompletionProduct K →ₗ[ℝ] ℝ := (trL K).comp (LinearMap.mulLeft ℝ (φK K (Algebra.trace K L z)).1)
  have : T₁ = T₂ := (mixedEmbedding.latticeBasis K).ext fun i => by
    rw [mixedEmbedding.latticeBasis_apply]
    show trI ((φK L z).1 * ArchimedeanAlgebraMap K L (φK K _).1) = trI ((φK K _).1 * (φK K _).1)
    rw [archimedeanMap_algebraMap, ← Prod.fst_mul, ← Prod.fst_mul, ← map_mul, ← map_mul]
    exact (tr_tower _ _).symm
  exact LinearMap.congr_fun this x
theorem trace_eq_zero_of_forall_archimedeanMap (z : L) (hz : ∀ x : ArchimedeanCompletionProduct K, trI ((φK L z).1 * ArchimedeanAlgebraMap K L x) = 0) : Algebra.trace K L z = 0 := by
  by_contra c
  have := hz (φK K (Algebra.trace K L z)⁻¹).1
  rw [tr_key, ← Prod.fst_mul, ← map_mul, mul_inv_cancel₀ c, map_one] at this
  have e := archimedeanTrace_rational (1 : K)
  rw [map_one, this] at e
  have t : Algebra.trace ℚ K 1 = finrank ℚ K := by simpa using Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ)
  rw [t] at e
  have : (finrank ℚ K : ℝ) = 0 := by exact_mod_cast e.symm
  exact (finrank_pos (R := ℚ) (M := K)).ne' (by exact_mod_cast this)
theorem adelicMap_algebraMap (a : K) : (ArchimedeanAlgebraMap K L (φK K a).1, FiniteAdeleMap K L (φK K a).2) = φK L (algebraMap K L a) :=
  Prod.ext (archimedeanMap_algebraMap a) (Fm_algebraMap a)
section
variable (δ : L) (hδ : Algebra.trace K L δ = 0)
include hδ
theorem tr_R (x : ArchimedeanCompletionProduct K) : trI ((φK L δ).1 * ArchimedeanAlgebraMap K L x) = 0 := by
  rw [tr_key, hδ, map_zero, Prod.fst_zero, zero_mul]
  simp [trI]
theorem addChar_mul_archimedeanMap_eq_one (x : ArchimedeanCompletionProduct K) : χK L (φK L δ * (ArchimedeanAlgebraMap K L x, 0)) = 1 := by
  rw [χK_ap, Prod.fst_mul, Prod.snd_mul, tr_R δ hδ, mul_zero]
  simp
theorem addChar_mul_finiteMap_eq_one (y : FiniteAdeles₄ K) : χK L (φK L δ * (0, FiniteAdeleMap K L y)) = 1 := by
  have c : Continuous fun y : FiniteAdeles₄ K => χK L (φK L δ * ((0 : ArchimedeanCompletionProduct L), FiniteAdeleMap K L y)) :=
    χK_cont.comp (continuous_const.mul (continuous_const.prodMk continuous_finiteAdeleMap))
  refine strongApproximation_finiteAdeles.induction_on y (isClosed_eq c continuous_const) fun a => ?_
  have e : (φK L δ * ((0 : ArchimedeanCompletionProduct L), FiniteAdeleMap K L (algebraMap K (FiniteAdeles₄ K) a))) = φK L (δ * algebraMap K L a) + -(φK L δ * (ArchimedeanAlgebraMap K L (φK K a).1, 0)) := by
    rw [map_mul, ← adelicMap_algebraMap a, ← mul_neg, ← mul_add]
    congr 1
    exact Prod.ext (by simp) (by simp [φK])
  rw [e, AddChar.map_add_eq_mul, χK_rat, one_mul, AddChar.map_neg_eq_inv, addChar_mul_archimedeanMap_eq_one δ hδ, inv_one]
theorem addChar_mul_adelicMap_eq_one (x : AdeleRingProduct K) : χK L (φK L δ * (ArchimedeanAlgebraMap K L x.1, FiniteAdeleMap K L x.2)) = 1 := by
  have e : ((ArchimedeanAlgebraMap K L x.1, FiniteAdeleMap K L x.2) : AdeleRingProduct L) = (ArchimedeanAlgebraMap K L x.1, 0) + (0, FiniteAdeleMap K L x.2) := by simp
  rw [e, mul_add, AddChar.map_add_eq_mul, addChar_mul_archimedeanMap_eq_one δ hδ, addChar_mul_finiteMap_eq_one δ hδ, one_mul]
theorem addChar_finiteAdele_base_eq_one (y : FiniteAdeles₄ K) : finiteAdeleAddChar (algebraMap L (FiniteAdeles₄ L) δ * FiniteAdeleMap K L y) = 1 := by
  have := addChar_mul_finiteMap_eq_one δ hδ y
  rw [χK_ap, Prod.fst_mul, Prod.snd_mul] at this
  simp only [mul_zero] at this
  have t : trI (0 : ArchimedeanCompletionProduct L) = 0 := by simp [trI]
  rw [t] at this
  exact Circle.ext (by simpa [φK] using this)
theorem tr_v (v : Pl K) (x : Fv K v) : ∏ w : placesOver₃ L v, psi w.1 (algebraMap L (Fv L w.1) δ * lcm w x) = 1 := by
  have e : algebraMap L (FiniteAdeles₄ L) δ * FiniteAdeleMap K L (upd v 0 x) =
      ∑ w : placesOver₃ L v, upd w.1 0 (algebraMap L (Fv L w.1) δ * lcm w x) := ext_ev fun u => by
    rw [map_mul, ev_alg, map_sum]
    by_cases hu : u ∈ placesOver₃ L v
    · rw [Finset.sum_eq_single ⟨u, hu⟩ (fun w _ hw => by
        rw [ev_update_ne (fun e => hw (Subtype.ext e.symm)), map_zero]) (by simp), ev_update_self,
        ev_Fm_eq_lcm_ev v ⟨u, hu⟩, ev_update_self]; rfl
    · have n : u.under (𝓞 K) ≠ v := fun e => hu (mem_placesOver_iff₃.2 (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal e))
      rw [ev_finiteAdeleMap, ev_update_ne n, map_zero, map_zero, mul_zero]
      refine (Finset.sum_eq_zero fun w _ => ?_).symm
      rw [ev_update_ne (fun e => hu (by rw [e]; exact w.2)), map_zero]
  have := addChar_finiteAdele_base_eq_one δ hδ (upd v 0 x)
  rw [e, ac_sum] at this
  rw [← this]
  exact Finset.prod_congr rfl fun w _ => (finiteAdelicChar_update _ _).symm
end
end CyclicBaseChange.InfiniteEmbeddingTrace
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
open CyclicBaseChange.InfiniteEmbeddingTrace in
theorem embAll : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
    Module.finrank K L = 2 → Nonempty (CMBaseChange.Emb K L) := fun K L _ _ _ _ _ h2 => by
  obtain ⟨δ, t, hk⟩ := CMBaseChange.ex_δ (K := K) (L := L) h2
  exact ⟨{ δ := δ, R := ArchimedeanAlgebraMap K L, F := CMBaseChange.FiniteAdeleMap K L
           nd := fun y hy => by
            obtain ⟨c, hc⟩ := hk _ (trace_eq_zero_of_forall_archimedeanMap _ hy)
            exact ⟨c, mul_left_cancel₀ δ.ne_zero (by rw [← hc, Algebra.smul_def, mul_comm])⟩
           R_norm := norm_archimedeanMap, R_smul := archimedeanMap_smul, F_cont := CMBaseChange.continuous_finiteAdeleMap, F_ev := CMBaseChange.ev_Fm_eq_lcm_ev, rat := adelicMap_algebraMap
           dk := CMBaseChange.absDegree_eq_two_mul_of_finrank_eq_two h2, trR := tr_R (δ : L) t, prodAdditiveCharacterTrivial := tr_v (δ : L) t, trA := addChar_mul_adelicMap_eq_one (δ : L) t, ae := CMBaseChange.ae_spl h2 }⟩
end CyclicBaseChange
end
end
