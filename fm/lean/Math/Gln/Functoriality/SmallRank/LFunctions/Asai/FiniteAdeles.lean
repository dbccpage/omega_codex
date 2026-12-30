import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
section
open NumberField IsDedekindDomain Module Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK trI χK_ap χK_rat χK_cont finiteAdeleAddChar psi finiteAdelicChar_update)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (K L) in
def FiniteAdeleMap : FiniteAdeles₄ K →+* FiniteAdeles₄ L :=
  { finiteAdeleInclusion K L with
    map_zero' := ext_ev fun w => by
      show iL w (ev _ 0) = ev w 0
      simp
    map_add' := fun x y => ext_ev fun w => by
      show iL w (ev _ (x + y)) = iL w (ev _ x) + iL w (ev _ y)
      rw [map_add, map_add] }
theorem ev_finiteAdeleMap (x : FiniteAdeles₄ K) (w : Pl L) : ev w (FiniteAdeleMap K L x) = iL w (ev (w.under (𝓞 K)) x) := rfl
theorem under_of {v : Pl K} {w : Pl L} (h : w ∈ placesOver₃ L v) : w.under (𝓞 K) = v :=
  HeightOneSpectrum.ext (mem_placesOver_iff₃.1 h)
theorem ev_Fm_eq_lcm_ev (v : Pl K) (w : placesOver₃ L v) (x : FiniteAdeles₄ K) : ev w.1 (FiniteAdeleMap K L x) = lcm w (ev v x) := by
  obtain ⟨w, hw⟩ := w
  obtain rfl := under_of hw
  rw [ev_finiteAdeleMap]
  exact congrFun (congrArg DFunLike.coe ((Ex_algebraMap_iL w).uniq (exists_completion_hom_of_mem_plOv hw).choose_spec)) _
theorem continuous_finiteAdeleMap : Continuous (FiniteAdeleMap K L) := by
  refine continuous_of_continuousAt_zero (FiniteAdeleMap K L) (ContinuousOn.continuousAt ?_ (isOpen_integralFiniteAdeles₄.mem_nhds (zero_mem _)))
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_finiteAdeles_of_components₃ ∅ (fun x w _ => norm_iL_le_one w (mem_integralFiniteAdeles.1 x.2 _))
    fun w => (continuous_iL₃ w).comp ((ev_cont _).comp continuous_subtype_val)
theorem Fm_algebraMap (a : K) : FiniteAdeleMap K L (algebraMap K (FiniteAdeles₄ K) a) = algebraMap L (FiniteAdeles₄ L) (algebraMap K L a) := finiteAdeleInclusion_algebraMap a
theorem infiniteAdeleMap_finiteAdeleMap_diagonal (h : IsTotallyComplex K) (a : K) :
    (InfiniteAdeleMap₂ h (φK K a).1, FiniteAdeleMap K L (φK K a).2) = φK L (algebraMap K L a) := Prod.ext (infiniteAdeleMap_diagonal h a) (Fm_algebraMap a)
theorem ac_sum {A M ι : Type} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
section
variable (h : IsTotallyComplex K) (δ : L) (hδ : Algebra.trace K L δ = 0)
include h hδ
theorem tr_R (x : ArchimedeanCompletionProduct K) : trI ((φK L δ).1 * InfiniteAdeleMap₂ h x) = 0 := by
  rw [tr_key, hδ, map_zero, Prod.fst_zero, zero_mul]
  simp [trI]
theorem addChar_mul_infiniteAdeleMap_eq_one (x : ArchimedeanCompletionProduct K) : χK L (φK L δ * (InfiniteAdeleMap₂ h x, 0)) = 1 := by
  rw [χK_ap, Prod.fst_mul, Prod.snd_mul, tr_R h δ hδ, mul_zero]
  simp
theorem addChar_mul_finiteAdeleMap_eq_one (y : FiniteAdeles₄ K) : χK L (φK L δ * (0, FiniteAdeleMap K L y)) = 1 := by
  have c : Continuous fun y : FiniteAdeles₄ K => χK L (φK L δ * ((0 : ArchimedeanCompletionProduct L), FiniteAdeleMap K L y)) :=
    χK_cont.comp (continuous_const.mul (continuous_const.prodMk continuous_finiteAdeleMap))
  refine strongApproximation_finiteAdeles.induction_on y (isClosed_eq c continuous_const) fun a => ?_
  have e : (φK L δ * ((0 : ArchimedeanCompletionProduct L), FiniteAdeleMap K L (algebraMap K (FiniteAdeles₄ K) a))) = φK L (δ * algebraMap K L a) + -(φK L δ * (InfiniteAdeleMap₂ h (φK K a).1, 0)) := by
    rw [map_mul, ← infiniteAdeleMap_finiteAdeleMap_diagonal h a, ← mul_neg, ← mul_add]
    congr 1
    exact Prod.ext (by simp) (by simp [φK])
  rw [e, AddChar.map_add_eq_mul, χK_rat, one_mul, AddChar.map_neg_eq_inv, addChar_mul_infiniteAdeleMap_eq_one h δ hδ, inv_one]
theorem addChar_mul_adeleMap_eq_one (x : AdeleRingProduct K) : χK L (φK L δ * (InfiniteAdeleMap₂ h x.1, FiniteAdeleMap K L x.2)) = 1 := by
  have e : ((InfiniteAdeleMap₂ h x.1, FiniteAdeleMap K L x.2) : AdeleRingProduct L) = (InfiniteAdeleMap₂ h x.1, 0) + (0, FiniteAdeleMap K L x.2) := by simp
  rw [e, mul_add, AddChar.map_add_eq_mul, addChar_mul_infiniteAdeleMap_eq_one h δ hδ, addChar_mul_finiteAdeleMap_eq_one h δ hδ, one_mul]
theorem addChar_finiteAdele_base_eq_one (y : FiniteAdeles₄ K) : finiteAdeleAddChar (algebraMap L (FiniteAdeles₄ L) δ * FiniteAdeleMap K L y) = 1 := by
  have := addChar_mul_finiteAdeleMap_eq_one h δ hδ y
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
    · have n : u.under (𝓞 K) ≠ v := fun e => hu (mem_placesOver_iff₃.2 (congrArg HeightOneSpectrum.asIdeal e))
      rw [ev_finiteAdeleMap, ev_update_ne n, map_zero, map_zero, mul_zero]
      refine (Finset.sum_eq_zero fun w _ => ?_).symm
      rw [ev_update_ne (fun e => hu (by rw [e]; exact w.2)), map_zero]
  have := addChar_finiteAdele_base_eq_one h δ hδ (upd v 0 x)
  rw [e, ac_sum] at this
  rw [← this]
  exact Finset.prod_congr rfl fun w _ => (finiteAdelicChar_update _ _).symm
end
end CMBaseChange
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
theorem embEx : EmbEx := fun K L _ _ _ _ _ h h2 => by
  obtain ⟨δ, t, hk⟩ := ex_δ (K := K) (L := L) h2
  exact ⟨{ δ := δ, R := InfiniteAdeleMap₂ h, F := FiniteAdeleMap K L
           nd := fun y hy => by
            obtain ⟨c, hc⟩ := hk _ (trace_eq_zero_of_forall_infiniteTrace_eq_zero h _ hy)
            exact ⟨c, mul_left_cancel₀ δ.ne_zero (by rw [← hc, Algebra.smul_def, mul_comm])⟩
           R_norm := norm_infiniteAdeleMap h, R_smul := infiniteAdeleMap_smul h, F_cont := continuous_finiteAdeleMap, F_ev := ev_Fm_eq_lcm_ev, rat := infiniteAdeleMap_finiteAdeleMap_diagonal h
           dk := absDegree_eq_two_mul_of_finrank_eq_two h2, trR := tr_R h (δ : L) t, prodAdditiveCharacterTrivial := tr_v h (δ : L) t, trA := addChar_mul_adeleMap_eq_one h (δ : L) t, ae := ae_spl h2 }⟩
end CMBaseChange
end
end
