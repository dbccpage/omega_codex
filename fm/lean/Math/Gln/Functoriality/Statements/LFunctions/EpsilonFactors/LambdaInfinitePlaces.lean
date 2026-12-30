import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.LambdaFinitePlaces
import Gln.Functoriality.Statements.LFunctions.InducedParameters.LocalFactors
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.ArchimedeanComparison
section
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.La
open AutomorphicRepresentationsGL (restrictRealParameterToComplex weilInductionComplexReal RP CP incl)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄)
open AdmissibleField.In (atEm cjC IndInf)
open CharactersWithLocalConditions (Fld)
open InfinitePlace (mk)
open ArchimedeanWeilGroup.IndInfty (plR)
open AutomorphicRepresentationsGL (chC chR)
theorem realEpsilon_add₂ (c : ℝ) (X Y : RealParameter₃) (s : ℂ) : eR c (X + Y) s = eR c X s * eR c Y s := by simp [eR]
theorem complexEpsilon_add₂ (c : ℂ) (X Y : ComplexParameter₄) (s : ℂ) : eC c (X + Y) s = eC c X s * eC c Y s := by simp [eC]
theorem eR_sum_eq_prod₂ {ι : Type} (S : Finset ι) (c : ℝ) (g : ι → RealParameter₃) (s : ℂ) : eR c (∑ i ∈ S, g i) s = ∏ i ∈ S, eR c (g i) s := by
  induction S using Finset.induction_on with
  | empty => simp [eR]
  | insert a S h ih => rw [Finset.sum_insert h, Finset.prod_insert h, realEpsilon_add₂, ih]
theorem eC_sum_eq_prod {ι : Type} (S : Finset ι) (c : ℂ) (g : ι → ComplexParameter₄) (s : ℂ) : eC c (∑ i ∈ S, g i) s = ∏ i ∈ S, eC c (g i) s := by
  induction S using Finset.induction_on with
  | empty => simp [eC]
  | insert a S h ih => rw [Finset.sum_insert h, Finset.prod_insert h, complexEpsilon_add₂, ih]
def sg (x : ℝ) : ℂ := ((SignType.sign x : ℝ) : ℂ)
theorem sign_mul_self_eq_one₃ {x : ℝ} (h : x ≠ 0) : sg x * sg x = 1 := by
  rcases lt_or_gt_of_ne h with e | e
  · simp [sg, sign_neg e]
  · simp [sg, sign_pos e]
theorem sign_ne_zero_of_ne_zero {x : ℝ} (h : x ≠ 0) : sg x ≠ 0 := left_ne_zero_of_mul_eq_one (sign_mul_self_eq_one₃ h)
theorem sg_zpow_eq_pow_natAbs {x : ℝ} (h : x ≠ 0) (l : ℤ) : sg x ^ l = sg x ^ l.natAbs := by
  have i : (sg x)⁻¹ = sg x := inv_eq_of_mul_eq_one_left (sign_mul_self_eq_one₃ h)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg l
  · rw [zpow_natCast, Int.natAbs_natCast]
  · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow, i]
theorem complexCharacter_ofReal {x : ℝ} (h : x ≠ 0) (l : ℤ) (u : ℂ) : chC l u (x : ℂ) = sg x ^ l.natAbs * ((|x| : ℝ) : ℂ) ^ (2 * u) := by
  have e : (x : ℂ) / ‖(x : ℂ)‖ = sg x := by
    have t : (x : ℂ) ≠ 0 := by exact_mod_cast h
    have n : ((‖(x : ℂ)‖ : ℝ) : ℂ) = ((|x| : ℝ) : ℂ) := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [n]
    rcases lt_or_gt_of_ne h with e | e
    · rw [abs_of_neg e, sg, sign_neg e, Complex.ofReal_neg, div_neg, div_self t]; simp
    · rw [abs_of_pos e, sg, sign_pos e, div_self t]; simp
  rw [chC, e, sg_zpow_eq_pow_natAbs h, Complex.norm_real, Real.norm_eq_abs]
theorem eR_weilInduction_singleton {x : ℝ} (h : x ≠ 0) (a : ℤ × ℂ) (s : ℂ) : eR x (weilInductionComplexReal {a}) s = (I * sg x) * eC (x : ℂ) {a} s := by
  obtain ⟨l, u⟩ := a
  have hP : ((|x| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 h
  have c1 : ∀ e w, chR e w x = sg x ^ e * ((|x| : ℝ) : ℂ) ^ w := fun _ _ => rfl
  have c2 : eC (x : ℂ) {(l, u)} s = I ^ l.natAbs * (sg x ^ l.natAbs * ((|x| : ℝ) : ℂ) ^ (2 * (u + s - 1 / 2))) := by
    simp only [eC, Multiset.map_singleton, Multiset.prod_singleton, complexCharacter_ofReal h]
  have hz : (u.re : ℂ) + u.im * I + s - 1 / 2 = u + s - 1 / 2 := by rw [ArchimedeanWeilGroup.ParameterAlgebra.cast_re_im]
  rw [c2, ArchimedeanWeilGroup.ParameterAlgebra.ind_single]
  simp only
  rcases Nat.eq_zero_or_pos l.natAbs with hl | hl
  · rw [hl, ArchimedeanWeilGroup.ParameterAlgebra.D_zero]
    simp only [eR, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      Sum.elim_inl, c1, Bool.toNat_false, Bool.toNat_true, hz]
    rw [two_mul, Complex.cpow_add _ _ hP]
    simp
    ring
  · rw [ArchimedeanWeilGroup.ParameterAlgebra.D_pos hl]
    simp only [eR, Multiset.map_singleton, Multiset.prod_singleton, Sum.elim_inr, c1, hz]
    simp only [PNat.mk_coe, pow_succ]
    ring
theorem eR_weilInduction_eq_pow_card_mul_eC {x : ℝ} (h : x ≠ 0) (X : ComplexParameter₄) (s : ℂ) : eR x (weilInductionComplexReal X) s = (I * sg x) ^ Multiset.card X * eC (x : ℂ) X s := by
  induction X using Multiset.induction_on with
  | empty => simp [eR, eC, ArchimedeanWeilGroup.ParameterAlgebra.ind_zero]
  | cons a X ih =>
    have e : ∀ Y : ComplexParameter₄, ∀ b, b ::ₘ Y = {b} + Y := fun _ _ => rfl
    rw [e, ArchimedeanWeilGroup.ParameterAlgebra.ind_add, realEpsilon_add₂, ih, eR_weilInduction_singleton h, complexEpsilon_add₂, Multiset.card_add, Multiset.card_singleton, pow_add, pow_one]
    ring
variable {f k : Fld} [NumberField f] [NumberField k]
theorem eC_atEm_eq_eW (a : TotallyRealAndCMFunctoriality.Fam k) (u : k →+* ℂ) (hu : ¬ (mk u).IsReal) (x : kˣ) (s : ℂ) : eC (u x) (atEm a u) s = eW x a (mk u) s := by
  rw [eW, dif_neg hu]
  by_cases e : u = (mk u).embedding
  · have : (mk u).embedding x = u x := by rw [← e]
    rw [ArchimedeanWeilGroup.IndInfty.atEm_pos a u hu e, this]
  · have hc : u x ≠ 0 := by simp
    rw [ArchimedeanWeilGroup.IndInfty.atEm_neg a u hu e, ArchimedeanComparison.eC_cjC_eq_eC_conj _ hc]
    rcases InfinitePlace.embedding_mk_eq u with e' | e'
    · exact absurd e'.symm e
    · rw [e', ComplexEmbedding.conjugate_coe_eq]
theorem emb_real {v : InfinitePlace f} (hv : v.IsReal) (x : f) : (((v.embedding x).re : ℝ) : ℂ) = v.embedding x := by
  have e := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hv)) x
  rw [ComplexEmbedding.conjugate_coe_eq] at e
  exact Complex.conj_eq_iff_real.1 e |>.choose_spec ▸ by simp
theorem emb_eq (h : f ≤ k) {v : InfinitePlace f} {w : InfinitePlace k} (hv : v.IsReal) (e : w.comap (incl h) = v) (c : fˣ) :
    w.embedding (upC h c).val = v.embedding c := by
  have m : mk (w.embedding.comp (incl h)) = v := by
    rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]; exact e
  have t := InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 (m ▸ hv))
  rw [← m, t]
  rfl
def kap (c : fˣ) (v : InfinitePlace f) (w : InfinitePlace k) : ℂ :=
  if v.IsReal ∧ ¬ w.IsReal then I * sg (v.embedding c).re else 1
def cd (a : TotallyRealAndCMFunctoriality.Fam k) (w : InfinitePlace k) : ℕ := Multiset.card (atEm a w.embedding)
theorem re_ne {v : InfinitePlace f} (hv : v.IsReal) (c : fˣ) : (v.embedding c).re ≠ 0 := fun e => by
  have := emb_real hv c.val
  rw [e] at this
  simp only [Complex.ofReal_zero] at this
  exact (map_ne_zero _).2 c.ne_zero this.symm
theorem eR_plR_eq_kap_pow_mul_eW (h : f ≤ k) (c : fˣ) (a : TotallyRealAndCMFunctoriality.Fam k) {v : InfinitePlace f} (hv : v.IsReal) {w : InfinitePlace k}
    (e : w.comap (incl h) = v) (s : ℂ) : eR (v.embedding c).re (plR a w) s = kap c v w ^ cd a w * eW (upC h c) a w s := by
  have q := emb_eq h hv e c
  by_cases hw : w.IsReal
  · rw [plR, dif_pos hw, kap, if_neg (by tauto), one_pow, one_mul, eW, dif_pos hw, q]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.1 hw
    rw [plR, dif_neg hw, eR_weilInduction_eq_pow_card_mul_eC (re_ne hv c), kap, if_pos ⟨hv, hw⟩, cd, eW, dif_neg hw, q, emb_real hv,
      show atEm a w.embedding = a.co ⟨w, hc⟩ from RealGammaFactors.at_co a ⟨w, hc⟩]
theorem eW_eq_prod_of_indInf (h : f ≤ k) (c : fˣ) {a : TotallyRealAndCMFunctoriality.Fam k} {b : TotallyRealAndCMFunctoriality.Fam f} (J : IndInf h a b) (v : InfinitePlace f) (s : ℂ) :
    eW c b v s = ∏ w with w.comap (incl h) = v, kap c v w ^ cd a w * eW (upC h c) a w s := by
  by_cases hv : v.IsReal
  · have e1 : eW c b v s = eR (v.embedding c).re (b.re ⟨v, hv⟩) s := by rw [eW, dif_pos hv]
    rw [e1, J.1 ⟨v, hv⟩, ArchimedeanWeilGroup.IndInfty.sum_real_add_sum_weilInduction_eq, eR_sum_eq_prod₂]
    exact Finset.prod_congr rfl fun w m => eR_plR_eq_kap_pow_mul_eW h c a hv (Finset.mem_filter.1 m).2 s
  · let v' : CP f := ⟨v, InfinitePlace.not_isReal_iff_isComplex.1 hv⟩
    have e1 : eW c b v s = eC (v.embedding c) (b.co v') s := by rw [eW, dif_neg hv]
    rw [e1, J.2 v', eC_sum_eq_prod]
    have e2 : ∏ u : k →+* ℂ with u.comp (incl h) = v'.1.embedding, eC (v.embedding c) (atEm a u) s =
        ∏ u : k →+* ℂ with u.comp (incl h) = v'.1.embedding, eW (upC h c) a (mk u) s :=
      Finset.prod_congr rfl fun u m => by
        have m' := (Finset.mem_filter.1 m).2
        have e3 : u (upC h c).val = v.embedding c := RingHom.congr_fun m' c.val
        rw [← e3]
        exact eC_atEm_eq_eW a u (InducedParameterOperations.not_real h m') (upC h c) s
    rw [e2, ← ArchimedeanWeilGroup.ArchGammaFactorRegrouping.reidx h v' fun u => eW (upC h c) a (mk u) s]
    refine Finset.prod_bij (fun w _ => w.1) (fun w m => ?_) (fun a _ b _ e => Subtype.ext e) (fun w m => ?_) fun w _ => ?_
    · simpa using (Finset.mem_filter.1 m).2
    · have e := (Finset.mem_filter.1 m).2
      have c : w.IsComplex := by
        rw [← InfinitePlace.not_isReal_iff_isComplex]
        intro r
        have := r.comap (incl h)
        rw [e] at this
        exact hv this
      exact ⟨⟨w, c⟩, by simpa using e, rfl⟩
    · rw [ArchimedeanWeilGroup.ArchGammaFactorRegrouping.mk_top, kap, if_neg (by tauto), one_pow, one_mul]
theorem eI_mul_eI_upC_pow_eq (h : f ≤ k) (c : fˣ) {o φ : TotallyRealAndCMFunctoriality.Fam k} {i ψ : TotallyRealAndCMFunctoriality.Fam f} (n : ℕ) (Io : IndInf h o i) (Ip : IndInf h φ ψ)
    (hk : ∀ (v : InfinitePlace f) (w : InfinitePlace k), kap c v w ^ cd φ w = (kap c v w ^ cd o w) ^ n) (s : ℂ) :
    eI c ψ s * eI (upC h c) o s ^ n = eI c i s ^ n * eI (upC h c) φ s := by
  have e : ∀ a : TotallyRealAndCMFunctoriality.Fam k, eI (upC h c) a s = ∏ v, ∏ w with w.comap (incl h) = v, eW (upC h c) a w s := fun a =>
    (Finset.prod_fiberwise _ _ _).symm
  rw [e o, e φ, eI, eI, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [eW_eq_prod_of_indInf h c Ip, eW_eq_prod_of_indInf h c Io, Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_pow, Finset.prod_congr rfl fun w _ => hk v w,
    Finset.prod_pow]
  ring
theorem realCharacter_ne_zero {x : ℝ} (h : x ≠ 0) (e : ℕ) (u : ℂ) : chR e u x ≠ 0 := by
  have hP : ((|x| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 h
  refine mul_ne_zero (pow_ne_zero _ (sign_ne_zero_of_ne_zero h)) ?_
  rw [Complex.cpow_def_of_ne_zero hP]
  exact Complex.exp_ne_zero _
theorem complexCharacter_ne_zero {z : ℂ} (h : z ≠ 0) (l : ℤ) (u : ℂ) : chC l u z ≠ 0 := by
  have hP : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
  refine mul_ne_zero (zpow_ne_zero _ (div_ne_zero h hP)) ?_
  rw [Complex.cpow_def_of_ne_zero hP]
  exact Complex.exp_ne_zero _
theorem infinitePlaceEpsilon_ne_zero (c : kˣ) (a : TotallyRealAndCMFunctoriality.Fam k) (w : InfinitePlace k) (s : ℂ) : eW c a w s ≠ 0 := by
  unfold eW
  split
  · rename_i hw
    refine Multiset.prod_ne_zero fun e => ?_
    obtain ⟨b, -, hb⟩ := Multiset.mem_map.1 e
    obtain ⟨⟨p⟩ | ⟨p⟩, t⟩ := b
    · exact mul_ne_zero (pow_ne_zero _ I_ne_zero) (realCharacter_ne_zero (re_ne hw c) _ _) hb
    · exact mul_ne_zero (pow_ne_zero _ I_ne_zero) (realCharacter_ne_zero (re_ne hw c) _ _) hb
  · refine Multiset.prod_ne_zero fun e => ?_
    obtain ⟨b, -, hb⟩ := Multiset.mem_map.1 e
    exact mul_ne_zero (pow_ne_zero _ I_ne_zero) (complexCharacter_ne_zero ((map_ne_zero _).2 c.ne_zero) _ _) hb
end CompletedLFunctionTheory.La
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open La
theorem epsilonInductivityDegreeZero_holds : EpsilonInductivityDegreeZero := by
  intro f k _ _ h o φ i ψ n c ho Fo Jo hn hc hU Fp Jp
  obtain rfl := LocalAdjointLifts.isOne_eq ho
  have u1 : ∀ᶠ w in cofinite, SymmetricPowerDeduction.Loc.Unr ((LocalAdjointLifts.oneF k).fin w) := Eventually.of_forall one_unr
  have a1 := eventually_finiteEpsilon_eq_one_of_unramified c (unr_ind h hU Fp)
  have a2 := eventually_finiteEpsilon_eq_one_of_unramified c (unr_ind h u1 Fo)
  have a3 := eventually_finiteEpsilon_eq_one_of_unramified (upC h c) u1
  have a4 := eventually_finiteEpsilon_eq_one_of_unramified (upC h c) hU
  have hk : ∀ (v : InfinitePlace f) (w : InfinitePlace k), kap c v w ^ cd φ w = (kap c v w ^ cd (LocalAdjointLifts.oneF k) w) ^ n := fun v w => by
    by_cases hw : w.IsReal
    · rw [kap, if_neg (by tauto)]; simp
    · rw [cd, cd, hc, LocalAdjointLifts.at_one (by rw [InfinitePlace.mk_embedding]; exact hw)]; simp
  refine ⟨a1, a4, fun s => ⟨?_, ?_⟩, fun s => ?_⟩
  · exact mul_ne_zero (fp_ne _ fun v => eF_ne_zero _ _ v s) (Finset.prod_ne_zero_iff.2 fun w _ => infinitePlaceEpsilon_ne_zero _ _ w s)
  · exact mul_ne_zero (fp_ne _ fun v => eF_ne_zero _ _ v s) (Finset.prod_ne_zero_iff.2 fun w _ => infinitePlaceEpsilon_ne_zero _ _ w s)
  · have e1 := fin_main h c one_dim n hn Fo Fp a1 a2 a3 a4 s
    have e2 := eI_mul_eI_upC_pow_eq h c n Jo Jp hk s
    simp only [eG, mul_pow]
    calc _ = ((∏ᶠ v, eF c ψ v s) * (∏ᶠ w, eF (upC h c) (LocalAdjointLifts.oneF k) w s) ^ n) * (eI c ψ s * eI (upC h c) (LocalAdjointLifts.oneF k) s ^ n) := by ring
      _ = _ := by rw [e1, e2]; ring
end CompletedLFunctionTheory
end
end
