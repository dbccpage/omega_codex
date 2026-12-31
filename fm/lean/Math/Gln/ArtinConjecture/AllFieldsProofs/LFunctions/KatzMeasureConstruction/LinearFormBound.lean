import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureConstruction.PadicEmbeddingProduct
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureConstruction.ReadingsOpen
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.LinearFormBound
open ArtinAllFieldsProofs.Z
open ArtinSoluble.X.Katz (SquareMatrix₂ integralMatricesOff Reads mix cut)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {S T : Set (FinitePlaceType K)} {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)}

theorem cut_eq {f : U → ℂ_[p]} (d : ∀ x y : U, (∀ w ∈ S, x.1.val 0 0 w = y.1.val 0 0 w) → f x = f y)
    {y : SquareMatrix₂ 1 (FiniteAdeles₆ K)} (i : y ∈ integralMatricesOff S) {x : U} (r : Reads S T x.1 y) : cut S T f y = f x := by
  have h : ∃ x : U, Reads S T x.1 y := ⟨x, r⟩
  refine (dif_pos ⟨i, h⟩).trans (d h.choose x fun w m => ?_)
  have := (reads_iff.1 h.choose_spec w m).symm.trans (reads_iff.1 r w m)
  split_ifs at this
  · rw [inv_at, inv_at] at this; exact inv_injective this
  · exact this

theorem continuous_cut (fin : S.Finite) (hU : ArtinAllFieldsProofs.Z.X.IsOpenIn U) {f : U → ℂ_[p]}
    (d : ∀ x y : U, (∀ w ∈ S, x.1.val 0 0 w = y.1.val 0 0 w) → f x = f y) (c : Continuous f) :
    Continuous (cut S T f) ∧ HasCompactSupport (cut S T f) := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (compact_U hU)
  have : CompactSpace (integralMatricesOff (K := K) (N := 1) ∅) := isCompact_iff_compactSpace.1 isCompact_integralMatrices₂
  let C := integralMatricesOff (N := 1) S ∩ {y | ∃ x : U, Reads S T x.1 y}
  have o : IsOpen C := (isOpen_integralMatrices₂ S).inter (isOpen_reads fin hU)
  have r (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (z) : Reads S T x (mix S (mix T x⁻¹.val x.val) z) := reads_iff.2 fun w s => by
    rw [mix_at, if_pos s, mix_at]
  have m1 (z : SquareMatrix₂ 1 (FiniteAdeles₆ K)) (hz : z ∈ integralMatricesOff ∅) (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : mix S (mix T x⁻¹.val x.val) z ∈ integralMatricesOff S := fun w s i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, mix_at, if_neg s]; exact hz w id 0 0
  let π (x : U × integralMatricesOff (K := K) (N := 1) ∅) : C := ⟨_, m1 x.2.1 x.2.2 x.1.1, x.1, r x.1.1 x.2.1⟩
  have v : Continuous fun x : U × integralMatricesOff (K := K) (N := 1) ∅ => x.1.1 := by fun_prop
  have cm {Y : Type} [TopologicalSpace Y] {f g : Y → SquareMatrix₂ 1 (FiniteAdeles₆ K)} (P : Set (FinitePlaceType K)) (a : Continuous f) (b : Continuous g) :
      Continuous fun y => mix P (f y) (g y) :=
    continuous_matrix fun i j => ((a.matrix_elem i j).const_mul (ArtinSoluble.Z.K.idem P)).add ((b.matrix_elem i j).const_mul (ArtinSoluble.Z.K.idem Pᶜ))
  have cπ : Continuous π :=
    .subtype_mk (cm S (cm T (Units.continuous_coe_inv.comp v) (Units.continuous_val.comp v)) continuous_snd.subtype_val) _
  have s : Function.Surjective π := fun ⟨y, i, x, h⟩ => ⟨(x, ⟨mix S 0 y, fun w _ a b => by
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0, mix_at]
      split_ifs with hw
      · change ‖(0 : w.adicCompletion K)‖ ≤ 1
        rw [norm_zero]; exact zero_le_one
      · exact i w hw 0 0⟩), Subtype.ext <| matrix_ext₂ fun w => by
    simp only [π, mix_at]
    split_ifs with hw hT
    · rw [reads_iff.1 h w hw, if_pos hT]
    · rw [reads_iff.1 h w hw, if_neg hT]
    · rfl⟩
  have k : IsCompact C := isCompact_iff_compactSpace.2 (s.compactSpace cπ)
  have z (y) (h : y ∉ C) : cut S T f y = 0 := dif_neg h
  have on : ContinuousOn (cut S T f) C := continuousOn_iff_continuous_domRestrict.2 <|
    (cπ.isClosedMap.isQuotientMap cπ s).continuous_iff.2 ((c.comp continuous_fst).congr fun x => (cut_eq d (π x).2.1 (r _ _)).symm)
  exact ⟨on.continuous_of_tsupport_subset o (closure_minimal (Function.support_subset_iff'.2 z) k.isClosed), .intro k z⟩

end ArtinAllFieldsLemmas.LinearFormBound

open ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.LinearFormBound in
theorem ArtinAllFieldsProofs.Z.X.headFormBound_holds : ArtinAllFieldsProofs.Z.X.HeadFormBound := by
  intro p _ ι E _ _ ιE hs K _ _ _ S hL U hU A n u μ hA hμ f hf
  set T := P ι E ιE K with hT
  set Φ' := Φ E ιE K with hΦ
  let F : U → ℂ_[p] := fun x => ∏ σ ∈ Φ', (ArtinSoluble.Z.K.padicEmb ι σ (x.1⁻¹.val 0 0))⁻¹
  have hom : ∀ σ ∈ Φ', ∃ w ∈ T, ∃ e : w.adicCompletion K →+* ℂ_[p],
      (∀ x y, ‖e x‖ ≤ ‖e y‖ ↔ Valued.v x ≤ Valued.v y) ∧ ∀ x : FiniteAdeles₆ K, ArtinSoluble.Z.K.padicEmb ι σ x = e (x w) := fun σ hσ => by
    obtain ⟨w, e, h, hv, -, hx⟩ := padicEmb_hom (ι := ι) σ
    exact ⟨w, ⟨σ, hσ, h⟩, e, hv, hx⟩
  have n1 : ∀ σ ∈ Φ', ∀ x : U, ‖ArtinSoluble.Z.K.padicEmb ι σ (x.1⁻¹.val 0 0)‖ = 1 := fun σ hσ x => by
    obtain ⟨w, -, e, hv, hx⟩ := hom σ hσ
    have h1 : Valued.v (x.1⁻¹.val 0 0 w) = 1 := valuation_eq_one_of_mem_KO (hU.2 _ (inv_mem x.2) w)
    rw [hx, ← norm_one (α := ℂ_[p]), ← map_one e]
    exact le_antisymm ((hv _ _).2 (by rw [h1, map_one])) ((hv _ _).2 (by rw [h1, map_one]))
  have F1 : ∀ x, ‖F x‖ = 1 := fun x => by
    simp only [F, norm_prod, norm_inv]
    exact Finset.prod_eq_one fun σ hσ => by rw [n1 σ hσ x, inv_one]
  have FW : ∀ x, F x ∈ ArtinSoluble.Z.K.Witt p := fun x => by
    obtain ⟨q, hq⟩ := prod_range hs (x.1⁻¹.val 0 0 : FiniteAdeles₆ K)
    have e : F x = algebraMap ℚ_[p] ℂ_[p] q⁻¹ := by
      rw [map_inv₀, hq]; exact Finset.prod_inv_distrib _
    rw [e]
    refine witt_of_padic _ (le_of_eq ?_)
    rw [← norm_algebraMap' ℂ_[p], ← e, F1]
  let G (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : U → ℂ_[p] := fun x => F x * f (cls K S (Matrix.GeneralLinearGroup.det (a * x.1))⁻¹)
  have Gdep : ∀ a, ∀ x y : U, (∀ w ∈ S, x.1.val 0 0 w = y.1.val 0 0 w) → G a x = G a y := fun a x y h => by
    have hF : F x = F y := Finset.prod_congr rfl fun σ hσ => by
      obtain ⟨w, hw, e, -, hx⟩ := hom σ hσ
      rw [hx, hx, inv_at, inv_at, h w (hL.P_sub hw)]
    have hc : cls K S (Matrix.GeneralLinearGroup.det (a * x.1))⁻¹ = cls K S (Matrix.GeneralLinearGroup.det (a * y.1))⁻¹ := by
      refine QuotientGroup.eq.2 ?_
      rw [inv_inv, ← map_inv, ← map_mul, mul_assoc, mul_inv_rev, show a * (x.1 * (y.1⁻¹ * a⁻¹)) = (a * x.1) * (y.1⁻¹ * a⁻¹) by group,
        map_mul, map_mul, map_mul, mul_comm (Matrix.GeneralLinearGroup.det a), mul_comm (Matrix.GeneralLinearGroup.det y.1⁻¹),
        mul_assoc, ← mul_assoc (Matrix.GeneralLinearGroup.det a), ← map_mul, mul_inv_cancel, map_one, one_mul, ← map_mul]
      refine Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.subset_closure fun w => ⟨fun hw => ?_, fun _ => ?_⟩))
      · rw [det_at, Units.val_mul, at_mul, inv_at, ← h w hw, ← inv_at, at_inv]
      · rw [det_at]; exact valuation_eq_one_of_mem_KO (hU.2 _ (mul_mem x.2 (inv_mem y.2)) w)
    simp only [G]; rw [hF, hc]
  have Gc : ∀ a, Continuous (G a) := fun a => by
    refine Continuous.mul ?_ (hf.comp ?_)
    · exact continuous_finsetProd _ fun σ hσ => Continuous.inv₀
        ((ArtinSoluble.Z.K.Ad.continuous_padicEmb ι σ).comp ((Units.continuous_coe_inv.comp continuous_subtype_val).matrix_elem 0 0))
        fun x h0 => zero_ne_one ((norm_eq_zero.2 h0).symm.trans (n1 σ hσ x))
    · exact QuotientGroup.continuous_mk.comp ((Matrix.GeneralLinearGroup.continuous_det.comp
        (continuous_const.mul continuous_subtype_val)).inv)
  have test : ∀ a ∈ A, ArtinAllFieldsProofs.Z.X.latticeTestFunctionLinearMap ι Φ' S T U a f = fun y => ArtinSoluble.X.Katz.cut S T (G a) (y * a⁻¹.val) := fun a ha => by
    funext y
    simp only [ArtinAllFieldsProofs.Z.X.latticeTestFunctionLinearMap, LinearMap.pi_apply]
    split_ifs with h
    · obtain ⟨i, r⟩ := h.choose_spec
      rw [cut_eq (Gdep a) i r]
      simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, G, F]
      congr 1
      refine Finset.prod_congr rfl fun σ hσ => ?_
      obtain ⟨w, hw, e, -, hx⟩ := hom σ hσ
      have h1 := reads_iff.1 r w (hL.P_sub hw)
      rw [if_pos hw, at_mul] at h1
      have ha1 : a.val 0 0 w = 1 := by
        have := ha |> hA a |> fun h => h w (hL.P_sub hw)
        rw [← cpt_at, this]; simp
      rw [inv_at a, ha1, inv_one, mul_one] at h1
      rw [hx, hx, h1]
    · rw [LinearMap.zero_apply]
      unfold ArtinSoluble.X.Katz.cut
      rw [dif_neg]
      exact fun ⟨i, x, r⟩ => h ⟨x, i, r⟩
  have cs : ∀ a ∈ A, Continuous (ArtinAllFieldsProofs.Z.X.latticeTestFunctionLinearMap ι Φ' S T U a f) ∧ HasCompactSupport (ArtinAllFieldsProofs.Z.X.latticeTestFunctionLinearMap ι Φ' S T U a f) := fun a ha => by
    rw [test a ha]
    obtain ⟨c, k⟩ := continuous_cut (T := T) hL.finite hU (Gdep a) (Gc a)
    let e : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) ≃ₜ ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) :=
      { toEquiv := Units.mulRight a⁻¹, continuous_toFun := continuous_id.mul continuous_const, continuous_invFun := continuous_id.mul continuous_const }
    exact ⟨c.comp e.continuous, k.comp_homeomorph e⟩
  have key : ArtinAllFieldsProofs.Z.X.thetaForm ι Φ' S T U A u μ f = ∑ a ∈ A, ∑ π : Equiv.Perm (Fin n),
      (Equiv.Perm.sign π : ℤ) • μ a (ArtinAllFieldsProofs.Z.X.pr1 (ArtinAllFieldsProofs.Z.X.stdList u π)) (ArtinAllFieldsProofs.Z.X.latticeTestFunctionLinearMap ι Φ' S T U a f) := by
    simp [ArtinAllFieldsProofs.Z.X.thetaForm]
  refine ⟨fun r hr => ?_, fun hW => ?_⟩
  · have r0 : 0 ≤ r := (norm_nonneg _).trans (hr 1)
    rw [key]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 fun a ha => ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 fun π _ => ?_
    refine (IsUltrametricDist.norm_zsmul_le _ _).trans ((hμ _ _).bound _ (cs a ha).1 (cs a ha).2 r fun y => ?_)
    rw [test a ha]; unfold ArtinSoluble.X.Katz.cut
    dsimp only; split_ifs
    · simp only [G]; rw [norm_mul, F1, one_mul]; exact hr _
    · rw [norm_zero]; exact r0
  · rw [key]
    refine sum_mem fun a ha => sum_mem fun π _ => zsmul_mem ((hμ _ _).witt _ (cs a ha).1 (cs a ha).2 fun y => ?_) _
    rw [test a ha]; unfold ArtinSoluble.X.Katz.cut
    dsimp only; split_ifs
    · exact mul_mem (FW _) (hW _)
    · exact zero_mem _
