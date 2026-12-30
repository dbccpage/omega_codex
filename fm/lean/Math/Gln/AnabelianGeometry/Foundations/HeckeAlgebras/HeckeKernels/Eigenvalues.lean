import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part01
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.NewtonIdentity
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.ConstantTermHecke
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.KernelSum
import Gln.AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.Iwasawa
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.FiniteDoubleCosets
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open Cv.WhittakerUnfolding B2 Finset.HasAntidiagonal
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {V : P ka K} {t : Kˣ}
  {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem biinvariant_inverseTransposeHom_eq_inv {ψ : AddChar K Om} (fr : Lo.Fr V.1 t ψ) (w : GL (Fin k) K → Om) (hw : ∀ y, ∀ h ∈ Kx k V, w (h * y) = w y ∧ w (y * h) = w y) (a) :
    w (InverseTransposeHom a) = w a⁻¹ := by
  obtain ⟨n, h, hh, h', hh', -, rfl⟩ := (Lo.iwasawa_holds K V.1 t Om ψ k fr a).2
  rw [map_mul, map_mul, (hw _ _ ((inverseTransposeHom_mem_Kg_iff _).2 hh')).2, (hw _ _ ((inverseTransposeHom_mem_Kg_iff _).2 hh)).1, _root_.mul_inv_rev, _root_.mul_inv_rev,
    (hw _ _ (inv_mem hh')).1, (hw _ _ (inv_mem hh)).2]
  exact congrArg w (Units.ext (Matrix.diagonal_transpose _))

theorem localHeckeFunction_biinvariant (V : P ka K) (j : ℤ) (y) : ∀ h ∈ Kx k V, (fj V j (h * y) : Om) = fj V j y ∧ (fj V j (y * h) : Om) = fj V j y :=
  fun _ ha => ⟨by simpa using fj_biinvariant ha (one_mem _), by simpa using fj_biinvariant (one_mem _) ha⟩

theorem finsum_localHeckeFunction_eq_powerSum_mul (hZ : Lo.ZMu) (hQ : OrbitSumCombinatorics.SubspaceSumOverFiniteField) (hG : G1) (F : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (ht : B.IsUnif V (t : K)) {W : GL (Fin k) K → Om} (rk : Lo.IsRightIntegralInvariant₄ V.1 W)
    {A : Multiset Om} {r : Om} (hE : ∀ n g, Lo.Zn V.1 t n W g = r ^ n * FunctionFieldLFunctionRoots.hC A n * W g) {n : ℕ} (hn : n ≠ 0) :
    ∑ᶠ c : GL (Fin k) K ⧸ Kx k V, fj V n c.out * W c.out = r ^ n * (A.map (· ^ n)).sum * W 1 := by
  obtain ⟨f1, f2, H⟩ := sum_translation_positiveHeckeWeight_eq_nsmul hZ hQ hG F ht k
  have z : ∀ n g, WeightedTranslationOperator (MonoidHom.id _) (Kx k V) (ColengthIndicator V t n) W g = r ^ n * FunctionFieldLFunctionRoots.hC A n * W g := fun n g => by
    rw [← hE, weightedTranslationOperator_apply _ (f1 _)]
    simp only [Lo.Zn, finsum_eq_if, ColengthIndicator, ite_mul, one_mul, zero_mul]
    rfl
  have := eq_zero_of_antidiagonal_sum_eq_zero (fun n => WeightedTranslationOperator (MonoidHom.id _) (Kx k V) (ColengthIndicator V t n)) (weightedTranslationOperator_injective _ fun c => by simp only [ColengthIndicator, colength_zero_iff_mem_maximalCompact])
    (fun n => WeightedTranslationOperator (MonoidHom.id _) (Kx k V) (HeckeWeightOfPosIndex V n) W - (r ^ n * if n = 0 then 0 else (A.map (· ^ n)).sum) • W) (fun n => funext fun g => ?_) n
  · simpa [weightedTranslationOperator_apply _ (f2 _), HeckeWeightOfPosIndex, hn, sub_eq_zero] using congrFun this 1
  have e := congrArg (PowerSeries.coeff n) (newton_identity_powerSeriesEulerOperator A)
  simp only [PowerSeriesEulerOperator, PowerSeries.coeff_mk, PowerSeries.coeff_mul] at e
  simp only [map_sub, map_smul, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_sub_distrib, Pi.zero_apply]
  rw [H _ _ W g fun c h hh => by simpa only [MonoidHom.id_apply, mul_assoc] using rk (g * c) h hh, sub_eq_zero, z, ← smul_mul_assoc, ← mul_smul_comm, ← e,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [z, ← mem_antidiagonal.1 hp, pow_add, smul_eq_mul]; ring

theorem finite_coset_support_localHeckeFunction {R : Type} [Field R] {ψ : AddChar K R} (hZ : Lo.ZMu) (fr : Lo.Fr V.1 t ψ) (ht : B.IsUnif V (t : K)) (j : ℤ) :
    {c : GL (Fin k) K ⧸ Kx k V | (fj V j c.out : Om) ≠ 0}.Finite := by
  have f0 : ∀ n, {c : GL (Fin k) K ⧸ Kx k V | Lo.Len V.1 t c.out n}.Finite := fun n => (hZ K V.1 t R ψ k fr 0 n 1 fun _ _ _ => rfl).1
  have e : ∀ (n : ℕ) (c : GL (Fin k) K), (fp V n c : Om) ≠ 0 → Lo.Len V.1 t c n := fun n c h => by
    obtain ⟨M, a, b⟩ := exists_integral_matrix_of_fp_ne_zero h
    exact ⟨fun x y => a ▸ (M x y).2, by simpa using b t ht⟩
  unfold fj
  split_ifs with h
  · lift j to ℕ using h
    exact (f0 j).subset fun c => e _ _
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
    refine (finite_coset_support_reindex (w := (ColengthIndicator V t n : _ → Om)) InverseTransposeHom inverseTransposeHom_inverseTransposeHom inverseTransposeHom_mem_Kg_iff ((f0 n).subset fun c h => by_contra fun a => h (if_neg a))
      fun g h hh => (colengthIndicator_biinvariant g h hh).2).subset fun c h => (if_pos ?_).trans_ne one_ne_zero
    rw [← len_inverseTransposeHom_inv_iff, inverseTransposeHom_inverseTransposeHom]; exact e _ _ (hn ▸ h)

theorem hecke_properties_of_premises : Lo.ZMu → OrbitSumCombinatorics.SubspaceSumOverFiniteField → G1 → LocalZetaHeckeIdentity → ConstantExtensionBaseChange.TwoPlaceOperatorRelation := by
  intro hZ hQ hG zt ka K Om _ _ _ _ gen K0 om ψ k F V V' j j' φ hφ
  have fr : ∀ V : P ka K, ∃ (t : Kˣ) (ψ' : AddChar K Om), B.IsUnif V (t : K) ∧ Lo.Fr V.1 t ψ' ∧ Nat.card (Lo.κ V.1) = Nat.card ka ^ V.deg := fun V => by
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ F.2.1 V
    lift t to Kˣ using (show t ≠ 0 by simpa using (valuation_unif_pos₃ ht).ne').isUnit
    obtain ⟨a, ψ', b, -⟩ := (hG ka K Om gen K0 om ψ k F).1 V t ht
    exact ⟨t, ψ', ht, b, a⟩
  have fin : ∀ (V : P ka K) j, {c : GL (Fin k) K ⧸ Kx k V | (fj V j c.out : Om) ≠ 0}.Finite := fun V j => by
    obtain ⟨t, ψ', a, b, -⟩ := fr V
    exact finite_coset_support_localHeckeFunction hZ b a j
  obtain ⟨t, ψ', ht, fr, hq⟩ := fr V
  have rk : ∀ g, Lo.IsRightIntegralInvariant₄ V.1 fun x => φ (g * PlaceInclusionGL k V x) := fun g x h hh => by
    simp only [map_mul, ← mul_assoc]
    exact hφ _ _ (fun W e _ => by simp [e]) ((kn_placeInclusionGL_iff_mem_Kg rfl h).2 hh)
  refine ⟨fin V j, fun _ _ => funext fun g => ?_, fun sq A g hs hj hA hg => ?_⟩
  · unfold hk
    by_cases e : V' = V
    · subst e
      simp only [mul_assoc, ← Pi.mulSingle_mul]
      exact finsum_coset_convolution_comm (W := fun x => φ (g * PlaceInclusionGL k V' x)) InverseTransposeHom inverseTransposeHom_inverseTransposeHom inverseTransposeHom_mem_Kg_iff (biinvariant_inverseTransposeHom_eq_inv fr) (fin _ _) (fin _ _) (localHeckeFunction_biinvariant _ _) (localHeckeFunction_biinvariant _ _) (rk g)
    · rw [finsum_mul_finsum_mul_comm _ _ _ (fin _ _) (fin _ _)]
      simp only [mul_assoc, (Pi.mulSingle_commute (f := fun _ => GL (Fin k) K) e _ _).eq]
  have hE := local_hecke_eigen_at_place hA ht hg
  have hr : (sq ^ V.deg) ^ 2 = Nat.card (Lo.κ V.1) := by rw [pow_right_comm, hs, hq, Nat.cast_pow]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · have := finsum_localHeckeFunction_eq_powerSum_mul hZ hQ hG F ht (rk g) (fun n x => by rw [← pow_mul]; exact hE n x) (n := n) (by omega)
    rw [← pow_mul, ← pow_mul, ← mul_assoc, mul_comm V.deg] at this
    simpa [ev, hk] using this
  by_cases h0 : 0 ∈ A V
  · have : ∀ x, φ (g * Pi.mulSingle V x) = 0 := fun x => by
      have := hecke_eigen_mul_central_uniformizer zt fr (rk g) hA.1 hr hE (x * (Lo.pw t 1)⁻¹)
      rwa [inv_mul_cancel_right, Multiset.prod_eq_zero h0, zero_mul] at this
    simp [hk, this, show φ g = 0 by simpa using this 1]
  have := finsum_localHeckeFunction_eq_powerSum_mul hZ hQ hG F ht (W := fun x => φ (g * PlaceInclusionGL k V (InverseTransposeHom x))) (fun x h hh => by
    simpa only [map_mul] using rk g _ _ ((inverseTransposeHom_mem_Kg_iff _).2 hh)) (fun n x => by rw [← pow_mul]; exact hecke_eigen_comp_inverseTranspose zt fr (rk g) hA.1 hr hE h0 n x) (n := n) (by omega)
  rw [← pow_mul, ← pow_mul, ← mul_assoc, mul_comm V.deg] at this
  refine (finsum_coset_out_reindex (J := Kx k V) InverseTransposeHom inverseTransposeHom_inverseTransposeHom inverseTransposeHom_mem_Kg_iff (fun c : GL (Fin k) K => fj V (-n) c * φ (g * PlaceInclusionGL k V c)) fun x h hh =>
    congrArg₂ (· * ·) (localHeckeFunction_biinvariant _ _ _ _ hh).2 (rk g x h hh)).symm.trans ?_
  simp only [biinvariant_inverseTransposeHom_eq_inv fr _ (localHeckeFunction_biinvariant _ _), fj_neg_inv (show (n : ℤ) ≠ 0 by omega)]
  simpa [ev] using this
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
