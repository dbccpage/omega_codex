import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.BiInvariance
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.CongruenceGroup
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]
open Cv.WhittakerUnfolding

theorem valuation_det_eq_one_of_mem_maximalCompact₂ {V : P ka K} {g : GL (Fin k) K} (h : g ∈ Kx k V) : V.1.valuation g.val.det = 1 := by
  obtain ⟨g, rfl⟩ := h
  exact (congrArg V.1.valuation (V.1.subtype.map_det g.val)).symm.trans (V.1.valuation_unit (GeneralLinearGroup.det g))

variable {X : Ce ka K} {D : WeightData ka K Om k} {r : ℤ} {W' : P ka K → G X k → Om} {Φ Ψ φ : ExtendedMatrixFamily X k → Om} {N' : B.HDiv X.kb X.L}
theorem productOfLocalFunctions_biinvariant_finite_heckeAgree (h : E0) (hB : ClosureApproximationDescent) (h1 : E1) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) (hP : IsPullbackDivisor X D.N N') (H : IsProductOfLocalFunctions X D.N D.T Φ (bx X D r W')) :
    IsBiinvariant₂ N' Φ ∧ HasFiniteSupportInDegree N' (0 - D.b * r) Φ ∧ LeftRightHeckeAgree N' Φ := by
  obtain ⟨b, hb, -⟩ := exists_place_map_ov_iff_finite_fibers h hX
  have hb' := fun V => (hb _ V).2 rfl
  have r1 : ∀ u c, IsAdelicFamily u → IsInPrincipalCongruenceLevel N' c → Φ (u * c) = Φ u := fun u c hu hc => by
    choose d hd using fun x => (hB ka K X ℚ k hX hk x (D.N x) (H.1 x)).2.1 u
    rw [H.2.2.2 u d hu hd, H.2.2.2 _ d (ad_mul hu (isAdelicFamily_of_mem_level hc)) fun x V hV => ?_]
    rw [Pi.mul_apply, ← mul_assoc]
    exact mul_mem (cong_iff_mem_localCongruenceSubgroup.1 (hd x V hV)) (cong_iff_mem_localCongruenceSubgroup.1 (hP x V hV ▸ hc V))
  have r2 : ∀ u c, IsAdelicFamily u → IsInPrincipalCongruenceLevel N' c → Φ u ≠ 0 → Φ (c * u) = Φ u := fun u c hu hc z => by
    rw [← r1 u (u⁻¹ * c * u) hu fun V => cong_conj_of_product_ne_zero h hB hX hk hD H hu z (hc V), mul_assoc, mul_inv_cancel_left]
  have bi : IsBiinvariant₂ N' Φ := fun u c hu hc => ⟨by
    by_cases z : Φ (c * u) = 0
    · by_contra e; exact e (r2 u c hu hc fun a => e (z.trans a.symm))
    · rw [← r2 _ _ (ad_mul (isAdelicFamily_of_mem_level hc) hu) (kn_inv hc) z, inv_mul_cancel_left], r1 u c hu hc⟩
  refine ⟨bi, ?_, leftRightHeckeAgree_of_support bi fun u V hu z e => (mem_kx_and_exists_cong_of_tn_ne_zero h hB hX hk H hu z).1 V fun ⟨x, a, c⟩ => ?_⟩
  · choose! S hS using fun x hx => (H.2.2.1 x hx).2
    obtain ⟨E, e1, e2, -⟩ := (h1 ka K X ℚ k hX hk).1 (Finsupp.single D.z (-(D.M * r * k)))
    refine ⟨(Fintype.piFinset fun x : D.T => S x).image fun τ V => if e : b V ∈ D.T then τ ⟨_, e⟩ else 1, fun u hu z => ⟨⟨E, ?_, fun V t ht => ?_⟩, ?_⟩⟩
    · rw [e2, B.HDiv.deg, Finsupp.sum_single_index (by simp), WeightData.b]; push_cast; ring
    · have := valuation_det_eq_one_of_mem_maximalCompact₂ (centralShift_mul_mem_integralGL h hB hX hk hD H hu z (hb' V))
      rw [e1 _ V (hb' V), Finsupp.single_apply]
      rw [CentralShiftAtPlace] at this
      by_cases e : b V = D.z
      · have u1 := (localExtensionProperties_of_isUnif h hX hD.2.1).up V (e ▸ hb' V)
        rw [if_pos e, io_sc_eq_sc_map, Units.val_mul, det_mul, map_mul] at this
        rw [if_pos e.symm, eq_inv_of_mul_eq_one_right this, le_antisymm (u1.2 _ ht.1) (ht.2 _ u1.1), _root_.zpow_neg, _root_.zpow_mul _ _ (k : ℤ)]
        have : ∀ a : X.Lˣ, (sc k a).val.det = a.val ^ k := fun a => by simp [sc]
        rw [this]; simp
      · rw [if_neg e, inclusion_scalar_one, one_mul] at this
        rw [if_neg (Ne.symm e), this, zpow_zero]
    · obtain ⟨a, c⟩ := mem_kx_and_exists_cong_of_tn_ne_zero h hB hX hk H hu z
      choose! c c1 c2 using c
      choose! τ t1 t2 using fun x hx => hS x hx _ (c2 x hx)
      refine ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun x : D.T => t1 x x.2), fun V => ?_⟩
      rw [hP _ V (hb' V), Pi.mul_apply, Pi.inv_apply]
      split_ifs with e
      · simpa [mul_assoc, cong_iff_mem_localCongruenceSubgroup] using mul_mem (cong_iff_mem_localCongruenceSubgroup.1 (mem_kb_iff_cong.1 (t2 _ e) V (hb' V))) (cong_iff_mem_localCongruenceSubgroup.1 (c1 _ e V (hb' V)))
      · rw [H.2.1 _ e, inv_one, one_mul]
        exact cong_zero_of_mem_Kx₂ (a V fun ⟨x, p, q⟩ => e ((hb _ _).1 q ▸ p))
  · have := (hD.2.2.2.2 x a).1.1
    rw [← hP x V c] at this; omega

theorem convolution_eq_finsum_quotient (g) : Rop X N' Ψ φ g = ∑ᶠ c : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N', (if IsAdelicFamily c.out then Ψ c.out else 0) * φ ((tf X)^[X.n - 1] (g * c.out)) :=
  finsum_congr fun c => by rw [finsum_eq_if, ite_mul, zero_mul]

omit [Field Om] in
theorem inv_comp_tf_iterate (T : BaseChangeBasicFacts) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N} (hP : IsPullbackDivisor X N N') (h : Inv N' φ) (n : ℕ) : Inv N' fun g => φ ((tf X)^[n] g) := by
  have T := T ka K X ℚ k hX hk
  induction n with
  | zero => exact h
  | succ n ih =>
    intro g hg
    have := ih _ ((T g g).2.2.1.2 hg)
    simp only [iterate_succ_apply, fun a b => (T a b).1, (T g g).2.2.2.2.2.1]
    exact ⟨fun γ => this.1 _, fun c hc => this.2 _ (((T c c).2.2.2.2.1 _ _ hP).2 hc)⟩

theorem kernel_finsum_translate (b : IsBiinvariant₂ N' Ψ) (h : Inv N' φ) {g a : ExtendedMatrixFamily X k} (hg : IsAdelicFamily g) (ha : IsAdelicFamily a) :
    ∑ᶠ c : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N', (if IsAdelicFamily c.out then Ψ c.out else 0) * φ (g * a * c.out) = ∑ᶠ c : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N', (if IsAdelicFamily c.out then Ψ (a⁻¹ * c.out) else 0) * φ (g * c.out) := by
  rw [← finsum_coset_out_mul_left (fun c => (if IsAdelicFamily c then Ψ (a⁻¹ * c) else 0) * φ (g * c)) (fun c u hu => ?_) a]
  · simp only [ad_mul_iff' ha, inv_mul_cancel_left, mul_assoc]
  · have hu := mem_jn_iff_kn.1 hu
    simp only [ad_mul_iff (isAdelicFamily_of_mem_level hu)]
    split_ifs with e
    · rw [← mul_assoc, ← mul_assoc, (b _ _ (ad_mul (isAdelicFamily_inv₂ ha) e) hu).2, (h _ (ad_mul hg e)).2 _ hu]
    · simp

theorem heckeKernelTrace_of_traceFormula : E0 → ClosureApproximationDescent → E1 → WeightLiftsMatch → TwoPlaceOperatorRelation → DistinctLegsProduct → BaseChangeBasicFacts → BaseChangeAuxiliaryClaim := by
  rintro h hB h1 - hE - T ka K _ _ _ X Om _ _ k hX hk _ D N' hD hP r l Φ ⟨W', -, H⟩ hl
  have := hX.1
  obtain ⟨gen, K0, om, ψ, F⟩ := exists_isGlobalCharacterFrame₂ (Om := Om) hX.2.2.1
  obtain ⟨b, f, s⟩ : IsBiinvariant₂ N' (kr l Φ) ∧ HasFiniteSupportInDegree N' (dl l - D.b * r) (kr l Φ) ∧ LeftRightHeckeAgree N' (kr l Φ) := by
    induction l with
    | nil => exact productOfLocalFunctions_biinvariant_finite_heckeAgree h hB h1 hX hk hD hP H
    | cons a l ih =>
      obtain ⟨b, f, s⟩ := ih fun b hb => hl b (by simp [hb])
      obtain ⟨p, q⟩ := hl a (by simp)
      refine ⟨biinvariant_kernel b q, ?_, leftRightHeckeAgree_kernel hE F b s q p⟩
      rw [show dl (a :: l) - D.b * r = a.1.deg * a.2 + (dl l - D.b * r) by simp [dl, add_sub_assoc]]
      exact finiteSupportInDegree_kernel (finite_cosets_fj_ne_zero hE F k _ _) f
  refine ⟨b, f, s, fun φ V j g hφ hV hg => ?_⟩
  have i := inv_comp_tf_iterate T hX hk hP hφ (X.n - 1)
  refine ⟨fun g hg => ⟨fun γ => ?_, fun c hc => ?_⟩, ?_⟩
  · refine finsum_congr fun c => finsum_congr fun e => ?_
    rw [mul_assoc]; exact congrArg _ ((i _ (ad_mul hg e)).1 γ)
  · rw [convolution_eq_finsum_quotient, convolution_eq_finsum_quotient, kernel_finsum_translate b i hg (isAdelicFamily_of_mem_level hc)]
    refine finsum_congr fun u => ?_
    split_ifs with e
    · rw [(b _ _ e (kn_inv hc)).1]
    · rfl
  · simp only [ConstantExtensionBaseChange.hk, convolution_eq_finsum_quotient, kernel_finsum_translate b i hg (ad_single _ _)]
    rw [← (finsum_mul_finite_and_comm _ _ (finite_cosets_fj_ne_zero hE F k V j) fun a => ?_).2]
    · refine finsum_congr fun c => ?_
      split_ifs with e
      · simp only [kr_cons_eq_finsum, finsum_mul, mul_assoc]
      · simp
    · obtain ⟨R, f⟩ := f
      refine (R.finite_toSet.image fun t => ((Pi.mulSingle V a.out * t : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N')).subset fun c hc => ?_
      have := left_ne_zero_of_mul hc
      split_ifs at this with e
      · obtain ⟨-, t, p, q⟩ := f _ (isAdelicFamily_mulSingle_inv_mul e _ _) this
        exact ⟨t, p, (QuotientGroup.eq.2 (mem_jn_iff_kn.2 (by rwa [_root_.mul_inv_rev, mul_assoc]))).trans c.out_eq'⟩
      · exact (this rfl).elim
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
