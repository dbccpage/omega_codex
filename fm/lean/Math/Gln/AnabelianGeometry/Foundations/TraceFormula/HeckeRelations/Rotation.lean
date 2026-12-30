import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.RotationNonvanishing
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.RotationAdjoint
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LocalGroups
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.MatrixRankBaseChange
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om] {X : Ce ka K} {V : P X.kb X.L} {N' : B.HDiv X.kb X.L}

theorem deg_pl_eq_deg (h : E0) (hX : X.IsValidConstantExtension) : (pl X V).deg = V.deg := by
  obtain ⟨-, n1, -, -, -, h3, h4⟩ := h ka K X ℚ 1 hX le_rfl
  obtain ⟨x, hx, -⟩ := (h3 V).1
  exact (Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ n1) ((((h4 x).2.1 V hx).1).trans ((h4 x).2.1 _ (ov_pl_of_e0 h hX hx)).1.symm)).symm

theorem fj_tg_eq_fj_pl (h : E0) (hX : X.IsValidConstantExtension) (j) (c : G X k) : (fj V j (tg X c) : Om) = fj (pl X V) j c := by
  have pc := pl_eq_comap_theta₂ h hX V
  have key : ∀ j (c : G X k), (fp V j (tg X c) : Om) = fp (pl X V) j c := fun j c => by
    have e : ∀ s, V.1.valuation (tg X c).val.det = V.1.valuation ((X.θ : X.L →+* X.L) s) ^ j ↔ (pl X V).1.valuation c.val.det = (pl X V).1.valuation s ^ j := fun s => by
      rw [← map_zpow₀, ← map_zpow₀, ← map_zpow₀, ← valuation_map_eq_iff_of_comap_eq _ pc.symm, RingHom.map_det]; rfl
    by_cases a : ∃ M : Matrix (Fin k) (Fin k) (pl X V).1, M.map (pl X V).1.subtype = c.val ∧ ∀ t, B.IsUnif (pl X V) t → (pl X V).1.valuation c.val.det = (pl X V).1.valuation t ^ j
    · obtain ⟨M, a, b⟩ := a
      let ρ : (pl X V).1 →+* V.1 := (X.θ : X.L →+* X.L).restrict _ _ fun x hx => by rwa [pc] at hx
      have : IsLocalHom ρ := ⟨fun x hx => by
        rw [ValuationSubring.valuation_eq_one_iff] at hx ⊢
        rw [← map_one (pl X V).1.valuation, ← valuation_map_eq_iff_of_comap_eq _ pc.symm, map_one, map_one]; exact hx⟩
      rw [fp_eq_prod_of_residue_rank M a b, fp_eq_prod_of_residue_rank (M.map ρ) (show _ = c.val.map _ by rw [← a]; rfl) fun t ht => ?_, deg_pl_eq_deg h hX,
        ← MatrixRankFieldExtension.rank_map_field (IsLocalRing.ResidueField.map ρ)]
      · rfl
      · obtain ⟨s, hs, rfl⟩ := exists_isUnif_pl_theta_eq h hX ht
        exact (e s).2 (b s hs)
    · refine Eq.trans (dif_neg fun ⟨M, b, d⟩ => a ?_) (Eq.symm (a := fp _ _ _) (dif_neg a))
      have : IsIntegralMatrixAtPlace (pl X V) c := (isIntegralAtPlace_twist_iff h hX).1 fun x y => b ▸ (M x y).2
      exact ⟨fun x y => ⟨_, this x y⟩, rfl, fun s hs => (e s).1 (d _ (isUnif_theta_of_isUnif_pl h hX hs))⟩
  rw [fj, fj, ← map_inv, key, key]

theorem finsum_cosets_reindex_tg (h : E0) (hX : X.IsValidConstantExtension) (F : G X k → Om) (hF : ∀ c, ∀ u ∈ Kx k V, F (c * u) = F c) :
    ∑ᶠ c : G X k ⧸ Kx k V, F c.out = ∑ᶠ c : G X k ⧸ Kx k (pl X V), F (tg X c.out) := by
  have tb : Bijective (tg X : G X k → _) := by
    have : (tg X : G X k → _)^[X.n - 1 + 1] = id := by rw [Nat.sub_add_cancel (one_le_constantExtensionDegree h hX)]; exact funext (tg_iterate_n_eq_self h hX)
    exact ⟨Injective.of_comp (f := (tg X)^[X.n - 1]) (by rw [← iterate_succ, this]; exact injective_id),
      Surjective.of_comp (g := (tg X)^[X.n - 1]) (by rw [← iterate_succ', this]; exact surjective_id)⟩
  let E : G X k ⧸ Kx k (pl X V) ≃ G X k ⧸ Kx k V := Quotient.congr (Equiv.ofBijective _ tb) fun a b => by
    simp only [QuotientGroup.leftRel_apply, Equiv.ofBijective_apply]
    rw [← map_inv, ← map_mul, twist_mem_maximalCompact_iff h hX]
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun c => ?_
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) (tg X c.out)
  rw [show E c = (tg X c.out : G X k) from congrArg E c.out_eq.symm, e, hF _ _ u.2]

theorem exists_gl_charpoly_eq_of_irreducible {Q : K[X]} (hQ : Irreducible Q) {δ : G X k} (e : Q.map (algebraMap K X.L) = δ.val.charpoly) : ∃ γ : GL (Fin k) K, γ.val.charpoly = Q := by
  have m : Q.Monic := monic_of_injective (algebraMap K X.L).injective (e ▸ charpoly_monic _)
  have d : Q.coeff 0 ≠ 0 := fun z => δ.det_ne_zero (by rw [det_eq_sign_charpoly_coeff, ← e, coeff_map, z]; simp)
  obtain rfl : k = Q.natDegree := by simpa using (congrArg natDegree e).symm
  obtain ⟨M, this⟩ : ∃ M : Matrix (Fin Q.natDegree) (Fin Q.natDegree) K, M.charpoly = Q :=
    ⟨_, (charpoly_leftMulMatrix (AdjoinRoot.powerBasis hQ.ne_zero)).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic m)⟩
  exact ⟨GeneralLinearGroup.mkOfDetNeZero M (by rw [det_eq_sign_charpoly_coeff, this]; simpa using d), this⟩

theorem fd_of_tn_of_el [CharZero Om] (hC : TwistedClassNorms) (hG : ClassSumVolumeFactorization) (hF : SupportedCharpolySet) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (z : P ka K) {N T} {Φ : ExtendedMatrixFamily X k → Om} {Φx} (hP : IsPullbackDivisor X N N') (H : IsProductOfLocalFunctions X N T Φ Φx)
    (e : IsEllipticSupported X Φ) : HasFiniteTwistedSupport X N' Φ := fun d => by
  have hC := hC ka K X Om k hX hk
  refine ((hF ka K X Om k hX hk N T Φ Φx H).1.biUnion (t := fun Q => {c : Cls N' k | IsAdelicFamily (Quot.out c) ∧ IsDeg (Quot.out c) d ∧ ∃ δ, Q = (TwistedNorm₃ X δ).val.charpoly ∧
    Φ ((Quot.out c)⁻¹ * cst δ * tf X (Quot.out c)) ≠ 0}) ?_).subset fun c ⟨a, b, δ, q⟩ => Set.mem_biUnion ⟨δ, ⟨_, a, q⟩, rfl⟩ ⟨a, b, δ, rfl, q⟩
  rintro _ ⟨δ, s, rfl⟩
  obtain ⟨Q, q⟩ := (hC δ).1
  have i := e δ s Q q
  obtain ⟨γ, rfl⟩ := exists_gl_charpoly_eq_of_irreducible i q
  obtain ⟨u, p⟩ := ((hC δ).2 γ i).1 q
  obtain ⟨_, g⟩ := hG ka K Om k 0 z γ
  refine ((g X N N' T Φ Φx _ hX hP H p).1 d).subset fun c ⟨a, b, δ', r, s⟩ => ⟨a, b, ?_⟩
  obtain ⟨v, p'⟩ := ((hC δ').2 γ i).1 (q.trans r)
  obtain ⟨w, -, t⟩ := (((hC _).2 γ i).2 p).2 _ p'
  refine ⟨w * v⁻¹, ?_⟩
  rwa [show (w * v⁻¹)⁻¹ * (u⁻¹ * δ * tg X u) * tg X (w * v⁻¹) = v * (w⁻¹ * (u⁻¹ * δ * tg X u) * tg X w) * (tg X v)⁻¹ by
    rw [map_mul, map_inv]; group, ← t, show v * (v⁻¹ * δ' * tg X v) * (tg X v)⁻¹ = δ' by group]

theorem twisted_kernel_sum_invariant (h : E0) (hX : X.IsValidConstantExtension) {N} (hP : IsPullbackDivisor X N N') {Ψ : ExtendedMatrixFamily X k → Om} (b : IsBiinvariant₂ N' Ψ) (γ : G X k) (g g' u u' : ExtendedMatrixFamily X k) (a : IsAdelicFamily g) (a' : IsAdelicFamily g') (c : IsInPrincipalCongruenceLevel N' u) (c' : IsInPrincipalCongruenceLevel N' u') :
    ∑ᶠ δ : G X k, Ψ ((cst γ * g' * u')⁻¹ * cst δ * tf X (cst γ * g * u)) = ∑ᶠ δ : G X k, Ψ (g'⁻¹ * cst δ * tf X g) := by
  have := hX.1
  rw [← finsum_comp_equiv ((Equiv.mulLeft γ).trans (Equiv.mulRight (tg X γ)⁻¹))]
  refine finsum_congr fun δ => ?_
  have ad := ad_mul (ad_mul (isAdelicFamily_inv₂ a') (isAdelicFamily_const hX.2.2.1 δ)) (ad_tf h hX a)
  rw [← (b _ _ ad (kn_inv c')).1, ← (b _ _ (ad_mul (isAdelicFamily_of_mem_level (kn_inv c')) ad) (kn_tf h hX hP c)).2, tf_mul₂, tf_mul₂]
  congr 1
  show _ * ((cst γ : ExtendedMatrixFamily X k) * cst δ * (tf X (cst γ))⁻¹) * _ = _
  group

theorem rotation_of_premises : OrbitSumFubini → E0 → TwistedClassNorms → ClassSumVolumeFactorization → SupportedCharpolySet → TwoPlaceOperatorRelation → DistinctLegsProduct → LegRotationProperties := by
  rintro hG h hC hGE hF hE hT ka K _ _ _ X Om _ _ k hX hk _ D N' hD hP r l Φ ⟨-, hl⟩ ⟨W', -, H⟩
  have hB := localGroups_of_constantExtension h
  have := hX.1
  obtain ⟨gen, K0, om, ψ, F⟩ := exists_isGlobalCharacterFrame₂ (Om := Om) hX.2.2.1
  have fin := finite_cosets_fj_ne_zero hE F k
  have nz := (pullbackLevel_nonneg_and_eq_zero_iff h hX hD hP).2
  simp only [← nz] at hl
  have k1 : IsInPrincipalCongruenceLevel N' (1 : ExtendedMatrixFamily X k) := fun _ => cong_one _ _
  have b0 : IsBiinvariant₂ N' Φ := fun u a hu ha => ⟨by simpa using productOfLocalFunctions_level_biinvariant h hB hX hk hP H hu ha k1, by simpa using productOfLocalFunctions_level_biinvariant h hB hX hk hP H hu k1 ha⟩
  have h0 : ∀ u V, IsAdelicFamily u → Φ u ≠ 0 → N' V = 0 → u V ∈ Kx k V := fun u V hu z e => (mem_kx_and_exists_cong_of_tn_ne_zero h hB hX hk H hu z).1 V fun ⟨x, a, c⟩ => (nz V).1 e x a c
  have key : ∀ l : List (P X.kb X.L × ℤ), (∀ a ∈ l, a.2 ≠ 0 ∧ N' a.1 = 0) → IsBiinvariant₂ N' (kr l Φ) ∧ LeftRightHeckeAgree N' (kr l Φ) ∧ ∃ T Φx, IsProductOfLocalFunctions X D.N T (kr l Φ) Φx := fun l hl => by
    induction l with
    | nil => exact ⟨b0, leftRightHeckeAgree_of_support b0 h0, _, _, H⟩
    | cons a l ih =>
      obtain ⟨b, s, T, Φx, t⟩ := ih fun b hb => hl b (by simp [hb])
      obtain ⟨p, q⟩ := hl a (by simp)
      refine ⟨biinvariant_kernel b q, leftRightHeckeAgree_kernel hE F b s q p, ?_⟩
      obtain ⟨x, hx, -⟩ := ((h ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 a.1).1
      have := hT ka K X Om k hX hk _ _ _ _ x a.1 a.2 t hx
      by_cases e : x ∈ T
      · exact ⟨_, _, (this.2 e (hP x _ hx ▸ q)).choose_spec⟩
      · exact ⟨_, _, this.1 e⟩
  obtain ⟨b, -, T, Φx, t⟩ := key l hl
  refine ⟨fd_of_tn_of_el hC hGE hF hX hk D.z hP t, fun l' u p => ?_, fun d => ⟨?_, ?_⟩⟩
  · clear t b
    induction p generalizing u with
    | nil => exact fun _ => rfl
    | cons a _ ih =>
      intro hu
      rw [kr_cons_eq_finsum, kr_cons_eq_finsum]
      exact finsum_congr fun c => congrArg _ (ih (fun b hb => hl b (by simp [hb])) _ (isAdelicFamily_mulSingle_inv_mul hu _ _))
    | swap a c l =>
      intro hu
      obtain ⟨p, q⟩ := hl c (by simp)
      refine Eq.trans ?_ ((key (a :: l) fun b hb => hl b (List.mem_cons_of_mem _ hb)).2.1 _ _ u p q hu).symm
      rw [kr_cons_eq_finsum]
      refine (finsum_congr fun y => congrArg _ ((key l fun b hb => hl b (by simp [hb])).2.1 _ _ _ p q (isAdelicFamily_mulSingle_inv_mul hu _ _))).trans ?_
      simp only [kr, ConstantExtensionBaseChange.hk, one_mul, mul_assoc]
      exact finsum_mul_finsum_mul_comm _ _ _ (fin _ _) (fin _ _)
    | trans p _ i i' => exact fun hu => (i' (fun b hb => hl b (p.mem_iff.2 hb)) u hu).trans (i hl u hu)
  · simp only [Tr, TwistedKernelTrace, finsum_mem_univ]
    have a := ad_az_and_isDeg_az h hX hD 1
    rw [mul_one] at a
    refine degreeClassIntegral_add_of_central hX _ (fun γ g u a c => twisted_kernel_sum_invariant h hX hP b γ g g u u a a c c) (az_mem_center 1) a.1 a.2 fun g => finsum_congr fun δ => congrArg _ ?_
    rw [tf_mul₂, tf_az_fixed h hX, mul_assoc, ← mul_assoc (cst δ), Subgroup.mem_center_iff.1 (az_mem_center 1) (cst δ)]; group
  rintro V j l rfl fd
  obtain ⟨p, q⟩ := hl _ List.mem_cons_self
  obtain ⟨b, s, T, Φx, t⟩ := key l fun b hb => hl b (by simp [hb])
  have q' : N' V = 0 := by
    obtain ⟨x, hx, -⟩ := ((h ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).1
    rw [hP x V hx, ← hP x _ (ov_pl_of_e0 h hX hx)]; exact q
  have f2 := (hF ka K X Om k hX hk _ _ _ _ t).2
  have e : ∀ (g a : ExtendedMatrixFamily X k) δ, (g * a)⁻¹ * cst δ * tf X g = a⁻¹ * (g⁻¹ * cst δ * tf X g) := fun g a δ => by group
  simp only [Tr, TwistedKernelTrace, finsum_mem_univ]
  rw [← deg_pl_eq_deg h hX]
  refine Eq.trans ?_ ((degreeClassIntegral_hecke_adjoint hG h hF hX hk q p (fin _ _) (fun g g' => ∑ᶠ δ : G X k, kr l Φ (g'⁻¹ * cst δ * tf X g)) (twisted_kernel_sum_invariant h hX hP b)
    ((fd d).subset fun c ⟨a, b, y, z, w⟩ => ⟨a, b, ?_⟩)).trans ?_)
  · refine finsum_congr fun c => finsum_congr fun a => congrArg (· / _) ?_
    simp only [kr_cons_eq_finsum, ← e]
    exact (finsum_mul_finite_and_comm _ _ (fin _ _) fun y => f2 _ _ (ad_mul a.1 (ad_single _ _)) (ad_tf h hX a.1)).2
  · obtain ⟨δ, w⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero w)
    exact ⟨δ, kr_cons_ne_zero hX.2.2.1 hk b0 q (fun u a z => h0 u _ a z q) l j (ad_inv_mul_cst_mul_tf h hX hk a δ) z (e _ _ _ ▸ w)⟩
  · refine finsum_congr fun c => finsum_congr fun a => congrArg (· / _) ?_
    refine (finsum_mul_finite_and_comm _ _ (fin _ _) fun y => f2 _ _ a.1 (ad_tf h hX (ad_mul a.1 (ad_single _ _)))).2.symm.trans (finsum_congr fun δ => Eq.symm ?_)
    have ad := ad_inv_mul_cst_mul_tf h hX hk a.1 δ
    refine (s V j _ p q' ad).trans ((finsum_cosets_reindex_tg h hX (fun y : G X k => fj V (-j) y * kr l Φ ((Quot.out c)⁻¹ * cst δ * tf X (Quot.out c) * B2.PlaceInclusionGL k V y)) fun y u hu => ?_).trans
      (finsum_congr fun y => ?_))
    · rw [(localHeckeFunction_biinvariant _ _ _ _ hu).2, map_mul, ← mul_assoc]
      exact congrArg _ (b _ _ (ad_mul ad (ad_single _ _)) (kn_mulSingle q' hu)).2
    · rw [fj_tg_eq_fj_pl h hX, tf_mul₂, (spectralTwistedFrobenius_of_premises h ka K X ℚ k hX hk 1 1).2.2.2.2.2.2, ← mul_assoc]; rfl
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
