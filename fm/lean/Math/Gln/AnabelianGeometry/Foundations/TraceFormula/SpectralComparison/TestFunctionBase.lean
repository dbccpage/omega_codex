import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LevelCharacter
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.DegreeClassesLemmas
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]

theorem mem_proIwahori_of_valuation_lt_one {V : P ka K} {π : Kˣ} (un : B.IsUnif V (π : K)) {h : GL (Fin (k + 1)) K} (a : h ∈ Kx _ V) (b : ∀ a b, b ≤ a → V.1.valuation ((h.val - 1) a b) < 1) : MemProUnipotentIwahori V π h := fun p q => by
  split_ifs with e
  exacts [un.2 _ (b p q e), sub_mem (mem_boundedValuationMatrices_one_of_mem_Kx a) (one_mem_boundedValuationMatrices V) p q]

theorem mem_proIwahori_of_congruent_two {V : P ka K} {π : Kˣ} (un : B.IsUnif V (π : K)) {h : GL (Fin (k + 1)) K} (a : Cong V 2 h) : MemProUnipotentIwahori V π h :=
  mem_proIwahori_of_valuation_lt_one un a.1 fun p q => (mem_iwahoriRadical_of_mem_boundedValuationMatrices id un (by omega) (a.2 _ un) p q).2

theorem isC0_of_proUnipotentIwahori_equivariant (sc : ScC) {gen K0 om ψ} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {V : P ka K} {π : Kˣ} (un : B.IsUnif V (π : K)) {N : B.HDiv ka K} (hN : 0 ≤ N) (h2 : N V = 2)
    {φ : Fam ka K (k + 1) → Om} (i : Inv N φ) (χ : Fin (k + 1) → AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K V) Om) (ne : ∀ j, χ j ≠ 1)
    (e : ∀ g, IsAdelicFamily g → ∀ h, MemProUnipotentIwahori V π h → φ (g * Pi.mulSingle V h) = (∏ j, χ j (ResidueClassAtPlace V (AffineSimpleCoord π h j))) * φ g) : IsCuspFormWithoutCentralCharacter N φ := by
  have := finite_residueField_place₂ (local_hyp_one_of_isUnif fr un).ok V
  have := fr.2.2.1
  obtain ⟨f, f1, f2⟩ := V.max.exists_dual_map_eq_bot_of_notMem (x := 1) (fun h => (show V.1.valuation 1 < 1 from h).ne (map_one _)) inferInstance
  have c1 : ∀ x, V.1.valuation x < 1 → ψ.compAddMonoidHom f.toAddMonoidHom x = 1 := fun x hx => by
    have : f x = 0 := f2.le (Submodule.mem_map_of_mem hx)
    simp [this]
  have c2 : ∃ x ∈ V.1, ψ.compAddMonoidHom f.toAddMonoidHom x ≠ 1 := by
    obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 fr.2.2.2.2.2
    exact ⟨_, V.2.1 (c / f 1), by rw [Algebra.algebraMap_eq_smul_one]; simpa [f1] using hc⟩
  generalize ψ.compAddMonoidHom f.toAddMonoidHom = η at c1 c2
  obtain ⟨Ψ, p⟩ := exists_addChar_residueClass η c1
  have n1 : Ψ ≠ 1 := by rintro rfl; obtain ⟨x, a, b⟩ := c2; exact b (p x a)
  choose c hc using fun j => exists_addChar_eq_mulShift n1 (χ j)
  let l : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K V)ˣ := fun j => Units.mk0 (c j) fun z => ne j (AddChar.ext _ _ fun x => by simp [hc, z])
  obtain ⟨m, -, hm⟩ := exists_torus_conj_affineSimpleCoord (π := π) l _ (prod_lastCoordUnit (k := k) (∏ i, l i)).symm
  generalize ∏ i, l i = a at hm
  have ad := ad_single V m⁻¹
  have e' : ∀ g, IsAdelicFamily g → ∀ h, MemProUnipotentIwahori V π h → φ (g * Pi.mulSingle V h * Pi.mulSingle V m⁻¹) = Ψ (∑ j, LastCoordUnit k a j * ResidueClassAtPlace V (AffineSimpleCoord π h j)) * φ (g * Pi.mulSingle V m⁻¹) := fun g hg h hh => by
    have s : ∀ y : Fin (k + 1) → FunctionFieldLFunctionRoots.PlaceResidueField ka K V, Ψ (∑ i, y i) = ∏ i, Ψ (y i) := fun y => map_prod Ψ.toMonoidHom (fun i => Multiplicative.ofAdd (y i)) _
    have := e _ (ad_mul hg ad) _ (hm h hh).1
    simp only [mul_assoc g, ← Pi.mulSingle_mul, hc] at this ⊢
    simp only [s, ← (hm h hh).2]
    rw [show h * m⁻¹ = m⁻¹ * (m * h * m⁻¹) by group]
    exact this
  obtain ⟨a1, a2⟩ := residueClass_resLift a.1
  have a3 : V.1.valuation (FunctionFieldLFunctionRoots.resLift V a.1) = 1 := le_antisymm ((V.1.valuation_le_one_iff _).2 a1) (not_lt.1 fun z => a.ne_zero (a2.symm.trans ((residueClass_eq_zero_iff a1).2 z)))
  have C := sc ka K Om gen K0 om ψ k fr N V (fun g => φ (g * Pi.mulSingle V m⁻¹)) hN (fun g hg γ => by simpa only [mul_assoc] using (i _ (ad_mul hg ad)).1 γ) (fun g u hg hu => by
    have q : g * u * Pi.mulSingle V m⁻¹ = g * Pi.mulSingle V (u V) * Pi.mulSingle V m⁻¹ * update u V 1 := funext fun W => by
      by_cases z : W = V
      · subst z; simp
      · simp [z]
    have t : Cong V 2 (u V) := h2 ▸ hu V
    beta_reduce
    rw [q, (i _ (ad_mul (ad_mul hg (ad_single _ _)) ad)).2 _ fun W => ?_, e' g hg _ (mem_proIwahori_of_congruent_two un t)]
    · simp [residueClass_affineSimpleCoord_eq_zero un t]
    · by_cases z : W = V
      · subst z; simpa using HeckeRootBoundMain.cong_one W _
      · simpa [z] using hu W) ⟨π / FunctionFieldLFunctionRoots.resLift V a.1, η, by simpa only [B.IsUnif, map_div₀, a3, div_one] using un, c1, c2, fun g hg h h1 h3 => by
    have hh := mem_proIwahori_of_valuation_lt_one un h1 h3
    have i := affineSimpleCoord_mem hh
    have i1 := sum_mem fun (j : Fin k) (_ : j ∈ Finset.univ) => i j.castSucc
    have i2 := mul_mem a1 (i (Fin.last k))
    have e2 : (h.val - 1) (Fin.last k) 0 / (π / FunctionFieldLFunctionRoots.resLift V a.1) = FunctionFieldLFunctionRoots.resLift V a.1 * AffineSimpleCoord π h (Fin.last k) := by rw [affineSimpleCoord_last, div_div_eq_mul_div]; ring
    simp only [e' g hg h hh, e2, ← affineSimpleCoord_castSucc (π := π)]
    rw [p _ (add_mem i1 i2), residueClass_add i1 i2, (residueClass_sum_and_prod fun j : Fin k => i j.castSucc).1, residueClass_mul a1 (i _), a2]
    simp [LastCoordUnit, Fin.sum_univ_castSucc, (Fin.castSucc_lt_last _).ne]⟩
  refine ⟨hN, fun g hg => (i g hg).1, fun g u hg => (i g hg).2 u, fun j h1 h3 g hg => ?_⟩
  simpa only [mul_assoc, ← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one, mul_one] using C.2.2.2 j h1 h3 _ (ad_mul hg (ad_single V m))

variable {X : Ce ka K} {N' : B.HDiv X.kb X.L}
theorem exists_tn_of_local_functions (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N : B.HDiv ka K} {T} (hN : 0 ≤ N) (h0 : ∀ x ∉ T, N x = 0) {Φx : P ka K → G X k → Om} (bi : ∀ x ∈ T, IsBiinvariantCompactSupport X x (N x) (Φx x)) :
    ∃ Φ, IsProductOfLocalFunctions X N T Φ Φx := by
  choose ch hch using fun u x => (hB ka K X ℚ k hX hk x _ (hN x)).2.1 u
  refine ⟨fun u => if ∀ x ∉ T, ch u x ∈ Kb X x 0 then ∏ x ∈ T, Φx x (ch u x) else 0, hN, h0, bi, fun u c _ hc => ?_⟩
  have m : ∀ x, (c x)⁻¹ * ch u x ∈ Kb X x (N x) := fun x => Subgroup.subset_closure fun V hV => by
    have := cong_mul_inv (hc x V hV) (hch u x V hV)
    rwa [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  refine if_congr (forall₂_congr fun x hx => ?_) (Finset.prod_congr rfl fun x hx => ?_) rfl
  · have := m x
    rw [h0 x hx] at this
    rw [← Subgroup.mul_mem_cancel_right _ this (y := c x), mul_inv_cancel_left]
  · rw [← ((bi x hx).1 (c x) _ (m x)).2, mul_inv_cancel_left]

theorem isC0_Rop_kr_of_proUnipotentIwahori_equivariant [CharZero Om] [IsAlgClosed Om] (sc : ScC) (h : E0) (hE : TwoPlaceOperatorRelation) (hX : X.IsValidConstantExtension) {N} (hP : IsPullbackDivisor X N N') (hN : 0 ≤ N') {V} {π : X.Lˣ} (un : B.IsUnif V (π : X.L)) (h2 : N' V = 2)
    {I : Type} [Fintype I] (co : I → Om) (χ : I → Fin (k + 1) → AddChar (FunctionFieldLFunctionRoots.PlaceResidueField X.kb X.L V) Om) (ne : ∀ i j, χ i j ≠ 1) {φ} (hφ : Inv N' φ) (l) (hl : ∀ a ∈ l, N' a.1 = 0)
    {Φ} {Ψ : I → ExtendedMatrixFamily X (k + 1) → Om} (H : (∀ u, IsAdelicFamily u → Φ u = ∑ i, co i * Ψ i u) ∧ ∀ i, IsBiinvariant₂ N' (Ψ i) ∧ (∃ d, HasFiniteSupportInDegree N' d (Ψ i)) ∧
      ∀ u, IsAdelicFamily u → ∀ c, MemProUnipotentIwahori V π c → Ψ i ((Pi.mulSingle V c)⁻¹ * u) = (∏ j, χ i j (ResidueClassAtPlace V (AffineSimpleCoord π c j))) * Ψ i u) : IsCuspFormWithoutCentralCharacter N' (Rop X N' (kr l Φ) φ) := by
  have := hX.1
  obtain ⟨gen, K0, om, ψ, F⟩ := exists_isGlobalCharacterFrame₂ (Om := Om) hX.2.2.1
  obtain ⟨a, b⟩ : (∀ u, IsAdelicFamily u → kr l Φ u = ∑ i, co i * kr l (Ψ i) u) ∧ ∀ i, IsBiinvariant₂ N' (kr l (Ψ i)) ∧ (∃ d, HasFiniteSupportInDegree N' d (kr l (Ψ i))) ∧
      ∀ u, IsAdelicFamily u → ∀ c, MemProUnipotentIwahori V π c → kr l (Ψ i) ((Pi.mulSingle V c)⁻¹ * u) = (∏ j, χ i j (ResidueClassAtPlace V (AffineSimpleCoord π c j))) * kr l (Ψ i) u := by
    induction l with
    | nil => exact H
    | cons a l ih =>
      obtain ⟨p, q⟩ := ih fun b hb => hl b (by simp [hb])
      have z := hl a (by simp)
      obtain ⟨W, j⟩ := a
      have fi := finite_cosets_fj_ne_zero hE F (k + 1) W j
      refine ⟨fun u hu => ?_, fun i => ⟨biinvariant_kernel (q i).1 z, ⟨_, finiteSupportInDegree_kernel fi (q i).2.1.choose_spec⟩, fun u hu c hc => ?_⟩⟩
      · simp only [kr_cons_eq_finsum, p _ (isAdelicFamily_mulSingle_inv_mul hu _ _), mul_finsum, Finset.mul_sum, mul_left_comm (co _)]
        exact finsum_sum_comm _ _ fun i _ => fi.subset fun c hc => left_ne_zero_of_mul hc
      · have ne : W ≠ V := by rintro rfl; simp [h2] at z
        simp only [kr_cons_eq_finsum, mul_finsum]
        refine finsum_congr fun y => ?_
        rw [mul_left_comm, ← (q i).2.2 _ (isAdelicFamily_mulSingle_inv_mul hu _ _) c hc, (Pi.mulSingle_commute (f := fun _ => G X (k + 1)) ne y.out c).inv_inv.left_comm]
  have i := inv_comp_tf_iterate (spectralTwistedFrobenius_of_premises h) hX (by omega) hP hφ (X.n - 1)
  have e : Rop X N' (kr l Φ) φ = ∑ i, co i • Rop X N' (kr l (Ψ i)) φ := funext fun g => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, convolution_eq_finsum_quotient, mul_finsum]
    rw [← finsum_sum_comm _ _ fun i _ => (finite_levelCoset_support_of_hasFiniteSupportInDegree (b i).2.1.choose_spec).subset fun c hc => by simpa using left_ne_zero_of_mul (right_ne_zero_of_mul hc)]
    refine finsum_congr fun c => ?_
    split_ifs with z
    · simp only [a _ z, Finset.sum_mul, mul_assoc]
    · simp
  have z : IsCuspFormWithoutCentralCharacter N' (0 : ExtendedMatrixFamily X (k + 1) → Om) := ⟨hN, by simp, by simp, fun _ _ _ _ _ => ⟨0, by simp⟩⟩
  rw [e]
  refine Finset.sum_induction _ _ (fun p q s t => by simpa using HeckeRootBoundMain.c0_lin s t 1) z fun y _ => ?_
  have := isC0_of_proUnipotentIwahori_equivariant sc F un hN h2 (inv_rop_of_biinvariant h hX (by omega) hP (b y).1 hφ) (χ y) (ne y) fun g hg c hc => by
    rw [convolution_eq_finsum_quotient, convolution_eq_finsum_quotient, kernel_finsum_translate (b y).1 i hg (ad_single _ _), mul_finsum]
    refine finsum_congr fun u => ?_
    split_ifs with s
    · rw [(b y).2.2 _ s c hc, mul_assoc]
    · simp
  simpa using HeckeRootBoundMain.c0_lin this z (co y)

variable {D : WeightData ka K Om k} {r : ℤ} {W' : P ka K → G X k → Om} {Φ : ExtendedMatrixFamily X k → Om}
theorem biinvariant_finiteSupport_of_isProductOfLocalFunctions (h : E0) (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) (hP : IsPullbackDivisor X D.N N') (H : IsProductOfLocalFunctions X D.N D.T Φ (bx X D r W')) :
    IsBiinvariant₂ N' Φ ∧ HasFiniteSupportInDegree N' (D.b * -r) Φ ∧ LeftRightHeckeAgree N' Φ := by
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
    refine ⟨(Fintype.piFinset fun x : D.T => S x).image fun τ V => if e : b V ∈ D.T then τ ⟨_, e⟩ else 1, fun u hu z => ⟨?_, ?_⟩⟩
    · have := (ad_az_and_isDeg_az h hX hD (-r)).2
      rw [← B2.isDeg_mul_of_mem_Kx _ (h := az X D r * u) fun V => ?_, az_eq_az_one_zpow r, az_eq_az_one_zpow (-r), _root_.zpow_neg, inv_mul_cancel_left] at this
      · exact this
      · have := centralShift_mul_mem_integralGL h hB hX hk hD H hu z (hb' V)
        simp only [Pi.mul_apply, az, hb, CentralShiftAtPlace] at this ⊢
        split_ifs at this ⊢
        exacts [this, by rwa [inclusion_scalar_one] at this]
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

end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
