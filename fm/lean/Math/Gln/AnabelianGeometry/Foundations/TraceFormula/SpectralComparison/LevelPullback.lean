import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.KernelTrace
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.TwistedConjugationAction
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.FiniteDimension
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Eigenforms.CommutingOperators
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]
variable {X : Ce ka K} {D : WeightData ka K Om k} {Φ Ψ φ : ExtendedMatrixFamily X k → Om} {N' : B.HDiv X.kb X.L}

theorem isUnif_theta_of_isUnif_pl (h : E0) (hX : X.IsValidConstantExtension) {W s} (hs : B.IsUnif (pl X W) s) : B.IsUnif W (X.θ s) := by
  have e := (pl_eq_comap_theta₂ h hX W).symm
  refine ⟨(valuation_map_lt_one_iff_of_comap_eq₅ _ e s).2 hs.1, fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := X.θ.surjective a
  exact (valuation_map_le_iff_of_comap_eq₂ _ e a s).2 (hs.2 _ ((valuation_map_lt_one_iff_of_comap_eq₅ _ e a).1 ha))

theorem comp_twist_mem_forms (h : E0) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (a : φ ∈ B2.CuspidalFunctions X.kb X.L Om k) : (fun g => φ (tf X g)) ∈ B2.CuspidalFunctions X.kb X.L Om k := by
  have T := spectralTwistedFrobenius_of_premises h ka K X ℚ k hX hk
  have := hX.1
  have hB := FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1
  refine ⟨fun g hg => a.1 _ (mt (T g g).2.2.1.1 hg), fun j h1 h2 g hg => ?_⟩
  obtain ⟨D₀, H⟩ := a.2 j h1 h2 _ ((T g g).2.2.1.2 hg)
  let e := Equiv.ofBijective _ (pl_bijective h hX)
  let σ : (P X.kb X.L → X.L) ≃ (P X.kb X.L → X.L) := Equiv.arrowCongr e.symm X.θ.toEquiv
  have s0 : ∀ a V, σ a V = (X.θ : X.L →+* X.L) (a (pl X V)) := fun _ _ => rfl
  have s1 : ∀ a, σ a ∈ PadicSections.K.RepartitionSpace X.kb X.L ↔ a ∈ PadicSections.K.RepartitionSpace X.kb X.L := fun a => by
    have : ∀ V, σ a V ∈ V.1 ↔ a (e V) ∈ (e V).1 := fun V => by
      show _ ↔ _ ∈ (pl X V).1
      rw [pl_eq_comap_theta₂ h hX]; rfl
    refine ⟨fun b => mem_rrAA_of_finite_nonintegral hX.2.2.1 _ ?_, fun b => mem_rrAA_of_finite_nonintegral hX.2.2.1 _ ?_⟩
    · refine (Set.Finite.preimage e.symm.injective.injOn (eventually_mem_of_mem_rrAA hB b)).subset fun V hV c => hV ?_
      simpa using (this _).1 c
    · exact (Set.Finite.preimage e.injective.injOn (eventually_mem_of_mem_rrAA hB b)).subset fun V hV c => hV ((this _).2 c)
  have s2 : ∀ E a, σ a ∈ PadicSections.K.RrA (Finsupp.equivMapDomain e.symm E) ↔ a ∈ PadicSections.K.RrA E := fun E a => by
    have : ∀ V s, V.1.valuation (σ a V) ≤ V.1.valuation ((X.θ : X.L →+* X.L) s) ^ (-E (pl X V)) ↔ (pl X V).1.valuation (a (pl X V)) ≤ (pl X V).1.valuation s ^ (-E (pl X V)) := fun V s => by
      rw [← map_zpow₀, ← map_zpow₀, ← map_zpow₀, s0, valuation_map_le_iff_of_comap_eq₂ _ (pl_eq_comap_theta₂ h hX V).symm]
    refine ⟨fun b V s hs => ?_, fun b V t ht => ?_⟩
    · obtain ⟨V, rfl⟩ := (pl_bijective h hX).2 V
      exact (this V s).1 (b V _ (isUnif_theta_of_isUnif_pl h hX hs))
    · obtain ⟨s, hs, rfl⟩ := exists_isUnif_pl_theta_eq h hX ht
      exact (this V s).2 (b _ s hs)
  have s3 : ∀ a b f, σ (a - b - PadicSections.K.PrincipalRepartition X.kb f) = σ a - σ b - PadicSections.K.PrincipalRepartition X.kb (X.θ f) := fun a b f => funext fun V => by
    simp only [s0, Pi.sub_apply, map_sub]; rfl
  refine ⟨Finsupp.equivMapDomain e D₀, fun E hE R hR nu hn => ?_⟩
  let ε : R ≃ R.map σ.toEmbedding := Equiv.subtypeEquiv σ (by simp)
  have := H (Finsupp.equivMapDomain e.symm E) (fun V => by simpa using hE (e V)) (R.map σ.toEmbedding) ⟨fun ξ b => ?_, fun ξ b => ?_⟩
    (fun u => tf X (nu fun i => ε.symm (u i))) fun u V a b => ?_
  · rw [← this, ← (Equiv.piCongrRight fun _ => ε).sum_comp]
    exact Finset.sum_congr rfl fun u _ => by simp [(T _ _).1]
  · obtain ⟨ξ, c, rfl⟩ := Finset.mem_map.1 b
    exact (s1 _).2 (hR.1 _ c)
  · obtain ⟨ξ, rfl⟩ := σ.surjective ξ
    refine (σ.existsUnique_congr fun ρ => and_congr (by simp) (X.θ.toEquiv.exists_congr fun f => ?_)).1 (hR.2 ξ ((s1 _).1 b))
    rw [← s2, s3]; rfl
  · show (X.θ : X.L →+* X.L) ((nu _ (pl X V)).val a b) = _
    rw [hn _ (pl X V) a b]
    split_ifs
    · simp
    · exact congrFun (σ.apply_symm_apply (u (a, b)).1) V
    · simp

theorem az_eq_az_one_zpow (r : ℤ) : az X D r = az X D 1 ^ r := by
  funext V
  simp only [az, Pi.pow_apply, mul_one]
  split_ifs
  · rw [sc, sc, ← map_zpow, ← map_zpow, _root_.zpow_mul]
  · simp

theorem az_mem_center (r : ℤ) : az X D r ∈ Subgroup.center (ExtendedMatrixFamily X k) := Subgroup.mem_center_iff.2 fun g => funext fun V => by
  simp only [az, Pi.mul_apply]
  split_ifs
  · rw [io_sc_eq_sc_map]
    exact Units.ext (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).symm
  · simp

theorem tf_az_fixed (h : E0) (hX : X.IsValidConstantExtension) (r : ℤ) : tf X (az X D r) = az X D r := by
  obtain ⟨b, hb, -⟩ := exists_place_map_ov_iff_finite_fibers h hX
  funext V
  have : b (pl X V) = b V := (hb _ _).1 (ov_pl_iterate_of_comap (pl_eq_comap_theta₂ h hX) ((hb _ _).2 rfl) 1)
  simp only [tf, az, hb, this]
  split_ifs
  · exact Units.ext (Matrix.ext fun a b => X.θ.commutes _)
  · simp

theorem ad_az_and_isDeg_az (h : E0) (hX : X.IsValidConstantExtension) (hD : D.IsValidWeightData) (r : ℤ) : IsAdelicFamily (az X D r) ∧ IsDeg (az X D r) (D.b * r) := by
  obtain ⟨b, hb, hf⟩ := exists_place_map_ov_iff_finite_fibers h hX
  have hf : {V | liesOverPlace₄ X D.z V}.Finite := by simpa only [hb] using hf D.z
  obtain ⟨h1, h2, -⟩ := (h ka K X ℚ 1 hX le_rfl).2.2.2.2.2.2 D.z
  refine ⟨hf.subset fun V hV => by_contra fun e : ¬ liesOverPlace₄ X D.z V => hV (by rw [az, if_neg e]; exact one_mem _),
    Finsupp.indicator hf.toFinset fun _ _ => D.M * r * k, ?_, fun V t ht => ?_⟩
  · rw [B.HDiv.deg, Finsupp.sum_indicator_index _ (by simp)]
    have g0 : (Nat.gcd X.n D.z.deg : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.gcd_pos_of_pos_left _ (one_le_constantExtensionDegree h hX)).ne'
    refine mul_right_cancel₀ g0 ?_
    rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun _ => D.M * r * k * D.z.deg) fun V hV => ?_, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hf, h1, WeightData.b]
    · simp; ring
    · rw [mul_assoc, ← Nat.cast_mul, (h2 V (hf.mem_toFinset.1 hV)).1]
  · rw [az, Finsupp.indicator_apply]
    by_cases e : liesOverPlace₄ X D.z V
    · have u1 := (h2 V e).2.1 _ hD.2.1
      have : ∀ a : X.Lˣ, (sc k a).val.det = a.val ^ k := fun a => by simp [sc]
      rw [if_pos e, dif_pos (hf.mem_toFinset.2 e), io_sc_eq_sc_map, le_antisymm (u1.2 _ ht.1) (ht.2 _ u1.1), _root_.zpow_mul _ _ (k : ℤ), this]
      simp
    · rw [if_neg e, dif_neg (mt hf.mem_toFinset.1 e)]; simp

theorem period_pos₂ (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) : 0 < D.b := by
  have := hX.1
  have : Finite ka := Finite.of_injective _ (algebraMap ka X.kb).injective
  exact mul_pos (mul_pos hk hD.2.2.1) ((FunctionFieldLFunctionRoots.base_holds _ _ hX.2.1).2.2.2.2.2.2.1 D.z).1

theorem pullbackLevel_nonneg_and_eq_zero_iff (h : E0) (hX : X.IsValidConstantExtension) (hD : D.IsValidWeightData) (hP : IsPullbackDivisor X D.N N') : 0 ≤ N' ∧ ∀ V, N' V = 0 ↔ ∀ x ∈ D.T, ¬ liesOverPlace₄ X x V := by
  obtain ⟨b, hb, -⟩ := exists_place_map_ov_iff_finite_fibers h hX
  have e := fun V => hP _ V ((hb _ V).2 rfl)
  have a := fun x hx => (hD.2.2.2.2 x hx).1.1
  refine ⟨fun V => ?_, fun V => ⟨fun c x hx d => ?_, fun c => ?_⟩⟩
  · rw [e]
    by_cases c : b V ∈ D.T
    · exact zero_le_one.trans (a _ c)
    · exact (hD.2.2.2.1 _ c).ge
  · have := a x hx
    rw [← hP x V d] at this; omega
  · rw [e]; exact hD.2.2.2.1 _ fun d => c _ d ((hb _ V).2 rfl)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
