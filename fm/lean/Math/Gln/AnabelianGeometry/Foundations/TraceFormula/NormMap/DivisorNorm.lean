import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part02
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Basic
import Gln.AnabelianGeometry.Foundations.LFunctions.CurveZetaFunction.EffectiveDivisorsInClass
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {X : Ce ka K}

theorem nm_eq_prod_iterate {M : Type} [CommMonoid M] (s : M → M) (n : ℕ) (δ : M) : nm s n δ = ∏ i ∈ Finset.range n, s^[i] δ := by
  induction n with
  | zero => simp [nm]
  | succ n ih => rw [twistedNorm_succ, ih, Finset.prod_range_succ]

theorem nm_theta_eq_prod_pow (δ : X.L) : nm X.θ X.n δ = ∏ i ∈ Finset.range X.n, (X.θ ^ i) δ := by
  simp only [nm_eq_prod_iterate, AlgEquiv.coe_pow]

theorem prod_range_orderOf_eq_prod_zpowers {Γ M : Type} [Group Γ] [Fintype Γ] [CommMonoid M] (a : Γ) (f : Γ → M) :
    ∏ i ∈ Finset.range (orderOf a), f (a ^ i) = ∏ g with g ∈ Subgroup.zpowers a, f g := by
  refine Finset.prod_bij (fun i _ => a ^ i) (fun i _ => by simp) (fun i hi j hj h => pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) h)
    (fun g hg => ?_) fun _ _ => rfl
  simpa using mem_zpowers_iff_mem_range_orderOf.1 (Finset.mem_filter.1 hg).2

theorem isGalois_and_zpowers_eq_top (hX : X.IsValidConstantExtension) : ∃ (_ : FiniteDimensional K X.L) (_ : IsGalois K X.L), Subgroup.zpowers X.θ = ⊤ := by
  have := hX.1
  have h1 : FiniteDimensional K X.L := by
    refine ⟨Submodule.fg_def.2 ⟨Set.range (algebraMap X.kb X.L), Set.finite_range _, ?_⟩⟩
    have := congrArg Subalgebra.toSubmodule hX.2.2.2.2.2.2
    rwa [Algebra.adjoin_eq_span, show Submonoid.closure (Set.range (algebraMap X.kb X.L)) = _ from Submonoid.closure_eq (MonoidHom.mrange (algebraMap X.kb X.L))] at this
  have h2 : IntermediateField.fixedField (Subgroup.zpowers X.θ) = ⊥ :=
    eq_bot_iff.2 fun a ha => mem_range_of_frobenius_fixed₂ hX a (ha ⟨_, Subgroup.mem_zpowers _⟩)
  have h3 : Subgroup.zpowers X.θ = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers X.θ), h2, IntermediateField.fixingSubgroup_bot]
  exact ⟨h1, .of_fixedField_eq_bot _ _ (h3 ▸ h2), h3⟩

theorem twistedNorm_eq_algebraMap_norm (hX : X.IsValidConstantExtension) (δ : X.L) : nm X.θ X.n δ = algebraMap K X.L (Algebra.norm K δ) := by
  obtain ⟨_, _, h⟩ := isGalois_and_zpowers_eq_top hX
  rw [nm_theta_eq_prod_pow, ← orderOf_frobenius_eq_degree hX, prod_range_orderOf_eq_prod_zpowers X.θ fun g => g δ, Algebra.norm_eq_prod_automorphisms]
  simp [h]

theorem hilbert90_constantExtension (hX : X.IsValidConstantExtension) {f : X.L} (h : Algebra.norm K f = 1) : ∃ y : X.Lˣ, y / X.θ y = f := by
  obtain ⟨_, _, h3⟩ := isGalois_and_zpowers_eq_top hX
  have : IsCyclic (X.L ≃ₐ[K] X.L) := isCyclic_iff_exists_zpowers_eq_top.2 ⟨_, h3⟩
  exact groupCohomology.exists_div_of_norm_eq_one (fun x => h3 ▸ Subgroup.mem_top x) h

theorem mem_constants_of_divisor_eq_zero [Finite ka] (hK : B.IsFunField ka K) {a : K} (h : B.IsDivOf ka K a 0) : ∃ c : ka, algebraMap ka K c = a := by
  have hb := FunctionFieldLFunctionRoots.base_holds _ _ hK
  have h1 : a ∈ B.LSp (0 : B.HDiv ka K) := (FunctionFieldLFunctionRoots.mem_riemannRochSpace_iff_inL₄ _ _).2 ((FunctionFieldLFunctionRoots.inL_iff_nonneg_add hb.1 h 0).2 (by simp))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, FunctionFieldLFunctionRoots.one_mem_riemannRochSpace_zero⟩ : B.LSp (0 : B.HDiv ka K))
    (fun h => one_ne_zero (congrArg Subtype.val h))).1 hb.2.2.2.1 ⟨a, h1⟩
  exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact congrArg Subtype.val hc⟩

theorem exists_norm_const_eq (hX : X.IsValidConstantExtension) (c : ka) : ∃ d : X.kb, Algebra.norm K (algebraMap X.kb X.L d) = algebraMap ka K c := by
  have := hX.1
  have := constantExtension_finite_base hX
  obtain ⟨d, rfl⟩ := FiniteField.norm_surjective ka X.kb c
  refine ⟨d, (algebraMap K X.L).injective ?_⟩
  rw [← twistedNorm_eq_algebraMap_norm hX, nm_theta_eq_prod_pow, ← hX.2.2.2.2.1, FiniteField.algebraMap_norm_eq_prod_pow, map_prod, hX.2.2.2.1]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa [Algebra.smul_def] using theta_pow_smul hX i d 1

def PlaceBelow₃ (hX : X.IsValidConstantExtension) (V : P X.kb X.L) : P ka K := (existsUnique_place_below hX V).choose
theorem placeBelow_eq_iff₂ (hX : X.IsValidConstantExtension) {V x} : PlaceBelow₃ hX V = x ↔ liesOverPlace₄ X x V :=
  ⟨fun h => h ▸ (existsUnique_place_below hX V).choose_spec.1, fun h => ((existsUnique_place_below hX V).choose_spec.2 x h).symm⟩
theorem ov_placeBelow (hX : X.IsValidConstantExtension) (V) : liesOverPlace₄ X (PlaceBelow₃ hX V) V := (placeBelow_eq_iff₂ hX).1 rfl

def DivisorPullback (hX : X.IsValidConstantExtension) : B.HDiv ka K →ₗ[ℤ] B.HDiv X.kb X.L where
  toFun D := Finsupp.ofSupportFinite (fun V => D (PlaceBelow₃ hX V)) ((D.support.finite_toSet.biUnion fun x _ => finite_placesAbove hX x).subset
    fun V hV => Set.mem_biUnion (Finsupp.mem_support_iff.2 hV) (ov_placeBelow hX V))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
theorem divisorPullback_apply (hX : X.IsValidConstantExtension) (D V) : DivisorPullback hX D V = D (PlaceBelow₃ hX V) := rfl
theorem pb_iff_divisorPullback_eq (hX : X.IsValidConstantExtension) {D D'} : IsPullbackDivisor X D D' ↔ DivisorPullback hX D = D' :=
  ⟨fun h => Finsupp.ext fun V => (h _ V (ov_placeBelow hX V)).symm, fun h x V hV => by rw [← h, divisorPullback_apply, (placeBelow_eq_iff₂ hX).2 hV]⟩
theorem divisorPullback_injective (hX : X.IsValidConstantExtension) : Function.Injective (DivisorPullback hX) := fun D E h => Finsupp.ext fun x => by
  obtain ⟨V, hV⟩ := exists_place_above₂ hX x
  rw [← (placeBelow_eq_iff₂ hX).2 hV, ← divisorPullback_apply, h, divisorPullback_apply]

theorem valuation_eq_of_isUnif₆ {V : P ka K} {s t : K} (hs : B.IsUnif V s) (ht : B.IsUnif V t) : V.1.valuation s = V.1.valuation t :=
  le_antisymm (ht.2 _ hs.1) (hs.2 _ ht.1)

theorem valuation_map_eq_zpow_of_comap_eq {F E : Type} [Field F] [Field E] (f : F →+* E) {V : ValuationSubring E} {W : ValuationSubring F}
    (h : V.comap f = W) (a b : F) (n : ℤ) (e : W.valuation a = W.valuation b ^ n) : V.valuation (f a) = V.valuation (f b) ^ n := by
  rw [← map_zpow₀, le_antisymm_iff, ← valuation_map_le_iff_of_comap f h, ← valuation_map_le_iff_of_comap f h, ← le_antisymm_iff] at e
  rw [e, map_zpow₀, map_zpow₀]

theorem exists_uniformizer_unramified (hX : X.IsValidConstantExtension) (x : P ka K) : ∃ t, B.IsUnif x t ∧ ∀ V, liesOverPlace₄ X x V → B.IsUnif V (algebraMap K X.L t) := by
  have := constantExtension_finite_base hX
  obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds _ _ hX.2.1).1 x
  exact ⟨t, ht, fun V hV => (((constant_extension_holds ka K X ℚ 1 hX le_rfl).2.2.2.2.2.2 x).2.1 V hV).2.1 t ht⟩

theorem isDivOf_divisorPullback (hX : X.IsValidConstantExtension) {y D} (h : B.IsDivOf ka K y D) : B.IsDivOf X.kb X.L (algebraMap K X.L y) (DivisorPullback hX D) := fun V t ht => by
  obtain ⟨s, hs, h2⟩ := exists_uniformizer_unramified hX (PlaceBelow₃ hX V)
  rw [valuation_eq_of_isUnif₆ ht (h2 V (ov_placeBelow hX V))]
  exact valuation_map_eq_zpow_of_comap_eq _ (ov_placeBelow hX V) _ _ _ (h _ s hs)

theorem pl_iterate_degree (hX : X.IsValidConstantExtension) (V) : (pl X)^[X.n] V = V := Subtype.ext (by rw [← comap_theta_pow_eq_pl_iterate hX, frobenius_pow_degree_eq_one hX]; rfl)
theorem placeTwist_bijective (hX : X.IsValidConstantExtension) : Function.Bijective (pl X) := by
  obtain ⟨m, hm⟩ : ∃ m, X.n = m + 1 := ⟨X.n - 1, by have := one_le_extensionDegree hX; omega⟩
  have := pl_iterate_degree hX
  rw [hm] at this
  exact Function.bijective_iff_has_inverse.2 ⟨(pl X)^[m], this, fun V => by simpa only [Function.iterate_succ_apply'] using this V⟩

def DivisorGaloisAction (hX : X.IsValidConstantExtension) : Module.End ℤ (B.HDiv X.kb X.L) := Finsupp.lcomapDomain (pl X) (placeTwist_bijective hX).1
theorem divisorGaloisAction_pow_apply (hX : X.IsValidConstantExtension) (i : ℕ) (D V) : (DivisorGaloisAction hX ^ i) D V = D ((pl X)^[i] V) := by
  induction i generalizing V with
  | zero => rfl
  | succ i ih => rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply, ← ih]; rfl
theorem divisorGaloisAction_mapDomain_pl (hX : X.IsValidConstantExtension) (D) : DivisorGaloisAction hX (D.mapDomain (pl X)) = D := Finsupp.ext fun V => Finsupp.mapDomain_apply_of_injective (placeTwist_bijective hX).1 D V
theorem mapDomain_pl_divisorGaloisAction (hX : X.IsValidConstantExtension) (D) : (DivisorGaloisAction hX D).mapDomain (pl X) = D := Finsupp.ext fun V => by
  obtain ⟨W, rfl⟩ := (placeTwist_bijective hX).2 V
  exact Finsupp.mapDomain_apply_of_injective (placeTwist_bijective hX).1 _ W

theorem isDivOf_pow_divisorGaloisAction (hX : X.IsValidConstantExtension) (i : ℕ) {f D} (h : B.IsDivOf X.kb X.L f D) : B.IsDivOf X.kb X.L ((X.θ ^ i) f) ((DivisorGaloisAction hX ^ i) D) := fun V t ht => by
  obtain ⟨s, -, h2⟩ := exists_uniformizer_unramified hX (PlaceBelow₃ hX V)
  rw [valuation_eq_of_isUnif₆ ht (h2 V (ov_placeBelow hX V)), divisorGaloisAction_pow_apply]
  have := valuation_map_eq_zpow_of_comap_eq _ (comap_theta_pow_eq_pl_iterate hX V i) _ _ _ (h _ _ (h2 _ (ov_pl_iterate_of_ok hX (ov_placeBelow hX V) i)))
  simpa only [RingHom.coe_coe, AlgEquiv.commutes] using this

def DivisorNormEnd (hX : X.IsValidConstantExtension) : Module.End ℤ (B.HDiv X.kb X.L) := ∑ i ∈ Finset.range X.n, DivisorGaloisAction hX ^ i
theorem divisorGaloisAction_pow_degree (hX : X.IsValidConstantExtension) : DivisorGaloisAction hX ^ X.n = 1 := LinearMap.ext fun D => Finsupp.ext fun V => by rw [divisorGaloisAction_pow_apply, pl_iterate_degree hX]; rfl
theorem divisorNormEnd_divisorGaloisAction (hX : X.IsValidConstantExtension) (D) : DivisorNormEnd hX (DivisorGaloisAction hX D) = DivisorNormEnd hX D := by
  have := LinearMap.congr_fun (geom_sum_mul (DivisorGaloisAction hX) X.n) D
  rw [divisorGaloisAction_pow_degree, sub_self, mul_sub, mul_one] at this
  exact sub_eq_zero.1 this
theorem divisorGaloisAction_divisorNormEnd (hX : X.IsValidConstantExtension) (D) : DivisorGaloisAction hX (DivisorNormEnd hX D) = DivisorNormEnd hX D := by
  have := LinearMap.congr_fun (mul_geom_sum (DivisorGaloisAction hX) X.n) D
  rw [divisorGaloisAction_pow_degree, sub_self, sub_mul, one_mul] at this
  exact sub_eq_zero.1 this
theorem isDivOf_norm_divisorNormEnd (hX : X.IsValidConstantExtension) {f D} (h : B.IsDivOf X.kb X.L f D) :
    B.IsDivOf X.kb X.L (algebraMap K X.L (Algebra.norm K f)) (DivisorNormEnd hX D) := by
  rw [← twistedNorm_eq_algebraMap_norm hX, nm_theta_eq_prod_pow, DivisorNormEnd, LinearMap.sum_apply]
  induction X.n with
  | zero => intro V t _; simp
  | succ n ih => rw [Finset.prod_range_succ, Finset.sum_range_succ]; exact FunctionFieldLFunctionRoots.isDivOf_mul₁₀ ih (isDivOf_pow_divisorGaloisAction hX n h)

theorem exists_divisorPullback_eq_of_fixed (hX : X.IsValidConstantExtension) {D'} (h : DivisorGaloisAction hX D' = D') : ∃ D, DivisorPullback hX D = D' := by
  choose v hv using exists_place_above₂ hX
  have hi : Function.Injective v := fun x y e => ((placeBelow_eq_iff₂ hX).2 (hv x)).symm.trans ((placeBelow_eq_iff₂ hX).2 (e ▸ hv y))
  refine ⟨D'.comapDomain v hi.injOn, Finsupp.ext fun V => ?_⟩
  obtain ⟨i, -, e⟩ := placesAbove_transitive hX (ov_placeBelow hX V) (hv _)
  rw [divisorPullback_apply, Finsupp.comapDomain_apply, ← e, ← divisorGaloisAction_pow_apply hX, Module.End.pow_apply, Function.iterate_fixed h]
theorem divisorGaloisAction_pow_divisorPullback (hX : X.IsValidConstantExtension) (i : ℕ) (D) : (DivisorGaloisAction hX ^ i) (DivisorPullback hX D) = DivisorPullback hX D := Finsupp.ext fun V => by
  rw [divisorGaloisAction_pow_apply, divisorPullback_apply, divisorPullback_apply, (placeBelow_eq_iff₂ hX).2 (ov_pl_iterate_of_ok hX (ov_placeBelow hX V) i)]

theorem degHom_single (x : P ka K) (m : ℤ) : B.degHom ka K (Finsupp.single x m) = m * x.deg := by
  simp [B.degHom, B.HDiv.deg]
theorem degHom_divisorGaloisAction (hX : X.IsValidConstantExtension) (D) : B.degHom _ _ (DivisorGaloisAction hX D) = B.degHom _ _ D := by
  conv_rhs => rw [← mapDomain_pl_divisorGaloisAction hX D]
  generalize DivisorGaloisAction hX D = E
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => simp only [Finsupp.mapDomain_add, map_add, ← h, ← h']
  | single V m =>
    have h := ((constant_extension_holds ka K X ℚ 1 hX le_rfl).2.2.2.2.2.2 (PlaceBelow₃ hX V)).2.1
    have := (h _ (ov_placeBelow hX V)).1.trans (h _ (ov_pl_iterate_of_ok hX (ov_placeBelow hX V) 1)).1.symm
    rw [Finsupp.mapDomain_single, degHom_single, degHom_single, Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ (one_le_extensionDegree hX)) this]; rfl
theorem degHom_divisorNormEnd (hX : X.IsValidConstantExtension) (D) : B.degHom _ _ (DivisorNormEnd hX D) = X.n * B.degHom _ _ D := by
  have : ∀ i, B.degHom _ _ ((DivisorGaloisAction hX ^ i) D) = B.degHom _ _ D := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Module.End.mul_apply, degHom_divisorGaloisAction, ih]
  simp [DivisorNormEnd, LinearMap.sum_apply, this]
theorem degHom_divisorPullback (hX : X.IsValidConstantExtension) (D) : B.degHom _ _ (DivisorPullback hX D) = B.degHom _ _ D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => simp only [map_add, h, h']
  | single x m =>
    have h := (constant_extension_holds ka K X ℚ 1 hX le_rfl).2.2.2.2.2.2 x
    have : DivisorPullback hX (.single x m) = ∑ V ∈ (finite_placesAbove hX x).toFinset, .single V m := Finsupp.ext fun V => by
      simp [divisorPullback_apply, Finsupp.single_apply, ← placeBelow_eq_iff₂ hX, eq_comm]
    have g : (Nat.gcd X.n x.deg : ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left _ (one_le_extensionDegree hX)).ne'
    rw [this, map_sum, degHom_single, ← mul_left_inj' g, Finset.sum_mul, Finset.sum_congr rfl (g := fun _ => m * x.deg) fun V hV => by
      rw [degHom_single, mul_assoc, ← Nat.cast_mul, (h.2.1 V (by simpa using hV)).1], Finset.sum_const, ← Set.ncard_eq_toFinset_card _ (finite_placesAbove hX x), h.1]
    simp [mul_comm]

theorem exists_divisorPullback_single_eq_norm (hX : X.IsValidConstantExtension) {x V} (hV : liesOverPlace₄ X x V) : ∃ c : ℤ, DivisorPullback hX (.single x c) = DivisorNormEnd hX (.single V 1) ∧ c * x.deg = X.n * V.deg := by
  obtain ⟨D, hD⟩ := exists_divisorPullback_eq_of_fixed hX (divisorGaloisAction_divisorNormEnd hX (.single V 1))
  have : D = .single x (D x) := Finsupp.ext fun y => by
    by_cases h : y = x
    · simp [h]
    · obtain ⟨W, hW⟩ := exists_place_above₂ hX y
      rw [Finsupp.single_eq_of_ne h, ← (placeBelow_eq_iff₂ hX).2 hW, ← divisorPullback_apply, hD, DivisorNormEnd, LinearMap.sum_apply, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [divisorGaloisAction_pow_apply]
      exact Finsupp.single_eq_of_ne fun e => h (((placeBelow_eq_iff₂ hX).2 (e ▸ ov_pl_iterate_of_ok hX hW i)).symm.trans ((placeBelow_eq_iff₂ hX).2 hV))
  rw [this] at hD
  refine ⟨_, hD, ?_⟩
  rw [← degHom_single, ← degHom_divisorPullback hX, hD, degHom_divisorNormEnd, degHom_single, one_mul]

theorem exists_divisorPullback_eq_divisorNormEnd (hX : X.IsValidConstantExtension) (D') : ∃ D, DivisorPullback hX D = DivisorNormEnd hX D' ∧ ∀ x : P ka K, (X.n : ℤ) ∣ x.deg * D x := by
  induction D' using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add a b h h' =>
    obtain ⟨c, h1, h2⟩ := h
    obtain ⟨d, h3, h4⟩ := h'
    exact ⟨c + d, by simp [h1, h3], fun x => by rw [Finsupp.add_apply, mul_add]; exact dvd_add (h2 x) (h4 x)⟩
  | single V m =>
    obtain ⟨c, h1, h2⟩ := exists_divisorPullback_single_eq_norm hX (ov_placeBelow hX V)
    refine ⟨m • .single (PlaceBelow₃ hX V) c, by rw [map_smul, h1, ← map_smul]; simp, fun x => ?_⟩
    by_cases h : x = PlaceBelow₃ hX V
    · exact ⟨m * V.deg, by simp only [h, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul]; linear_combination m * h2⟩
    · simp [Finsupp.single_eq_of_ne h]

theorem divisorPullback_mem_range_norm (hX : X.IsValidConstantExtension) (D : B.HDiv ka K) (h : ∀ x : P ka K, (X.n : ℤ) ∣ x.deg * D x) : DivisorPullback hX D ∈ LinearMap.range (DivisorNormEnd hX) := by
  rw [← Finsupp.sum_single D, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun x _ => ?_
  obtain ⟨V, hV⟩ := exists_place_above₂ hX x
  obtain ⟨c, h1, h2⟩ := exists_divisorPullback_single_eq_norm hX hV
  have := hX.1
  have h3 : (V.deg : ℤ) * Nat.gcd X.n x.deg = x.deg := by exact_mod_cast (((constant_extension_holds ka K X ℚ 1 hX le_rfl).2.2.2.2.2.2 x).2.1 V hV).1
  have h4 : (V.deg : ℤ) ≠ 0 := by have := ((FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1).2.2.2.2.2.2.1 V).1; omega
  have g : (Nat.gcd X.n x.deg : ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left _ (one_le_extensionDegree hX)).ne'
  have h5 : c * Nat.gcd X.n x.deg = X.n := mul_right_cancel₀ h4 (by linear_combination h2 + c * h3)
  obtain ⟨r, hr⟩ := h x
  have h6 : D x = (Nat.gcdA X.n x.deg * D x + r * Nat.gcdB X.n x.deg) * c := mul_right_cancel₀ g (by
    rw [mul_assoc, h5, Nat.gcd_eq_gcd_ab]; linear_combination Nat.gcdB X.n x.deg * hr)
  rw [h6, ← smul_eq_mul (_ + _), ← Finsupp.smul_single, map_smul, h1]
  exact Submodule.smul_mem _ _ ⟨_, rfl⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
