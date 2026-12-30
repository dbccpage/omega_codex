import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.DegreeOfRationalElements
import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.PlaceCycle
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]

theorem congruence_mono {V : P ka K} {N M : ℤ} (h : N ≤ M) {g : GL (Fin k) K} (hg : Cong V M g) : Cong V N g :=
  ⟨hg.1, fun t ht i j => (hg.2 t ht i j).trans (zpow_le_zpow_right_of_le_one₀ (valuation_unif_pos₃ ht) ht.1.le h)⟩

theorem eventually_congruence_conj (hF : B.IsFunField ka K) {V : P ka K} {t} (ht : B.IsUnif V t) (N : ℤ) (g : GL (Fin k) K) :
    ∀ᶠ M in Filter.atTop, ∀ h, Cong V M h → Cong V N (g⁻¹ * h * g) := by
  obtain ⟨r, hr⟩ := exists_mem_boundedValuationMatrices hF ht g⁻¹.val
  obtain ⟨s, hs⟩ := exists_mem_boundedValuationMatrices hF ht g.val
  refine (Filter.eventually_ge_atTop (max N 1 + r + s)).mono fun M hM h hh => ?_
  have := mul_mem_boundedValuationMatrices (mul_mem_boundedValuationMatrices hr ((cong_iff_sub_one_mem_boundedValuationMatrices ht _ _).1 (congruence_mono hM hh)).2) hs
  rw [← zpow_add₀ (valuation_unif_pos₃ ht).ne', ← zpow_add₀ (valuation_unif_pos₃ ht).ne', show -(r : ℤ) + (max N 1 + r + s) + -s = max N 1 by ring] at this
  obtain ⟨u, hu, e⟩ := exists_cong_eq_one_add_of_mem_boundedValuationMatrices ht (le_max_right _ _) this
  have : u = g⁻¹ * h * g := Units.ext (by
    rw [e, mul_sub, sub_mul, mul_one, Units.inv_mul, add_sub_cancel]; rfl)
  exact this ▸ congruence_mono (le_max_left _ _) hu

theorem isAdelicFamily_mul₂ {g h : Fam ka K k} (a : IsAdelicFamily g) (b : IsAdelicFamily h) : IsAdelicFamily (g * h) :=
  (Set.Finite.union a b).subset fun V hV => by
    by_contra e
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at e
    exact hV (mul_mem e.1 e.2)

theorem ad_and_isDeg_zero_of_kn {N} {h : Fam ka K k} (hh : IsInPrincipalCongruenceLevel N h) : IsAdelicFamily h ∧ IsDeg h 0 := by
  refine ⟨Set.finite_empty.subset fun V hV => hV (hh V).1, 0, by simp [B.HDiv.deg], fun V t _ => ?_⟩
  obtain ⟨u, e⟩ := (hh V).1
  rw [← e, Finsupp.zero_apply, zpow_zero]
  exact (congrArg _ (V.1.subtype.map_det u.val).symm).trans (V.1.valuation_unit (Matrix.GeneralLinearGroup.det u))

theorem valuation_le_unif_zpow_iff_div_mem {V : P ka K} {t} (ht : B.IsUnif V t) (a : K) (N : ℤ) : V.1.valuation a ≤ V.1.valuation t ^ N ↔ a / t ^ N ∈ V.1 := by
  rw [← V.1.valuation_le_one_iff, map_div₀, map_zpow₀, div_le_one₀ (zpow_pos (valuation_unif_pos₃ ht) _)]

variable {X : Ce ka K}
theorem finite_constantField_of_extension (hX : X.IsValidConstantExtension) : Finite ka := have := hX.1; .of_injective _ (algebraMap ka X.kb).injective

theorem cong_tg_of_cong_pl (h0 : E0) (hX : X.IsValidConstantExtension) {V N} {g : G X k} (h : Cong (pl X V) N g) : Cong V N (tg X g) := by
  obtain ⟨-, -, -, -, -, h2, h3⟩ := h0 ka K X ℚ 1 hX le_rfl
  obtain ⟨x, hx, -⟩ := (h2 V).1
  have := finite_constantField_of_extension hX
  obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hX.2.1).1 x
  have u1 := ((h3 x).2.1 V hx).2.1 t ht
  have u2 := ((h3 x).2.1 _ (ov_pl_iterate_of_comap (fun W => (h2 W).2) hx 1)).2.1 t ht
  have hI : ∀ u : G X k, IsIntegralMatrixAtPlace V (tg X u) ↔ IsIntegralMatrixAtPlace (pl X V) u := fun u => by rw [IsIntegralMatrixAtPlace, IsIntegralMatrixAtPlace, (h2 V).2]; rfl
  refine (cong_iff_sub_one_mem_boundedValuationMatrices u1 _ _).2 ⟨?_, fun a b => ?_⟩
  · have := h.1
    rwa [mem_kx_iff_isIntegralAtPlace, ← hI, ← hI, map_inv, ← mem_kx_iff_isIntegralAtPlace] at this
  · have := (valuation_le_unif_zpow_iff_div_mem u2 _ _).1 (h.2 _ u2 a b)
    rw [Function.iterate_one, (h2 V).2, ValuationSubring.mem_comap, map_div₀, map_zpow₀] at this
    rw [valuation_le_unif_zpow_iff_div_mem u1, tg_val_sub_one, ← X.θ.commutes t]
    exact this

theorem ov_pl_of_e0 (h0 : E0) (hX : X.IsValidConstantExtension) {x V} (h : liesOverPlace₄ X x V) : liesOverPlace₄ X x (pl X V) :=
  ov_pl_iterate_of_comap (fun W => ((h0 ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 W).2) h 1

theorem kn_tf (h0 : E0) (hX : X.IsValidConstantExtension) {N N'} (hP : IsPullbackDivisor X N N') {h : ExtendedMatrixFamily X k} (hh : IsInPrincipalCongruenceLevel N' h) : IsInPrincipalCongruenceLevel N' (tf X h) := fun V => by
  obtain ⟨x, hx, -⟩ := ((h0 ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).1
  refine cong_tg_of_cong_pl h0 hX ?_
  rw [hP x V hx, ← hP x _ (ov_pl_of_e0 h0 hX hx)]; exact hh _

theorem ad_tf (h0 : E0) (hX : X.IsValidConstantExtension) {g : ExtendedMatrixFamily X k} (hg : IsAdelicFamily g) : IsAdelicFamily (tf X g) := by
  obtain ⟨b, hb, hf⟩ := exists_place_map_ov_iff_finite_fibers h0 hX
  refine (Set.Finite.biUnion hg fun W _ => hf (b W)).subset fun V hV => Set.mem_biUnion (x := pl X V) (fun e => hV (cong_tg_of_cong_pl h0 hX (cong_zero_of_mem_Kx₂ e)).1) ?_
  exact ((hb _ _).1 (ov_pl_of_e0 h0 hX ((hb _ _).2 rfl))).symm

theorem tf_mul₂ (g h : ExtendedMatrixFamily X k) : tf X (g * h) = tf X g * tf X h := funext fun _ => map_mul _ _ _

theorem productOfLocalFunctions_level_biinvariant (h0 : E0) (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N N' T} (hP : IsPullbackDivisor X N N') {Φ : ExtendedMatrixFamily X k → Om} {Φx} (H : IsProductOfLocalFunctions X N T Φ Φx) {u h h' : ExtendedMatrixFamily X k} (hu : IsAdelicFamily u)
    (hh : IsInPrincipalCongruenceLevel N' h) (hh' : IsInPrincipalCongruenceLevel N' h') : Φ (h * u * h') = Φ u := by
  obtain ⟨b, hb, hf⟩ := exists_place_map_ov_iff_finite_fibers h0 hX
  have := hX.1
  choose c hc using fun x => (hB ka K X ℚ k hX hk x (N x) (H.1 x)).2.1 u
  have : ∀ x, ∃ d ∈ Kb X x (N x), ∀ V, liesOverPlace₄ X x V → Cong V (N x) ((d * c x)⁻¹ * (h * u * h') V) := fun x => by
    obtain ⟨M, hM, h1⟩ := ((Filter.eventually_ge_atTop (N x)).and ((Filter.eventually_all_finite (hf x)).2 fun V _ =>
      eventually_congruence_conj hX.2.2.1 ((FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1).1 V).choose_spec (N x) (c x))).exists
    obtain ⟨d, hd⟩ := (hB ka K X ℚ k hX hk x M ((H.1 x).trans hM)).2.1 h
    refine ⟨d, mem_kb_iff_cong.2 fun V hV => ?_, fun V hV => ?_⟩
    · have e : h V * (d⁻¹ * h V)⁻¹ = d := by group
      exact e ▸ cong_mul_inv (hP x V hV ▸ hh V) (congruence_mono hM (hd V hV))
    · have := mul_mem (mul_mem (cong_iff_mem_localCongruenceSubgroup.1 (h1 V ((hb _ _).1 hV) _ (hd V hV))) (cong_iff_mem_localCongruenceSubgroup.1 (hc x V hV))) (cong_iff_mem_localCongruenceSubgroup.1 (hP x V hV ▸ hh' V))
      simpa [mul_assoc, cong_iff_mem_localCongruenceSubgroup] using this
  choose d hd he using this
  rw [H.2.2.2 u c hu hc, H.2.2.2 _ _ (isAdelicFamily_mul₂ (isAdelicFamily_mul₂ (ad_and_isDeg_zero_of_kn hh).1 hu) (ad_and_isDeg_zero_of_kn hh').1) he]
  exact if_congr (forall₂_congr fun x _ => mul_mem_cancel_left (mem_level_zero_of_mem_level (hd x))) (Finset.prod_congr rfl fun x hx => ((H.2.2.1 x hx).1 _ _ (hd x)).1) rfl

def TwistedKernelSummand (Φ : ExtendedMatrixFamily X k → Om) (d : ℤ) (g : ExtendedMatrixFamily X k) (δ : G X k) : Om := if IsAdelicFamily g ∧ IsDeg g d then Φ (g⁻¹ * cst δ * tf X g) else 0

theorem isAdelicFamily_and_isDeg_const_mul_mul_iff (hX : X.IsValidConstantExtension) {N'} {h : ExtendedMatrixFamily X k} (hh : IsInPrincipalCongruenceLevel N' h) (γ : G X k) (g : ExtendedMatrixFamily X k) (d) : IsAdelicFamily (cst γ * g * h) ∧ IsDeg (cst γ * g * h) d ↔ IsAdelicFamily g ∧ IsDeg g d := by
  have := hX.1
  have key : ∀ (h : ExtendedMatrixFamily X k) γ g, IsInPrincipalCongruenceLevel N' h → IsAdelicFamily g ∧ IsDeg g d → IsAdelicFamily (cst γ * g * h) ∧ IsDeg (cst γ * g * h) d := fun h γ g hh a =>
    ⟨isAdelicFamily_mul₂ (isAdelicFamily_mul₂ (isAdelicFamily_const hX.2.2.1 γ) a.1) (ad_and_isDeg_zero_of_kn hh).1, by
      simpa using isDeg_mul (isDeg_mul (isDeg_cst_zero hX.2.2.1 γ) a.2) (ad_and_isDeg_zero_of_kn hh).2⟩
  refine ⟨fun a => ?_, key h γ g hh⟩
  have := key h⁻¹ γ⁻¹ _ (mem_jn_iff_kn.1 (inv_mem (mem_jn_iff_kn.2 hh))) a
  rwa [show cst γ⁻¹ * (cst γ * g * h) * h⁻¹ = g from funext fun V => by simp [cst, mul_assoc]] at this

theorem twistedKernelSummand_invariant (h0 : E0) (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N N' T} (hP : IsPullbackDivisor X N N') {Φ : ExtendedMatrixFamily X k → Om} {Φx} (H : IsProductOfLocalFunctions X N T Φ Φx) {h}
    (hh : IsInPrincipalCongruenceLevel N' h) (d γ g δ) : TwistedKernelSummand Φ d (cst γ * g * h) (γ * δ * (tg X γ)⁻¹) = TwistedKernelSummand Φ d g δ := by
  have := hX.1
  refine if_ctx_congr (isAdelicFamily_and_isDeg_const_mul_mul_iff hX hh γ g d) (fun a => ?_) fun _ => rfl
  rw [← productOfLocalFunctions_level_biinvariant h0 hB hX hk hP H (isAdelicFamily_mul₂ (isAdelicFamily_mul₂ (isAdelicFamily_inv₂ a.1) (isAdelicFamily_const hX.2.2.1 δ)) (ad_tf h0 hX a.1))
    (mem_jn_iff_kn.1 (inv_mem (mem_jn_iff_kn.2 hh))) (kn_tf h0 hX hP hh)]
  congr 1
  funext V
  simp [cst, tf, mul_assoc]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
