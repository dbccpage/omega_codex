import Gln.Functoriality.Statements.AutomorphicForms.Growth.CasimirEstimates
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
section
open NumberField Matrix Filter Topology
open scoped Classical InnerProductSpace
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V.FamilyModule₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero expG_val mem_unitaryMaximalCompact lD)
open RamanujanSelberg (GK GLFin SquareMatrix₇ SmoothAt elementaryLieDerivative cj)
open SymplecticTransfer (rt)
open AutomorphicRepComparison.Cen AutomorphicRepComparison.CasimirEstimates
theorem fin_eval {Y M : Type} [AddCommGroup M] [Module ℂ M] (N : Submodule ℂ (Y → M)) [FiniteDimensional ℂ N] :
    ∃ F : Finset Y, ∀ v ∈ N, (∀ y ∈ F, v y = 0) → v = 0 := by
  let kr : Finset Y → Submodule ℂ N := fun F => ⨅ y ∈ F, LinearMap.ker (LinearMap.proj y ∘ₗ N.subtype)
  have mk : ∀ F (x : N), x ∈ kr F ↔ ∀ y ∈ F, x.1 y = 0 := fun F x => by
    simp only [kr, Submodule.mem_iInf, LinearMap.mem_ker]; rfl
  obtain ⟨Q, ⟨F, rfl⟩, hQ⟩ := (wellFounded_lt (α := Submodule ℂ N)).has_min (Set.range kr) ⟨_, ⟨∅, rfl⟩⟩
  refine ⟨F, fun v hv h => funext fun y => ?_⟩
  have le : kr (insert y F) ≤ kr F := fun x hx =>
    (mk _ _).2 fun z hz => (mk _ _).1 hx z (Finset.mem_insert_of_mem hz)
  have e : kr (insert y F) = kr F := le.eq_of_not_lt (hQ _ ⟨_, rfl⟩)
  have m : (⟨v, hv⟩ : N) ∈ kr (insert y F) := e ▸ (mk _ _).2 h
  exact (mk _ _).1 m y (Finset.mem_insert_self _ _)
section gen
variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {M H : Type} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem bound_gen (l : SquareMatrix₇ n 𝕜 → Module.End ℂ M) (add : ∀ X Y, l (X + Y) = l X + l Y)
    (smul : ∀ (c : ℝ) X, l (c • X) = (c : ℂ) • l X) {φ : M} (sk : ∀ Y : SquareMatrix₇ n 𝕜, Yᴴ = -Y → IsLocallyFiniteVector (l Y) φ)
    (hc : IsLocallyFiniteVector (Omg (fun a b => l (single a b 1)) - Omg fun a b => l (single a b RCLike.I)) φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : M →ₗ[ℂ] H, (∀ X, Skw S (l X)) → ∀ X, ‖S (l X φ)‖ ≤ c * nrm X * ‖S φ‖ := by
  let lA : SquareMatrix₇ n 𝕜 →+ Module.End ℂ M := AddMonoidHom.mk' l add
  have sub : ∀ X Y, l (X - Y) = l X - l Y := fun X Y => lA.map_sub X Y
  obtain ⟨c, c0, b⟩ := energy (H := H) _ _ (fun a b => by
      rw [← sub]; exact sk _ (by simp [conjTranspose_single]))
    (fun a b => by
      rw [← add]
      refine sk _ ?_
      simp only [conjTranspose_add, conjTranspose_single, RCLike.star_def, RCLike.conj_I, neg_add]
      rw [add_comm, ← single_neg, ← single_neg]) hc
  refine ⟨2 * c, by positivity, fun S hS X => ?_⟩
  have e : X = ∑ a, ∑ b, (RCLike.re (X a b) • single a b (1 : 𝕜) + RCLike.im (X a b) • single a b RCLike.I) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [smul_single, smul_single, ← single_add]
    congr 1
    rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one, RCLike.re_add_im]
  have e2 : l X = ∑ a, ∑ b, (((RCLike.re (X a b) : ℝ) : ℂ) • l (single a b (1 : 𝕜)) +
      ((RCLike.im (X a b) : ℝ) : ℂ) • l (single a b RCLike.I)) := by
    conv_lhs => rw [e]
    refine (map_sum lA _ _).trans (Finset.sum_congr rfl fun a _ => (map_sum lA _ _).trans
      (Finset.sum_congr rfl fun b _ => ?_))
    rw [← smul, ← smul, ← add]; rfl
  rw [e2, nrm]
  simp only [LinearMap.sum_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun d _ => ?_
  obtain ⟨p, q⟩ := b S (fun _ _ => hS _) (fun _ _ => hS _) a d
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real]
  have r1 := mul_le_mul (RCLike.norm_re_le_norm (X a d)) p (norm_nonneg _) (norm_nonneg _)
  have r2 := mul_le_mul (RCLike.norm_im_le_norm (X a d)) q (norm_nonneg _) (norm_nonneg _)
  linarith
end gen
theorem hasDerivAt_family_mem {Y Z : Type} (N : Submodule ℂ (Y → Z → ℂ)) [FiniteDimensional ℂ N] {f : ℝ → Y → Z → ℂ} {f' : Y → Z → ℂ}
    (m : ∀ t, f t ∈ N) (d : ∀ y z, HasDerivAt (fun t => f t y z) (f' y z) 0) : f' ∈ N := by
  have hc : IsClosed (N : Set (Y → Z → ℂ)) := Submodule.closed_of_finiteDimensional N
  have T : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (f (0 + t) - f 0)) (𝓝[≠] (0 : ℝ)) (𝓝 f') := by
    refine tendsto_pi_nhds.2 fun y => tendsto_pi_nhds.2 fun g => ?_
    simpa only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.1 (d y g)
  exact hc.mem_of_tendsto T (.of_forall fun t => N.smul_mem _ (N.sub_mem (m _) (m _)))
section fam
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {V : Submodule ℂ (Fa K n)} {Y : Type}
theorem fd_comapY (N : Submodule ℂ (Y → Fa K n)) [FiniteDimensional ℂ N] :
    FiniteDimensional ℂ (N.comap (V.subtype.compLeft Y)) :=
  FiniteDimensional.of_injective ((V.subtype.compLeft Y).restrict (p := N.comap (V.subtype.compLeft Y)) (q := N) fun _ h => h)
    fun a b e => Subtype.ext (funext fun y => Subtype.ext (congrFun (congrArg (fun z : N => z.1) e) y))
theorem isLocallyFiniteVector_compLeft (E : Module.End ℂ V) {v : Y → V} {U : Submodule ℂ (Y → Fa K n)} [FiniteDimensional ℂ U]
    (hv : (fun y => (v y).1) ∈ U) (hE : ∀ ψ : Y → V, (fun y => (ψ y).1) ∈ U → (fun y => (E (ψ y)).1) ∈ U) :
    IsLocallyFiniteVector (E.compLeft Y) v :=
  ⟨U.comap (V.subtype.compLeft Y), fd_comapY U, hv, fun ψ hψ => hE ψ hψ⟩
variable {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n}
variable (Y) in
def lieActionOnFamilies (h : IsSmoothStableAtPlace V j) (X : SquareMatrix₇ n 𝕜) : Module.End ℂ (Y → V) := (h.lv X).compLeft Y
theorem lieActionOnFamilies_add (h : IsSmoothStableAtPlace V j) (X Z) : lieActionOnFamilies Y h (X + Z) = lieActionOnFamilies Y h X + lieActionOnFamilies Y h Z :=
  LinearMap.ext fun v => funext fun y => by
    show h.lv (X + Z) (v y) = h.lv X (v y) + h.lv Z (v y)
    rw [h.add]; rfl
theorem lieActionOnFamilies_smul (h : IsSmoothStableAtPlace V j) (c : ℝ) (X) : lieActionOnFamilies Y h (c • X) = (c : ℂ) • lieActionOnFamilies Y h X :=
  LinearMap.ext fun v => funext fun y => by
    show h.lv (c • X) (v y) = (c : ℂ) • h.lv X (v y)
    rw [h.smul]; rfl
theorem locallyFinite_family_of_skewHermitian (h : IsSmoothStableAtPlace V j) {v : Y → V} {N : Submodule ℂ (Y → Fa K n)} [FiniteDimensional ℂ N] (hv : (fun y => (v y).1) ∈ N)
    (hN : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ ψ ∈ N, (fun y => rt (j k) (ψ y)) ∈ N) {X : SquareMatrix₇ n 𝕜} (hX : Xᴴ = -X) : IsLocallyFiniteVector (lieActionOnFamilies Y h X) v :=
  isLocallyFiniteVector_compLeft _ hv fun ψ hψ => hasDerivAt_family_mem N (f := fun t y => rt (j (matrixExpGL X t)) (ψ y).1)
    (fun t => hN _ (skew_K hX t) _ hψ) fun y => hasDerivAt_lieD_zero (h.sm _ (ψ y).2) X
def placeCasimirOperator (h : IsSmoothStableAtPlace V j) : Module.End ℂ V :=
  Omg (fun a b => h.lv (single a b 1)) - Omg fun a b => h.lv (single a b RCLike.I)
theorem omg_compLeft {ι : Type} [Fintype ι] (P : ι → ι → Module.End ℂ V) :
    Omg (fun a b => (P a b).compLeft Y) = (Omg P).compLeft Y :=
  LinearMap.ext fun v => funext fun y => by
    simp only [Omg, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, LinearMap.compLeft_apply, Function.comp]
theorem casimir_family_eq_compLeft (h : IsSmoothStableAtPlace V j) : Omg (fun a b => lieActionOnFamilies Y h (single a b 1)) - Omg (fun a b => lieActionOnFamilies Y h (single a b RCLike.I)) =
    (placeCasimirOperator h).compLeft Y := by
  simp only [lieActionOnFamilies]
  rw [omg_compLeft, omg_compLeft]
  rfl
end fam
section cas
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {V : Submodule ℂ (Fa K n)}
theorem casE_val_real {j : GLFin n ℝ →* GK K n} (h : IsSmoothStableAtPlace V j) (ψ : V) : (placeCasimirOperator h ψ).1 = ∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a ψ.1) := by
  rw [sum_elementaryDeriv_eq_casimir_val (fun a b => h.lv (single a b 1)) (fun a b ψ => by rw [h.elementaryDeriv_eq_restrictedLieDeriv]; simp [h.zero])]
  simp [placeCasimirOperator, Omg, h.zero]
theorem casE_val_complex {j : GLFin n ℂ →* GK K n} (h : IsSmoothStableAtPlace V j) (ψ : V) : (placeCasimirOperator h ψ).1 =
    (2 : ℂ) • ((∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a ψ.1)) + ∑ a, ∑ b, elementaryLieDerivative (j.comp (cj n)) a b (elementaryLieDerivative (j.comp (cj n)) b a ψ.1)) := by
  rw [sum_elementaryDeriv_eq_casimir_val _ h.elementaryDeriv_eq_restrictedLieDeriv, sum_elementaryDeriv_eq_casimir_val (fun a b =>
    (Module.finrank ℝ ℂ : ℂ)⁻¹ • (h.lv (single a b 1) + Complex.I • h.lv (single a b RCLike.I))) (fun a b ψ => by
      have e1 : lieDerivativeAlong (j.comp (cj n)) (single a b 1) ψ.1 = lieDerivativeAlong j (single a b 1) ψ.1 := by
        rw [lieDeriv_comp_conj, map_single, map_one]
      have e2 : lieDerivativeAlong (j.comp (cj n)) (single a b RCLike.I) ψ.1 = -lieDerivativeAlong j (single a b RCLike.I) ψ.1 := by
        rw [lieDeriv_comp_conj, map_single, RCLike.conj_I, ← single_neg]
        exact congrArg (fun P : Module.End ℂ V => (P ψ).1) (h.neg _)
      funext g
      show (lieDerivativeAlong _ _ _ g - _ * lieDerivativeAlong _ _ _ g) / _ = _ * (lieDerivativeAlong _ _ _ g + _ * lieDerivativeAlong _ _ _ g)
      rw [e1, e2, div_eq_inv_mul, Pi.neg_apply, mul_neg, sub_neg_eq_add])]
  rw [← Submodule.coe_add, ← Submodule.coe_smul, ← LinearMap.add_apply, ← LinearMap.smul_apply]
  have := casimir_holomorphic_add_antiholomorphic (fun a b => h.lv (single a b 1)) fun a b => h.lv (single a b RCLike.I)
  exact congrArg (fun P : Module.End ℂ V => (P ψ).1) this.symm
variable {Y : Type}
theorem isLocallyFiniteVector_casE_compLeft_real {j : GLFin n ℝ →* GK K n} (h : IsSmoothStableAtPlace V j) {v : Y → V} {U : Submodule ℂ (Y → Fa K n)} [FiniteDimensional ℂ U]
    (hv : (fun y => (v y).1) ∈ U) (hU : ∀ ψ ∈ U, (fun y => ∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a (ψ y))) ∈ U) :
    IsLocallyFiniteVector ((placeCasimirOperator h).compLeft Y) v :=
  isLocallyFiniteVector_compLeft _ hv fun ψ hψ => by
    rw [show (fun y => (placeCasimirOperator h (ψ y)).1) = fun y => ∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a (ψ y).1) from funext fun y => casE_val_real h (ψ y)]
    exact hU _ hψ
theorem isLocallyFiniteVector_casE_compLeft_complex {j : GLFin n ℂ →* GK K n} (h : IsSmoothStableAtPlace V j) {v : Y → V} {U : Submodule ℂ (Y → Fa K n)} [FiniteDimensional ℂ U]
    (hv : (fun y => (v y).1) ∈ U) (hU : ∀ ψ ∈ U, (fun y => ∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a (ψ y))) ∈ U)
    (hU' : ∀ ψ ∈ U, (fun y => ∑ a, ∑ b, elementaryLieDerivative (j.comp (cj n)) a b (elementaryLieDerivative (j.comp (cj n)) b a (ψ y))) ∈ U) :
    IsLocallyFiniteVector ((placeCasimirOperator h).compLeft Y) v :=
  isLocallyFiniteVector_compLeft _ hv fun ψ hψ => by
    have := U.smul_mem 2 (U.add_mem (hU _ hψ) (hU' _ hψ))
    convert this using 1
    funext y
    rw [casE_val_complex]
    rfl
end cas
end AutomorphicRepComparison.V.FamilyModule₂
end
end
section
open NumberField Matrix Filter Topology MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V.FamilyModule₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ ipK PairsWithCuspidal)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (mem_KA')
open RankinSelbergTheory (GF)
open AutomorphicRepComparison.Cen AutomorphicRepComparison.InvariantPairing AutomorphicRepComparison.Pair AutomorphicRepComparison.CasimirEstimates
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))}
  {V : Submodule ℂ (Fa K n)} {Y : Type} {w : Y → Fa K n} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R : Fa K n →ₗ[ℂ] H}
def compactTranslateFamilySpan (w : Y → Fa K n) : Submodule ℂ (Y → Fa K n) :=
  Submodule.span ℂ {v : Y → Fa K n | ∃ k ∈ StandardMaximalCompactAdelic K n, v = fun y => rt k (w y)}
theorem self_mem_compactTranslateFamilySpan : w ∈ compactTranslateFamilySpan w :=
  Submodule.subset_span ⟨1, one_mem _, funext fun y => (rightTranslate_one₁₃ _).symm⟩
theorem rightTranslate_mem_compactTranslateFamilySpan {g : GK K n} (hg : g ∈ StandardMaximalCompactAdelic K n) : ∀ ψ ∈ compactTranslateFamilySpan w, (fun y => rt g (ψ y)) ∈ compactTranslateFamilySpan w := fun ψ hψ =>
  (Submodule.span_le (p := (compactTranslateFamilySpan w).comap ((SymplecticTransfer.rtL g).compLeft Y))).2 (by
    rintro _ ⟨k, hk, rfl⟩
    exact Submodule.subset_span ⟨g * k, mul_mem hg hk, funext fun y => rightTranslate_rightTranslate₉ _ _ _⟩) hψ
theorem open_inf (U : Y → Subgroup (GF K n)) (o : ∀ y, IsOpen (U y : Set (GF K n))) (s : Finset Y) :
    ∃ J : Subgroup (GF K n), IsOpen (J : Set (GF K n)) ∧ ∀ y ∈ s, J ≤ U y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, isOpen_univ, by simp⟩
  | insert a s h ih =>
    obtain ⟨J, p, q⟩ := ih
    refine ⟨J ⊓ U a, p.inter (o a), fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact inf_le_right
    · exact inf_le_left.trans (q y hy)
theorem exists_common_open_level (F : ∀ y, Fin' (w y)) (hk : IsCompactFiniteFamily w) :
    ∃ J : Subgroup (GF K n), IsOpen (J : Set (GF K n)) ∧ ∀ u ∈ J, ∀ y, rt ((1, u) : GK K n) (w y) = w y := by
  have : FiniteDimensional ℂ (compactTranslateFamilySpan w) := hk
  obtain ⟨s, hs⟩ := fin_eval (compactTranslateFamilySpan w)
  choose U Uo hU using fun y => (F y).lev
  obtain ⟨J, Jo, hJ⟩ := open_inf U Uo s
  refine ⟨J ⊓ AutomorphicRepresentationsGL.Loc.Kf K (Fin n), Jo.inter LocalHarmonicAnalysis.NumberFieldFlath.Kf_open, fun u hu y => ?_⟩
  have m : (fun y => rt ((1, u) : GK K n) (w y)) ∈ compactTranslateFamilySpan w :=
    Submodule.subset_span ⟨_, mem_KA'.2 ⟨one_mem _, hu.2⟩, rfl⟩
  have z := hs _ ((compactTranslateFamilySpan w).sub_mem m self_mem_compactTranslateFamilySpan) fun y hy => sub_eq_zero.2 (funext (hU y u (hJ y hy hu.1)))
  exact sub_eq_zero.1 (congrFun z y)
theorem placeY (hn : 0 < n) (hR : ∀ a b, IsSquareIntegrableCuspidal μ D a → IsSquareIntegrableCuspidal μ D b → ⟪R b, R a⟫_ℂ = ipK μ D a b) (wV : ∀ y, w y ∈ V)
    {I : Type} {π : I → Cusp K (Fin n)} {yy : I → Y} (p : ∀ i, PairsWithCuspidal (w (yy i)) (π i) μ D) {T : I → Fa K n →ₗ[ℂ] Fa K n}
    (eT : ∀ i, Eqv V (T i)) (mT : ∀ i, ∀ ψ ∈ V, T i ψ ∈ (π i).fin) {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n}
    (hj : AtOne 𝕜 j) (h : IsSmoothStableAtPlace V j) (jk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j k ∈ StandardMaximalCompactAdelic K n) (hk : IsCompactFiniteFamily w)
    (hc : IsLocallyFiniteVector ((placeCasimirOperator h).compLeft Y) fun y => (⟨w y, wV y⟩ : V))
    {q : GK K n → GLFin n 𝕜} (hq : Continuous q) (q1 : q 1 = 1) : IsUniformlyNearIdentity R (fun i => T i (w (yy i))) fun x => j (q x) := by
  have : FiniteDimensional ℂ (compactTranslateFamilySpan w) := hk
  obtain ⟨c, c0, b⟩ := bound_gen (H := H) (lieActionOnFamilies Y h) (lieActionOnFamilies_add h) (lieActionOnFamilies_smul h) (φ := fun y => (⟨w y, wV y⟩ : V))
    (fun X hX => locallyFinite_family_of_skewHermitian h (N := compactTranslateFamilySpan w) self_mem_compactTranslateFamilySpan (fun k hk => rightTranslate_mem_compactTranslateFamilySpan (jk k hk)) hX) (by rw [casimir_family_eq_compLeft]; exact hc)
  have eq : ∀ i X (ψ : V), T i (h.lv X ψ).1 = lieDerivativeAlong j X (T i ψ.1) := fun i X ψ => hj _ (eT i ψ.1 ψ.2).1 X
  have sk : ∀ i Z (a c : V), ⟪R (T i (h.lv Z c).1), R (T i a.1)⟫_ℂ = -⟪R (T i c.1), R (T i (h.lv Z a).1)⟫_ℂ := fun i Z a c => by
    have ma := mT i _ a.2
    have mc := mT i _ c.2
    have ma' := mT i _ (h.lv Z a).2
    have mc' := mT i _ (h.lv Z c).2
    have sc := u2 K n hn (π i) (unitary_of_pairable (p i))
    rw [hR _ _ (lt_of (p i) ma.1) (lt_of (p i) mc'.1), hR _ _ (lt_of (p i) ma'.1) (lt_of (p i) mc.1)]
    rw [eq] at ma' mc'
    rw [eq, eq, eq_neg_iff_add_eq_zero, add_comm]
    exact hj _ (pair mgB K n hn μ D ⟨(p i).1, (p i).2.1⟩ _ _ (cm_fin hn (p i) ma (sc _ ma)) (sc _ mc)
      (sameSplitCentreAction_of_pairable (pairable_of_mem (p i) ma.1) mc.1)).2.2.1 Z (sc _ ma).sm (cm_fin hn (p i) ma' (sc _ ma')) (sc _ mc')
  refine isUniformlyNearIdentity_place c0 (fun i X => (step hn hR (p i) (mT i _ (wV _)) hj X).trans ?_) hq q1
  have := b (R ∘ₗ T i ∘ₗ V.subtype ∘ₗ LinearMap.proj (yy i)) (fun Z a c => sk i Z (a (yy i)) (c (yy i))) X
  have e : ‖R (T i (h.lv X ⟨w (yy i), wV _⟩).1)‖ ≤ c * nrm X * ‖R (T i (w (yy i)))‖ := this
  rw [eq] at e
  gcongr
end AutomorphicRepComparison.V.FamilyModule₂
end
end
section
open NumberField Matrix Filter Topology MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ ipK PairsWithCuspidal)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (mem_KA')
open AutomorphicRepComparison.Cen AutomorphicRepComparison.InvariantPairing AutomorphicRepComparison.Pair AutomorphicRepComparison.CasimirEstimates AutomorphicRepComparison.V.FamilyModule₂
theorem uniB : UniB := by
  intro K _ _ n hn V μ D hPD hV hC ⟨om, hom, _⟩ Y w wV hk ⟨U, fU, mU, _, cU⟩
  rw [← Set.finite_coe_iff]
  set I := {π : Cusp K (Fin n) | ∃ y, PairsWithCuspidal (w y) π μ D ∧ ∃ ψ ∈ π.fin, ipK μ D (w y) ψ ≠ 0}
  have ex : ∀ i : I, ∃ y, PairsWithCuspidal (w y) i.1 μ D ∧ ∃ ψ ∈ i.1.fin, ipK μ D (w y) ψ ≠ 0 := fun i => i.2
  choose yy p q using ex
  have h0 : ∀ i : I, w (yy i) ≠ 0 := fun i e => by
    obtain ⟨ψ, -, h⟩ := q i
    exact h (e ▸ End.innerProduct_zero_left ψ)
  have prV : ∀ i : I, ∀ ψ ∈ V, PairsWithCuspidal ψ i.1 μ D := fun i ψ h => by
    obtain ⟨g, hg⟩ := Function.ne_iff.1 (h0 i)
    obtain ⟨p1, p2, p3, s, hs, c, d⟩ := p i
    refine ⟨p1, p2, p3, s, hs, c, End.cen_span fun t x => ?_⟩
    have a := d (w (yy i)) (Submodule.mem_span_singleton_self _) t g
    rw [hom _ (wV _)] at a
    rw [hom ψ h, mul_right_cancel₀ hg a]
  choose T eT hT using fun i : I => d4 u1 u2 mgB pair K n hn V i.1 μ D hV fun ψ h => ⟨(hC ψ h).1, (hC ψ h).2, prV i ψ h⟩
  obtain ⟨ρ, R, compactApproximateIdentity₂, hR, eR⟩ := ex_R hPD
  have mT : ∀ i : I, ∀ ψ ∈ V, T i ψ ∈ i.1.fin := fun i ψ h => (hT i ψ h).1
  have lt : ∀ i : I, IsSquareIntegrableCuspidal μ D (T i (w (yy i))) := fun i => lt_of (p i) (mT i _ (wV _)).1
  have hv : (fun y => ((⟨w y, wV y⟩ : V) : Fa K n)) ∈ U := mU
  have td : IsUniformlyNearIdentity R (fun i => T i (w (yy i))) fun x => x := by
    refine isUniformlyNearIdentity_id (fun i x y => norm_map_rightTranslate hR (p i) (sub_mem (i.1.rinv y _ (mT i _ (wV _)).1) (mT i _ (wV _)).1) x)
      (fun v => ?_) (fun v => ?_) fun ε hε => ?_
    · have h : IsSmoothStableAtPlace V (jR v) := ⟨fun ψ a => smoothAt_jR (hC ψ a).2.sm v, fun ψ a => (hV ψ a).1.1 v⟩
      exact placeY hn hR wV p eT mT (fun Q q => q.1 v) h (fun k hk => mem_KA'.2 ⟨⟨mulSingle_mem_pi_KU v hk, one_mem _⟩, one_mem _⟩) hk
        (isLocallyFiniteVector_casE_compLeft_real h hv (cU.1 v)) ((continuous_apply v).comp (continuous_fst.comp continuous_fst)) rfl
    · have h : IsSmoothStableAtPlace V (jC v) := ⟨fun ψ a => smoothAt_jC (hC ψ a).2.sm v, fun ψ a => ((hV ψ a).1.2 v).1⟩
      exact placeY hn hR wV p eT mT (fun Q q => (q.2 v).1) h (fun k hk => mem_KA'.2 ⟨⟨one_mem _, mulSingle_mem_pi_KU v hk⟩, one_mem _⟩) hk
        (isLocallyFiniteVector_casE_compLeft_complex h hv (cU.2 v).1 (cU.2 v).2) ((continuous_apply v).comp (continuous_snd.comp continuous_fst)) rfl
    · obtain ⟨J, o, f⟩ := exists_common_open_level (fun y => (hC _ (wV y)).2) hk
      filter_upwards [(o.preimage continuous_snd).mem_nhds (show (1 : GK K n) ∈ _ from J.one_mem)] with x hx i
      rw [← (eT i _ (wV _)).2.2, f _ hx, sub_self, norm_zero]
      positivity
  have := hPD.1
  refine orth_fin ρ μ compactApproximateIdentity₂ (fun i : I => R (T i (w (yy i)))) (fun i z => ?_) (fun i k ne => ?_) ?_
  · obtain ⟨ψ, a, b⟩ := q i
    apply b
    rw [← (hT i _ (wV _)).2 ψ a, ← hR _ _ (lt i) (lt_of (p i) a.1), z, inner_zero_right]
  · rw [hR _ _ (lt k) (lt i)]
    exact orth hn (h0 i) (prV k _ (wV _)) (p i) (fun e => ne (Subtype.ext e).symm) (mT k _ (wV _)) (mT i _ (wV _))
  · filter_upwards [(continuous_subtype_val.tendsto (1 : G1 K (Fin n))).eventually (td (1 / 4) (by norm_num))] with g hg i
    rw [← eR g _ (lt i)]
    exact hg i
end AutomorphicRepComparison.V
end
end
