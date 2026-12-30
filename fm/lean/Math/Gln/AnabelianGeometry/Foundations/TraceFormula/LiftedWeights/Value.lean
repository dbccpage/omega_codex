import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwistedFrobenius
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LocalCharacters
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.TwistedRepresentative
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]

theorem cong_conj_of_mem_kx {V : P ka K} {N} {u h : GL (Fin k) K} (hu : u ∈ Kx k V) (hh : Cong V N h) : Cong V N (u⁻¹ * h * u) :=
  ⟨mul_mem (mul_mem (inv_mem hu) hh.1) hu, fun t ht => by
    have := mul_mem_boundedValuationMatrices (mul_mem_boundedValuationMatrices (mem_boundedValuationMatrices_one_of_mem_Kx (inv_mem hu)) (z := h.val - 1) (hh.2 t ht)) (mem_boundedValuationMatrices_one_of_mem_Kx hu)
    rw [one_mul, mul_one, mul_sub, sub_mul, mul_one, Units.inv_mul] at this
    exact this⟩

theorem isAdelicFamily_mulSingle_inv_mul {u : Fam ka K k} (hu : IsAdelicFamily u) (V c) : IsAdelicFamily ((Pi.mulSingle V c)⁻¹ * u) := B2.adelic_mul (isAdelicFamily_inv₂ (B2.adelic_mulSingle _ _)) hu

theorem exists_fj_ne_zero_of_kr_cons_ne_zero {V : P ka K} {j l} {Φ : Fam ka K k → Om} {u} (h : kr ((V, j) :: l) Φ u ≠ 0) :
    ∃ c : GL (Fin k) K ⧸ Kx k V, (fj V j c.out : Om) ≠ 0 ∧ kr l Φ ((Pi.mulSingle V c.out)⁻¹ * u) ≠ 0 := by
  by_contra e
  exact h ((kr_cons_eq_finsum ..).trans (finsum_eq_zero_of_forall_eq_zero fun c => by_contra fun a => e ⟨c, mul_ne_zero_iff.1 a⟩))

theorem exists_ne_zero_of_kr_ne_zero {Φ : Fam ka K k → Om} (l) : ∀ u, IsAdelicFamily u → kr l Φ u ≠ 0 → ∃ u', IsAdelicFamily u' ∧ Φ u' ≠ 0 ∧ ∀ V, (∀ a ∈ l, a.1 ≠ V) → u' V = u V := by
  induction l with
  | nil => exact fun u a b => ⟨u, a, b, fun _ _ => rfl⟩
  | cons a l ih =>
    intro u hu h
    obtain ⟨c, -, h⟩ := exists_fj_ne_zero_of_kr_cons_ne_zero h
    obtain ⟨u', a1, a2, a3⟩ := ih _ (isAdelicFamily_mulSingle_inv_mul hu _ _) h
    exact ⟨u', a1, a2, fun V e => by rw [a3 V fun b hb => e b (by simp [hb])]; simp [(e a (by simp)).symm]⟩

variable {X : Ce ka K} {D : WeightData ka K Om k} {r : ℤ} {x : P ka K} {W' : P ka K → G X k → Om} {Φ : ExtendedMatrixFamily X k → Om}
theorem mem_kx_and_exists_cong_of_tn_ne_zero (h : E0) (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N T Φx} (H : IsProductOfLocalFunctions X N T Φ Φx) {u} (hu : IsAdelicFamily u) (h0 : Φ u ≠ 0) :
    (∀ V, ¬ liesOverSet X T V → u V ∈ Kx k V) ∧ ∀ x ∈ T, ∃ c, (∀ V, liesOverPlace₄ X x V → Cong V (N x) (c⁻¹ * u V)) ∧ Φx x c ≠ 0 := by
  choose d hd using fun x => (hB ka K X ℚ k hX hk x (N x) (H.1 x)).2.1 u
  rw [eq_ite_prod_of_cong h hB hX hk H hu d fun x _ => hd x] at h0
  split_ifs at h0 with e
  · exact ⟨e, fun x hx => ⟨d x, hd x, Finset.prod_ne_zero_iff.1 h0 x hx⟩⟩
  · exact (h0 rfl).elim

def CentralShiftAtPlace (D : WeightData ka K Om k) (r : ℤ) (x : P ka K) : Kˣ := if x = D.z then D.t ^ (D.M * r) else 1

theorem inclusion_scalar_one : io X (sc k 1) = 1 := by rw [sc, map_one, map_one]

theorem mem_jj_and_ne_zero_of_bx_ne_zero {δ} (h : bx X D r W' x δ ≠ 0) : io X (sc k (CentralShiftAtPlace D r x)) * δ ∈ OnePlusExtendedSubalgebra X (D.J x) ∧ W' x (io X (sc k (CentralShiftAtPlace D r x)) * δ) ≠ 0 := by
  have : (if x = D.z then io X (sc k (D.t ^ (D.M * r))) * δ else δ) = io X (sc k (CentralShiftAtPlace D r x)) * δ := by
    rw [CentralShiftAtPlace]; split_ifs; exacts [rfl, by rw [inclusion_scalar_one, one_mul]]
  rw [bx, this, wt] at h
  split_ifs at h with e
  · exact ⟨e, fun a => h (by rw [a, zero_div])⟩
  · exact (h rfl).elim

theorem nl_and_subset_of_mem_support (hD : D.IsValidWeightData) (hx : x ∈ D.T) : IsNilpotentLevelSubalgebra x (D.N x) (D.J x) ∧ (∀ y ∈ D.i x, y ∈ D.J x) ∧ ∀ y ∈ D.c x, y ∈ D.J x := by
  obtain ⟨a, b, c, -⟩ := hD.2.2.2.2 x hx
  have h1 : ∀ y ∈ D.i x, y ∈ D.J x := fun y hy => (le_sup_right.trans c.ge : (D.i x).toSubmodule ≤ _) hy
  exact ⟨⟨a.1, b, fun h hh => h1 _ (a.2.2 h hh)⟩, h1, fun y hy => (le_sup_left.trans c.ge : (D.c x).toSubmodule ≤ _) hy⟩

theorem exists_local_uniformizer_hyp (h : E0) (hX : X.IsValidConstantExtension) (x : P ka K) : ∃ t, LocalExtensionProperties X x t := by
  obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hX.2.1 x
  exact ⟨t, localExtensionProperties_of_isUnif h hX ht⟩

theorem centralShift_mul_mem_integralGL (h : E0) (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) (H : IsProductOfLocalFunctions X D.N D.T Φ (bx X D r W')) {u} (hu : IsAdelicFamily u) (h0 : Φ u ≠ 0) {V} (hV : liesOverPlace₄ X x V) :
    io X (sc k (CentralShiftAtPlace D r x)) * u V ∈ Kx k V := by
  obtain ⟨h1, h2⟩ := mem_kx_and_exists_cong_of_tn_ne_zero h hB hX hk H hu h0
  by_cases hx : x ∈ D.T
  · obtain ⟨c, a, b⟩ := h2 x hx
    obtain ⟨t, H⟩ := exists_local_uniformizer_hyp h hX x
    simpa [mul_assoc] using mul_mem (mem_level_zero_iff_forall_over.1 (mem_level_zero_of_mem_onePlusExtendedSubalgebra H (nl_and_subset_of_mem_support hD hx).1 (mem_jj_and_ne_zero_of_bx_ne_zero b).1) V hV) (a V hV).1
  · rw [CentralShiftAtPlace, if_neg fun e : x = D.z => hx (e ▸ hD.1), inclusion_scalar_one, one_mul]
    exact h1 V fun ⟨y, a, b⟩ => hx (((h ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).1.unique b hV ▸ a)

theorem cong_conj_of_product_ne_zero (h : E0) (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) (H : IsProductOfLocalFunctions X D.N D.T Φ (bx X D r W')) {u} (hu : IsAdelicFamily u) (h0 : Φ u ≠ 0) {V N c}
    (hc : Cong V N c) : Cong V N ((u V)⁻¹ * c * u V) := by
  obtain ⟨x, hV, -⟩ := ((h ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).1
  have := cong_conj_of_mem_kx (centralShift_mul_mem_integralGL h hB hX hk hD H hu h0 hV) hc
  rwa [_root_.mul_inv_rev, mul_assoc, ← mul_assoc c, ← io_scalar_mul_comm, mul_assoc, mul_assoc, inv_mul_cancel_left, ← mul_assoc] at this

theorem ad_inv_mul_cst_mul_tf (h : E0) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {g : ExtendedMatrixFamily X k} (hg : IsAdelicFamily g) (δ) : IsAdelicFamily (g⁻¹ * cst δ * tf X g) :=
  have := hX.1
  B2.adelic_mul (B2.adelic_mul (isAdelicFamily_inv₂ hg) (isAdelicFamily_const hX.2.2.1 δ)) ((spectralTwistedFrobenius_of_premises h ka K X ℚ k hX hk g g).2.2.1.2 hg)

theorem exists_local_twistedConj_ne_zero_of_support (h : E0) (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) (H : IsProductOfLocalFunctions X D.N D.T Φ (bx X D r W')) {l} (hl : IsLegListOffPlaces X D r l) {δ}
    (hs : Sup X (kr l Φ) δ) (hx : x ∈ D.T) : ∃ g, bx X D r W' x (g⁻¹ * δ * tg X g) ≠ 0 := by
  obtain ⟨g, hg, h0⟩ := hs
  obtain ⟨u, hu, h0, e⟩ := exists_ne_zero_of_kr_ne_zero l _ (ad_inv_mul_cst_mul_tf h hX hk hg δ) h0
  obtain ⟨c, a, b⟩ := (mem_kx_and_exists_cong_of_tn_ne_zero h hB hX hk H hu h0).2 x hx
  obtain ⟨d, hd⟩ := (hB ka K X ℚ k hX hk x (D.N x) (H.1 x)).2.1 g
  refine ⟨d, ?_⟩
  rw [← mul_inv_cancel_left c (_ * _), ((H.2.2.1 x hx).1 c _ (mem_kb_iff_cong.2 fun V hV => ?_)).2]
  · exact b
  have := mul_mem (mul_mem (cong_iff_mem_localCongruenceSubgroup.1 (a V hV)) (cong_iff_mem_localCongruenceSubgroup.1 (cong_conj_of_product_ne_zero h hB hX hk hD H hu h0 (hd V hV))))
    (inv_mem (cong_iff_mem_localCongruenceSubgroup.1 (congruent_twist_of_congruent h hX (hd (pl X V) (ov_pl_iterate_of_comap (pl_eq_comap_theta₂ h hX) hV 1)))))
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_right, e V fun a ha e => (hl.2 a ha).2 x hx (e ▸ hV)] at this
  simpa [mul_assoc, tf, cst, cong_iff_mem_localCongruenceSubgroup] using this

theorem lifted_weight_value {t} (H : LocalExtensionProperties X x t) (hD : D.IsValidWeightData) (hx : x ∈ D.T) {W} (hW : IsNormTraceLift₂ X D x W) {η} (h : η ∈ OnePlusExtendedSubalgebra X (D.J x)) : ∃ c ∈ OnePlusExtendedSubalgebra X (D.c x), ∃ κ ∈ OnePlusExtendedSubalgebra X (D.i x), ∃ γ γ',
    η = c * κ ∧ TwistedNorm₃ X c = io X γ ∧ (io X γ').val - 1 = ∑ a ∈ Finset.range X.n, (((tg X)^[a] κ).val - 1) ∧ γ'.val - 1 ∈ D.i x ∧ W η = D.W x (γ * γ') := by
  obtain ⟨a, -, b, c, d, -⟩ := hD.2.2.2.2 x hx
  obtain ⟨u, hu, κ, hκ, rfl⟩ := exists_mul_eq_of_mem_onePlusExtendedSubalgebra H (nl_and_subset_of_mem_support hD hx).1 b d h
  obtain ⟨γ, e⟩ := exists_norm_eq_io_of_commute H c hu
  obtain ⟨γ', e'⟩ := exists_io_sub_one_eq_sum_iterate_tg H a hκ
  refine ⟨u, hu, κ, hκ, γ, γ', rfl, e, e', mem_of_matrixBaseChangeHom_mem_constantExtensionSpan H.ok (S := (D.i x).toSubmodule) ?_, hW u hu κ hκ γ γ' e e'⟩
  rw [← io_val_sub_one, e']
  exact sum_mem fun n _ => sub_one_mem_constantExtensionSpan_of_mem_JJ H a (nm_tg_mem_jj H.ok hκ n).2
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
