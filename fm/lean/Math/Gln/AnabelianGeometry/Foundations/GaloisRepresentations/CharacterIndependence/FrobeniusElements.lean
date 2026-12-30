import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterIndependence.MonoidCharacters
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterIndependence.GeometricSubgroup
noncomputable section
open Classical Topology
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.FrobeniusElementExistence₄
open HE FrobeniusDegreeDensity
theorem near {K G ι : Type} [NormedField K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype ι] (H : Subgroup G)
    (f : G → ι → K) (hf : Continuous f) : ∃ V ∈ 𝓝 (1 : G), ∃ (κ : Type) (h : κ → H), ∀ u : κ → H, (∀ k, (u k : G) ∈ V) →
      ∀ x ∈ H, f x ∈ Submodule.span K (Set.range fun k => f (h k * u k)) := by
  obtain ⟨κ, a, -, hs, hl⟩ := exists_linearIndependent' K (fun x : H => f x)
  have : Finite κ := hl.finite
  have := Fintype.ofFinite κ
  obtain ⟨π, hπ⟩ := (Fintype.linearCombination K ((fun x : H => f x) ∘ a)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hl))
  let D : (κ → G) → K := fun u => (Matrix.of fun k => π (f (a k * u k))).det
  have hD : Continuous D := Continuous.matrix_det (continuous_pi fun k => π.continuous_on_pi.comp (hf.comp (by fun_prop)))
  have h1 : D 1 = 1 := by
    have : (Matrix.of fun k => π (f (a k * (1 : κ → G) k))) = 1 := by
      ext k j
      have := congrFun (DFunLike.congr_fun hπ (Pi.single k 1)) j
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
    simp only [D, this, Matrix.det_one]
  have h2 : {u | D u ≠ 0} ∈ 𝓝 (1 : κ → G) := (isOpen_ne_fun hD continuous_const).mem_nhds (by simp [h1])
  rw [nhds_pi, Filter.mem_pi] at h2
  obtain ⟨I, -, t, ht, hI⟩ := h2
  refine ⟨⋂ k, t k, Filter.iInter_mem.2 ht, κ, a, fun u hu x hx => ?_⟩
  have h3 : D (fun k => u k) ≠ 0 := hI fun k _ => Set.mem_iInter.1 (hu k) k
  have h4 : LinearIndependent K fun k => f (a k * u k) :=
    LinearIndependent.of_comp π (Matrix.linearIndependent_rows_of_det_ne_zero h3)
  have h5 : Submodule.span K (Set.range fun k => f (a k * u k)) = Submodule.span K (Set.range ((fun x : H => f x) ∘ a)) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [finrank_span_eq_card h4, finrank_span_eq_card hl])
    rw [hs]; refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩; exact ⟨a k * u k, rfl⟩
  rw [h5, hs]; exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
theorem nice {a b : A} (h : Nice ka A a) (hab : a ∣ b) (hb : b ≠ 0) : Nice ka A b := by
  refine ⟨hb, h.2.1, ?_⟩
  obtain ⟨c, rfl⟩ := hab
  have := h.2.2
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h.1)
  have hc : algebraMap A (Localization.Away a) c ≠ 0 := fun h0 => right_ne_zero_of_mul hb
    (IsLocalization.injective (Localization.Away a) (powers_le_nonZeroDivisors_of_noZeroDivisors h.1) (h0.trans (map_zero _).symm))
  have := isIntegrallyClosed_of_isLocalization (Localization.Away (algebraMap A (Localization.Away a) c)) _ (powers_le_nonZeroDivisors_of_noZeroDivisors hc)
  have := IsLocalization.Away.mul' (Localization.Away a) (Localization.Away (algebraMap A (Localization.Away a) c)) a c
  exact IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv (Submonoid.powers (a * c)) (Localization.Away (algebraMap A (Localization.Away a) c)) _).toRingEquiv
theorem rat {z : A →ₐ[ka] kb} {n : ℕ} {g : FractionFieldGaloisGroup A} (h : Frb z n g) : Rat n z := fun a => by
  obtain ⟨ph, h1, h2⟩ := h
  rw [← h1]
  exact (h2 _ _ (g.commutes (algebraMap A _ a))).symm
theorem frobenius_pow₂ {z : A →ₐ[ka] kb} {n : ℕ} {g : FractionFieldGaloisGroup A} (h : Frb z n g) (k : ℕ) : Frb z (n * k) (g ^ k) := by
  obtain ⟨ph, h1, h2⟩ := h
  refine ⟨ph, h1, ?_⟩
  induction k with
  | zero => intro x y h; rw [show x = y from Subtype.ext h]; simp
  | succ k ih =>
    intro x y h
    have hi : IsIntegral A (g x) := x.2.map ((g.restrictScalars A : FractionFieldClosure A ≃ₐ[A] FractionFieldClosure A) : FractionFieldClosure A →ₐ[A] FractionFieldClosure A)
    rw [ih ⟨_, hi⟩ y (by rw [← h, pow_succ]; rfl), h2 x ⟨_, hi⟩ rfl, ← pow_mul, ← pow_add]
    congr 2; ring
omit [IsDomain A] in
theorem rat_mul {z : A →ₐ[ka] kb} {n : ℕ} (h : Rat n z) (k : ℕ) : Rat (n * k) z := fun a => by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, h]
omit [IsDomain A] [Fact l.Prime] in
theorem ex_rat (hb : Base ka kb l) [Algebra.FiniteType ka A] (z : A →ₐ[ka] kb) : ∃ n, 1 ≤ n ∧ Rat n z := by
  obtain ⟨h1, h2, -⟩ := hb
  have := h2.isAlgebraic
  have : Algebra.FiniteType ka z.range := .of_surjective z.rangeRestrict z.rangeRestrict_surjective
  have : Algebra.IsIntegral ka z.range := Algebra.IsIntegral.of_injective z.range.val Subtype.val_injective
  have : Module.Finite ka z.range := Algebra.IsIntegral.finite
  have : Finite z.range := Module.finite_of_finite ka
  let := Fintype.ofFinite z.range
  let := Fintype.ofFinite ka
  let := Fintype.fieldOfDomain z.range
  refine ⟨Module.finrank ka z.range, Module.finrank_pos, fun a => ?_⟩
  have := congrArg Subtype.val (FiniteField.pow_card (⟨z a, a, rfl⟩ : z.range))
  rw [Nat.card_eq_fintype_card, ← Module.card_eq_pow_finrank]
  exact this
omit [Fact l.Prime] in
theorem ex_pt (hb : Base ka kb l) [Algebra.FiniteType ka A] {a : A} (ha : a ≠ 0) : ∃ n, 1 ≤ n ∧ ∃ z, z ∈ RationalPointsOfBasicOpen ka kb a n := by
  have := hb.2.1.isAlgClosed
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Localization.Away a)
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType ka (Localization.Away a) := .trans (S := A) inferInstance inferInstance
  have : Module.Finite ka (Localization.Away a ⧸ m) := finite_of_finite_type_of_isJacobsonRing _ _
  let w : Localization.Away a →ₐ[ka] kb := (IsAlgClosed.lift : (Localization.Away a ⧸ m) →ₐ[ka] kb).comp (Ideal.Quotient.mkₐ ka m)
  obtain ⟨n, hn, h⟩ := ex_rat hb (w.comp (IsScalarTower.toAlgHom ka A _))
  exact ⟨n, hn, _, ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map w).ne_zero, h⟩
theorem ev_eq (hp : Pts) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {R : LadicGaloisSystem l A} (hR : R.Unr kb ka a) {z : A →ₐ[ka] kb} (hz : z a ≠ 0) {n g}
    (hg : Frb z n g) : R.ev n z = (R.ρ g⁻¹).val.charpoly.roots := (((hp ka kb l A hb h.2.1).2.2 a n h z ⟨hz, rat hg⟩).2 g R hg hR).2
theorem tr_eq (hp : Pts) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {R : LadicGaloisSystem l A} (hR : R.Unr kb ka a) {z : A →ₐ[ka] kb} (hz : z a ≠ 0) {n g}
    (hg : Frb z n g) : R.tr n z = (R.ρ g⁻¹).val.trace := by
  rw [LadicGaloisSystem.tr, ev_eq hp hb h hR hz hg, Matrix.trace_eq_sum_roots_charpoly]
theorem deg_of (hp : Pts) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {z : A →ₐ[ka] kb} (hz : z a ≠ 0) {n g}
    (hg : Frb z n g) : Deg ka g n := (((hp ka kb l A hb h.2.1).2.2 a n h z ⟨hz, rat hg⟩).2 g (one l A) hg fun _ _ _ _ => rfl).1
theorem exists_Frb_of_mem_PQ (hp : Pts) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {n} {z : A →ₐ[ka] kb} (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) : ∃ g, Frb z n g :=
  ((hp ka kb l A hb h.2.1).2.2 a n h z hz).1
theorem ex_deg (hp : Pts) (hb : Base ka kb l) {a : A} (h : Nice ka A a) : ∃ n, 1 ≤ n ∧ ∃ g : FractionFieldGaloisGroup A, Deg ka g n := by
  have := h.2.1
  obtain ⟨n, hn, z, hz⟩ := ex_pt hb h.1
  obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
  exact ⟨n, hn, g, deg_of hp hb h hz.1 hg⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.FrobeniusElementExistence₄
