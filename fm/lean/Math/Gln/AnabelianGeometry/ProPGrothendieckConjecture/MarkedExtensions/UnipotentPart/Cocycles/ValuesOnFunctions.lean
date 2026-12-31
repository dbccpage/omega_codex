import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology nonZeroDivisors
section
variable {O R K A : Type} [CommRing R] [Field K] [CommRing A]

def endomorphismValues (a : R →+* A) (s : Module.End A (O → A)) : (O →₀ (O → R)) →ₛₗ[a] A :=
  Finsupp.lsum ℕ fun x =>
    { toFun := fun b => s (a ∘ b) x
      map_add' := fun b c => by
        rw [show a ∘ (b + c) = a ∘ b + a ∘ c from funext fun y => map_add a _ _, map_add]; rfl
      map_smul' := fun r b => by
        rw [show a ∘ (r • b) = a r • a ∘ b from funext fun y => map_mul a _ _, map_smul]; rfl }

theorem endomorphismValues_single (a : R →+* A) (s : Module.End A (O → A)) (x : O) (b : O → R) :
    endomorphismValues a s (Finsupp.single x b) = s (a ∘ b) x := by
  simp [endomorphismValues]

variable [IsDomain R] [Algebra R K] [IsFractionRing R K]

theorem baer_fractionField : Module.Baer R K := by
  intro I f
  by_cases h : ∃ x ∈ I, x ≠ 0
  · obtain ⟨x, hx, h0⟩ := h
    have h1 : algebraMap R K x ≠ 0 := by simpa using h0
    refine ⟨LinearMap.toSpanSingleton R K (f ⟨x, hx⟩ / algebraMap R K x), fun y hy => ?_⟩
    have : x • f ⟨y, hy⟩ = y • f ⟨x, hx⟩ := by
      rw [← map_smul, ← map_smul]; congr 1; ext; simp [mul_comm]
    simp only [Algebra.smul_def] at this
    simp only [LinearMap.toSpanSingleton_apply, Algebra.smul_def]
    field_simp
    linear_combination -this
  · push Not at h
    refine ⟨0, fun y hy => ?_⟩
    rw [show (⟨y, hy⟩ : I) = 0 from Subtype.ext (h y hy)]; simp

theorem exists_generic_solution_of_pointwise_solutions {J : Type} (a : J → R →+* A) (s : J → Module.End A (O → A)) (ha : ∀ t ≠ 0, ∃ j, a j t ≠ 0) :
    ∃ s' : Module.End K (O → K), ∀ v t, (∀ j, endomorphismValues (a j) (s j) v = a j t) →
      endomorphismValues (algebraMap R K) s' v = algebraMap R K t := by
  let P : Submodule R ((O →₀ (O → R)) × R) :=
    { carrier := {w | ∀ j, endomorphismValues (a j) (s j) w.1 = a j w.2}
      add_mem' := fun h h' j => by simp [h j, h' j]
      zero_mem' := fun j => by simp
      smul_mem' := fun r w h j => by simp [map_smulₛₗ, h j] }
  let g : (O → R) →ₗ[R] (O → K) := (Algebra.linearMap R K).compLeft O
  have hg : Function.Injective g := fun b c h => funext fun x => IsFractionRing.injective R K (congrFun h x)
  let i : P →ₗ[R] (O →₀ (O → K)) := Finsupp.mapRange.linearMap g ∘ₗ LinearMap.fst _ _ _ ∘ₗ P.subtype
  have hi : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨v, t⟩, hw⟩ h
    have hv : v = 0 := by
      ext1 x
      exact hg (by simpa [i] using DFunLike.congr_fun h x)
    subst hv
    have ht : t = 0 := by
      by_contra h0
      obtain ⟨j, hj⟩ := ha t h0
      exact hj (by simpa using (hw j).symm)
    subst ht; rfl
  obtain ⟨φ, hφ⟩ := (baer_fractionField (R := R) (K := K)).extension_property i hi
    (Algebra.linearMap R K ∘ₗ LinearMap.snd _ _ _ ∘ₗ P.subtype)
  let s0 : (O → K) →ₗ[R] (O → K) := LinearMap.pi fun x => φ ∘ₗ Finsupp.lsingle x
  refine ⟨s0.extendScalarsOfIsLocalization R⁰ K, fun v t h => ?_⟩
  have h1 : φ (Finsupp.mapRange.linearMap g v) = algebraMap R K t := DFunLike.congr_fun hφ ⟨(v, t), h⟩
  rw [← h1]
  clear h1 h
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w h h' => simp only [map_add, h, h']
  | single x b => rw [endomorphismValues_single]; simp [s0, g]; rfl

theorem mem_submodule_of_integral_relations {V I : Type} [AddCommGroup V] [Module K V] (e : I → V →ₗ[K] K) (he : ∀ v, (∀ i, e i v = 0) → v = 0)
    (W : Submodule K V) [Module.Finite K W] (w : V)
    (h : ∀ (S : Finset I) (c : I → R), (∀ v ∈ W, ∑ i ∈ S, algebraMap R K (c i) * e i v = 0) → ∑ i ∈ S, algebraMap R K (c i) * e i w = 0) :
    w ∈ W := by
  let T : V →ₗ[K] (I →₀ K) →ₗ[K] K := (Finsupp.linearCombination K e).flip
  have hT : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact he v fun i => by simpa [T] using DFunLike.congr_fun hv (Finsupp.single i 1)
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 ‹Module.Finite K W›)
  have h1 : T w ∈ Submodule.span K (Set.range (T ∘ v)) := by
    refine mem_span_of_iInf_ker_le_ker fun l hl => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hl ⊢
    have h2 : ∀ u ∈ W, T u l = 0 := by
      intro u hu
      rw [← hv] at hu
      induction hu using Submodule.span_induction with
      | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hl k
      | zero => simp
      | add x y _ _ a b => simp [a, b]
      | smul r x _ a => simp [a]
    obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples R⁰ l.support l
    choose! c hc using hr
    have h3 : ∀ u, ∑ i ∈ l.support, algebraMap R K (c i) * e i u = algebraMap R K r * T u l := by
      intro u
      simp only [T, LinearMap.flip_apply, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hc i hi, Algebra.smul_def]; simp [mul_assoc]
    have h4 := h l.support c fun u hu => by rw [h3, h2 u hu, mul_zero]
    rw [h3] at h4
    exact (mul_eq_zero.1 h4).resolve_left (by simpa using nonZeroDivisors.ne_zero r.2)
  rw [Set.range_comp, ← Submodule.map_span, hv] at h1
  obtain ⟨u, hu, h2⟩ := h1
  rwa [← hT h2]
end
section
variable {O R K A M : Type} [Group O] [TopologicalSpace O] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Field K] [CommRing A]
  [IsDomain R] [Algebra R K] [IsFractionRing R K] (θ χ : O →* R) (m : O → R)

theorem exists_denominator_extensionCocycle (w) (hw : w ∈ ExtensionCocycleSpan θ (algebraMap R K) χ m) : ∃ r : R, r ≠ 0 ∧ ∃ c b, IsContinuousCocycle₃ θ b ∧ Continuous c ∧
    (∀ x y, c (x * y) = c x + χ x * θ x * c y + m x * θ x * b y) ∧ algebraMap R K r • w = (algebraMap R K ∘ c, algebraMap R K ∘ b) := by
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨c, b, h1, h2, h3, rfl⟩ := hx; exact ⟨1, one_ne_zero, c, b, h1, h2, h3, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, 0, ⟨continuous_zero, by simp⟩, continuous_zero, by simp, by ext <;> simp⟩
  | add u v _ _ h h' =>
    obtain ⟨r, hr, c, b, h1, h2, h3, h4⟩ := h
    obtain ⟨r', hr', c', b', h1', h2', h3', h4'⟩ := h'
    refine ⟨r * r', mul_ne_zero hr hr', r' • c + r • c', r' • b + r • b', ⟨(h1.1.const_smul _).add (h1'.1.const_smul _), fun x y => ?_⟩,
      (h2.const_smul _).add (h2'.const_smul _), fun x y => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1.2, h1'.2]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h3, h3']; ring
    · rw [smul_add, map_mul, mul_smul _ _ v, mul_comm, mul_smul, h4, h4']
      ext <;> simp [-algebraMap_smul]
  | smul k u _ h =>
    obtain ⟨r, hr, c, b, h1, h2, h3, h4⟩ := h
    obtain ⟨⟨n, d⟩, hk⟩ := IsLocalization.surj R⁰ k
    refine ⟨r * d, mul_ne_zero hr (nonZeroDivisors.ne_zero d.2), n • c, n • b, ⟨h1.1.const_smul _, fun x y => ?_⟩, h2.const_smul _, fun x y => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, h1.2]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, h3]; ring
    · rw [smul_smul, map_mul, mul_assoc, mul_comm _ k, hk, mul_comm, mul_smul, h4]
      ext <;> simp [-algebraMap_smul]

theorem finite_extensionCocycleSpan {I : Type} [Finite I] (e : I → O) (h : ∀ z, IsContinuousCocycle₃ θ z → (∀ i, z (e i) = 0) → z = 0)
    (h' : ∀ z, IsContinuousCocycle₃ (χ * θ) z → (∀ i, z (e i) = 0) → z = 0) : Module.Finite K (ExtensionCocycleSpan θ (algebraMap R K) χ m) := by
  refine Module.Finite.of_injective (((LinearMap.funLeft K K e).prodMap (LinearMap.funLeft K K e)) ∘ₗ (ExtensionCocycleSpan θ (algebraMap R K) χ m).subtype) ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨w, hw⟩ h0
  obtain ⟨r, hr, c, b, h1, h2, h3, h4⟩ := exists_denominator_extensionCocycle θ χ m w hw
  have e1 : ∀ i, w.1 (e i) = 0 := fun i => congrFun (congrArg Prod.fst h0) i
  have e2 : ∀ i, w.2 (e i) = 0 := fun i => congrFun (congrArg Prod.snd h0) i
  have hb : b = 0 := h b h1 fun i => by simpa [e2] using (congrFun (congrArg Prod.snd h4) (e i)).symm
  subst hb
  have hc : c = 0 := h' c ⟨h2, by simpa using h3⟩ fun i => by simpa [e1] using (congrFun (congrArg Prod.fst h4) (e i)).symm
  subst hc
  have : algebraMap R K r • w = 0 := by rw [h4]; ext <;> simp
  exact Subtype.ext ((smul_eq_zero.1 this).resolve_left (by simpa using hr))

omit [TopologicalSpace O] [TopologicalSpace R] [IsTopologicalRing R] [IsDomain R] in
theorem coboundarySpan_cross_sub_eq_zero (a : R →+* A) {w} (hw : w ∈ CoboundarySpan θ a) (x y : O) : a (θ y - 1) * w x - a (θ x - 1) * w y = 0 := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
  simp only [map_sub, map_one, Pi.smul_apply, smul_eq_mul]; ring

omit [TopologicalSpace O] [TopologicalSpace R] [IsTopologicalRing R] [IsDomain R] in
theorem mem_coboundarySpan_of_cross_sub_eq_zero {w : O → K} {y : O} (hy : θ y ≠ 1) (h : ∀ x, algebraMap R K (θ y - 1) * w x - algebraMap R K (θ x - 1) * w y = 0) :
    w ∈ CoboundarySpan θ (algebraMap R K) := by
  have : algebraMap R K (θ y - 1) ≠ 0 := by rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact sub_ne_zero.2 hy
  refine Submodule.mem_span_singleton.2 ⟨w y / algebraMap R K (θ y - 1), funext fun x => ?_⟩
  have h1 := h x
  rw [map_sub _ (θ x), map_one] at h1
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination -h1

omit [IsTopologicalRing R] in
theorem generic_split_of_pointwise_split {J : Type} (a : J → R →+* A) (κ : M → O → O) (ha : ∀ t ≠ 0, ∃ j, a j t ≠ 0) (hs : ∀ j, CocycleExtensionSplits θ (a j) χ m κ) {y : O} (hy : (χ * θ) y ≠ 1)
    [Module.Finite K (ExtensionCocycleSpan θ (algebraMap R K) χ m)] : CocycleExtensionSplits θ (algebraMap R K) χ m κ := by
  choose s hs hs' using hs
  obtain ⟨σ, hσ⟩ := exists_generic_solution_of_pointwise_solutions (K := K) a s ha
  refine ⟨σ, fun b hb => ?_, mem_coboundarySpan_of_cross_sub_eq_zero _ hy fun x => ?_⟩
  · induction hb using Submodule.span_induction with
    | zero => exact ⟨by rw [map_zero]; exact zero_mem _, fun u => by simp [Pi.zero_comp]⟩
    | add u v _ _ h h' =>
      refine ⟨by rw [map_add]; exact add_mem h.1 h'.1, fun k => ?_⟩
      convert add_mem (h.2 k) (h'.2 k) using 1
      rw [Pi.add_comp, map_add, map_add, Pi.add_comp]; abel
    | smul r u _ h =>
      refine ⟨by rw [map_smul]; exact Submodule.smul_mem _ r h.1, fun k => ?_⟩
      convert Submodule.smul_mem _ r (h.2 k) using 1
      rw [Pi.smul_comp, map_smul, map_smul, Pi.smul_comp, smul_sub]
    | mem _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      have hz : ∀ j, a j ∘ b ∈ CocycleSpan θ (a j) := fun j => Submodule.subset_span ⟨b, hb, rfl⟩
      refine ⟨mem_submodule_of_integral_relations (R := R) (Sum.elim (fun x => LinearMap.proj x ∘ₗ LinearMap.fst _ _ _) fun x => LinearMap.proj x ∘ₗ LinearMap.snd _ _ _)
        (fun v hv => ?_) _ _ fun S c h => ?_, fun u => mem_coboundarySpan_of_cross_sub_eq_zero _ hy fun x => ?_⟩
      · exact Prod.ext (funext fun x => hv (.inl x)) (funext fun x => hv (.inr x))
      · have h1 : ∀ j, ∀ w ∈ ExtensionCocycleSpan θ (a j) χ m, ∑ i ∈ S, a j (c i) * Sum.elim w.1 w.2 i = 0 := by
          intro j w hw
          induction hw using Submodule.span_induction with
          | mem _ hx =>
            obtain ⟨c', b', h1, h2, h3, rfl⟩ := hx
            have h4 : ∑ i ∈ S, c i * Sum.elim c' b' i = 0 := by
              rw [← FaithfulSMul.algebraMap_eq_zero_iff (R := R) (A := K), ← h _ (Submodule.subset_span ⟨c', b', h1, h2, h3, rfl⟩), map_sum]
              refine Finset.sum_congr rfl fun i _ => by cases i <;> simp
            rw [← map_zero (a j), ← h4, map_sum]
            refine Finset.sum_congr rfl fun i _ => by cases i <;> simp
          | zero => exact Finset.sum_eq_zero fun i _ => by cases i <;> simp
          | add u v _ _ e e' =>
            rw [← add_zero 0]
            convert congrArg₂ (· + ·) e e' using 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by cases i <;> simp [mul_add]
          | smul r u _ e =>
            rw [← mul_zero r, ← e, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by cases i <;> simp [mul_left_comm]
        have h2 : ∀ (B : Type) [CommRing B] (g : R →+* B) (t : Module.End B (O → B)),
            endomorphismValues g t (∑ i ∈ S, c i • Sum.elim (fun x => Finsupp.single x b) 0 i) = g (-∑ i ∈ S, c i * Sum.elim (fun _ => 0) b i) ↔
            ∑ i ∈ S, g (c i) * Sum.elim (t (g ∘ b)) (g ∘ b) i = 0 := by
          intro B _ g t
          rw [map_neg, eq_neg_iff_add_eq_zero, map_sum, map_sum, ← Finset.sum_add_distrib]
          refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
          rw [map_smulₛₗ]
          cases i <;> simp [endomorphismValues_single]
        have h3 := (h2 _ _ _).1 (hσ _ _ fun j => (h2 _ _ _).2 (h1 j _ (hs j _ (hz j)).1))
        rw [← h3]
        refine Finset.sum_congr rfl fun i _ => by cases i <;> simp
      · have h1 := hσ (((χ * θ) y - 1) • (Finsupp.single x (b ∘ κ u) - Finsupp.single (κ u x) b) -
          ((χ * θ) x - 1) • (Finsupp.single y (b ∘ κ u) - Finsupp.single (κ u y) b)) 0 fun j => by
            rw [map_zero, ← coboundarySpan_cross_sub_eq_zero _ _ ((hs j _ (hz j)).2 u) x y]
            simp only [map_sub, map_smulₛₗ, endomorphismValues_single, smul_eq_mul]; rfl
        rw [map_zero] at h1
        rw [← h1]
        simp only [map_sub, map_smulₛₗ, endomorphismValues_single, smul_eq_mul]; rfl
  · have h2 : ∀ (B : Type) [CommRing B] (g : R →+* B), g ∘ (fun x => θ x - 1) = fun x => g (θ x) - 1 := fun B _ g => funext fun x => by simp
    have h1 := hσ (((χ * θ) y - 1) • Finsupp.single x (fun x => θ x - 1) - ((χ * θ) x - 1) • Finsupp.single y (fun x => θ x - 1))
      (((χ * θ) y - 1) * (m x * θ x) - ((χ * θ) x - 1) * (m y * θ y)) fun j => by
        have := coboundarySpan_cross_sub_eq_zero _ _ (hs' j) x y
        simp only [map_sub, map_smulₛₗ, endomorphismValues_single, smul_eq_mul, h2, Pi.sub_apply, map_mul (a j) (_ - 1)] at this ⊢
        linear_combination this
    simp only [map_sub, map_smulₛₗ, endomorphismValues_single, smul_eq_mul, h2, Pi.sub_apply, map_mul (algebraMap R K) (_ - 1)] at h1 ⊢
    linear_combination h1
end

theorem isLocallyConstant_of_Ch {p : ℕ} [Fact p.Prime] {E R : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W) [Monoid R] (χ : L.O →* R) (h : L.IsFiniteOrderMovingCharacter χ) :
    IsLocallyConstant χ := by
  obtain ⟨n, h⟩ := h
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have : ∀ i, ∀ᶠ y in nhds x, (p : ℤ_[p]) ^ n ∣ (L.l (x⁻¹ * y)).toAdd i := by
    intro i
    have c : Continuous fun y => ‖(L.l (x⁻¹ * y)).toAdd i‖ := by fun_prop
    have hp : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    filter_upwards [c.continuousAt.eventually_lt (x₀ := x) (continuousAt_const (y := (p : ℝ) ^ (-(n : ℤ)))) (by simpa using hp)] with y hy
    exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 hy.le)
  filter_upwards [eventually_all.2 this] with y hy
  rw [show y = x * (x⁻¹ * y) by simp, map_mul, h _ hy, mul_one]

theorem extensionCocycleStatement_of (r0 : R0) (dn : TorsionPointsDense) (zv : CocyclesFromValues) (bc : UniversalCharacterBaseChange) : ExtensionCocycleStatement := by
  intro p _ E _ _ _ W hp ax L o Φ N χ m f _ _ hχ hm hf hs
  have cχ : Continuous (cs χ) := WithPiTopology.continuous_C.comp (isLocallyConstant_of_Ch L χ hχ).continuous
  have hm' : IsContinuousCocycle₃ (cs χ) (C ∘ m) := ⟨WithPiTopology.continuous_C.comp hm.1, fun x y => by simp [hm.2]⟩
  have hz : ∀ θ : L.O →* MvPowerSeries (Fin L.d) o, Continuous θ → ∀ z, IsContinuousCocycle₃ θ z → (∀ i, z (L.z i) = 0) → z = 0 := by
    intro θ c z h h0
    obtain ⟨J, hJ, -⟩ := (zv p E W hp ax L o _ θ θ Φ.oi c c).2.1
    funext x; rw [hJ z h x]; simp [h0]
  have : IsDomain (MvPowerSeries (Fin L.d) o) := NoZeroDivisors.to_isDomain _
  have := finite_extensionCocycleSpan (K := FractionRing (MvPowerSeries (Fin L.d) o)) Φ.θ (cs χ) (C ∘ m) L.z (hz _ Φ.ct.1) (hz _ (cχ.mul Φ.ct.1))
  let i : Fin L.d := ⟨0, by have := L.four; omega⟩
  obtain ⟨y, hy⟩ := L.onto (ofAdd (Pi.single i 1))
  have h0 : ∀ c : o, c ≠ 0 → C c * Φ.θ y - 1 ≠ 0 := by
    intro c hc h
    have := congrArg (coeff (Finsupp.single i 1)) h
    rw [(Φ.val y).2 i hy] at this
    simp [coeff_one, coeff_C_mul, hc] at this
  have h1 : Φ.θ y - 1 ≠ 0 := by simpa using h0 1 one_ne_zero
  have h2 : cs χ y * Φ.θ y - 1 ≠ 0 := h0 _ ((Group.isUnit y).map χ).ne_zero
  refine generic_split_of_pointwise_split Φ.θ (cs χ) (C ∘ m) (J := {a : MvPowerSeries (Fin L.d) o →+* PadicAlgCl p // IsTorsionPointEvaluation a ∧ a (f * (Φ.θ y - 1) * (cs χ y * Φ.θ y - 1)) ≠ 0})
    (fun j => j.1) (L.k N) (fun t ht => ?_) (fun ⟨a, ha, h⟩ => ?_) (y := y) (sub_ne_zero.1 h2)
  · obtain ⟨_, -, ⟨a, ha, h⟩, -⟩ := dn p o L.d Φ.oi _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hf h1) h2) ht)
    rw [map_mul, mul_ne_zero_iff] at h
    exact ⟨⟨a, ha, h.1⟩, h.2⟩
  · rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff, map_sub, map_sub, map_one, sub_ne_zero, sub_ne_zero] at h
    obtain ⟨e1, e2⟩ := (bc p E W hp ax L o Φ Φ.θ (cs χ) Φ.ct.1 cχ).2 a ha ⟨y, h.1.2⟩
    have e3 := e2 _ hm' ⟨y, h.2⟩
    have e4 : a.toMonoidHom.comp (cs χ) = up χ := MonoidHom.ext fun x => ha.2.1 _
    have e5 : a ∘ C ∘ m = (↑) ∘ m := funext fun x => ha.2.1 _
    have e6 : CoboundarySpan (cs χ * Φ.θ) a = CoboundarySpan (up χ * a.toMonoidHom.comp Φ.θ) (RingHom.id _) := by
      rw [← e4]; unfold CoboundarySpan; congr; funext x; simp
    obtain ⟨s, s1, s2⟩ := hs a ha h.1.1
    refine ⟨s, ?_, ?_⟩
    · dsimp only
      rw [e1, e3, e4, e5, e6]; exact s1
    · dsimp only
      rw [e6]; convert s2 using 3 with x <;> simp [ha.2.1]
end ProPGrothendieck.MarkedExtensions₂.B
