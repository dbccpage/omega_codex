import Mathlib
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ExtensionOfPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
section
open Filter Topology Polynomial
noncomputable section
namespace UniformisedCompactification.DivisibilityFromLines

theorem dvd_of_loc (p h : Polynomial ℂ) (h0 : h ≠ 0)
    (hb : ∀ a, h.IsRoot a → ∃ K : ℝ, ∀ᶠ t in 𝓝[≠] a, h.eval t ≠ 0 → ‖p.eval t‖ ≤ K * ‖h.eval t‖) :
    h ∣ p := by
  by_cases p0 : p = 0
  · simp [p0]
  classical
  refine (IsAlgClosed.splits h).dvd_of_roots_le_roots h0 (Multiset.le_iff_count.2 fun a => ?_)
  rw [count_roots, count_roots]
  by_cases ha : h.IsRoot a
  swap
  · rw [rootMultiplicity_eq_zero ha]; exact Nat.zero_le _
  obtain ⟨K, hK⟩ := hb a ha
  obtain ⟨s, hs, hs'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p p0 a
  obtain ⟨u, hu, hu'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h h0 a
  rw [dvd_iff_isRoot] at hs' hu'
  by_contra hlt
  rw [not_le] at hlt
  set k := rootMultiplicity a p
  set k' := rootMultiplicity a h
  have cu : Continuous fun t => u.eval t := u.continuous
  have cs : Continuous fun t => s.eval t := s.continuous
  have hu_ev : ∀ᶠ t in 𝓝[≠] a, u.eval t ≠ 0 :=
    nhdsWithin_le_nhds (cu.continuousAt.eventually_ne hu')
  have key : ∀ᶠ t in 𝓝[≠] a, ‖s.eval t‖ ≤ K * ‖t - a‖ ^ (k' - k) * ‖u.eval t‖ := by
    filter_upwards [hK, hu_ev, self_mem_nhdsWithin] with t h1 h2 h3
    have hta : t - a ≠ 0 := sub_ne_zero.2 h3
    have hne : h.eval t ≠ 0 := by
      rw [hu]; simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact mul_ne_zero (pow_ne_zero _ hta) h2
    have h4 := h1 hne
    rw [hu, hs] at h4
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow] at h4
    have hpos : 0 < ‖t - a‖ ^ k := pow_pos (norm_pos_iff.2 hta) _
    rw [show k' = k + (k' - k) by omega, pow_add] at h4
    have h5 : ‖t - a‖ ^ k * ‖s.eval t‖ ≤ ‖t - a‖ ^ k * (K * ‖t - a‖ ^ (k' - k) * ‖u.eval t‖) :=
      h4.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_left h5 hpos
  have t1 : Tendsto (fun t => ‖s.eval t‖) (𝓝[≠] a) (𝓝 ‖s.eval a‖) :=
    (cs.norm.tendsto a).mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun t => K * ‖t - a‖ ^ (k' - k) * ‖u.eval t‖) (𝓝[≠] a)
      (𝓝 (K * ‖a - a‖ ^ (k' - k) * ‖u.eval a‖)) := by
    have : Continuous (fun t : ℂ => K * ‖t - a‖ ^ (k' - k) * ‖u.eval t‖) := by fun_prop
    exact (this.tendsto a).mono_left nhdsWithin_le_nhds
  have h6 := le_of_tendsto_of_tendsto t1 t2 key
  rw [sub_self, norm_zero, zero_pow (by omega), mul_zero, zero_mul] at h6
  exact hs' (norm_le_zero_iff.1 h6)

theorem dvd_of_lines (e M : ℕ) (η b : MvPolynomial (Fin (e + 1)) ℂ) (g₀ : MvPolynomial (Fin e) ℂ)
    (hm : (MvPolynomial.finSuccEquiv ℂ e η).Monic) (hg : g₀ ≠ 0)
    (hb : ∀ c : Fin e → ℂ, MvPolynomial.eval c g₀ ≠ 0 → ∀ R : ℝ, ∃ K : ℝ, ∀ t : ℂ, ‖t‖ ≤ R →
      MvPolynomial.eval (Fin.cons t c) η ≠ 0 →
      ‖MvPolynomial.eval (Fin.cons t c) b‖ ≤ K * ‖MvPolynomial.eval (Fin.cons t c) η‖ ^ M) :
    η ^ M ∣ b := by
  have hmM : (MvPolynomial.finSuccEquiv ℂ e η ^ M).Monic := hm.pow M
  have line : ∀ c, MvPolynomial.eval c g₀ ≠ 0 →
      (MvPolynomial.finSuccEquiv ℂ e η ^ M).map (MvPolynomial.eval c) ∣ (MvPolynomial.finSuccEquiv ℂ e b).map (MvPolynomial.eval c) := by
    intro c hc
    apply dvd_of_loc _ _ (hmM.map _).ne_zero
    intro a ha
    have hM : M ≠ 0 := by
      rintro rfl
      simp at ha
    obtain ⟨K, hK⟩ := hb c hc (‖a‖ + 1)
    refine ⟨K, ?_⟩
    have hnear : ∀ᶠ t in 𝓝 a, ‖t‖ < ‖a‖ + 1 :=
      (continuous_norm.tendsto a).eventually (gt_mem_nhds (lt_add_one ‖a‖))
    filter_upwards [nhdsWithin_le_nhds hnear] with t ht hne
    simp only [Polynomial.map_pow, eval_pow, ← MvPolynomial.eval_eq_eval_mv_eval', norm_pow] at hne ⊢
    exact hK t ht.le (fun h0 => hne (by rw [h0, zero_pow hM]))
  have hr : MvPolynomial.finSuccEquiv ℂ e b %ₘ (MvPolynomial.finSuccEquiv ℂ e η ^ M) = 0 := by
    refine Polynomial.ext fun j => ?_
    rw [coeff_zero]
    suffices hsuf : g₀ * (MvPolynomial.finSuccEquiv ℂ e b %ₘ (MvPolynomial.finSuccEquiv ℂ e η ^ M)).coeff j = 0 from
      (mul_eq_zero.1 hsuf).resolve_left hg
    apply MvPolynomial.funext
    intro c
    rw [map_mul, map_zero]
    by_cases hc : MvPolynomial.eval c g₀ = 0
    · rw [hc, zero_mul]
    have h1 := line c hc
    rw [← modByMonic_eq_zero_iff_dvd (hmM.map _), ← map_modByMonic _ hmM] at h1
    have h2 := congrArg (fun p => p.coeff j) h1
    simp only [coeff_map, coeff_zero] at h2
    rw [h2, mul_zero]
  have h3 : MvPolynomial.finSuccEquiv ℂ e (η ^ M) ∣ MvPolynomial.finSuccEquiv ℂ e b := by
    rw [map_pow]; exact (modByMonic_eq_zero_iff_dvd hmM).1 hr
  simpa using map_dvd (MvPolynomial.finSuccEquiv ℂ e).symm h3

end UniformisedCompactification.DivisibilityFromLines
end
end
section
open Polynomial
noncomputable section
namespace UniformisedCompactification

theorem algebraicity_integral : IntegralOfBoundedOnLines := by
  intro e N B _ _ _ P η g₀ G₀ hinj hfin hm hg hbd
  let _ : Algebra (MvPolynomial (Fin (e + 1)) ℂ) B := P.toRingHom.toAlgebra
  have _ : IsScalarTower ℂ (MvPolynomial (Fin (e + 1)) ℂ) B :=
    IsScalarTower.of_algebraMap_eq fun x => (P.commutes x).symm
  have _ : FaithfulSMul (MvPolynomial (Fin (e + 1)) ℂ) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have _ : Algebra.IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) B := ⟨fun x => hfin.to_isIntegral x⟩
  have hG : IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) G₀ := Algebra.IsIntegral.isIntegral G₀
  have hmon := minpoly.monic hG
  have hdiv : ∀ i, η ^ (N * ((minpoly (MvPolynomial (Fin (e + 1)) ℂ) G₀).natDegree - i)) ∣
      (minpoly (MvPolynomial (Fin (e + 1)) ℂ) G₀).coeff i := by
    intro i
    apply DivisibilityFromLines.dvd_of_lines e _ η _ g₀ hm hg
    intro c hc R
    obtain ⟨K, hK⟩ := hbd c R hc
    refine ⟨K ^ ((minpoly (MvPolynomial (Fin (e + 1)) ℂ) G₀).natDegree - i) *
      ((minpoly (MvPolynomial (Fin (e + 1)) ℂ) G₀).natDegree.choose i), fun t ht hη => ?_⟩
    have hroots : ∀ z ∈ ((minpoly (MvPolynomial (Fin (e + 1)) ℂ) G₀).map
        (MvPolynomial.eval (Fin.cons t c))).roots,
        ‖z‖ ≤ K * ‖MvPolynomial.eval (Fin.cons t c) η‖ ^ N := by
      intro z hz
      have hz' := (mem_roots (hmon.map _).ne_zero).1 hz
      obtain ⟨χ, hpt, hχ⟩ := UnitarySimilitudeShimura.ExtensionOfPoints.exists_pt G₀ (Fin.cons t c) z hz'
      have hev : ∀ r, χ (P r) = MvPolynomial.eval (Fin.cons t c) r := fun r => by
        rw [← hpt]; exact UnitarySimilitudeShimura.ExtensionOfPoints.pt_eval χ r
      rw [← hχ, ← hev η]
      refine hK χ (fun j => by rw [hev]; simp) (by rw [hev]; simpa using ht) (by rw [hev]; exact hη)
    have h1 := Polynomial.coeff_le_of_roots_le i hmon (IsAlgClosed.splits _) hroots
    rw [coeff_map] at h1
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul, mul_comm N]
    ring
  choose a ha using hdiv
  refine ⟨(minpoly (MvPolynomial (Fin (e + 1)) ℂ) G₀).natDegree, a, ?_⟩
  have h0 : Polynomial.aeval G₀ (minpoly (MvPolynomial (Fin (e + 1)) ℂ) G₀) = 0 := minpoly.aeval _ _
  rw [hmon.as_sum] at h0
  simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
  rw [← h0]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha i, mul_comm (a i)]
  rfl

end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace FlatSheafBaseChange
theorem flatC (S : Type) [CommRing S] [IsDomain S] [Algebra S ℂ] [FaithfulSMul S ℂ] : Module.Flat S ℂ := by
  letI : Algebra (FractionRing S) ℂ :=
    (IsFractionRing.lift (K := FractionRing S) (FaithfulSMul.algebraMap_injective S ℂ)).toAlgebra
  haveI : IsScalarTower S (FractionRing S) ℂ := .of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (K := FractionRing S) (FaithfulSMul.algebraMap_injective S ℂ) x).symm
  exact Module.Flat.trans S (FractionRing S) ℂ
theorem flatSpec (S : Type) [CommRing S] [IsDomain S] [Algebra S ℂ] [FaithfulSMul S ℂ] :
    Flat (specMapOfRingHom₂ (algebraMap S ℂ)) := by
  haveI := flatC S
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  change (algebraMap S ℂ).Flat
  exact RingHom.flat_algebraMap_iff.mpr inferInstance
theorem baseChangeRestriction_of_iso {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {T T' : SmallScheme₂} {p : T ⟶ Sp A}
    {p' : T' ⟶ Sp B} {e : T' ⟶ T} (hpb : IsPullback e p' p (specMapOfRingHom₂ φ)) (W : T.Opens)
    (key : IsIso (pushoutSection hpb (US := ⊤) (UT := ⊤) (UX := W) (UY := e ⁻¹ᵁ W) le_top le_top (by simp))) :
    IsRingBaseChange φ (sectionsStructureHom p W) (sectionsStructureHom p' (e ⁻¹ᵁ W)) (e.app W).hom := by
  have k2 := ((isIso_pushoutSection_iff ..).mp key).flip
  refine IsPushout.of_iso k2 (Scheme.ΓSpecIso (CommRingCat.of A)) (Scheme.ΓSpecIso (CommRingCat.of B))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · have e1 : Scheme.Hom.appLE (specMapOfRingHom₂ φ) ⊤ ⊤ le_top = (specMapOfRingHom₂ φ).appTop :=
      (Scheme.Hom.app_eq_appLE ..).symm
    rw [e1]
    exact Scheme.ΓSpecIso_naturality _
  · simp [sectionsStructureHom]
  · simp [sectionsStructureHom]
  · simp [Scheme.Hom.app_eq_appLE]
theorem mem_closure_mul_of_isRingBaseChange {S A B C : Type} [CommRing S] [CommRing A] [CommRing B] [CommRing C]
    {φ : S →+* A} {j : S →+* B} {k : A →+* C} {m : B →+* C} (H : IsRingBaseChange φ j k m) (c : C) :
    c ∈ AddSubmonoid.closure {x | ∃ a b, x = k a * m b} := by
  letI := φ.toAlgebra
  letI := j.toAlgebra
  letI := k.toAlgebra
  letI := m.toAlgebra
  letI := (k.comp φ).toAlgebra
  haveI : IsScalarTower S A C := .of_algebraMap_eq' rfl
  haveI : IsScalarTower S B C := .of_algebraMap_eq' (by
    have := congrArg CommRingCat.Hom.hom H.w
    exact this)
  have P : Algebra.IsPushout S A B C := CommRingCat.isPushout_iff_isPushout.mp H
  obtain ⟨t, rfl⟩ := (Algebra.IsPushout.equiv S A B C).surjective c
  induction t with
  | zero => simp
  | tmul a b =>
    rw [Algebra.IsPushout.equiv_tmul]
    refine AddSubmonoid.subset_closure ⟨a, b, ?_⟩
    rfl
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
theorem injective_of_isRingBaseChange_of_flat {S A B C : Type} [CommRing S] [CommRing A] [CommRing B] [CommRing C]
    {φ : S →+* A} {j : S →+* B} {k : A →+* C} {m : B →+* C} (H : IsRingBaseChange φ j k m)
    (hφ : Function.Injective φ) (hj : j.Flat) : Function.Injective m := by
  letI := φ.toAlgebra
  letI := j.toAlgebra
  letI := k.toAlgebra
  letI := m.toAlgebra
  letI := (k.comp φ).toAlgebra
  haveI : IsScalarTower S A C := .of_algebraMap_eq' rfl
  haveI : IsScalarTower S B C := .of_algebraMap_eq' (by
    have := congrArg CommRingCat.Hom.hom H.w
    exact this)
  have P : Algebra.IsPushout S A B C := CommRingCat.isPushout_iff_isPushout.mp H
  haveI : Module.Flat S B := hj
  have h1 := Algebra.TensorProduct.includeRight_injective (R := S) (A := A) (B := B) hφ
  intro x y hxy
  refine h1 ?_
  apply (Algebra.IsPushout.equiv S A B C).injective
  change (Algebra.IsPushout.equiv S A B C) (1 ⊗ₜ x) = (Algebra.IsPushout.equiv S A B C) (1 ⊗ₜ y)
  rw [Algebra.IsPushout.equiv_tmul, Algebra.IsPushout.equiv_tmul]
  simp only [map_one, one_mul]
  exact hxy
theorem appLE_sectionsStructureHom {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {T T' : SmallScheme₂} {p : T ⟶ Sp A}
    {p' : T' ⟶ Sp B} {v : T' ⟶ T} (hp : v ≫ p = p' ≫ specMapOfRingHom₂ φ) (V₁ : T.Opens) (V : T'.Opens)
    (h : V ≤ v ⁻¹ᵁ V₁) (c : A) : v.appLE V₁ V h (sectionsStructureHom p V₁ c) = sectionsStructureHom p' V (φ c) := by
  have key : ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appLE ⊤ V₁ le_top) ≫ v.appLE V₁ V h =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ p'.appLE ⊤ V le_top := by
    have e1 : Scheme.Hom.appLE p ⊤ V₁ le_top ≫ Scheme.Hom.appLE v V₁ V h = Scheme.Hom.appLE (v ≫ p) ⊤ V le_top :=
      Scheme.Hom.appLE_comp_appLE v p ⊤ V₁ V le_top h
    have e2 : ∀ g : T' ⟶ Sp A, g = p' ≫ specMapOfRingHom₂ φ → Scheme.Hom.appLE g ⊤ V le_top =
        (specMapOfRingHom₂ φ).appTop ≫ Scheme.Hom.appLE p' ⊤ V le_top := by
      rintro g rfl
      exact Scheme.Hom.comp_appLE p' (specMapOfRingHom₂ φ) ⊤ V le_top
    calc _ = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (Scheme.Hom.appLE p ⊤ V₁ le_top ≫ Scheme.Hom.appLE v V₁ V h) :=
          Category.assoc _ _ _
      _ = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ ((specMapOfRingHom₂ φ).appTop ≫ Scheme.Hom.appLE p' ⊤ V le_top) :=
          congrArg (fun t => (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ t) (e1.trans (e2 _ hp))
      _ = ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (specMapOfRingHom₂ φ).appTop) ≫ Scheme.Hom.appLE p' ⊤ V le_top :=
          (Category.assoc _ _ _).symm
      _ = (CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv) ≫ Scheme.Hom.appLE p' ⊤ V le_top := by
          rw [Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)]
      _ = _ := Category.assoc _ _ _
  exact congr($(key).hom c)
def ClSum {T TC : SmallScheme₂} (pC : TC ⟶ Sp ℂ) (e : TC ⟶ T) (W : T.Opens) (V : TC.Opens) (hle : V ≤ e ⁻¹ᵁ W)
    (D : Set ℂ) : AddSubmonoid Γ(TC, V) :=
  AddSubmonoid.closure {x | ∃ c ∈ D, ∃ w : Γ(T, W), x = sectionsStructureHom pC V c * e.appLE W V hle w}
theorem ClSum_mono {T TC : SmallScheme₂} (pC : TC ⟶ Sp ℂ) (e : TC ⟶ T) (W : T.Opens) (V : TC.Opens) (hle : V ≤ e ⁻¹ᵁ W)
    {D D' : Set ℂ} (h : D ⊆ D') : ClSum pC e W V hle D ≤ ClSum pC e W V hle D' :=
  AddSubmonoid.closure_mono fun _ ⟨c, hc, w, hw⟩ => ⟨c, h hc, w, hw⟩
theorem ext_fin {S : Type} [CommRing S] [IsDomain S] [Algebra S ℂ] [FaithfulSMul S ℂ] {T TC : SmallScheme₂} [IsQuasiCompactSeparated T]
    {p : T ⟶ Sp S} {pC : TC ⟶ Sp ℂ} {e : TC ⟶ T} (hpb : IsPullback e pC p (specMapOfRingHom₂ (algebraMap S ℂ)))
    (W : T.Opens) (hc : IsCompact (X := T) W) (V : TC.Opens) (hV : V = e ⁻¹ᵁ W) (y : Γ(TC, V)) :
    ∃ D : Set ℂ, D.Finite ∧ y ∈ ClSum pC e W V hV.le D := by
  subst hV
  haveI := flatSpec S
  have hq : IsQuasiSeparated (α := T) W := .of_quasiSeparatedSpace _
  have key := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right hpb (US := ⊤) (UT := ⊤) (UX := W)
    (UY := e ⁻¹ᵁ W) le_top le_top (by simp) (isAffineOpen_top _) (isAffineOpen_top _) hc hq
  have H := baseChangeRestriction_of_iso _ hpb W key
  refine AddSubmonoid.closure_induction (motive := fun y _ => ∃ D : Set ℂ, D.Finite ∧ y ∈ ClSum pC e W _ le_rfl D)
    ?_ ?_ ?_ (mem_closure_mul_of_isRingBaseChange H y)
  · rintro x ⟨a, b, rfl⟩
    refine ⟨{a}, Set.finite_singleton a, AddSubmonoid.subset_closure ⟨a, rfl, b, ?_⟩⟩
    rw [Scheme.Hom.app_eq_appLE]
  · exact ⟨∅, Set.finite_empty, zero_mem _⟩
  · rintro x y _ _ ⟨D, hD, hx⟩ ⟨D', hD', hy⟩
    exact ⟨D ∪ D', hD.union hD', add_mem (ClSum_mono pC e W _ _ Set.subset_union_left hx)
      (ClSum_mono pC e W _ _ Set.subset_union_right hy)⟩
theorem lift_cl {S₁ : Type} [CommRing S₁] (φ : S₁ →+* ℂ) {T T₁ TC : SmallScheme₂} {p₁ : T₁ ⟶ Sp S₁} {pC : TC ⟶ Sp ℂ}
    {e : TC ⟶ T} {u : T₁ ⟶ T} {v : TC ⟶ T₁} (hvu : v ≫ u = e) (hp : v ≫ p₁ = pC ≫ specMapOfRingHom₂ φ) (W : T.Opens)
    (V₁ : T₁.Opens) (V : TC.Opens) (h₁ : V₁ ≤ u ⁻¹ᵁ W) (h₂ : V ≤ v ⁻¹ᵁ V₁) (hle : V ≤ e ⁻¹ᵁ W) {D : Set ℂ}
    (hD : D ⊆ Set.range φ) {y : Γ(TC, V)} (hy : y ∈ ClSum pC e W V hle D) :
    ∃ w : Γ(T₁, V₁), v.appLE V₁ V h₂ w = y := by
  subst hvu
  refine AddSubmonoid.closure_induction (motive := fun y _ => ∃ w : Γ(T₁, V₁), v.appLE V₁ V h₂ w = y)
    ?_ ?_ ?_ hy
  · rintro x ⟨c, hc, w, rfl⟩
    obtain ⟨c', rfl⟩ := hD hc
    refine ⟨sectionsStructureHom p₁ V₁ c' * u.appLE W V₁ h₁ w, ?_⟩
    rw [map_mul, appLE_sectionsStructureHom φ hp]
    congr 1
    exact congr($(Scheme.Hom.appLE_comp_appLE v u W V₁ V h₁ h₂).hom w)
  · exact ⟨0, map_zero _⟩
  · rintro x y _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨w + w', map_add _ _ _⟩
theorem inj_aff {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : Function.Injective φ) {T T' : SmallScheme₂}
    {p : T ⟶ Sp A} {p' : T' ⟶ Sp B} {e : T' ⟶ T} (hpb : IsPullback e p' p (specMapOfRingHom₂ φ)) [Flat p] (W : T.Opens)
    (hW : IsAffineOpen W) : Function.Injective (e.app W) := by
  have key := isIso_pushoutSection_of_isAffineOpen hpb (US := ⊤) (UT := ⊤) (UX := W)
    (UY := e ⁻¹ᵁ W) le_top le_top (by simp) (isAffineOpen_top _) (isAffineOpen_top _) hW
  have H := baseChangeRestriction_of_iso _ hpb W key
  refine injective_of_isRingBaseChange_of_flat H hφ ?_
  have h1 := p.flat_appLE (isAffineOpen_top _) hW le_top
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv)) h1
theorem inj_app {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : Function.Injective φ) {T T' : SmallScheme₂}
    {p : T ⟶ Sp A} {p' : T' ⟶ Sp B} {e : T' ⟶ T} (hpb : IsPullback e p' p (specMapOfRingHom₂ φ)) [Flat p] (W : T.Opens) :
    Function.Injective (e.app W) := by
  intro x y hxy
  refine TopCat.Presheaf.section_ext T.sheaf W x y fun z hz => ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVW⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open hz W.isOpen
  have hle : V ≤ W := hVW
  have hres : T.presheaf.map (homOfLE hle).op x = T.presheaf.map (homOfLE hle).op y := by
    apply inj_aff φ hφ hpb V hV
    have h1 : ∀ t, e.app V (T.presheaf.map (homOfLE hle).op t) =
        T'.presheaf.map (homOfLE (e.preimage_mono hle)).op (e.app W t) :=
      fun t => congr($(e.naturality (homOfLE hle).op).hom t)
    rw [h1, h1, hxy]
  have g1 := T.presheaf.germ_res_apply (homOfLE hle) z hzV x
  have g2 := T.presheaf.germ_res_apply (homOfLE hle) z hzV y
  exact g1.symm.trans ((congrArg _ hres).trans g2)
end FlatSheafBaseChange
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace FlatSheafBaseChange
theorem specMap_comp_ringHom₄ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    specMapOfRingHom₂ (ψ.comp φ) = specMapOfRingHom₂ ψ ≫ specMapOfRingHom₂ φ := by
  change Spec.map (CommRingCat.ofHom φ ≫ CommRingCat.ofHom ψ) = _
  rw [Spec.map_comp]
variable {l : ℕ} {R : Type} [CommRing R] {X : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X}
theorem exists_level {A : Type} [CommRing A] (ρ : R →+* A) :
    ∃ (Z : SmallScheme₂) (h : Z ⟶ Sp A) (a : Z ⟶ X), IsPullback a h f (specMapOfRingHom₂ ρ) :=
  ⟨_, _, _, IsPullback.of_hasPullback f (specMapOfRingHom₂ ρ)⟩
theorem exists_map {A B : Type} [CommRing A] [CommRing B] {ρ : R →+* A} {ρ' : R →+* B} (φ : A →+* B)
    (hρ : φ.comp ρ = ρ') {Z Z' : SmallScheme₂} {h : Z ⟶ Sp A} {a : Z ⟶ X} {h' : Z' ⟶ Sp B} {a' : Z' ⟶ X}
    (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) (ha' : IsPullback a' h' f (specMapOfRingHom₂ ρ')) :
    ∃ e : Z' ⟶ Z, e ≫ a = a' ∧ IsPullback e h' h (specMapOfRingHom₂ φ) := by
  subst hρ
  have w : a' ≫ f = (h' ≫ specMapOfRingHom₂ φ) ≫ specMapOfRingHom₂ ρ := by
    rw [ha'.w, specMap_comp_ringHom₄, Category.assoc]
  refine ⟨ha.lift a' (h' ≫ specMapOfRingHom₂ φ) w, ha.lift_fst _ _ _, ?_⟩
  refine IsPullback.of_right ?_ (ha.lift_snd _ _ _) ha
  rw [ha.lift_fst, ← specMap_comp_ringHom₄]
  exact ha'
theorem exists_cor (c : Cor l f ω) {A : Type} [CommRing A] (ρ : R →+* A) {Z : SmallScheme₂} {h : Z ⟶ Sp A} {a : Z ⟶ X}
    (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) : Nonempty (CorrespondenceBaseChange₃ c ρ h a) := by
  have sq := IsPullback.of_hasPullback (c.p₁ ≫ f) (specMapOfRingHom₂ ρ)
  set b := pullback.fst (c.p₁ ≫ f) (specMapOfRingHom₂ ρ)
  set g := pullback.snd (c.p₁ ≫ f) (specMapOfRingHom₂ ρ)
  have w₁ : (b ≫ c.p₁) ≫ f = g ≫ specMapOfRingHom₂ ρ := by rw [Category.assoc]; exact sq.w
  have w₂ : (b ≫ c.p₂) ≫ f = g ≫ specMapOfRingHom₂ ρ := by rw [Category.assoc, c.ov]; exact sq.w
  have wσ : ∀ δ, (b ≫ c.σ δ) ≫ c.p₁ ≫ f = g ≫ specMapOfRingHom₂ ρ := fun δ => by
    rw [Category.assoc, ← Category.assoc (c.σ δ), c.gal.ovr]; exact sq.w
  exact ⟨{ Y := _, g := g, b := b, sq := sq, q₁ := ha.lift _ _ w₁, q₂ := ha.lift _ _ w₂
           q₁a := ha.lift_fst _ _ _, q₂a := ha.lift_fst _ _ _, q₁h := ha.lift_snd _ _ _, q₂h := ha.lift_snd _ _ _
           σ := fun δ => sq.lift _ _ (wσ δ), σb := fun δ => sq.lift_fst _ _ _
           σq := fun δ => ha.hom_ext (by simp [sq.lift_fst_assoc, c.gal.ovr, ha.lift_fst, ha.lift_fst_assoc])
             (by simp [sq.lift_snd_assoc, ha.lift_snd]) }⟩
theorem exists_cmp {c : Cor l f ω} {A B : Type} [CommRing A] [CommRing B] {ρ : R →+* A} {ρ' : R →+* B} {φ : A →+* B}
    (hρ : φ.comp ρ = ρ') {Z Z' : SmallScheme₂} {h : Z ⟶ Sp A} {a : Z ⟶ X} {h' : Z' ⟶ Sp B} {a' : Z' ⟶ X} {e : Z' ⟶ Z}
    (he : e ≫ a = a') (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) (hs : IsPullback e h' h (specMapOfRingHom₂ φ))
    (y : CorrespondenceBaseChange₃ c ρ h a) (y' : CorrespondenceBaseChange₃ c ρ' h' a') :
    ∃ eY : y'.Y ⟶ y.Y, IsPullback eY y'.g y.g (specMapOfRingHom₂ φ) ∧ eY ≫ y.b = y'.b ∧ eY ≫ y.q₁ = y'.q₁ ≫ e ∧
      eY ≫ y.q₂ = y'.q₂ ≫ e ∧ ∀ δ, eY ≫ y.σ δ = y'.σ δ ≫ eY := by
  subst hρ he
  have w : y'.b ≫ c.p₁ ≫ f = (y'.g ≫ specMapOfRingHom₂ φ) ≫ specMapOfRingHom₂ ρ := by
    rw [y'.sq.w, specMap_comp_ringHom₄, Category.assoc]
  have hb := y.sq.lift_fst y'.b (y'.g ≫ specMapOfRingHom₂ φ) w
  have hg := y.sq.lift_snd y'.b (y'.g ≫ specMapOfRingHom₂ φ) w
  set eY := y.sq.lift y'.b (y'.g ≫ specMapOfRingHom₂ φ) w
  have wg : ∀ δ, y.σ δ ≫ y.g = y.g := fun δ => by rw [← y.q₁h, ← Category.assoc, y.σq]
  have wg' : ∀ δ, y'.σ δ ≫ y'.g = y'.g := fun δ => by rw [← y'.q₁h, ← Category.assoc, y'.σq]
  refine ⟨eY, ?_, hb, ?_, ?_, fun δ => ?_⟩
  · refine IsPullback.of_right ?_ hg y.sq
    rw [hb, ← specMap_comp_ringHom₄]
    exact y'.sq
  · refine ha.hom_ext ?_ ?_
    · rw [Category.assoc, y.q₁a, ← Category.assoc, hb, Category.assoc, y'.q₁a]
    · rw [Category.assoc, y.q₁h, hg, Category.assoc, hs.w, ← Category.assoc, y'.q₁h]
  · refine ha.hom_ext ?_ ?_
    · rw [Category.assoc, y.q₂a, ← Category.assoc, hb, Category.assoc, y'.q₂a]
    · rw [Category.assoc, y.q₂h, hg, Category.assoc, hs.w, ← Category.assoc, y'.q₂h]
  · refine y.sq.hom_ext ?_ ?_
    · rw [Category.assoc, y.σb, ← Category.assoc, hb, Category.assoc, hb, y'.σb]
    · rw [Category.assoc, wg, Category.assoc, hg, ← Category.assoc, wg']
theorem sq_one {c : Cor l f ω} {A : Type} [CommRing A] {ρ : R →+* A} {Z : SmallScheme₂} {h : Z ⟶ Sp A} {a : Z ⟶ X}
    (y : CorrespondenceBaseChange₃ c ρ h a) (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) : IsPullback y.b y.q₁ c.p₁ a :=
  IsPullback.of_bot (by rw [y.q₁h]; exact y.sq) y.q₁a.symm ha
theorem sq_two {c : Cor l f ω} {A : Type} [CommRing A] {ρ : R →+* A} {Z : SmallScheme₂} {h : Z ⟶ Sp A} {a : Z ⟶ X}
    (y : CorrespondenceBaseChange₃ c ρ h a) (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) : IsPullback y.b y.q₂ c.p₂ a :=
  IsPullback.of_bot (by rw [y.q₂h, c.ov]; exact y.sq) y.q₂a.symm ha
theorem level_aff {A : Type} [CommRing A] {ρ : R →+* A} {Z : SmallScheme₂} {h : Z ⟶ Sp A} {a : Z ⟶ X}
    (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) : IsAffineHom a :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) ha.flip inferInstance
theorem qs_correspondence_baseChange {c : Cor l f ω} {A : Type} [CommRing A] {ρ : R →+* A} {Z : SmallScheme₂} [IsQuasiCompactSeparated Z] {h : Z ⟶ Sp A} {a : Z ⟶ X}
    (y : CorrespondenceBaseChange₃ c ρ h a) (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) : IsQuasiCompactSeparated y.Y := by
  haveI : IsFinite y.q₁ := MorphismProperty.of_isPullback (P := @IsFinite) (sq_one y ha) c.fin₁
  exact EtaleCohomologyTheory.isQuasiCompactSeparated_of_isAffineHom y.q₁
theorem cmp₁ {c : Cor l f ω} {A : Type} [CommRing A] {ρ : R →+* A} {Z : SmallScheme₂} {h : Z ⟶ Sp A} {a : Z ⟶ X}
    (y : CorrespondenceBaseChange₃ c ρ h a) (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) (W : Z.Opens) (hW : IsCompact (X := Z) W) :
    IsCompact (X := y.Y) (y.q₁ ⁻¹ᵁ W) := by
  haveI : IsFinite y.q₁ := MorphismProperty.of_isPullback (P := @IsFinite) (sq_one y ha) c.fin₁
  exact QuasiCompact.isCompact_preimage (f := y.q₁) _ W.isOpen hW
theorem cmp₂ {c : Cor l f ω} {A : Type} [CommRing A] {ρ : R →+* A} {Z : SmallScheme₂} {h : Z ⟶ Sp A} {a : Z ⟶ X}
    (y : CorrespondenceBaseChange₃ c ρ h a) (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) (W : Z.Opens) (hW : IsCompact (X := Z) W) :
    IsCompact (X := y.Y) (y.q₂ ⁻¹ᵁ W) := by
  haveI : IsFinite y.q₂ := MorphismProperty.of_isPullback (P := @IsFinite) (sq_two y ha) c.fin₂
  exact QuasiCompact.isCompact_preimage (f := y.q₂) _ W.isOpen hW
end FlatSheafBaseChange
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace FlatSheafBaseChange
theorem nat_app {T T' : SmallScheme₂} (e : T' ⟶ T) {V W : T.Opens} (hle : V ≤ W) (t : Γ(T, W)) :
    e.app V (T.presheaf.map (homOfLE hle).op t) =
      T'.presheaf.map (homOfLE (e.preimage_mono hle)).op (e.app W t) :=
  congr($(e.naturality (homOfLE hle).op).hom t)
variable {R : Type} [CommRing R] {X : SmallScheme₂} {ω : Coc X}
theorem sec_of_pull {A : Type} [CommRing A] (φ : A →+* ℂ) (hφ : Function.Injective φ) {Z ZC : SmallScheme₂}
    {h : Z ⟶ Sp A} {hC : ZC ⟶ Sp ℂ} {e : ZC ⟶ Z} (he : IsPullback e hC h (specMapOfRingHom₂ φ)) [Flat h] {a : Z ⟶ X}
    (m : ℕ) (s : LocalSectionFamily₂ ω a) (H : ω.Sec (e ≫ a) m fun j => e.app _ (s j)) : ω.Sec a m s := by
  intro i j
  apply inj_app φ hφ he
  rw [map_mul, map_pow, nat_app, nat_app]
  have h1 := H i j
  rw [Scheme.Hom.comp_app] at h1
  exact h1
theorem nz_pull {Z Z' : SmallScheme₂} {a : Z ⟶ X} {a' : Z' ⟶ X} (e : Z' ⟶ Z) (he : e ≫ a = a') (s : LocalSectionFamily₂ ω a)
    (s' : LocalSectionFamily₂ ω a') (h : ∀ j pf, e.appLE (a ⁻¹ᵁ ω.U j) (a' ⁻¹ᵁ ω.U j) pf (s j) = s' j) :
    ω.nz a' s' = e ⁻¹ᵁ ω.nz a s := by
  subst he
  obtain rfl : s' = fun j => e.app _ (s j) := funext fun j =>
    (h j le_rfl).symm.trans (congr($(Scheme.Hom.app_eq_appLE (f := e) (U := a ⁻¹ᵁ ω.U j)).hom (s j))).symm
  unfold Coc.nz
  rw [Scheme.Hom.preimage_iSup]
  exact iSup_congr fun j => (Scheme.preimage_basicOpen e (s j)).symm
theorem nz_compact {Z : SmallScheme₂} {a : Z ⟶ X} [IsAffineHom a] (s : LocalSectionFamily₂ ω a) :
    IsCompact (X := Z) (ω.nz a s) := by
  rw [Coc.nz, TopologicalSpace.Opens.coe_iSup]
  exact isCompact_iUnion fun j => (((ω.aff j).preimage a).basicOpen (s j)).isCompact
variable {l : ℕ} {f : X ⟶ Sp R} {𝒞 : Type} {c : 𝒞 → Cor l f ω}
def imageSections {Z ZC : SmallScheme₂} (e : ZC ⟶ Z) (W : Z.Opens) (G : Finset Γ(Z, W)) : Finset Γ(ZC, e ⁻¹ᵁ W) :=
  open Classical in G.image (e.app W)
theorem core {S : Type} [CommRing S] {ρ : R →+* S} {φ : S →+* ℂ} (hφ : Function.Injective φ) {ρC : R →+* ℂ}
    (hρ : φ.comp ρ = ρC) {Z ZC : SmallScheme₂} {h : Z ⟶ Sp S} [Flat h] {a : Z ⟶ X} {hC : ZC ⟶ Sp ℂ} {e : ZC ⟶ Z}
    {b : ZC ⟶ X} (he : IsPullback e hC h (specMapOfRingHom₂ φ)) (hb : e ≫ a = b) {k M : ℕ} (hk : 0 < k)
    (sC : Fin M → LocalSectionFamily₂ ω b) (V : Fin M → ZC.Opens) (rC : ∀ i, Fin M → Γ(ZC, V i)) (GC : ∀ i, Finset Γ(ZC, V i))
    (secC : ∀ i, ω.Sec b k (sC i))
    (ratC : ∀ i j c' (O : ZC.Opens) (l₁ : O ≤ b ⁻¹ᵁ ω.U c') (l₂ : O ≤ V i),
      restrictSection₂ l₁ (sC j c') = restrictSection₂ l₂ (rC i j) * restrictSection₂ l₁ (sC i c'))
    (cov : ⨆ i, V i = ⊤) (fin : ∀ i, (MvPolynomial.eval₂Hom (sectionsStructureHom hC (V i)) (rC i)).Finite)
    (aff : ∀ i, ∀ g ∈ GC i, IsAffineOpen (ZC.basicOpen g)) (sup : ∀ i, ⨆ g ∈ GC i, ZC.basicOpen g = V i)
    (N : Fin M → Type) (finN : ∀ i, Finite (N i)) (x : ∀ i, N i → 𝒞)
    (yC : ∀ i ν, CorrespondenceBaseChange₃ (c (x i ν)) ρC hC b) (dC : ∀ i ν, ChartLocalData (yC i ν) (V i) (GC i))
    (pts : ∀ i, ∀ χ : Γ(ZC, V i) →+* ℂ, χ.comp (sectionsStructureHom hC (V i)) = RingHom.id ℂ → (∀ g ∈ GC i, χ g = 0) →
      ∃ (ν : N i) (χ' : Γ((yC i ν).Y, (dC i ν).V) →+* ℂ), χ'.comp ((yC i ν).q₁.appLE (V i) _ (dC i ν).le₁).hom = χ ∧
        χ'.comp ((yC i ν).q₂.appLE (V i) _ (dC i ν).le₂).hom = χ)
    (tC : ∀ i ν, (c (x i ν)).Δ → Γ((yC i ν).Y, (yC i ν).q₁ ⁻¹ᵁ V i))
    (htC : ∀ i ν δ, δ ∉ (c (x i ν)).Δ' → IsUnit (restrictSection₂ (dC i ν).le₁ ((yC i ν).actionOnPreimageFunctions (V i) δ (tC i ν δ) - tC i ν δ)))
    (s : Fin M → LocalSectionFamily₂ ω a)
    (hs : ∀ i j pf, e.appLE (a ⁻¹ᵁ ω.U j) (b ⁻¹ᵁ ω.U j) pf (s i j) = sC i j)
    (hV : ∀ i, V i = e ⁻¹ᵁ ω.nz a (s i))
    (r : ∀ i, Fin M → Γ(Z, ω.nz a (s i))) (hr : ∀ i j pf, e.appLE _ (V i) pf (r i j) = rC i j)
    (G : ∀ i, Finset Γ(Z, ω.nz a (s i)))
    (hG : ∀ i g, g ∈ GC i ↔ ∃ g' ∈ G i, ∀ pf, e.appLE _ (V i) pf g' = g)
    (y : ∀ i ν, CorrespondenceBaseChange₃ (c (x i ν)) ρ h a) (eY : ∀ i ν, (yC i ν).Y ⟶ (y i ν).Y)
    (sqY : ∀ i ν, IsPullback (eY i ν) (yC i ν).g (y i ν).g (specMapOfRingHom₂ φ))
    (eYb : ∀ i ν, eY i ν ≫ (y i ν).b = (yC i ν).b)
    (eY₁ : ∀ i ν, eY i ν ≫ (y i ν).q₁ = (yC i ν).q₁ ≫ e)
    (eY₂ : ∀ i ν, eY i ν ≫ (y i ν).q₂ = (yC i ν).q₂ ≫ e)
    (eYσ : ∀ i ν δ, eY i ν ≫ (y i ν).σ δ = (yC i ν).σ δ ≫ eY i ν)
    (β₁ : ∀ i ν, Γ((y i ν).Y, (y i ν).q₁ ⁻¹ᵁ ω.nz a (s i)))
    (hβ₁ : ∀ i ν pf, (eY i ν).appLE _ _ pf (β₁ i ν) = (dC i ν).β₁)
    (β₂ : ∀ i ν, Γ((y i ν).Y, (y i ν).q₂ ⁻¹ᵁ ω.nz a (s i)))
    (hβ₂ : ∀ i ν pf, (eY i ν).appLE _ _ pf (β₂ i ν) = (dC i ν).β₂)
    (t : ∀ i ν, (c (x i ν)).Δ → Γ((y i ν).Y, (y i ν).q₁ ⁻¹ᵁ ω.nz a (s i)))
    (ht : ∀ i ν δ pf, (eY i ν).appLE _ _ pf (t i ν δ) = tC i ν δ) :
    ∃ (m : FibreModelData c ρ h a) (F : m.Fib φ hC e), F.BaseChangedFibreProperties := by
  subst hρ hb
  obtain rfl : V = fun i => e ⁻¹ᵁ ω.nz a (s i) := funext hV
  obtain rfl : sC = fun i j => e.app _ (s i j) := funext fun i => funext fun j =>
    (hs i j le_rfl).symm.trans (congr($(Scheme.Hom.app_eq_appLE (f := e) (U := a ⁻¹ᵁ ω.U j)).hom (s i j))).symm
  obtain rfl : rC = fun i j => e.app _ (r i j) := funext fun i => funext fun j =>
    (hr i j le_rfl).symm.trans (congr($(Scheme.Hom.app_eq_appLE (f := e) (U := ω.nz a (s i))).hom (r i j))).symm
  obtain rfl : GC = fun i => imageSections e _ (G i) := funext fun i => by
    classical
    ext g
    rw [hG i g]
    simp only [imageSections, Finset.mem_image]
    constructor
    · rintro ⟨g', h1, h2⟩
      exact ⟨g', h1, (congr($(Scheme.Hom.app_eq_appLE (f := e) (U := ω.nz a (s i))).hom g')).trans (h2 le_rfl)⟩
    · rintro ⟨g', h1, rfl⟩
      exact ⟨g', h1, fun pf => (congr($(Scheme.Hom.app_eq_appLE (f := e) (U := ω.nz a (s i))).hom g')).symm⟩
  have hsec : ∀ i, ω.Sec a k (s i) := fun i => sec_of_pull φ hφ he k (s i) (secC i)
  have hrat : ∀ i j, IsRat ω a (s i) (s j) 1 (r i j) := fun i j c' => by
    apply inj_app φ hφ he
    rw [map_mul, map_pow, pow_one, nat_app, nat_app, nat_app]
    exact ratC i j c' _ _ _
  let m : FibreModelData c ρ h a := { k := k, M := M, s := s, r := r, G := G, pos := hk, sec := hsec, rat := hrat, N := N
                                      fin := finN, x := x, y := y, β₁ := β₁, β₂ := β₂, t := t }
  let F : m.Fib φ hC e := { sq := he, y := yC, eY := eY, sqY := sqY, fibreIso_comp_base := eYb, eY₁ := eY₁, eY₂ := eY₂, eYσ := eYσ }
  refine ⟨m, F, { cov := cov, fin := fin, aff := aff, sup := sup, loc := fun i => ⟨dC i, fun ν =>
    ⟨(hβ₁ i ν _).symm, (hβ₂ i ν _).symm, fun δ hδ t' ht' => ?_⟩, pts i⟩ }⟩
  rw [ht', ht i ν δ]
  exact htC i ν δ hδ
end FlatSheafBaseChange
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace FlatSheafBaseChange
theorem le_of_comp {A B C : SmallScheme₂} {p : A ⟶ B} {q : B ⟶ C} {r : A ⟶ C} (h : p ≫ q = r) (W : C.Opens) :
    r ⁻¹ᵁ W ≤ p ⁻¹ᵁ (q ⁻¹ᵁ W) := by
  subst h
  exact le_rfl
theorem pre_eq {A B C D : SmallScheme₂} {p : A ⟶ B} {q : B ⟶ D} {r : A ⟶ C} {t : C ⟶ D} (h : p ≫ q = r ≫ t) (W : D.Opens) :
    r ⁻¹ᵁ (t ⁻¹ᵁ W) = p ⁻¹ᵁ (q ⁻¹ᵁ W) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h]
theorem appLE_appLE {A B C : SmallScheme₂} (v : A ⟶ B) (u : B ⟶ C) (W : C.Opens) (V₁ : B.Opens) (V : A.Opens)
    (h₁ : V₁ ≤ u ⁻¹ᵁ W) (h₂ : V ≤ v ⁻¹ᵁ V₁) (h₃ : V ≤ (v ≫ u) ⁻¹ᵁ W) (w : Γ(C, W)) :
    v.appLE V₁ V h₂ (u.appLE W V₁ h₁ w) = (v ≫ u).appLE W V h₃ w :=
  congr($(Scheme.Hom.appLE_comp_appLE v u W V₁ V h₁ h₂).hom w)
variable {l : ℕ} {R : Type} [CommRing R] {X : SmallScheme₂} [IsQuasiCompactSeparated X] {f : X ⟶ Sp R} {ω : Coc X}
theorem tower [Algebra R ℂ] (S : Subalgebra R ℂ) : (algebraMap S ℂ).comp (algebraMap R S) = algebraMap R ℂ :=
  (IsScalarTower.algebraMap_eq R S ℂ).symm
theorem stage_one [IsDomain R] [Algebra R ℂ] [FaithfulSMul R ℂ] {XC : SmallScheme₂} {fC : XC ⟶ Sp ℂ} {b : XC ⟶ X}
    (hb : IsPullback b fC f (specMapOfRingHom₂ (algebraMap R ℂ))) {M : ℕ} (s : Fin M → LocalSectionFamily₂ ω b) :
    ∃ (S₀ : Subalgebra R ℂ) (Z₀ : SmallScheme₂) (h₀ : Z₀ ⟶ Sp S₀) (a₀ : Z₀ ⟶ X) (e₀ : XC ⟶ Z₀) (s₀ : Fin M → LocalSectionFamily₂ ω a₀),
      S₀.FG ∧ IsPullback a₀ h₀ f (specMapOfRingHom₂ (algebraMap R S₀)) ∧ IsPullback e₀ fC h₀ (specMapOfRingHom₂ (algebraMap S₀ ℂ)) ∧
      e₀ ≫ a₀ = b ∧ ∀ i j pf, e₀.appLE (a₀ ⁻¹ᵁ ω.U j) (b ⁻¹ᵁ ω.U j) pf (s₀ i j) = s i j := by
  have e1 : ∀ i j, ∃ D : Set ℂ, D.Finite ∧ s i j ∈ ClSum fC b (ω.U j) (b ⁻¹ᵁ ω.U j) le_rfl D := fun i j =>
    ext_fin hb (ω.U j) (ω.aff j).isCompact _ rfl (s i j)
  choose D hDf hD using e1
  have hfin : (⋃ i, ⋃ j, D i j).Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j => hDf i j
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Subalgebra R ℂ, S₀ = Algebra.adjoin R (⋃ i, ⋃ j, D i j) := ⟨_, rfl⟩
  have fg : S₀.FG := hS₀ ▸ Subalgebra.fg_def.2 ⟨_, hfin, rfl⟩
  obtain ⟨Z₀, h₀, a₀, ha₀⟩ := exists_level (f := f) (algebraMap R S₀)
  obtain ⟨e₀, hea, he⟩ := exists_map (algebraMap S₀ ℂ) (tower S₀) ha₀ hb
  have hs : ∀ i j, ∃ w : Γ(Z₀, a₀ ⁻¹ᵁ ω.U j), e₀.appLE (a₀ ⁻¹ᵁ ω.U j) (b ⁻¹ᵁ ω.U j) (le_of_comp hea _) w = s i j :=
    fun i j => lift_cl (algebraMap S₀ ℂ) hea he.w (ω.U j) _ _ le_rfl _ le_rfl
      (fun z hz => ⟨⟨z, hS₀ ▸ Algebra.subset_adjoin (Set.mem_iUnion₂.2 ⟨i, j, hz⟩)⟩, rfl⟩) (hD i j)
  choose s₀ hs₀ using hs
  exact ⟨S₀, Z₀, h₀, a₀, e₀, s₀, fg, ha₀, he, hea, fun i j pf => hs₀ i j⟩
theorem stage_level [Algebra R ℂ] {XC : SmallScheme₂} {fC : XC ⟶ Sp ℂ} {b : XC ⟶ X}
    (hb : IsPullback b fC f (specMapOfRingHom₂ (algebraMap R ℂ))) (S₀ : Subalgebra R ℂ) (fg₀ : S₀.FG) {Z₀ : SmallScheme₂}
    {h₀ : Z₀ ⟶ Sp S₀} {a₀ : Z₀ ⟶ X} {e₀ : XC ⟶ Z₀} (ha₀ : IsPullback a₀ h₀ f (specMapOfRingHom₂ (algebraMap R S₀)))
    (he₀ : IsPullback e₀ fC h₀ (specMapOfRingHom₂ (algebraMap S₀ ℂ))) (hea₀ : e₀ ≫ a₀ = b) (D : Set ℂ) (hD : D.Finite) :
    ∃ (S₁ : Subalgebra R ℂ) (ι : S₀ →+* S₁) (Z₁ : SmallScheme₂) (h₁ : Z₁ ⟶ Sp S₁) (a₁ : Z₁ ⟶ X) (u : Z₁ ⟶ Z₀) (v : XC ⟶ Z₁),
      S₁.FG ∧ D ⊆ Set.range (algebraMap S₁ ℂ) ∧ ι.comp (algebraMap R S₀) = algebraMap R S₁ ∧
      (algebraMap S₁ ℂ).comp ι = algebraMap S₀ ℂ ∧ IsPullback a₁ h₁ f (specMapOfRingHom₂ (algebraMap R S₁)) ∧
      IsPullback v fC h₁ (specMapOfRingHom₂ (algebraMap S₁ ℂ)) ∧ v ≫ a₁ = b ∧ IsPullback u h₁ h₀ (specMapOfRingHom₂ ι) ∧ u ≫ a₀ = a₁ ∧
      v ≫ u = e₀ := by
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Subalgebra R ℂ, S₁ = S₀ ⊔ Algebra.adjoin R D := ⟨_, rfl⟩
  have fg : S₁.FG := hS₁ ▸ fg₀.sup (Subalgebra.fg_def.2 ⟨_, hD, rfl⟩)
  have hle : S₀ ≤ S₁ := hS₁ ▸ le_sup_left
  have hsub : D ⊆ S₁ := fun z hz => hS₁ ▸ (le_sup_right : _ ≤ S₀ ⊔ Algebra.adjoin R D) (Algebra.subset_adjoin hz)
  have hι₁ : (Subalgebra.inclusion hle).toRingHom.comp (algebraMap R S₀) = algebraMap R S₁ :=
    (Subalgebra.inclusion hle).comp_algebraMap
  have hι₂ : (algebraMap S₁ ℂ).comp (Subalgebra.inclusion hle).toRingHom = algebraMap S₀ ℂ :=
    RingHom.ext fun _ => rfl
  obtain ⟨Z₁, h₁, a₁, ha₁⟩ := exists_level (f := f) (algebraMap R S₁)
  obtain ⟨u, hua, hu⟩ := exists_map (Subalgebra.inclusion hle).toRingHom hι₁ ha₀ ha₁
  obtain ⟨v, hva, hv⟩ := exists_map (algebraMap S₁ ℂ) (tower S₁) ha₁ hb
  refine ⟨S₁, _, Z₁, h₁, a₁, u, v, fg, fun z hz => ⟨⟨z, hsub hz⟩, rfl⟩, hι₁, hι₂, ha₁, hv, hva, hu, hua, ?_⟩
  refine ha₀.hom_ext ?_ ?_
  · rw [Category.assoc, hua, hva, hea₀]
  · rw [Category.assoc, hu.w, ← Category.assoc, hv.w, Category.assoc, ← specMap_comp_ringHom₄, hι₂, he₀.w]
end FlatSheafBaseChange
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace FlatSheafBaseChange
variable {l : ℕ} {R : Type} [CommRing R] {X : SmallScheme₂} [IsQuasiCompactSeparated X] {f : X ⟶ Sp R} [Flat f] {ω : Coc X} {𝒞 : Type}
  {c : 𝒞 → Cor l f ω}
theorem main_V [IsDomain R] [Algebra R ℂ] [FaithfulSMul R ℂ] {ρC : R →+* ℂ} (hρC : ρC = algebraMap R ℂ)
    {XC : SmallScheme₂} {fC : XC ⟶ Sp ℂ} {b : XC ⟶ X} (hb : IsPullback b fC f (specMapOfRingHom₂ ρC)) {k M : ℕ} (hk : 0 < k)
    (s : Fin M → LocalSectionFamily₂ ω b) (V : Fin M → XC.Opens) (hV : ∀ i, V i = ω.nz b (s i))
    (r : ∀ i, Fin M → Γ(XC, V i)) (G : ∀ i, Finset Γ(XC, V i)) (sec : ∀ i, ω.Sec b k (s i))
    (ratC : ∀ i j c' (O : XC.Opens) (l₁ : O ≤ b ⁻¹ᵁ ω.U c') (l₂ : O ≤ V i),
      restrictSection₂ l₁ (s j c') = restrictSection₂ l₂ (r i j) * restrictSection₂ l₁ (s i c'))
    (cov : ⨆ i, V i = ⊤) (fin : ∀ i, (MvPolynomial.eval₂Hom (sectionsStructureHom fC (V i)) (r i)).Finite)
    (aff : ∀ i, ∀ g ∈ G i, IsAffineOpen (XC.basicOpen g)) (sup : ∀ i, ⨆ g ∈ G i, XC.basicOpen g = V i)
    (contr : ∀ i, Contr c ρC fC b (V i) (G i)) :
    ∃ (S : Subalgebra R ℂ) (Z : SmallScheme₂) (h : Z ⟶ Sp S) (a : Z ⟶ X) (m : FibreModelData c (algebraMap R S) h a) (e : XC ⟶ Z)
      (F : m.Fib (algebraMap S ℂ) fC e), S.FG ∧ IsPullback a h f (specMapOfRingHom₂ (algebraMap R S)) ∧ F.BaseChangedFibreProperties := by
  classical
  have hbA : IsPullback b fC f (specMapOfRingHom₂ (algebraMap R ℂ)) := hρC ▸ hb
  obtain ⟨S₀, Z₀, h₀, a₀, e₀, s₀, fg₀, ha₀, he₀, hea₀, hs₀⟩ := stage_one hbA s
  haveI := level_aff ha₀
  haveI : IsQuasiCompactSeparated Z₀ := EtaleCohomologyTheory.isQuasiCompactSeparated_of_isAffineHom a₀
  unfold Contr at contr
  choose N finN x yC dC pts using contr
  have tEx : ∀ i ν δ, ∃ t : Γ((yC i ν).Y, (yC i ν).q₁ ⁻¹ᵁ V i), δ ∉ (c (x i ν)).Δ' →
      IsUnit (restrictSection₂ (dC i ν).le₁ ((yC i ν).actionOnPreimageFunctions (V i) δ t - t)) := fun i ν δ => by
    by_cases hδ : δ ∈ (c (x i ν)).Δ'
    · exact ⟨0, fun h => absurd hδ h⟩
    · obtain ⟨t, ht⟩ := (dC i ν).free δ hδ
      exact ⟨t, fun _ => ht⟩
  choose tC htC using tEx
  have hV₀ : ∀ i, V i = e₀ ⁻¹ᵁ ω.nz a₀ (s₀ i) := fun i =>
    (hV i).trans (nz_pull e₀ hea₀ (s₀ i) (s i) (hs₀ i))
  have hρ₀ : (algebraMap S₀ ℂ).comp (algebraMap R S₀) = ρC := (tower S₀).trans hρC.symm
  have y₀ : ∀ i ν, CorrespondenceBaseChange₃ (c (x i ν)) (algebraMap R S₀) h₀ a₀ := fun i ν => (exists_cor _ _ ha₀).some
  have cm₀ := fun i ν => exists_cmp hρ₀ hea₀ ha₀ he₀ (y₀ i ν) (yC i ν)
  choose eY₀ sqY₀ eb₀ q₁₀ q₂₀ σ₀ using cm₀
  have qsY : ∀ i ν, IsQuasiCompactSeparated (y₀ i ν).Y := fun i ν => qs_correspondence_baseChange _ ha₀
  have hY₁ : ∀ i ν, (yC i ν).q₁ ⁻¹ᵁ V i = (eY₀ i ν) ⁻¹ᵁ ((y₀ i ν).q₁ ⁻¹ᵁ ω.nz a₀ (s₀ i)) := fun i ν => by
    rw [hV₀ i]; exact pre_eq (q₁₀ i ν) _
  have hY₂ : ∀ i ν, (yC i ν).q₂ ⁻¹ᵁ V i = (eY₀ i ν) ⁻¹ᵁ ((y₀ i ν).q₂ ⁻¹ᵁ ω.nz a₀ (s₀ i)) := fun i ν => by
    rw [hV₀ i]; exact pre_eq (q₂₀ i ν) _
  have xr : ∀ i j, ∃ D : Set ℂ, D.Finite ∧ r i j ∈ ClSum fC e₀ (ω.nz a₀ (s₀ i)) (V i) (hV₀ i).le D := fun i j =>
    ext_fin he₀ _ (nz_compact _) _ (hV₀ i) _
  have xG : ∀ i (g : G i), ∃ D : Set ℂ, D.Finite ∧ g.1 ∈ ClSum fC e₀ (ω.nz a₀ (s₀ i)) (V i) (hV₀ i).le D := fun i g =>
    ext_fin he₀ _ (nz_compact _) _ (hV₀ i) _
  have x₁ : ∀ i ν, ∃ D : Set ℂ, D.Finite ∧ (dC i ν).β₁ ∈ ClSum (yC i ν).g (eY₀ i ν) _ _ (hY₁ i ν).le D := fun i ν =>
    haveI := qsY i ν
    ext_fin (sqY₀ i ν) _ (cmp₁ _ ha₀ _ (nz_compact _)) _ (hY₁ i ν) _
  have x₂ : ∀ i ν, ∃ D : Set ℂ, D.Finite ∧ (dC i ν).β₂ ∈ ClSum (yC i ν).g (eY₀ i ν) _ _ (hY₂ i ν).le D := fun i ν =>
    haveI := qsY i ν
    ext_fin (sqY₀ i ν) _ (cmp₂ _ ha₀ _ (nz_compact _)) _ (hY₂ i ν) _
  have xt : ∀ i ν δ, ∃ D : Set ℂ, D.Finite ∧ tC i ν δ ∈ ClSum (yC i ν).g (eY₀ i ν) _ _ (hY₁ i ν).le D := fun i ν δ =>
    haveI := qsY i ν
    ext_fin (sqY₀ i ν) _ (cmp₁ _ ha₀ _ (nz_compact _)) _ (hY₁ i ν) _
  choose Dr fDr mDr using xr
  choose DG fDG mDG using xG
  choose D₁ fD₁ mD₁ using x₁
  choose D₂ fD₂ mD₂ using x₂
  choose Dt fDt mDt using xt
  have hfin : ((⋃ i, ⋃ j, Dr i j) ∪ (⋃ i, ⋃ g, DG i g) ∪ (⋃ i, ⋃ ν, D₁ i ν) ∪ (⋃ i, ⋃ ν, D₂ i ν) ∪
      (⋃ i, ⋃ ν, ⋃ δ, Dt i ν δ)).Finite := by
    haveI := finN
    exact ((((Set.finite_iUnion fun i => Set.finite_iUnion fun j => fDr i j).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun j => fDG i j)).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun j => fD₁ i j)).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun j => fD₂ i j)).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun j => Set.finite_iUnion fun δ => fDt i j δ)
  obtain ⟨S₁, ι, Z₁, h₁, a₁, u, v, fg₁, hsub, hι₁, hι₂, ha₁, hv, hva, hu, hua, hvu⟩ :=
    stage_level hbA S₀ fg₀ ha₀ he₀ hea₀ _ hfin
  have sr : ∀ i j, Dr i j ⊆ Set.range (algebraMap S₁ ℂ) := fun i j z hz =>
    hsub (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion₂.2 ⟨i, j, hz⟩)))))
  have sG : ∀ i g, DG i g ⊆ Set.range (algebraMap S₁ ℂ) := fun i j z hz =>
    hsub (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨i, j, hz⟩)))))
  have s₁' : ∀ i ν, D₁ i ν ⊆ Set.range (algebraMap S₁ ℂ) := fun i j z hz =>
    hsub (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨i, j, hz⟩))))
  have s₂' : ∀ i ν, D₂ i ν ⊆ Set.range (algebraMap S₁ ℂ) := fun i j z hz =>
    hsub (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨i, j, hz⟩)))
  have st : ∀ i ν δ, Dt i ν δ ⊆ Set.range (algebraMap S₁ ℂ) := fun i j δ z hz =>
    hsub (Or.inr (Set.mem_iUnion₂.2 ⟨i, j, Set.mem_iUnion.2 ⟨δ, hz⟩⟩))
  subst hvu
  have pu : ∀ j, a₁ ⁻¹ᵁ ω.U j ≤ u ⁻¹ᵁ (a₀ ⁻¹ᵁ ω.U j) := fun j => le_of_comp hua _
  obtain ⟨s₁, hs₁d⟩ : ∃ s₁ : Fin M → LocalSectionFamily₂ ω a₁, ∀ i j pf, u.appLE (a₀ ⁻¹ᵁ ω.U j) (a₁ ⁻¹ᵁ ω.U j) pf (s₀ i j) = s₁ i j :=
    ⟨fun i j => u.appLE _ _ (pu j) (s₀ i j), fun _ _ _ => rfl⟩
  have hs₁ : ∀ i j pf, v.appLE (a₁ ⁻¹ᵁ ω.U j) (b ⁻¹ᵁ ω.U j) pf (s₁ i j) = s i j := fun i j pf => by
    rw [← hs₁d i j (pu j)]
    exact (appLE_appLE v u _ _ _ (pu j) pf (le_of_comp hea₀ _) (s₀ i j)).trans (hs₀ i j _)
  have hW : ∀ i, ω.nz a₁ (s₁ i) = u ⁻¹ᵁ ω.nz a₀ (s₀ i) := fun i => nz_pull u hua _ _ (hs₁d i)
  have hV₁ : ∀ i, V i = v ⁻¹ᵁ ω.nz a₁ (s₁ i) := fun i => (hV i).trans (nz_pull v hva _ _ (hs₁ i))
  have hρ₁ : (algebraMap S₁ ℂ).comp (algebraMap R S₁) = ρC := (tower S₁).trans hρC.symm
  have y₁ : ∀ i ν, CorrespondenceBaseChange₃ (c (x i ν)) (algebraMap R S₁) h₁ a₁ := fun i ν => (exists_cor _ _ ha₁).some
  have cm₁ := fun i ν => exists_cmp hρ₁ hva ha₁ hv (y₁ i ν) (yC i ν)
  choose eY₁ sqY₁ eb₁ q₁₁ q₂₁ σ₁ using cm₁
  have cmU := fun i ν => exists_cmp hι₁ hua ha₀ hu (y₀ i ν) (y₁ i ν)
  choose eU sqU ebU q₁U q₂U σU using cmU
  have heY : ∀ i ν, eY₁ i ν ≫ eU i ν = eY₀ i ν := fun i ν => (y₀ i ν).sq.hom_ext
    (by rw [Category.assoc, ebU, eb₁, eb₀])
    (by rw [Category.assoc, (sqU i ν).w, ← Category.assoc, (sqY₁ i ν).w, Category.assoc, ← specMap_comp_ringHom₄, hι₂,
          (sqY₀ i ν).w])
  have e₁₁ : ∀ i ν, (y₁ i ν).q₁ ⁻¹ᵁ ω.nz a₁ (s₁ i) ≤ (eU i ν) ⁻¹ᵁ ((y₀ i ν).q₁ ⁻¹ᵁ ω.nz a₀ (s₀ i)) := fun i ν => by
    rw [hW i]; exact (pre_eq (q₁U i ν) _).le
  have e₂₁ : ∀ i ν, (y₁ i ν).q₂ ⁻¹ᵁ ω.nz a₁ (s₁ i) ≤ (eU i ν) ⁻¹ᵁ ((y₀ i ν).q₂ ⁻¹ᵁ ω.nz a₀ (s₀ i)) := fun i ν => by
    rw [hW i]; exact (pre_eq (q₂U i ν) _).le
  have e₁₂ : ∀ i ν, (yC i ν).q₁ ⁻¹ᵁ V i ≤ (eY₁ i ν) ⁻¹ᵁ ((y₁ i ν).q₁ ⁻¹ᵁ ω.nz a₁ (s₁ i)) := fun i ν => by
    rw [hV₁ i]; exact (pre_eq (q₁₁ i ν) _).le
  have e₂₂ : ∀ i ν, (yC i ν).q₂ ⁻¹ᵁ V i ≤ (eY₁ i ν) ⁻¹ᵁ ((y₁ i ν).q₂ ⁻¹ᵁ ω.nz a₁ (s₁ i)) := fun i ν => by
    rw [hV₁ i]; exact (pre_eq (q₂₁ i ν) _).le
  have lr : ∀ i j, ∃ w : Γ(Z₁, ω.nz a₁ (s₁ i)), v.appLE _ (V i) (hV₁ i).le w = r i j := fun i j =>
    lift_cl (algebraMap S₁ ℂ) rfl hv.w _ _ _ (hW i).le (hV₁ i).le (hV₀ i).le (sr i j) (mDr i j)
  have lG : ∀ i (g : G i), ∃ w : Γ(Z₁, ω.nz a₁ (s₁ i)), v.appLE _ (V i) (hV₁ i).le w = g.1 := fun i g =>
    lift_cl (algebraMap S₁ ℂ) rfl hv.w _ _ _ (hW i).le (hV₁ i).le (hV₀ i).le (sG i g) (mDG i g)
  have l₁ : ∀ i ν, ∃ w : Γ((y₁ i ν).Y, (y₁ i ν).q₁ ⁻¹ᵁ ω.nz a₁ (s₁ i)),
      (eY₁ i ν).appLE _ _ (e₁₂ i ν) w = (dC i ν).β₁ := fun i ν =>
    lift_cl (algebraMap S₁ ℂ) (heY i ν) (sqY₁ i ν).w _ _ _ (e₁₁ i ν) (e₁₂ i ν) (hY₁ i ν).le (s₁' i ν) (mD₁ i ν)
  have l₂ : ∀ i ν, ∃ w : Γ((y₁ i ν).Y, (y₁ i ν).q₂ ⁻¹ᵁ ω.nz a₁ (s₁ i)),
      (eY₁ i ν).appLE _ _ (e₂₂ i ν) w = (dC i ν).β₂ := fun i ν =>
    lift_cl (algebraMap S₁ ℂ) (heY i ν) (sqY₁ i ν).w _ _ _ (e₂₁ i ν) (e₂₂ i ν) (hY₂ i ν).le (s₂' i ν) (mD₂ i ν)
  have lt : ∀ i ν δ, ∃ w : Γ((y₁ i ν).Y, (y₁ i ν).q₁ ⁻¹ᵁ ω.nz a₁ (s₁ i)),
      (eY₁ i ν).appLE _ _ (e₁₂ i ν) w = tC i ν δ := fun i ν δ =>
    lift_cl (algebraMap S₁ ℂ) (heY i ν) (sqY₁ i ν).w _ _ _ (e₁₁ i ν) (e₁₂ i ν) (hY₁ i ν).le (st i ν δ) (mDt i ν δ)
  choose r₁ hr₁ using lr
  choose g₁ hg₁ using lG
  choose β₁ hβ₁ using l₁
  choose β₂ hβ₂ using l₂
  choose t₁ ht₁ using lt
  have hG₁ : ∀ i g, g ∈ G i ↔ ∃ g' ∈ (G i).attach.image (g₁ i), ∀ pf, v.appLE _ (V i) pf g' = g := fun i g => by
    constructor
    · intro hg
      exact ⟨g₁ i ⟨g, hg⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), fun _ => hg₁ i ⟨g, hg⟩⟩
    · rintro ⟨g', hg', h⟩
      obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.1 hg'
      have h2 := (h (hV₁ i).le).symm.trans (hg₁ i g₀)
      exact h2 ▸ g₀.2
  haveI : Flat h₁ := MorphismProperty.of_isPullback (P := @Flat) ha₁ inferInstance
  obtain ⟨m, F, ok⟩ := core (FaithfulSMul.algebraMap_injective S₁ ℂ) hρ₁ hv hva hk s V r G sec ratC cov fin aff sup
    N finN x yC dC pts tC htC s₁ hs₁ hV₁ r₁ (fun i j _ => hr₁ i j) _ hG₁ y₁ eY₁ sqY₁ eb₁ q₁₁ q₂₁ σ₁
    β₁ (fun i ν _ => hβ₁ i ν) β₂ (fun i ν _ => hβ₂ i ν) t₁ (fun i ν δ _ => ht₁ i ν δ)
  exact ⟨S₁, Z₁, h₁, a₁, m, v, F, fg₁, ha₁, ok⟩
theorem res_res {T : SmallScheme₂} {A B C : T.Opens} (h₁ : B ≤ A) (h₂ : C ≤ B) (x : Γ(T, A)) :
    restrictSection₂ h₂ (restrictSection₂ h₁ x) = restrictSection₂ (h₂.trans h₁) x :=
  (congr($(T.presheaf.map_comp (homOfLE h₁).op (homOfLE h₂).op).hom x)).symm
theorem res_mul {T : SmallScheme₂} {A B : T.Opens} (h : B ≤ A) (x y : Γ(T, A)) :
    restrictSection₂ h (x * y) = restrictSection₂ h x * restrictSection₂ h y :=
  map_mul (T.presheaf.map (homOfLE h).op).hom x y
end FlatSheafBaseChange
theorem descendsToFgSubring_holds : DescendsToFgSubring := by
  intro l n R _ X _ f _ ω 𝒞 c _ _ _ XC fC b hb hF
  haveI : Smooth f := SmoothOfRelativeDimension.smooth n f
  obtain ⟨k, M, s, r, G, good, contr⟩ := hF
  refine FlatSheafBaseChange.main_V rfl hb good.pos s (fun i => ω.nz b (s i)) (fun _ => rfl) r G good.sec ?_ good.cov good.fin
    good.aff good.sup contr
  intro i j c' O l₁ l₂
  have h := congrArg (restrictSection₂ (le_inf l₁ l₂ : O ≤ b ⁻¹ᵁ ω.U c' ⊓ ω.nz b (s i))) (good.rat i j c')
  rw [pow_one, FlatSheafBaseChange.res_mul, FlatSheafBaseChange.res_res, FlatSheafBaseChange.res_res, FlatSheafBaseChange.res_res] at h
  exact h
end UniformisedCompactification
end
end
