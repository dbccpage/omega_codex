import Gln.AnabelianGeometry.CoveringTowers.Algebra.Factorial
import Gln.AnabelianGeometry.CoveringTowers.Algebra.Height
import Gln.AnabelianGeometry.CoveringTowers.Algebra.PowerSeries
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Charts

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix

open MvPowerSeries

open Metabelian.Bundle (away)

variable {p n : ℕ} [Fact p.Prime] {O R : Type} [Monoid O] [CommRing R]

namespace Sections

variable {Ω ι : Type} [CommRing Ω] [Algebra R Ω] [Fintype ι]

theorem exists_action [DecidableEq ι] [IsDomain R] [IsNoetherianRing R] {M : Type} [AddCommGroup M]
    [Module R M] (hi : Function.Injective (algebraMap R Ω)) (j : M →ₗ[R] ι → R)
    (hj : Function.Injective j) {d : R} (hd : d ≠ 0) (hdj : ∀ v, ∃ m, j m = d • v)
    (r : O →* Matrix ι ι Ω) (hr : ∀ z m, ∃ m', algebraMap R Ω ∘ j m' = r z *ᵥ algebraMap R Ω ∘ j m)
    {τ : O → R} (ht : ∀ z, (r z).trace = algebraMap R Ω (τ z)) :
    ∃ f : O →* Module.End R M, ∀ z, HasTrace (f z) (τ z) := by
  have := Module.Finite.of_injective j hj
  let J := (Algebra.linearMap R Ω).compLeft ι ∘ₗ j
  have hJ : Function.Injective J := hi.comp_left.comp hj
  choose f hf using show ∀ z m, ∃ m', J m' = r z *ᵥ J m from hr
  choose u hu using hdj
  let F (z : O) : Module.End R M :=
    ⟨⟨f z, fun _ _ => hJ (by simp [hf, mulVec_add])⟩, fun _ _ => hJ (by simp [hf, mulVec_smul])⟩
  let U : (ι → R) →ₗ[R] M :=
    ⟨⟨u, fun _ _ => hj (by simp [hu])⟩, fun _ _ => hj (by simp [hu, smul_comm d])⟩
  refine ⟨⟨⟨F, LinearMap.ext fun _ => hJ (by simp [F, hf])⟩,
    fun _ _ => LinearMap.ext fun _ => hJ (by simp [F, hf])⟩, fun z => ?_⟩
  have h₁ : U ∘ₗ j ∘ₗ F z = d • F z := LinearMap.ext fun _ => hj (by simp [U, hu])
  have h₂ : LinearMap.trace R _ ((j ∘ₗ F z) ∘ₗ U) = d * τ z := hi <| by
    rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R ι), map_mul, ← ht, trace, trace, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa [J, F, U, hu, mulVec, dotProduct, Pi.single_apply, Algebra.smul_def, mul_comm,
      apply_ite (algebraMap R Ω)] using congr_fun (hf z (u (Pi.single i 1))) i
  refine mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 hd) ?_
  rw [← map_mul, ← h₂, ← LinearMap.trace_baseChange, LinearMap.baseChange_comp,
    LinearMap.trace_comp_comm', ← LinearMap.baseChange_comp, h₁, LinearMap.baseChange_smul,
    ← algebraMap_smul (FractionRing R) d, map_smul]
  rfl

structure IsCover (A : Fin 2 → Subalgebra R Ω) (x : Fin 2 → R) (u : Fin 2 → Ω) : Prop where
  injective : Function.Injective (algebraMap R Ω)
  mul_inv : ∀ k, algebraMap R Ω (x k) * u k = 1
  inv_mem : ∀ k, u k ∈ A k
  exists_eq : ∀ c ∈ A 0, c ∈ A 1 → ∃ a, algebraMap R Ω a = c

def numerator (x : R) (a : ι → R) : (Fin 2 ⊕ ι → R) →ₗ[R] ι → R :=
  x • LinearMap.funLeft R R .inr + (LinearMap.proj (.inl 1) : (Fin 2 ⊕ ι → R) →ₗ[R] R).smulRight a

omit [Fintype ι] in
@[simp]
theorem numerator_apply (x : R) (a : ι → R) (w : Fin 2 ⊕ ι → R) (i : ι) :
    numerator x a w i = x * w (.inr i) + w (.inl 1) * a i := rfl

variable {A : Fin 2 → Subalgebra R Ω} {x : Fin 2 → R} {u : Fin 2 → Ω} {a b : ι → R}

theorem mem_ker_iff {w : Fin 2 ⊕ ι → R} : w ∈ LinearMap.ker (Fintype.linearCombination R (Sum.elim x b)) ↔
    x 0 * w (.inl 0) + x 1 * w (.inl 1) + b ⬝ᵥ w ∘ .inr = 0 := by
  simp [Fintype.linearCombination_apply, dotProduct, mul_comm]

theorem dotProduct_numerator (hab : b ⬝ᵥ a = 0) (x : R) (w : Fin 2 ⊕ ι → R) :
    b ⬝ᵥ numerator x a w = x * b ⬝ᵥ w ∘ .inr := by
  change b ⬝ᵥ (x • w ∘ Sum.inr + w (.inl 1) • a) = _
  simp [hab]

namespace IsCover

variable (h : IsCover A x u)

include h

theorem ne_zero [Nontrivial R] (k : Fin 2) : x k ≠ 0 := fun hk =>
  zero_ne_one (h.injective (by simpa [hk] using h.mul_inv k))

theorem dvd {t : R} (ht : x 0 ∣ x 1 * t) : x 0 ∣ t := by
  obtain ⟨s, hs⟩ := ht
  replace hs := congr_arg (algebraMap R Ω) hs
  simp only [map_mul] at hs
  have h₀ := h.mul_inv 0
  have h₁ := h.mul_inv 1
  have : algebraMap R Ω t * u 0 = algebraMap R Ω s * u 1 := by grind
  obtain ⟨c, hc⟩ := h.exists_eq _ (mul_mem (algebraMap_mem _ t) (h.inv_mem 0))
    (this ▸ mul_mem (algebraMap_mem _ s) (h.inv_mem 1))
  exact ⟨c, h.injective (by rw [map_mul]; grind)⟩

theorem exists_free [DecidableEq ι] (r : O →* Matrix ι ι Ω) (h₀ : ∀ z i j, r z i j ∈ A 0)
    (h₁ : ∀ z i j, r z i j ∈ A 1) {τ : O → R} (ht : ∀ z, (r z).trace = algebraMap R Ω (τ z)) :
    ∃ f : O →* Matrix ι ι R, ∀ z, (f z).trace = τ z := by
  choose f hf using fun z i j => h.exists_eq _ (h₀ z i j) (h₁ z i j)
  replace hf : ∀ z, (algebraMap R Ω).mapMatrix (of (f z)) = r z := fun z => Matrix.ext (hf z)
  have hi : Function.Injective ((algebraMap R Ω).mapMatrix (m := ι)) := map_injective h.injective
  exact ⟨⟨⟨fun z => of (f z), hi (by simp only [hf, map_one])⟩,
    fun _ _ => hi (by simp only [hf, map_mul])⟩, fun z => h.injective
      ((AddMonoidHom.map_trace _ _).trans ((congr_arg trace (hf z)).trans (ht z)))⟩

variable (hab : b ⬝ᵥ a = 0)

include hab

theorem exists_smul_eq [IsDomain R] {w : Fin 2 ⊕ ι → R}
    (hw : w ∈ LinearMap.ker (Fintype.linearCombination R (Sum.elim x b))) (h0 : numerator (x 0) a w = 0) :
    ∃ c : R, c • Sum.elim ![x 1, -x 0] a = w := by
  have hb : b ⬝ᵥ w ∘ .inr = 0 := by simpa [h0, h.ne_zero] using dotProduct_numerator hab (x 0) w
  rw [mem_ker_iff, hb] at hw
  obtain ⟨c, hc⟩ := h.dvd (t := w (.inl 1)) ⟨-w (.inl 0), by linear_combination hw⟩
  refine ⟨-c, funext fun i => mul_left_cancel₀ (h.ne_zero 0) ?_⟩
  rcases i with i | i
  · fin_cases i <;> simp <;> grind
  · have := congr_fun h0 i
    simp only [numerator_apply, Pi.zero_apply, Pi.smul_apply, Sum.elim_inr, smul_eq_mul] at this ⊢
    grind

variable [DecidableEq ι] {g : Matrix ι ι Ω} (hg : g = 1 + (u 0 * u 1) • (vecMulVec a b).map (algebraMap R Ω))
  (ha : ∀ c : R, (∀ i, ∃ v ∈ A 0, v + u 0 * u 1 * algebraMap R Ω (a i * c) ∈ A 1) →
    c ∈ Ideal.span (Set.range x))

include hg ha

theorem section_iff (v : ι → Ω) : (∀ i, v i ∈ A 0 ∧ (g *ᵥ v) i ∈ A 1) ↔
    ∃ w ∈ LinearMap.ker (Fintype.linearCombination R (Sum.elim x b)),
      u 0 • algebraMap R Ω ∘ numerator (x 0) a w = v := by
  have h₀ := h.mul_inv 0
  have h₁ := h.mul_inv 1
  have hgv : g *ᵥ v = v + (u 0 * u 1 * algebraMap R Ω ∘ b ⬝ᵥ v) • algebraMap R Ω ∘ a := by
    rw [hg, add_mulVec, one_mulVec]
    congr 1
    ext i
    simp only [mulVec, dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp [vecMulVec_apply]; ring
  have hb : ∀ w, algebraMap R Ω ∘ b ⬝ᵥ u 0 • algebraMap R Ω ∘ numerator (x 0) a w =
      algebraMap R Ω (b ⬝ᵥ w ∘ .inr) := fun w => by
    rw [dotProduct_smul, ← RingHom.map_dotProduct, dotProduct_numerator hab, map_mul, smul_eq_mul]
    grind
  have hm : ∀ k c, u k * algebraMap R Ω c ∈ A k := fun k c => mul_mem (h.inv_mem k) (algebraMap_mem _ c)
  constructor
  · intro hv
    have : algebraMap R Ω ∘ b ⬝ᵥ g *ᵥ v = algebraMap R Ω ∘ b ⬝ᵥ v := by
      simp [hgv, ← RingHom.map_dotProduct, hab]
    obtain ⟨c, hc⟩ := h.exists_eq (algebraMap R Ω ∘ b ⬝ᵥ v)
      (sum_mem fun i _ => mul_mem (algebraMap_mem _ _) (hv i).1)
      (this ▸ sum_mem fun i _ => mul_mem (algebraMap_mem _ _) (hv i).2)
    simp only [hgv, ← hc, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hv
    obtain ⟨s, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 <| ha c fun i =>
      ⟨_, (hv i).1, by convert (hv i).2 using 1; rw [map_mul]; ring⟩
    choose w hw using fun i => h.exists_eq _ (add_mem (hv i).1 (hm 0 (s 1 * a i))) <| by
      convert sub_mem (hv i).2 (hm 1 (s 0 * a i)) using 1
      simp only [Fin.sum_univ_two, map_add, map_mul]
      grind only
    have hs : u 0 • algebraMap R Ω ∘ numerator (x 0) a (Sum.elim (-s) w) = v := by
      ext i
      simp [hw]
      grind only
    rw [← hs, hb] at hc
    refine ⟨_, mem_ker_iff.2 ?_, hs⟩
    simp only [← h.injective hc, Sum.elim_inl, Pi.neg_apply, Fin.sum_univ_two]
    ring
  · rintro ⟨w, hw, rfl⟩ i
    refine ⟨hm 0 _, ?_⟩
    rw [hgv, hb, eq_neg_of_add_eq_zero_right (mem_ker_iff.1 hw)]
    convert sub_mem (algebraMap_mem _ (w (.inr i))) (hm 1 (w (.inl 0) * a i)) using 1
    simp
    grind only

theorem exists_homology [IsDomain R] [IsNoetherianRing R] (r : Fin 2 → O →* Matrix ι ι Ω)
    (hr : ∀ k z i j, r k z i j ∈ A k) (hrg : ∀ z, r 1 z * g = g * r 0 z) {τ : O → R}
    (ht : ∀ z, (r 0 z).trace = algebraMap R Ω (τ z)) :
    ∃ (hc : _) (f : O →* Module.End R (Homology (Sum.elim ![x 1, -x 0] a) (Sum.elim x b) hc)),
      ∀ z, HasTrace (f z) (τ z) := by
  have hc : ∑ i, Sum.elim ![x 1, -x 0] a i * Sum.elim x b i = 0 := by
    simpa [dotProduct, mul_comm] using hab
  let j : Homology _ _ hc →ₗ[R] ι → R := Submodule.liftQSpanSingleton _
    (numerator (x 0) a ∘ₗ Submodule.subtype _) (funext fun i => by
      change x 0 * a i + -x 0 * a i = 0
      ring)
  refine ⟨hc, exists_action h.injective j ((injective_iff_map_eq_zero j).2 ?_)
    (mul_self_ne_zero.2 (h.ne_zero 0)) (fun v => ?_) (r 0) ?_ ht⟩
  · rintro ⟨w, hw⟩ h0
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton.2
      ((h.exists_smul_eq hab hw h0).imp fun _ hc => Subtype.ext hc))
  · refine ⟨Submodule.Quotient.mk ⟨Sum.elim ![-(b ⬝ᵥ v), 0] (x 0 • v), mem_ker_iff.2 (by simp)⟩,
      funext fun i => ?_⟩
    change x 0 * (x 0 * v i) + 0 * a i = x 0 * x 0 * v i
    ring
  · rintro z ⟨w, hw⟩
    have hv := (h.section_iff hab hg ha _).2 ⟨w, hw, rfl⟩
    obtain ⟨w', hw', he⟩ := (h.section_iff hab hg ha
      (r 0 z *ᵥ u 0 • algebraMap R Ω ∘ numerator (x 0) a w)).1 fun i =>
        ⟨sum_mem fun k _ => mul_mem (hr _ _ _ _) (hv k).1, by
          rw [mulVec_mulVec, ← hrg, ← mulVec_mulVec]
          exact sum_mem fun k _ => mul_mem (hr _ _ _ _) (hv k).2⟩
    rw [mulVec_smul, (IsUnit.of_mul_eq_one_right _ (h.mul_inv 0)).smul_left_cancel] at he
    exact ⟨Submodule.Quotient.mk ⟨w', hw'⟩, he⟩

end IsCover

theorem one_le_height [IsDomain R] {I : Ideal R} {x : R} (hx : x ∈ I) (h0 : x ≠ 0) : 1 ≤ I.height :=
  le_add_self.trans (Height.height_add_one_le bot_le hx (by simp [h0]))

theorem two_le_height [IsDomain R] {I : Ideal R} {x y : R} (hx : x ∈ I) (hy : y ∈ I) (h0 : x ≠ 0)
    (h : ∀ t, x ∣ y * t → x ∣ t) : 2 ≤ I.height :=
  (add_le_add_left (one_le_height (Ideal.mem_span_singleton_self x) h0) 1).trans
    (Height.height_add_one_le (I.span_singleton_le_iff_mem.2 hx) hy (by simpa [Ideal.mem_span_singleton]))

omit [Fintype ι] in
theorem two_le_height_span [IsDomain R] [UniqueFactorizationMonoid R]
    (hb : ∀ d, (∀ i, d ∣ b i) → IsUnit d) : 2 ≤ (Ideal.span (Set.range b)).height := by
  refine Height.le_height_iff.2 fun q hq hle => ?_
  have hm : ∀ i, b i ∈ q := fun i => hle Ideal.mem_span_range_self
  obtain ⟨d, hdq, hd⟩ := hq.exists_mem_prime_of_ne_bot fun h =>
    not_isUnit_zero (hb 0 (by simpa [h] using hm))
  obtain ⟨i, hi⟩ := not_forall.1 (mt (hb d) hd.irreducible.not_isUnit)
  exact two_le_height hdq (hm i) hd.ne_zero fun t ht => (hd.dvd_or_dvd ht).resolve_left hi

theorem exists_eq_of_mem_away {c : FractionRing (Plane p)} (h₀ : c ∈ away (X 0)) (h₁ : c ∈ away (X 1)) :
    ∃ a : Plane p, algebraMap _ _ a = c := by
  obtain ⟨k, a, ha⟩ := h₀
  obtain ⟨l, b, hb⟩ := h₁
  have : X 0 ^ k ∣ X 1 ^ l * a := ⟨b, IsFractionRing.injective _ (FractionRing (Plane p)) (by
    simp only [map_mul, ← ha, ← hb]; ring)⟩
  obtain ⟨a, rfl⟩ : X 0 ^ k ∣ a := X_pow_dvd_iff.2 fun m hm => by
    simpa [X_pow_eq, coeff_add_monomial_mul] using X_pow_dvd_iff.1 this (.single 1 l + m) (by simpa)
  rw [map_mul, map_pow] at ha
  exact ⟨a, mul_left_cancel₀ (pow_ne_zero _ (algebraMap_X_ne_zero 0)) ha.symm⟩

theorem constantCoeff_eq_zero {c : Plane p} {v : FractionRing (Plane p)} (h₀ : v ∈ away (X 0))
    (h₁ : v + (algebraMap (Plane p) _ (X 0 * X 1))⁻¹ * algebraMap _ _ c ∈ away (X 1)) :
    constantCoeff c = 0 := by
  obtain ⟨k, a, ha⟩ := h₀
  obtain ⟨l, b, hb⟩ := h₁
  have : X 0 ^ k * (X 1 ^ l * c) = X 0 ^ (k + 1) * (X 1 * b) - X 1 ^ (l + 1) * (X 0 * a) := by
    apply IsFractionRing.injective _ (FractionRing (Plane p))
    have := algebraMap_X_ne_zero (p := p) 0
    have := algebraMap_X_ne_zero (p := p) 1
    simp only [map_sub, map_mul, map_pow, ← ha, ← hb]
    field_simp
    ring
  replace this := congr_arg (coeff (.single 0 k + (.single 1 l + 0))) this
  rw [X_pow_eq 0 k, X_pow_eq 1 l, coeff_add_monomial_mul, coeff_add_monomial_mul] at this
  simpa [X_pow_eq, coeff_monomial_mul, Finsupp.le_def] using this

theorem exists_eq_sum {F : Total p n} (h : F.map constantCoeff = 0) :
    ∃ s : Fin 2 → Total p n, ∑ k, s k * C (X k) = F := by
  choose s hs using fun d => Ideal.mem_span_range_iff_exists_fun.1
    ((RegularLocal.span_X_eq_ker_constantCoeff ℤ_[p] (Fin 2)).ge (show coeff d F ∈ _ from
      congr_arg (coeff d) h))
  obtain ⟨S, hS⟩ : ∃ S : Fin 2 → Total p n, ∀ k d, coeff d (S k) = s d k :=
    ⟨fun k d => s d k, fun _ _ => rfl⟩
  exact ⟨S, MvPowerSeries.ext fun d => by simp only [map_sum, coeff_mul_C, hS, hs]⟩

theorem exists_isCover [Algebra R (Ambient p n)] (e : R ≃+* Total p n)
    (he : ∀ c, algebraMap R (Ambient p n) c = (e c).map (algebraMap _ _)) (hx : ∀ k, e (x k) = C (X k)) :
    ∃ A : Fin 2 → Subalgebra R (Ambient p n), (∀ k F, F ∈ A k ↔ InChart (X k) F) ∧
      IsCover A x fun k => C (algebraMap (Plane p) _ (X k))⁻¹ := by
  refine ⟨fun k =>
    { carrier := {F | ∀ d, coeff d F ∈ away (X k)}
      mul_mem' := fun hF hG d => by rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (hF _) (hG _)
      add_mem' := fun hF hG d => add_mem (hF d) (hG d)
      algebraMap_mem' := fun c d => by rw [he, coeff_map]; exact algebraMap_mem _ _ },
    fun _ _ => .rfl, fun c c' h => e.injective (MvPowerSeries.ext fun d => ?_), fun k => ?_,
    fun k d => ?_, fun F h₀ h₁ => ?_⟩
  · simpa [he] using congr_arg (coeff d) h
  · rw [he, hx, map_C, ← map_mul, mul_inv_cancel₀ (algebraMap_X_ne_zero k), map_one]
  · rw [coeff_C]
    split_ifs
    · exact ⟨1, 1, by rw [pow_one, mul_inv_cancel₀ (algebraMap_X_ne_zero k), map_one]⟩
    · exact zero_mem _
  · choose G hG using fun d => exists_eq_of_mem_away (h₀ d) (h₁ d)
    obtain ⟨c, hc⟩ := e.surjective G
    exact ⟨c, by rw [he, hc]; exact MvPowerSeries.ext hG⟩

end Sections

open Sections in
theorem HasNormalForm.hasMonad (e : R ≃+* Total p n) {τ : O → R} (h : HasNormalForm fun z => e (τ z))
    {I : Ideal R} (hI : ∀ a, constantCoeff (constantCoeff (e a)) = 0 → a ∈ I) {x : Fin 2 → R}
    (hx : ∀ k, e (x k) = C (X k)) : HasMonad n I x τ := by
  obtain ⟨a, b, r, hab, h0, hb, hr, ht, hrg⟩ := h
  obtain ⟨_, he⟩ : ∃ _ : Algebra R (Ambient p n),
      ∀ c, algebraMap R (Ambient p n) c = (e c).map (algebraMap _ _) :=
    ⟨((MvPowerSeries.map (algebraMap _ _)).comp e.toRingHom).toAlgebra, fun _ => rfl⟩
  obtain ⟨A, hA, h⟩ := exists_isCover e he hx
  simp only [← hA, ← he] at hr ht
  by_cases ha : a = 0
  · have : ∀ z, r 1 z = r 0 z := by simpa [transition, ha] using hrg
    exact .inl (h.exists_free (r 0) (hr 0) (fun z => this z ▸ hr 1 z) (ht 0))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 ha
  have := RegularLocal.mvPowerSeries ℤ_[p] (Index n)
  have := RegularLocal.isDomain (Transverse p n)
  have := RegularLocal.uniqueFactorizationMonoid (Transverse p n)
  have : IsDomain (Total p n) := NoZeroDivisors.to_isDomain _
  have : IsDomain R := e.toMulEquiv.isDomain
  have := isNoetherianRing_of_ringEquiv _ e.symm
  let q : R →+* Transverse p n := (MvPowerSeries.map constantCoeff).comp e.toRingHom
  let s : Transverse p n →+* R := e.symm.toRingHom.comp (MvPowerSeries.map C)
  have hqs : Function.LeftInverse q s := fun c => by ext; simp [q, s]
  have hqx : ∀ k, x k ∈ RingHom.ker q := by simp [q, hx]
  have hq : RingHom.ker q ≤ Ideal.span (Set.range x) := fun c hc => by
    obtain ⟨t, ht⟩ := exists_eq_sum (F := e c) hc
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨e.symm ∘ t, e.injective (by simpa [hx] using ht)⟩
  have hs : ∀ c, algebraMap R (Ambient p n) (s c) = c.map (algebraMap _ _) := fun c => by
    ext d
    simp [he, s, IsScalarTower.algebraMap_apply ℤ_[p] (Plane p) (FractionRing (Plane p)), c_eq_algebraMap]
  obtain ⟨hc, f, hf⟩ := h.exists_homology (a := s ∘ a) (b := s ∘ b) (g := transition a b)
    (by rw [← RingHom.map_dotProduct, hab, map_zero])
    (by
      rw [transition, map_mul, mul_inv, map_mul]
      congr 2
      exact Matrix.ext fun i j => by simp only [map_apply, vecMulVec_apply, map_mul, Function.comp, hs])
    (fun c hc => by
      obtain ⟨v, h₀, h₁⟩ := hc i₀
      rw [← map_mul, ← mul_inv, ← map_mul, he] at h₁
      have : q (s (a i₀) * c) = 0 := MvPowerSeries.ext fun d =>
        constantCoeff_eq_zero ((hA _ _).1 h₀ d) <| by
          have := (hA _ _).1 h₁ d
          rwa [map_add, coeff_C_mul, coeff_map] at this
      rw [map_mul, hqs] at this
      exact hq ((mul_eq_zero.1 this).resolve_left hi₀)) r hr hrg (ht 0)
  have hxa : ∀ k, x k ∈ Ideal.span (Set.range (Sum.elim ![x 1, -x 0] (s ∘ a))) :=
    Fin.forall_fin_two.2 ⟨neg_mem_iff.1 (Ideal.subset_span ⟨.inl 1, rfl⟩), Ideal.subset_span ⟨.inl 0, rfl⟩⟩
  have hxb : ∀ k, x k ∈ Ideal.span (Set.range (Sum.elim x (s ∘ b))) := fun k =>
    Ideal.subset_span ⟨.inl k, rfl⟩
  have height {y : Fin 2 → R} {c : Index n → Transverse p n} {m : ℕ∞}
      (hy : ∀ k, x k ∈ Ideal.span (Set.range (Sum.elim y (s ∘ c))))
      (hm : m ≤ (Ideal.span (Set.range c)).height) :
      m + 2 ≤ (Ideal.span (Set.range (Sum.elim y (s ∘ c)))).height := by
    refine (add_le_add hm (two_le_height (hqx 0) (hqx 1) (h.ne_zero 0) fun _ => h.dvd)).trans
      ((Height.height_add_height_ker_le hqs.surjective _).trans (Ideal.height_mono ?_))
    refine le_trans ?_ (sup_le le_rfl (hq.trans (Ideal.span_le.2 (Set.range_subset_iff.2 hy))))
    rw [← Ideal.comap_map_of_surjective' q hqs.surjective]
    refine Ideal.comap_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    rw [← hqs (c i)]
    exact Ideal.mem_map_of_mem q (Ideal.subset_span ⟨.inr i, rfl⟩)
  refine .inr ⟨_, _, hc, f, hf, fun i => And.imp (hI _) (hI _) ?_, fun k => ⟨hxa k, hxb k⟩,
    height hxa (one_le_height Ideal.mem_span_range_self hi₀), height hxb (two_le_height_span (hb ha))⟩
  rcases i with k | i
  · fin_cases k <;> simp [hx]
  · simpa [s] using h0 i

end MainClauses.AnabelianReciprocity.Tower.Metabelian
