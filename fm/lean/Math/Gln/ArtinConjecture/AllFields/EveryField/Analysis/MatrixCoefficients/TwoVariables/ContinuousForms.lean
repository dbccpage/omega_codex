import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.DiagonalMeasure
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Purity
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Diag
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.C.Rec (Pole)
open scoped MC Vec.CoefficientExtension₂
open MC (𝕆)
open Two.Aux
open scoped PowerSeries EF.Op.Weak
variable {p N e : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯 : Torus K) (F : Model 𝔈 K)
  {R B : Type} [CommRing R] [IsCNL R] [PComplete p R] [Ring B]
  {G κ : Type} [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G] (U : OpenSubgroup G)

scoped instance completeNoetherianLocal_powerSeries : IsCNL R⟦X⟧ := {}

theorem mem_pow {x : 𝕆 R} : x ∈ maximalIdeal _ ^ e ↔ ∀ k, x.coeff k ∈ maximalIdeal R ^ e := by rw [MC.𝕆.maximalIdeal_eq, ← Ideal.map_pow, MC.𝕆.mem_map_iff]

def cf (q : G ⧸ U.toSubgroup) : Iwasawa R G →ₗ[R] R := ⟨⟨fun x => (proj U x).coeff q, fun _ _ => rfl⟩, fun _ _ => rfl⟩
omit [IsCNL R] in
theorem cf_apply (q) (x : Iwasawa R G) : cf U q x = (proj U x).coeff q := rfl
def coO (k : ℤ) : 𝕆 R →ₗ[R] R := (MC.𝕆.isLinear_coeff k).mk' _
def coA (g : G) (k : ℤ) : MC.𝔸 R G →ₗ[R] R := coO k ∘ₗ (cf U g).restrictScalars R

variable (R) in
include hG in
theorem coeff_small (e : ℕ) : ∃ k : ℕ, ∀ x ∈ maximalIdeal (Iwasawa R G) ^ k, ∀ q, cf U q x ∈ maximalIdeal R ^ e := by
  obtain ⟨k, h⟩ := Iwasawa.exists_pow_le (PComplete.mem_maximalIdeal p R) U
  refine ⟨k * e, fun x m => coeff_mem_of_mem_map ?_⟩
  rw [Ideal.map_pow]; refine Ideal.pow_right_mono h e ?_
  rw [← Ideal.map_pow, ← pow_mul, ← Iwasawa.maximalIdeal_eq]; exact Ideal.mem_map_of_mem _ m

theorem riemann [Fintype (G ⧸ U.toSubgroup)] (a : Iwasawa R G) : proj U (a - ∑ q, cf U q a • of R q.out) = 0 := by
  ext q; simp [cf_apply, Finsupp.single_apply]

include hG in
theorem small_inc (l : MC.𝔸 R G →ₗ[𝕆 R] 𝕆 R) (h : ∀ a, proj U a = 0 → l a ∈ maximalIdeal _ ^ e) (k) :
    ∃ j : ℕ, ∀ a ∈ maximalIdeal (MC.𝕀 R G) ^ j, coO k (l (MC.inc R G a)) ∈ maximalIdeal R ^ e := by
  have le : maximalIdeal R⟦X⟧ ≤ (maximalIdeal R).map PowerSeries.C ⊔ .span {.X} := fun s m => s.eq_X_mul_shift_add_const ▸
    add_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ⟨_, rfl⟩)) (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (mt PowerSeries.isUnit_iff_constantCoeff.2 m)))
  have (x : 𝕆 R) : ∀ᶠ n : ℕ in atTop, ∀ s ∈ maximalIdeal R⟦X⟧ ^ n, coO k (MC.𝕆.of R s * x) ∈ maximalIdeal R ^ e := by
    obtain ⟨b, hb⟩ := MC.BoundaryRing₂.tends x e
    filter_upwards [eventually_ge_atTop (e + ((k - b).toNat + 1))] with n l s m
    obtain ⟨u, i, _, j, rfl⟩ := Submodule.mem_sup.1 (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_right_mono le _ (Ideal.pow_le_pow_right l m)))
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at j
    obtain ⟨s, rfl⟩ := j
    rw [map_add, add_mul, map_add, (MC.𝕆.of R).map_mul, map_pow, mul_rotate]
    refine add_mem (MC.𝕆.mem_map_iff.1 (Ideal.mul_mem_right _ _ ?_) k) (Set.mem_of_eq_of_mem (MC.BoundaryRing₂.coeff_shift ..) ?_)
    · have := Ideal.mem_map_of_mem (MC.𝕆.of R) i
      rwa [← Ideal.map_pow, Ideal.map_map] at this
    · have := MC.𝕆.coeff_mul (x := MC.𝕆.of R s) (a := 0) (fun k l => by simp [MC.𝕆.coeff_of, l.not_ge]) hb (k - ((k - b).toNat + 1 : ℕ))
      rwa [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_zero] at this
  let _ := Fintype.ofFinite (G ⧸ U.toSubgroup)
  obtain ⟨n, H⟩ := (eventually_all.2 fun q : G ⧸ U.toSubgroup => this (l (of _ q.out))).exists
  refine (coeff_small R⟦X⟧ U n).imp fun j c a m => ?_
  have : coO k _ ∈ _ := mem_pow.1 (h _ (riemann U (MC.inc R G a))) k
  rw [map_sub, map_sub, map_sum, map_sum] at this
  refine (Submodule.sub_mem_iff_left _ (sum_mem fun q _ => ?_)).1 this
  rw [l.map_smul, cf_apply, MC.inc, coeff_proj_mapCoeff]; exact H q _ (c a m q)

def Small (L : MC.𝕀 R G → R) : Prop := ∀ e : ℕ, ∃ j : ℕ, ∀ a ∈ maximalIdeal (MC.𝕀 R G) ^ j, L a ∈ maximalIdeal R ^ e

variable (R) in
def mono (i : ℕ) (c : G) : MC.𝕀 R G := algebraMap R⟦X⟧ _ (.X ^ i) * of _ c

include hG in
theorem mono_mem {i j : ℕ} (l : j ≤ i) (c : G) : mono R i c ∈ maximalIdeal _ ^ j := by
  rw [mono, map_pow]; exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right l (Ideal.pow_mem_pow (map_nonunit _ _ (by simp [PowerSeries.isUnit_iff_constantCoeff])) _))

include hG in
theorem exists_iwasawa {O A : Type} [CommRing O] [CommRing A] (z : (G → O) →+ A) : ∃ y : Iwasawa A G, ∀ U q, cf U q y = z fun c => if ↑c = q then 1 else 0 := by
  let _ (U : OpenSubgroup G) := Fintype.ofFinite (G ⧸ U.toSubgroup)
  let y (U : OpenSubgroup G) := ∑ q : G ⧸ U.toSubgroup, (z fun c => if ↑c = q then 1 else 0) • of A q.out
  have k {U V} (l : U ≤ V) (r) : cf V r (y U) = z fun c => if ↑c = r then 1 else 0 := by
    trans z (∑ q : G ⧸ U.toSubgroup, fun c => if ↑c = q then if ↑q.out = r then 1 else 0 else 0)
    · rw [map_sum, map_sum]; refine Fintype.sum_congr _ _ fun q => ?_
      by_cases h : ↑q.out = r <;> simp [cf_apply, h, ← Pi.zero_def]
    · refine congrArg z (funext fun c => ?_)
      rw [Finset.sum_apply, Fintype.sum_ite_eq, show ((c : G ⧸ U.toSubgroup).out : G ⧸ V.toSubgroup) = c from QuotientGroup.eq.2 (l (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))]
  clear_value y
  simp only [cf_apply] at k ⊢
  refine ⟨.mk (fun U => proj U (y U)) fun U V l => ?_, fun U q => ?_⟩
  · rw [transition_proj]; ext q; rw [k l, k le_rfl]
  · rw [proj_mk, k le_rfl]

structure IsContinuousForm₂ (L : Two 𝒯.E R →ₗ[R] R) : Prop where
  nil : ∀ e : ℕ, ∃ k : ℕ, ∀ x ∈ (diagonalIdeal 𝒯.E R).map (Two.of 𝒯.E R) ^ k, L x ∈ maximalIdeal R ^ e
  small : ∀ x, Small fun a => L (Two.of 𝒯.E R a * x)

theorem exists_sum {x : κ → 𝒯.E.𝔸 R} (null : Tendsto x cofinite (𝓝 0)) (y : κ → MC.𝕀 R 𝒯.G) : ∃ θ, ∀ L, IsContinuousForm₂ 𝒯 L → ∀ e : ℕ, ∃ s : Finset κ,
    (∀ α ∉ s, ∀ a, L (Two.of _ _ a * (maps 𝒯 R).here (x α)) ∈ maximalIdeal R ^ e) ∧ L θ - ∑ α ∈ s, L (Two.of _ _ (y α) * (maps 𝒯 R).here (x α)) ∈ maximalIdeal R ^ e := by
  obtain ⟨t, ht⟩ : ∃ t : MC.𝕀 R 𝒯.G, mapCoeff _ PowerSeries.C (𝒯.E.T R) = t := ⟨_, rfl⟩
  have tm : t ∈ maximalIdeal _ := by rw [← ht, Edge.T, map_sub, map_one, mapCoeff_of]; exact of_mem _ _
  have : IsAdicComplete (.span {t}) (MC.𝕀 R 𝒯.G) := isAdicComplete_of_le ((Ideal.span_singleton_le_iff_mem _).2 tm) (Ideal.fg_of_isNoetherianRing _)
  obtain ⟨ι, hι⟩ := Bdry.exists_lift (I := 𝒯.E.I R) (T := 𝒯.E.T R) (Bdry.ideal (diagonalIdeal 𝒯.E R) t) ((algebraMap (MC.𝕀 R 𝒯.G) _).comp (mapCoeff _ PowerSeries.C))
    (by rw [← Ideal.map_map, map_I]; rfl) (by rw [RingHom.comp_apply, ht]; exact Bdry.isUnit_T _ _)
  obtain ⟨φ, hφ⟩ := Bdry.exists_lift (I := diagonalIdeal 𝒯.E R) (T := t) _ (Two.of 𝒯.E R) le_rfl (by rw [← ht, ← (maps 𝒯 R).here_of]; exact (Bdry.isUnit_T _ _).map _)
  have eq : (maps 𝒯 R).here = φ.comp ι := Bdry.hom_ext ((diagonalIdeal 𝒯.E R).map (Two.of 𝒯.E R)) (fun a m => here_le 𝒯 R (Ideal.mem_map_of_mem _ m)) fun a => by
    rw [RingHom.comp_apply, hι, RingHom.comp_apply, hφ, Two.Maps.here_of]
  replace eq (a x) : Two.of _ _ a * (maps 𝒯 R).here x = φ (a • ι x) := by rw [Algebra.smul_def, map_mul, hφ, eq]; rfl
  have n := EF.Op.Weak.hasBasis_zero.tendsto_right_iff.1 (((EF.Op.Weak.continuous_of_extends (F := ι) (f := mapCoeff _ PowerSeries.C) ⟨hι, Ideal.le_comap_of_map_le (map_I _ _).le⟩
    (Ideal.le_radical (Ideal.mem_sup_left (Ideal.subset_span ht)))).tendsto' 0 0 ι.map_zero).comp null)
  obtain ⟨θ, h⟩ := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (f := fun α => y α • ι (x α))
    (EF.Op.Weak.hasBasis_zero.tendsto_right_iff.2 fun i h => (n i h).mono fun _ => Submodule.smul_mem _ _)
  refine ⟨φ θ, fun L c e => ?_⟩
  obtain ⟨⟨k, u⟩, j, v⟩ := And.intro (c.nil e) (c.small 1 e)
  have sm (z) (m : z ∈ EF.Op.Weak.weakNeighbourhood _ t k j) : L (φ z) ∈ maximalIdeal R ^ e := by
    obtain ⟨r, m⟩ := EF.Op.Weak.mem_nbd_iff_exists_sub_mem_pow.1 m
    have := u _ (map_mem_pow φ (Ideal.map_le_iff_le_comap.2 fun a m => by rw [Ideal.mem_comap, Ideal.mem_comap, hφ]; exact Ideal.mem_map_of_mem _ m) m)
    rw [map_sub, map_sub, hφ, ← mul_one (Two.of _ _ _)] at this
    exact (Submodule.sub_mem_iff_left _ (v _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow tm j)))).1 this
  obtain ⟨s, a, b⟩ := ((eventually_ge_atTop (eventually_cofinite.1 (n (k, j) trivial)).toFinset).and (EF.Op.Weak.tendsto_iff.1 h k j)).exists
  simp only [eq, ← map_sum, ← map_sub]
  exact ⟨s, fun α m r => sm _ (Submodule.smul_mem _ _ (by_contra fun n => m (a ((Set.Finite.mem_toFinset _).2 n)))), sm _ b⟩

variable [Algebra (Z2 p) R]

theorem lin_small {V : Type} [AddCommGroup V] (z : V →+ R) (v : V) : z (p ^ e • v) ∈ maximalIdeal R ^ e := by
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_pow]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p R) e)

theorem small_of_dvd (z : B →+ R) {a b : B} (h : (p : B) ^ e ∣ a - b) : Ideal.Quotient.mk (maximalIdeal R ^ e) (z a) = z b := h.elim fun c k => by
  rw [Ideal.Quotient.eq, ← map_sub, k, ← Nat.cast_pow, ← nsmul_eq_mul]; exact lin_small z c

variable [IsAddTorsionFree R]

variable (p R) in
theorem faithful (e : ℕ) : ∃ k ≥ e, ∀ z : Z2 p, algebraMap _ R z ∈ maximalIdeal R ^ k → (p : Z2 p) ^ e ∣ z := by
  obtain ⟨k, h⟩ := not_forall.1 fun h => (smul_ne_zero (pow_ne_zero e (Fact.out : p.Prime).ne_zero) one_ne_zero) (EF.Op.LocalMeasure.eq_of_sub (maximalIdeal R) h)
  exact ⟨k ⊔ e, le_sup_right, fun z m => (ValuationRing.dvd_total _ _).resolve_right fun d =>
    h (by simpa using Ideal.mem_of_dvd _ (map_dvd (algebraMap (Z2 p) R) d) (Ideal.pow_le_pow_right le_sup_left m))⟩

theorem exists_meas (z : ℕ → (G → Z2 p) →ₗ[Z2 p] R) : ∃ y, ∀ L : MC.𝕀 R G →ₗ[R] R, Small L → ∀ w : ℕ → G → Z2 p, (∀ i c, L (mono R i c) = algebraMap _ R (w i c)) →
    ∀ e : ℕ, ∀ᶠ j in atTop, Ideal.Quotient.mk (maximalIdeal R ^ e) (L y) = ∑ i ∈ .range j, Ideal.Quotient.mk _ (z i (w i)) := by
  obtain ⟨y, hy⟩ := exists_iwasawa (.mk' (fun w => PowerSeries.mk (z · w)) fun _ _ => by ext; simp)
  refine ⟨y, fun L sm w hw e => ?_⟩
  obtain ⟨k, le, fa⟩ := faithful p R e
  obtain ⟨n, sm⟩ := sm k
  obtain ⟨U, hU⟩ := cont_univ R⟦X⟧ G n
  replace hU (a) (h : proj U a = 0) := sm a (((Iwasawa.ker_proj U).trans_le (augIdeal_le.2 hU)) h)
  have eq {a b} (h : L (a - b) ∈ maximalIdeal R ^ k) := Ideal.Quotient.eq.2 (Ideal.pow_le_pow_right le (L.map_sub a b ▸ h))
  let _ := Fintype.ofFinite (G ⧸ U.toSubgroup)
  filter_upwards [eventually_ge_atTop n] with j l
  have tr (s : R⟦X⟧) (c : G) := @eq (s • of _ c) (∑ i ∈ .range j, s.coeff i • mono R i c) <| sm _ <| by
    obtain ⟨t, h⟩ : .X ^ j ∣ s - ∑ i ∈ .range j, s.coeff i • PowerSeries.X ^ i := PowerSeries.X_pow_dvd_iff.2 fun m l => by simp [PowerSeries.coeff_X_pow, l]
    simp only [mono, ← Algebra.smul_def, ← smul_assoc]
    rw [← Finset.sum_smul, ← sub_smul, h, mul_comm, mul_smul, Algebra.smul_def, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (mono_mem l c)
  simp only [eq (hU _ (riemann U y)), map_sum, tr]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Eq.trans ?_
    (small_of_dvd (p := p) (z i).toAddMonoidHom (a := ∑ q : G ⧸ U.toSubgroup, w i q.out • fun c : G => if ↑c = q then 1 else 0) (pi_dvd_iff.2 fun c => fa _ ?_)))
  · simp only [map_sum, LinearMap.toAddMonoidHom_coe, LinearMap.map_smul, hw, hy, AddMonoidHom.mk'_apply, PowerSeries.coeff_mk]
    simp only [smul_eq_mul, Algebra.smul_def (w i _), mul_comm]
  · simpa [hw] using hU (mono R i (c : G ⧸ U.toSubgroup).out - mono R i c) (by simp only [mono, map_sub, map_mul, proj_of, QuotientGroup.out_eq', sub_self])

theorem exists_rep {x : κ → 𝒯.E.𝔸 R} (null : Tendsto x cofinite (𝓝 0)) (z : ℕ → (κ → 𝒯.G → Z2 p) →ₗ[Z2 p] R) : ∃ θ, ∀ L, IsContinuousForm₂ 𝒯 L → ∀ w : ℕ → κ → 𝒯.G → Z2 p,
    (∀ α i c, L (Two.of _ _ (mono R i c) * (maps 𝒯 R).here (x α)) = algebraMap _ R (w i α c)) →
    ∀ e : ℕ, ∀ᶠ j in atTop, Ideal.Quotient.mk (maximalIdeal R ^ e) (L θ) = ∑ i ∈ .range j, Ideal.Quotient.mk _ (z i (w i)) := by
  choose y hy using fun α => exists_meas fun i => z i ∘ₗ .single _ (fun _ => 𝒯.G → Z2 p) α
  refine (exists_sum 𝒯 null y).imp fun θ h L c w hw e => ?_
  obtain ⟨k, le, fa⟩ := faithful p R e
  obtain ⟨s, a, b⟩ := h L c k
  filter_upwards [s.eventually_all.2 fun α _ => hy α (L ∘ₗ .mulRight R ((maps 𝒯 R).here (x α)) ∘ₗ (AlgHom.mk (Two.of 𝒯.E R) (of_const 𝒯)).toLinearMap) (c.small _) _ (hw α) e] with j H
  rw [Ideal.Quotient.eq.2 (Ideal.pow_le_pow_right le b), map_sum]
  refine ((Finset.sum_congr rfl H).trans Finset.sum_comm).trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [LinearMap.comp_apply, ← map_sum]
  refine small_of_dvd (p := p) (z i).toAddMonoidHom (pi_dvd_iff.2 fun α => pi_dvd_iff.2 fun c => fa _ ?_)
  by_cases m : α ∈ s <;> simp [m, ← hw, a]

end ArtinAllFields.EF.An.Diag
