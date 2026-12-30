import Gln.ArtinConjecture.AllFields.EveryField.Operators.SemilocalMeasure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] {Λ Λ' A A' ι : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CommRing A] [Algebra Λ A]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [CommRing A'] [Algebra Λ' A'] {φ₀ : Λ →+* Λ'} [IsLocalHom φ₀] {φ : A →+* A'}
  [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ] [IsAdicComplete (maximalIdeal Λ') Λ'] [ArtinSoluble.PComplete p Λ'] [Algebra (Witt p) Λ']
  {x x' : ι → A} {y y' : A}

theorem familySum_congr (h : FSum Λ x y) (e : ∀ i, x i = x' i) : FSum Λ x' y := funext e ▸ h

theorem fsum_map_semilinear (f : A →ₛₗ[φ₀] A') (h : FSum Λ x y) : FSum Λ' (fun i => f (x i)) (f y) := by
  obtain ⟨_, ⟨s, rfl⟩, h⟩ := h
  refine ⟨.span _ (f '' s), Submodule.fg_span (Set.toFinite _), fun n => (h n).mono fun _ m => ?_⟩
  rw [← map_sum, ← map_sub]
  refine Submodule.smul_induction_on m (fun r a z b => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
  rw [f.map_smulₛₗ]
  exact Submodule.smul_mem_smul (Ideal.le_comap_pow φ₀ n (Ideal.pow_right_mono (map_nonunit φ₀) n a)) (Submodule.image_span_subset_span f _ ⟨z, b, rfl⟩)

theorem familySum_map (comm : ∀ x, φ (algebraMap Λ A x) = algebraMap Λ' A' (φ₀ x)) (h : FSum Λ x y) : FSum Λ' (fun i => φ (x i)) (φ y) :=
  fsum_map_semilinear (φ₀ := φ₀) ⟨⟨φ, map_add φ⟩, by simp [Algebra.smul_def, comm]⟩ h

theorem familySum_mul_left (h : FSum Λ x y) (a : A) : FSum Λ (fun i => a * x i) (a * y) := fsum_map_semilinear (LinearMap.mulLeft Λ a) h

theorem familySum_add : FSum Λ x y → FSum Λ x' y' → FSum Λ (fun i => x i + x' i) (y + y') := fun ⟨_, f, h⟩ ⟨_, g, k⟩ => ⟨_, f.sup g, fun n => by
  filter_upwards [h n, k n] with s a b
  rw [Finset.sum_add_distrib, add_sub_add_comm, Submodule.smul_sup]; exact Submodule.add_mem_sup a b⟩

theorem familySum_finset_sum {J : Type} {x : J → ι → A} {y : J → A} (h : ∀ j, FSum Λ (x j) (y j)) (s : Finset J) : FSum Λ (fun i => ∑ j ∈ s, x j i) (∑ j ∈ s, y j) := by
  induction s using Finset.induction with
  | empty => exact ⟨⊥, Submodule.fg_bot, by simp⟩
  | insert j s n ih => simpa only [Finset.sum_insert n] using familySum_add (h j) ih

theorem familySum_unique (h : FSum Λ x y) (k : FSum Λ x y') : y = y' := by
  obtain ⟨B, f, h⟩ := familySum_add h (familySum_mul_left k (-1))
  simp only [neg_one_mul, ← sub_eq_add_neg, sub_self, Finset.sum_const_zero, sub_zero, eventually_const] at h
  have := Module.Finite.iff_fg.2 f
  exact sub_eq_zero.1 (congrArg Subtype.val (IsHausdorff.haus (I := maximalIdeal Λ) (M := B) inferInstance ⟨_, Submodule.smul_le_right (h 0)⟩
    fun n => SModEq.zero.2 ((Submodule.mem_smul_top_iff _ _ _).2 (h n))))

variable [Fact (7 ≤ p)] {N : ℕ} [NeZero N] {𝔈 : Curve p} {L : PField p} [FiniteDimensional ℚ_[p] L] (F : Model 𝔈 L) (s : Bool) {𝔟 : Bd Λ A L} {𝔟' : Bd Λ' A' L}
  {χ : Lˣ →* Aˣ} {χ' : Lˣ →* A'ˣ} {U : Set (GL (Fin N) L)}

set_option maxHeartbeats 600000 in
variable (N 𝔟) in
theorem bd_univ [Nontrivial A] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site L E} (u : S.IsUniv) :
    ∃ (Φ : E.𝔸 (Witt p) →+* A) (f : Iwasawa (Witt p) G →+* Λ), (∀ x, Φ (algebraMap _ _ x) = algebraMap _ _ (f x)) ∧
      (∀ w : Witt p, f (algebraMap _ _ w) = algebraMap _ _ w) ∧ (∀ g, f (Iwasawa.of _ g) - 1 ∈ maximalIdeal Λ) ∧
      (∀ u : Lˣ, ‖u.val‖ = 1 → algebraMap _ A (f (Iwasawa.of _ (S.π u))) = 𝔟.char u) ∧ (∃ e : ℕ, ∀ x ∈ E.𝕀 (Witt p) ^ e, Φ x = 0) ∧
      ∀ α, ∀ U ⊆ cpt L N, Φ (meas F s S (Witt p) α U) = 𝔟.φ (meas F s 𝔟.S 𝔟.Λ₀ α U) := by
  obtain ⟨φ, h, k⟩ := u.exists_hom 𝔟.S
  obtain ⟨e, nil⟩ := 𝔟.nil
  let j := algebraMap (Witt p) 𝔟.Λ₀
  refine ⟨𝔟.φ.comp (Edge.map h j), 𝔟.φ₀.comp ((Iwasawa.push _ φ).toRingHom.comp (Iwasawa.mapCoeff G j)), fun x => by simp [𝔟.φ_eq],
    fun w => by simp [j, 𝔟.φ₀_witt], fun g => ?_, fun u n => by simp [k u n, Bd.char, 𝔟.φ_eq], ⟨e, fun x m => nil ((Edge.extends_map j h).mem_pow m)⟩,
    fun α U le => congrArg 𝔟.φ (meas_map F s S _ 𝔟.S h j k (WittRing.alg_alg _) (fun g m => k _ (le m).2) α)⟩
  have : Ideal.span {𝔟.E.T 𝔟.Λ₀} ⊔ 𝔟.E.I 𝔟.Λ₀ ≤ (maximalIdeal Λ).comap 𝔟.φ₀ := sup_le ((Ideal.span_singleton_le_iff_mem _).2 𝔟.small) fun x m u =>
    ((u.map (algebraMap Λ A)).pow e).ne_zero (by rw [← 𝔟.φ_eq, ← map_pow]; exact nil (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ m) e))
  have sub {R : Type} [CommRing R] (f : R →+* Λ) (x : R) (m : x - 1 ∈ (maximalIdeal Λ).comap f) : f x - 1 ∈ maximalIdeal Λ := by simpa using m
  simpa using sub 𝔟.φ₀ (Iwasawa.of 𝔟.Λ₀ (φ g)) (this (𝔟.E.of_sub_one_mem_sup 𝔟.Λ₀ (h.mem g (u.D_eq.ge trivial))))

variable (𝔟 χ) in
def bm (α : C.Rec.Pole p (F.Idx N)) (U : Set (GL (Fin N) L)) : A := 𝔟.mu F s χ (U.indicator fun _ => 1) α

variable (𝔟) in
theorem bd_dist (α) : IsDist .univ (𝔟.φ ∘ meas (N := N) F s 𝔟.S 𝔟.Λ₀ α) := ((LocalMeasure.spec N F s 𝔟.S 𝔟.Λ₀).dist α).map 𝔟.φ.toAddMonoidHom

theorem boundaryMeasure_eq_of_char_eq (h : ∀ g ∈ U, χ g.det = 𝔟.char g.det) (α) : bm F s 𝔟 χ α U = 𝔟.φ (meas F s 𝔟.S 𝔟.Λ₀ α U) := by
  refine .trans (congrArg (Cx.integ (𝔟.φ ∘ meas F s 𝔟.S 𝔟.Λ₀ α)) (funext fun g => ?_)) ((integ_ite (bd_dist F s 𝔟 α).empty U (1 : A)).trans (mul_one _))
  by_cases m : g ∈ U <;> simp [m, h]

theorem isDist_boundaryMeasure (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u) (α) : IsDist .univ (bm (N := N) F s 𝔟 χ α) := fun U V a b d => by
  have sm : IsLocallyConstant fun g : GL (Fin N) L => (𝔟.char g.det / χ g.det).val := (IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨(· * g⁻¹) ⁻¹' cpt L N, RationalInterpolation.isClopen_cpt.2.preimage (continuous_mul_const g⁻¹), by simpa using RationalInterpolation.one_mem_cpt, fun x m =>
      congrArg Units.val (div_eq_div_iff_div_eq_div.1 (by simpa only [← div_eq_mul_inv, map_div] using (hχ _ m.2).symm))⟩
  refine .trans (congrArg (Cx.integ (𝔟.φ ∘ meas F s 𝔟.S 𝔟.Λ₀ α)) (funext fun g => ?_)) (integ_add (bd_dist F s 𝔟 α) ((IsSch.ite a (1 : A)).smul sm) ((IsSch.ite b (1 : A)).smul sm))
  rw [Set.indicator_union_of_disjoint d, smul_add]

variable (comm : ∀ x, φ (algebraMap Λ A x) = algebraMap Λ' A' (φ₀ x)) (witt : ∀ w : Witt p, φ₀ (algebraMap _ _ w) = algebraMap _ _ w)
include comm witt

theorem meas_eq (e : ∀ u : Lˣ, ‖u.val‖ = 1 → φ (𝔟.char u) = 𝔟'.char u) (le : U ⊆ cpt L N) (α) :
    φ (𝔟.φ (meas F s 𝔟.S 𝔟.Λ₀ α U)) = 𝔟'.φ (meas F s 𝔟'.S 𝔟'.Λ₀ α U) := by
  nontriviality A'
  have := φ.domain_nontrivial
  obtain ⟨G, _, _, _, E, S, u⟩ := exists_isUniv L
  obtain ⟨Φ, f, a, w, -, c, ⟨n, z⟩, m⟩ := bd_univ N F s 𝔟 u
  obtain ⟨Φ', f', a', w', o, c', ⟨n', z'⟩, m'⟩ := bd_univ N F s 𝔟' u
  rw [← m α U le, ← m' α U le]
  generalize meas F s S (Witt p) α U = x
  have key (x : Iwasawa (Witt p) G) : φ (Φ (algebraMap _ _ x)) = Φ' (algebraMap _ _ x) := by
    obtain ⟨B, _, _, q, su, k⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (q : Λ' →+* B), Surjective q ∧ ∀ a b, q a = q b ↔ algebraMap _ A' a = algebraMap _ _ b :=
      ⟨(algebraMap Λ' A').range, inferInstance, inferInstance, _, RingHom.rangeRestrict_surjective _, fun _ _ => Subtype.ext_iff⟩
    have := IsLocalRing.of_surjective' q su
    have := isNoetherianRing_of_surjective _ _ q su
    have := IsLocalHom.of_surjective q su
    have : q.comp f' = q.comp (φ₀.comp f) := Iwasawa.ringHom_ext' (p := p) (maximalIdeal B) (map_natCast q p ▸ map_nonunit q _ (PComplete.mem_maximalIdeal p Λ'))
      (fun g => by simpa only [map_sub, map_one, RingHom.comp_apply] using map_nonunit q _ (o g)) (by simp [w, w', witt]) fun g => by
        obtain ⟨u, h, rfl⟩ := u.exists_unit g
        simp only [RingHom.comp_apply, k, ← comm, c u h, c' u h, e u h]
    rw [a, a', comm, ← k]; exact RingHom.congr_fun this.symm x
  have inv : φ (Φ (Bdry.inv _ _)) = Φ' (Bdry.inv _ _) := inv_unique (x := Φ' (algebraMap _ _ (E.T (Witt p))))
    (by rw [← key, ← map_mul, ← map_mul, Bdry.T_mul_inv, map_one, map_one]) (by rw [← map_mul, Bdry.T_mul_inv, map_one])
  obtain ⟨r, j, h⟩ := x.approx (n ⊔ n')
  have i := z _ (Ideal.pow_le_pow_right le_sup_left h)
  have i' := z' _ (Ideal.pow_le_pow_right le_sup_right h)
  rw [map_sub, sub_eq_zero] at i i'
  simp only [i, i', map_mul, map_pow, key, inv]

theorem map_boundaryMeasure (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u) (hχ' : ∀ u : Lˣ, ‖u.val‖ = 1 → χ' u = 𝔟'.char u) (e : ∀ u, φ (χ u) = χ' u) (t : IsTest .univ U) (α) :
    φ (bm F s 𝔟 χ α U) = bm F s 𝔟' χ' α U := by
  refine LocalMeasure.eq_of_pre (m := fun U => φ (bm F s 𝔟 χ α U)) RationalInterpolation.isClopen_cpt.2 RationalInterpolation.one_mem_cpt ((isDist_boundaryMeasure F s hχ α).map φ.toAddMonoidHom) (isDist_boundaryMeasure F s hχ' α) t
    fun g W _ w => ?_
  have k (β) : φ (bm F s 𝔟 χ β W) = bm F s 𝔟' χ' β W := by
    rw [boundaryMeasure_eq_of_char_eq F s fun _ m => hχ _ (w.3 m).2, boundaryMeasure_eq_of_char_eq F s fun _ m => hχ' _ (w.3 m).2]
    exact meas_eq F s comm witt (fun u h => by rw [← hχ u h, ← hχ' u h, e]) w.3 β
  have cc : IsCc (W.indicator fun _ => (1 : A)) := ⟨(IsSch.ite w (1 : A)).1, (IsSch.ite w (1 : A)).2⟩
  have cc' : IsCc (W.indicator fun _ => (1 : A')) := ⟨(IsSch.ite w (1 : A')).1, (IsSch.ite w (1 : A')).2⟩
  have := familySum_unique (𝔟'.mu_act F s hχ' cc' g 1 α) (familySum_congr (familySum_map comm (𝔟.mu_act F s hχ cc g 1 α)) fun β => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, comm, witt]; exact congrArg _ (k β))
  rw [φ.map_mul, ← map_inv χ, e, map_inv χ', Units.mul_right_inj] at this
  exact this.symm

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
