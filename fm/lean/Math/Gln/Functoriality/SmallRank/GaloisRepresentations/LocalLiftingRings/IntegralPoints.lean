import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing Polynomial

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

theorem integral_of_norm {β : Ql l} (h : ‖β‖ ≤ 1) : IsIntegral (OE E) β := by
  have hi : IsIntegral ℚ_[l] β := Algebra.IsIntegral.isIntegral β
  have h1 := (spectralValue_le_one_iff (minpoly.monic hi)).1 h
  have h2 : (↑((minpoly ℚ_[l] β).map (algebraMap _ (Ql l))).coeffs : Set (Ql l)) ⊆ OE E := by
    intro c hc
    obtain ⟨k, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_map]
    exact mem_coefficientRing_iff.2 ⟨E.algebraMap_mem _, (PadicAlgCl.norm_extends l _).le.trans (h1 k)⟩
  refine ⟨toSubring _ _ h2, (monic_toSubring _ _ h2).2 ((minpoly.monic hi).map _), ?_⟩
  rw [eval₂_eq_eval_map]
  erw [map_toSubring]
  rw [eval_map_algebraMap, minpoly.aeval]

theorem pt_lt {R : Type} [CommRing R] [IsLocalRing R] [Algebra (OE E) R] (x : R →ₐ[OE E] Ql l)
    {r : R} (hr : r ∈ maximalIdeal R) : ‖x r‖ < 1 := by
  by_contra h
  have h0 : x r ≠ 0 := fun e => h (by simp [e])
  obtain ⟨p, hp, h1⟩ := integral_of_norm (E := E) (β := (x r)⁻¹) (by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 h))
  letI := invertibleOfNonzero (inv_ne_zero h0)
  rw [← eval₂_reverse_eq_zero_iff, invOf_eq_inv, inv_inv, ← aeval_def, aeval_algHom_apply,
    ← X_mul_divX_add p.reverse, coeff_zero_reverse, hp.leadingCoeff] at h1
  have h2 : IsUnit (aeval r (X * p.reverse.divX + C 1)) := by
    rw [← notMem_maximalIdeal]
    intro h3
    have := sub_mem h3 (Ideal.mul_mem_right (aeval r p.reverse.divX) _ hr)
    simp at this
  exact (h2.map x).ne_zero h1

theorem pt_le (R : CompleteNoetherianLocalAlgebra E) (x : R.R →ₐ[OE E] Ql l) (r : R.R) : ‖x r‖ ≤ 1 := by
  obtain ⟨o, ho⟩ := R.res r
  have h := IsUltrametricDist.norm_add_le_max (x (r - algebraMap _ _ o)) (x (algebraMap _ _ o))
  rw [← map_add, sub_add_cancel, x.commutes] at h
  exact h.trans (max_le (pt_lt x ho).le (nle o))

theorem pt_pow (R : CompleteNoetherianLocalAlgebra E) (x : R.R →ₐ[OE E] Ql l) :
    ∃ c < (1 : ℝ), 0 ≤ c ∧ ∀ N : ℕ, ∀ r ∈ maximalIdeal R.R ^ N, ‖x r‖ ≤ c ^ N := by
  obtain ⟨s, hs⟩ := (maximalIdeal R.R).fg_of_isNoetherianRing
  obtain ⟨c, h1, h0, hc⟩ : ∃ c < (1 : ℝ), 0 ≤ c ∧ ∀ y ∈ s, ‖x y‖ ≤ c := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, one_pos, le_rfl, by simp⟩
    · obtain ⟨y, hy, h⟩ := s.exists_max_image (fun y => ‖x y‖) hne
      exact ⟨_, pt_lt x (hs ▸ Ideal.subset_span hy), norm_nonneg _, h⟩
  have hadd : ∀ (d : ℝ) a b, ‖x a‖ ≤ d → ‖x b‖ ≤ d → ‖x (a + b)‖ ≤ d := fun d a b ha hb => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  have h2 : ∀ r ∈ maximalIdeal R.R, ‖x r‖ ≤ c := fun r hr => by
    rw [← hs] at hr
    induction hr using Submodule.span_induction with
    | mem y hy => exact hc y hy
    | zero => simpa
    | add a b _ _ ha hb => exact hadd _ _ _ ha hb
    | smul a b _ hb =>
      rw [smul_eq_mul, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pt_le R x a)).trans hb
  refine ⟨c, h1, h0, fun N => ?_⟩
  induction N with
  | zero => exact fun r _ => by simpa using pt_le R x r
  | succ N ih =>
    intro r hr
    rw [pow_succ] at hr ⊢
    refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) (hadd _)
    rw [map_mul, norm_mul]
    exact mul_le_mul (ih a ha) (h2 b hb) (norm_nonneg _) (pow_nonneg h0 _)

theorem push_val {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Rep n A) (g : G) (i j) :
    (push f ρ g).val i j = f ((ρ g).val i j) := rfl
theorem map_inj {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin n) f) := fun a b h => by
  ext i j
  exact hf (congrArg (fun u : GL (Fin n) B => u.val i j) h)
theorem IsHom.push {H : Subgroup G} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {ρ : Rep n A} (h : IsHom H ρ) : IsHom H (push f ρ) := fun a ha b hb => by
  simp only [LocalLiftingRing.push, h a ha b hb, map_mul]
theorem IsHom.of_push {H : Subgroup G} {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Injective f) {ρ : Rep n A} {σ : Rep n B} (h : IsHom H σ)
    (e : ∀ g ∈ H, LocalLiftingRing.push f ρ g = σ g) : IsHom H ρ := fun a ha b hb => map_inj hf (by
  rw [map_mul]
  exact (e _ (H.mul_mem ha hb)).trans (by rw [h a ha b hb, ← e a ha, ← e b hb]; rfl))
theorem IsHom.one {H : Subgroup G} {Q : Type} [Group Q] {f : G → Q} (h : IsHom H f) : f 1 = 1 := by
  simpa using h 1 H.one_mem 1 H.one_mem
theorem IsHom.inv {H : Subgroup G} {Q : Type} [Group Q] {f : G → Q} (h : IsHom H f) {g : G}
    (hg : g ∈ H) : f g⁻¹ = (f g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h _ (H.inv_mem hg) _ hg, inv_mul_cancel, IsHom.one h]
theorem mem_range_GL {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Injective f) (u : GL (Fin n) B) (h : ∀ i j, u.val i j ∈ f.range)
    (h' : ∀ i j, (u⁻¹).val i j ∈ f.range) : ∃ v, Matrix.GeneralLinearGroup.map f v = u := by
  choose a ha using h
  choose b hb using h'
  have e1 : (Matrix.of a).map f = u.val := by ext i j; exact ha i j
  have e2 : (Matrix.of b).map f = (u⁻¹).val := by ext i j; exact hb i j
  have inj := Matrix.map_injective (m := Fin n) (n := Fin n) hf
  refine ⟨⟨Matrix.of a, Matrix.of b, inj ?_, inj ?_⟩, Units.ext e1⟩ <;>
    simp only [Matrix.map_mul, e1, e2, Matrix.map_one _ f.map_zero f.map_one]
  exacts [u.mul_inv, u.inv_mul]
theorem corestrict {H : Subgroup G} {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Injective f) {σ : Rep n B} (h : IsHom H σ)
    (e : ∀ g ∈ H, ∀ i j, (σ g).val i j ∈ f.range) : ∃ ρ : Rep n A, ∀ g ∈ H, push f ρ g = σ g := by
  have : ∀ g, ∃ v, g ∈ H → Matrix.GeneralLinearGroup.map f v = σ g := fun g => by
    by_cases hg : g ∈ H
    · obtain ⟨v, hv⟩ := mem_range_GL hf (σ g) (e g hg) (IsHom.inv h hg ▸ e _ (H.inv_mem hg))
      exact ⟨v, fun _ => hv⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose ρ hρ using this
  exact ⟨ρ, hρ⟩

theorem contOn_of {H : Subgroup G} {σ : Rep n (Ql l)} (h : IsHom H σ)
    (hc : ∀ ε > 0, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H → ∀ i j, ‖((σ g).val - 1) i j‖ < ε) :
    ContinuousOn (fun g => (σ g).val) H := by
  have h1 : ContinuousWithinAt (fun g => (σ g).val) H 1 := by
    refine continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j => ?_
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨U, hU, h2⟩ := hc ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with g hg hg'
    simpa [IsHom.one h, dist_eq_norm] using h2 g hg hg' i j
  intro g hg
  have h2 : ContinuousWithinAt (fun y => (σ g).val * (σ (g⁻¹ * y)).val) H g := by
    refine continuousWithinAt_const.mul ?_
    refine ContinuousWithinAt.comp_of_eq (f := fun y => g⁻¹ * y) h1 (by fun_prop)
      (fun y hy => H.mul_mem (H.inv_mem hg) hy) (by simp)
  have h3 : ∀ y ∈ H, (σ y).val = (σ g).val * (σ (g⁻¹ * y)).val := fun y hy => by
    rw [← Units.val_mul, ← h _ hg _ (H.mul_mem (H.inv_mem hg) hy), mul_inv_cancel_left]
  exact h2.congr h3 (h3 g hg)

theorem ptInt : T.PtInt := fun l _ E R x _ => by
  obtain ⟨c, h1, h0, hc⟩ := pt_pow R x
  refine ⟨pt_le R x, ⟨c, h1, hc⟩, fun n H ρb ρ hρ => ⟨?_, fun σ hσ => ⟨⟨?_, ?_⟩, fun g hg => ?_⟩⟩⟩
  · exact ⟨push ((x : R.R →+* Ql l).codRestrict (Ol l) fun r => mem_padicClosureIntegers_iff_norm_le_one₂.2 (pt_le R x r)) ρ,
      fun g _ => rfl⟩
  · exact IsHom.of_push (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective
      (IsHom.push _ hρ.hom) fun g hg => (hσ g hg).symm
  · refine (contOn_of (IsHom.push (x : R.R →+* Ql l) hρ.hom) fun ε hε => ?_).congr
      fun g hg => congrArg Units.val (hσ g hg).symm
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε h1
    obtain ⟨U, hU, h2⟩ := hρ.cont N
    refine ⟨U, hU, fun g hg hg' i j => lt_of_eq_of_lt ?_ ((hc N _ (h2 g hg hg' i j)).trans_lt hN)⟩
    simp [push_val, Matrix.one_apply, apply_ite x]
  · ext i j
    obtain ⟨o, h2, h3⟩ := hρ.red g hg i j
    have h4 : x ((ρ g).val i j) = (σ g).val i j :=
      congrArg (fun u : GL (Fin n) (Ql l) => u.val i j) (hσ g hg)
    have h5 := pt_lt x h2
    rw [map_sub, h4, x.commutes] at h5
    rw [← h3]
    change residue _ ((σ g).val i j) = residue (Ol l) ⟨o, o.2.2⟩
    rw [← sub_eq_zero, ← map_sub]
    exact res_iff.2 h5

end LocalLiftingRing
