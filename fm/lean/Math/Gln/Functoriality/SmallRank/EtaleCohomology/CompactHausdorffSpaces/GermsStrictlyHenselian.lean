import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.ContinuousRoots
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
section
open Polynomial Filter Topology
noncomputable section
namespace UniformisedCohomology
variable {T : Type} [TopologicalSpace T]

def evalKernel (t : T) : Ideal C(T, ℂ) := RingHom.ker (ContinuousMap.evalAlgHom ℂ ℂ t).toRingHom
instance evalKernel_isPrime (t : T) : (evalKernel t).IsPrime := RingHom.ker_isPrime _
instance kerEv_isPrime (t : T) :
    (RingHom.ker (ContinuousMap.evalAlgHom ℂ ℂ t : C(T, ℂ) →ₐ[ℂ] ℂ).toRingHom).IsPrime := RingHom.ker_isPrime _
abbrev Germ (t : T) := Localization.AtPrime (evalKernel t)

theorem mem_evalKernel_iff (t : T) (f : C(T, ℂ)) : f ∈ evalKernel t ↔ f t = 0 := Iff.rfl

section
variable [CHaus T] (t : T) (S : Type) [CommRing S] [Algebra C(T, ℂ) S] [IsLocalization.AtPrime S (evalKernel t)]
include t

theorem germ_eq_zero (f : C(T, ℂ)) (h : ∀ᶠ x in 𝓝 t, f x = 0) : algebraMap C(T, ℂ) S f = 0 := by
  obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 h
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl isClosed_singleton
    (Set.disjoint_singleton_right.2 fun h => h htU)
  let v : C(T, ℂ) := ⟨fun x => (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  have hv : v ∈ (evalKernel t).primeCompl := by
    show ¬ (v t = 0)
    simp [v, hu1 (Set.mem_singleton t)]
  rw [IsLocalization.map_eq_zero_iff (evalKernel t).primeCompl]
  refine ⟨⟨v, hv⟩, ContinuousMap.ext fun x => ?_⟩
  show (u x : ℂ) * f x = 0
  by_cases hx : x ∈ U
  · rw [hU x hx, mul_zero]
  · rw [hu0 hx]; simp

theorem germ_surj : Function.Surjective (algebraMap C(T, ℂ) S) := by
  intro y
  obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective (evalKernel t).primeCompl y
  have hs : s.1 t ≠ 0 := s.2
  set c : ℝ := Complex.normSq (s.1 t) / 2 with hc
  have c0 : 0 < c := by rw [hc]; have := Complex.normSq_pos.2 hs; linarith
  have hd : ∀ x, max (Complex.normSq (s.1 x)) c ≠ 0 := fun x => (lt_max_of_lt_right c0).ne'
  let w : C(T, ℂ) := ⟨fun x => (starRingEnd ℂ) (s.1 x) * (((max (Complex.normSq (s.1 x)) c)⁻¹ : ℝ) : ℂ),
    by
      have h1 : Continuous fun x => Complex.normSq (s.1 x) := Complex.continuous_normSq.comp s.1.continuous
      exact (Complex.continuous_conj.comp s.1.continuous).mul
        (Complex.continuous_ofReal.comp ((h1.max continuous_const).inv₀ hd))⟩
  refine ⟨g * w, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, ← sub_eq_zero, ← map_sub]
  apply germ_eq_zero t S
  have ev : ∀ᶠ x in 𝓝 t, c < Complex.normSq (s.1 x) :=
    ((Complex.continuous_normSq.comp s.1.continuous).tendsto t).eventually
      (lt_mem_nhds (by rw [hc, Function.comp_apply]; linarith [Complex.normSq_pos.2 hs]))
  filter_upwards [ev] with x hx
  simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, w, ContinuousMap.coe_mk]
  rw [max_eq_left hx.le, Complex.ofReal_inv]
  have hn : (Complex.normSq (s.1 x) : ℂ) ≠ 0 := by exact_mod_cast (c0.trans hx).ne'
  have hw : (starRingEnd ℂ) (s.1 x) * ((Complex.normSq (s.1 x) : ℂ))⁻¹ * s.1 x = 1 := by
    rw [mul_right_comm, ← Complex.normSq_eq_conj_mul_self, mul_inv_cancel₀ hn]
  linear_combination (g x) * hw

def germEv : S →+* ℂ :=
  IsLocalization.lift (M := (evalKernel t).primeCompl) (g := SimpleRootContinuousBranch.evalRingHom₂ t) fun y => isUnit_iff_ne_zero.2 y.2

theorem germEv_alg (f : C(T, ℂ)) : germEv t S (algebraMap C(T, ℂ) S f) = f t :=
  IsLocalization.lift_eq _ f

theorem germEv_surj : Function.Surjective (germEv t S) := fun z =>
  ⟨algebraMap C(T, ℂ) S (ContinuousMap.const T z), by rw [germEv_alg]; rfl⟩

theorem germ_local : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S (evalKernel t)

theorem germ_ker : RingHom.ker (germEv t S) = @IsLocalRing.maximalIdeal S _ (germ_local t S) :=
  @IsLocalRing.ker_eq_maximalIdeal S ℂ _ (germ_local t S) _ _ (germEv_surj t S)

theorem strictlyHenselian_continuous_germs : EtaleCohomologyTheory.SH S := by
  let _ := germ_local t S
  have hk := germ_ker t S
  have surj := germ_surj t S
  have hens : ∀ (f : S[X]) (_ : f.Monic) (a₀ : S) (_ : f.eval a₀ ∈ IsLocalRing.maximalIdeal S)
      (_ : IsUnit (f.derivative.eval a₀)), ∃ a : S, f.IsRoot a ∧ a - a₀ ∈ IsLocalRing.maximalIdeal S := by
    intro f _ a₀ h₁ h₂
    obtain ⟨F, rfl⟩ := map_surjective _ surj f
    obtain ⟨α₀, rfl⟩ := surj a₀
    have key : ∀ (G : C(T, ℂ)[X]) (β : C(T, ℂ)), (G.map (algebraMap C(T, ℂ) S)).eval (algebraMap C(T, ℂ) S β) =
        algebraMap C(T, ℂ) S (G.eval β) := fun G β => by rw [eval_map, eval₂_at_apply]
    rw [← hk, RingHom.mem_ker, key, germEv_alg, SimpleRootContinuousBranch.eval_apply] at h₁
    have h₂' : (derivative (F.map (SimpleRootContinuousBranch.evalRingHom₂ t))).eval (α₀ t) ≠ 0 := by
      intro h0
      apply (IsLocalRing.mem_maximalIdeal _).1 (show _ ∈ IsLocalRing.maximalIdeal S from ?_) h₂
      rw [← hk, RingHom.mem_ker, derivative_map, key, germEv_alg, SimpleRootContinuousBranch.eval_apply, ← derivative_map]
      exact h0
    obtain ⟨α, hα, hz⟩ := cont_root F t (α₀ t) h₁ h₂'
    refine ⟨algebraMap C(T, ℂ) S α, ?_, ?_⟩
    · rw [IsRoot, key]; exact germ_eq_zero t S _ hz
    · rw [← hk, RingHom.mem_ker, map_sub, germEv_alg, germEv_alg, hα, sub_self]
  let e : IsLocalRing.ResidueField S ≃+* ℂ :=
    (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective (germEv_surj t S))
  haveI : IsAlgClosed (IsLocalRing.ResidueField S) := IsAlgClosed.of_ringEquiv ℂ _ e.symm
  exact { toIsLocalRing := inferInstance, is_henselian := hens, sep := inferInstance }
end

theorem strictlyHenselian_germ [CHaus T] (t : T) : EtaleCohomologyTheory.SH (Germ t) := strictlyHenselian_continuous_germs t (Germ t)
end UniformisedCohomology
end
end
section
open Filter Topology
noncomputable section
namespace UniformisedCohomology
variable {T : Type} [TopologicalSpace T]

def nzS {A : Type} [CommRing A] (α : A →+* C(T, ℂ)) (B : Set T) : Submonoid A where
  carrier := {a | ∀ t ∈ B, α a t ≠ 0}
  mul_mem' {a b} ha hb t ht := by
    rw [map_mul, ContinuousMap.mul_apply]; exact mul_ne_zero (ha t ht) (hb t ht)
  one_mem' t _ := by simp

theorem mem_nonvanishing_iff {A : Type} [CommRing A] (α : A →+* C(T, ℂ)) (B : Set T) (a : A) :
    a ∈ nzS α B ↔ ∀ t ∈ B, α a t ≠ 0 := Iff.rfl

theorem exists_inv_near [CHaus T] (B : Set T) (hB : IsClosed B) (s g : C(T, ℂ)) (hs : ∀ t ∈ B, s t ≠ 0) :
    ∃ h u : C(T, ℂ), (∀ t ∈ B, u t ≠ 0) ∧ u * (h * s - g) = 0 := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, fun t ht => ht.elim, zero_mul _⟩
  have hns : Continuous fun x => Complex.normSq (s x) := Complex.continuous_normSq.comp s.continuous
  obtain ⟨t₀, ht₀, hmin⟩ := hB.isCompact.exists_isMinOn hne hns.continuousOn
  set c : ℝ := Complex.normSq (s t₀) / 2 with hc
  have c0 : 0 < c := by rw [hc]; linarith [Complex.normSq_pos.2 (hs t₀ ht₀)]
  have cB : ∀ t ∈ B, c < Complex.normSq (s t) := fun t ht => by
    have h1 : Complex.normSq (s t₀) ≤ Complex.normSq (s t) := hmin ht
    rw [hc]; linarith [Complex.normSq_pos.2 (hs t₀ ht₀)]
  set U : Set T := {x | c < Complex.normSq (s x)} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const hns
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl hB
    (Set.disjoint_compl_left_iff_subset.2 fun t ht => cB t ht)
  have hd : ∀ x, max (Complex.normSq (s x)) c ≠ 0 := fun x => (lt_max_of_lt_right c0).ne'
  let w : C(T, ℂ) := ⟨fun x => (starRingEnd ℂ) (s x) * (((max (Complex.normSq (s x)) c)⁻¹ : ℝ) : ℂ),
    (Complex.continuous_conj.comp s.continuous).mul
      (Complex.continuous_ofReal.comp ((hns.max continuous_const).inv₀ hd))⟩
  let v : C(T, ℂ) := ⟨fun x => (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  refine ⟨g * w, v, fun t ht => by simp [v, hu1 ht], ContinuousMap.ext fun x => ?_⟩
  show (u x : ℂ) * (g x * w x * s x - g x) = 0
  by_cases hx : x ∈ U
  · have hx' : c < Complex.normSq (s x) := hx
    have hn : (Complex.normSq (s x) : ℂ) ≠ 0 := by exact_mod_cast (c0.trans hx').ne'
    have hw : w x * s x = 1 := by
      show (starRingEnd ℂ) (s x) * (((max (Complex.normSq (s x)) c)⁻¹ : ℝ) : ℂ) * s x = 1
      rw [max_eq_left hx'.le, Complex.ofReal_inv, mul_right_comm, ← Complex.normSq_eq_conj_mul_self,
        mul_inv_cancel₀ hn]
    rw [mul_assoc (g x), hw, mul_one, sub_self, mul_zero]
  · rw [hu0 hx]; simp

theorem algebraMap_localization_nonvanishing_surjective [CHaus T] (B : Set T) (hB : IsClosed B) :
    Function.Surjective (algebraMap C(T, ℂ) (Localization (nzS (RingHom.id C(T, ℂ)) B))) := by
  intro y
  obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nzS (RingHom.id C(T, ℂ)) B) y
  obtain ⟨h, u, hu, e⟩ := exists_inv_near B hB s.1 g s.2
  refine ⟨h, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, ← sub_eq_zero, ← map_sub,
    IsLocalization.map_eq_zero_iff (nzS (RingHom.id C(T, ℂ)) B)]
  exact ⟨⟨u, hu⟩, e⟩

theorem under_point [CHaus T] (P : PrimeSpectrum C(T, ℂ)) : ∃ t : T, ∀ a ∈ P.asIdeal, a t = 0 := by
  by_contra H
  push Not at H
  choose f hfP hft using H
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun t => {x | f t x ≠ 0})
    (fun t => isOpen_ne_fun (f t).continuous continuous_const) (fun x _ => Set.mem_iUnion.2 ⟨x, hft x⟩)
  let g : C(T, ℂ) := ∑ t ∈ F, star (f t) * f t
  have hg : g ∈ P.asIdeal := Ideal.sum_mem _ fun t _ => P.asIdeal.mul_mem_left _ (hfP t)
  have hpos : ∀ x, g x ≠ 0 := by
    intro x
    obtain ⟨t, htF, hx⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ x))
    have e : g x = ((∑ t ∈ F, Complex.normSq (f t x) : ℝ) : ℂ) := by
      simp only [g, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply]
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    rw [e, Complex.ofReal_ne_zero]
    refine (Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (f i x)) ⟨t, htF, Complex.normSq_pos.2 hx⟩).ne'
  exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hg ((ContinuousMap.isUnit_iff_forall_ne_zero g).2 hpos))
end UniformisedCohomology
end
end
