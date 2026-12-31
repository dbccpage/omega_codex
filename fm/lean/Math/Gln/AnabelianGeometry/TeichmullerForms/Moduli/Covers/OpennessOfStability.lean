import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Covers.Fibres

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {A B K : Type} [CommRing A] [CommRing B] [Field K]

namespace Covers
variable {W : Cover G n A} {h : Series G n A} {t : A →+* K}

omit [Group G] [Fintype G] in
theorem poly_mul_eq_sum {p : A[X]} {b : ℕ} (hp : p.degree < b) (h : Series G n A) :
    poly p * h = ∑ j : Fin b, p.coeff j • (coord ^ j.1 * h) := by
  nth_rw 1 [← p.sum_monomial_eq]
  rw [← sum_fin _ (by simp) hp]
  simp only [map_sum, poly_monomial, Finset.sum_mul, smul_mul_assoc]

theorem independent_nearby {ι : Type} [Fintype ι] (v : ι → Series G n A)
    (hv : ∀ c : ι → K, ∑ j, c j • Series.map t (v j) ∈ (W.map t).ring → c = 0) :
    ∃ a, t a ≠ 0 ∧ ∀ (B : Type) [CommRing B] (φ : A →+* B), IsUnit (φ a) →
      ∀ c : ι → B, ∑ j, c j • Series.map φ (v j) ∈ (W.map φ).ring → c = 0 := by
  classical
  let F : Series G n A →ₗ[A] ι → A := .pi fun j => residue ∘ₗ LinearMap.mulRight A (v j)
  have e {B : Type} [CommRing B] (φ : A →+* B) (c : ι → B) (f) :
      residue (Series.map φ f * ∑ j, c j • Series.map φ (v j)) = ∑ j, φ (F f j) * c j := by
    simp [F, Finset.mul_sum, ← residue_map, mul_comm (c _)]
  obtain ⟨a, ha, H⟩ := exists_smul_mem t (W.dualizing.map F) fun l hl => by
    obtain ⟨c, hc⟩ : ∃ c : ι → K, ∀ y, l y = ∑ j, t (y j) * c j :=
      ⟨fun j => l (Pi.single j 1), fun y => by simpa using congrArg l (pi_eq_sum_univ' y)⟩
    obtain rfl := hv c (mem_ring_map.2 fun f hf => by rw [e, ← hc]; exact hl _ ⟨f, hf, rfl⟩)
    simp [hc]
  refine ⟨a, ha, fun B _ φ hφ c hc => funext fun j => ?_⟩
  obtain ⟨f, hf, hj⟩ := H (Pi.single j 1)
  simpa [e, hj, Pi.single_apply, apply_ite φ, hφ.mul_right_eq_zero] using mem_ring_map.1 hc f hf

theorem spans_nearby (t : A →+* K) (N : Submodule A (Series G n A)) (hN : W.ring.toSubmodule ≤ N)
    (H : ∀ P : Submodule K (Series G n K), (W.map t).ring.toSubmodule ≤ P →
      (∀ f ∈ W.dualizing, f ∈ N → Series.map t f ∈ P) → ∀ f ∈ W.dualizing, Series.map t f ∈ P) :
    ∃ a, t a ≠ 0 ∧ ∀ (B : Type) [CommRing B] (φ : A →+* B), IsUnit (φ a) →
      ∀ P : Submodule B (Series G n B), (∀ f ∈ N, Series.map φ f ∈ P) → (W.map φ).dualizing ≤ P := by
  have := finite_quotient W hN
  obtain ⟨a, ha, h⟩ := exists_smul_mem t (N.comap W.dualizing.subtype) fun l hl y => by
    obtain ⟨l', hl'⟩ := (hasProjection_dualizing W).exists_extension l
    have h (f) (hf : f ∈ W.dualizing) (hN : f ∈ N) : l' (Series.map t f) = 0 := (hl' ⟨f, hf⟩).trans (hl _ hN)
    exact (hl' y).symm.trans (H (LinearMap.ker l')
      (fun _ => apply_mem (W.ring_map t) l' ⊥ fun w hw => h w (W.ring_le_dualizing hw) (hN hw)) h y y.2)
  exact ⟨a, ha, fun B _ φ hφ P hP _ => apply_mem (W.dualizing_map φ) .id P fun f hf => by
    simpa [P.smul_mem_iff_of_isUnit hφ] using hP _ (h ⟨f, hf⟩)⟩

theorem exists_C_mem {I : Ideal A[X]} {Δ : A[X]} (hΔ : Δ.Monic) (hI : Δ ∈ I)
    (h : I.map (mapRingHom t) = ⊤) : ∃ a, t a ≠ 0 ∧ C a ∈ I := by
  have : Module.Finite A (A[X] ⧸ I.restrictScalars A) :=
    have := hΔ.finite_quotient
    have hle := (Ideal.span_singleton_le_iff_mem I).2 hI
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ A hle).toLinearMap (Ideal.Quotient.factor_surjective hle)
  obtain ⟨a, ha, H⟩ := exists_smul_mem t (I.restrictScalars A) fun l hl y => by
    let l' : K[X] →ₗ[K] K := lsum fun j => LinearMap.toSpanSingleton K K (l (X ^ j))
    have e (p : A[X]) : l' (p.map t) = l p := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]
      | monomial j a => rw [map_monomial, ← smul_X_eq_monomial (a := a)]; simp [l']
    have key (q) (hq : q ∈ I.map (mapRingHom t)) (r) : l' (r * q) = 0 := by
      induction hq using Submodule.span_induction generalizing r with
      | mem q hq =>
        obtain ⟨q, hq, rfl⟩ := hq
        induction r using Polynomial.induction_on' with
        | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
        | monomial j a =>
          have := (e (X ^ j * q)).trans (hl _ (I.mul_mem_left _ hq))
          rw [Polynomial.map_mul, Polynomial.map_pow, map_X] at this
          simp [← smul_X_eq_monomial, this]
      | zero => simp
      | add p q _ _ hp hq => rw [mul_add, map_add, hp, hq, add_zero]
      | smul p q _ hq => rw [smul_eq_mul, ← mul_assoc, hq]
    simpa [e] using key 1 (h.ge trivial) (y.map t)
  exact ⟨a, ha, by simpa [smul_eq_C_mul] using H 1⟩

variable [Algebra ℚ A]

theorem IsGenerator.of_isCoprime {Δ p : A[X]} {h' : Series G n A} (H : IsGenerator W Δ h)
    (hi : h' ∈ invariants G n A) (hp : h' - poly p * h ∈ W.ring) (hc : IsCoprime Δ p) :
    IsGenerator W Δ h' := by
  have ⟨a, b, hab⟩ := hc
  have key {f w} (hw : w ∈ W.ring) (hf : f - w * h ∈ W.ring) : f - w * poly b * h' ∈ W.ring := by
    convert add_mem hf (mul_mem hw (sub_mem (mul_mem (W.poly_mem a) (H.poly_mul_mem H.mem))
      (mul_mem (W.poly_mem b) hp))) using 1
    have := congrArg (poly (G := G) (n := n)) hab
    simp only [map_add, map_mul, map_one] at this
    linear_combination -(w * h) * this
  refine ⟨by simpa using add_mem (W.ring_le_dualizing hp) (mul_dualizing (W.poly_mem p) H.mem), hi,
    fun q => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · rw [show poly q * h' = poly q * (h' - poly p * h) + poly (q * p) * h by rw [map_mul]; ring,
      add_mem_cancel_left (mul_mem (W.poly_mem q) hp), H.dvd_iff]
    exact ⟨hc.dvd_of_dvd_mul_right, (·.mul_right p)⟩
  · obtain ⟨q, hq⟩ := H.cyclic f hf
    exact ⟨q * b, by simpa using key (W.poly_mem q) hq⟩
  · obtain ⟨w, hw, hf⟩ := H.generates f hf
    exact ⟨_, mul_mem hw (W.poly_mem b), key hw hf⟩

open UniqueFactorizationMonoid in
theorem exists_isGenerator_map [Algebra ℚ K] {Δ : K[X]} (hW : (W.map t).IsAdmissible Δ) :
    ∃ h ∈ W.dualizing, h ∈ invariants G n A ∧ IsGenerator (W.map t) Δ (Series.map t h) := by
  classical
  obtain ⟨h, H⟩ := exists_isGenerator hW
  let _ : Module ℚ W.dualizing := Module.compHom _ (algebraMap ℚ A)
  have : IsScalarTower ℚ A W.dualizing := .of_algebraMap_smul fun _ _ => rfl
  let U (q : K[X]) := multiples (W.map t) (poly q * h) (LinearMap.range poly.toLinearMap)
  obtain ⟨f, hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun q : (factors Δ).toFinset =>
      ((((U q).comap average).comap (Series.mapₛₗ t)).comap W.dualizing.subtype).restrictScalars ℚ) (by
    rintro ⟨q, hq⟩ hU
    rw [Multiset.mem_toFinset] at hq
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := apply_mem (W.dualizing_map t) average (U q)
      (fun f hf => hU.ge (x := ⟨f, hf⟩) trivial) H.mem
    have : Δ ∣ 1 - p * q := (H.dvd_iff _).1 (by simpa [average_eq H.invariant, sub_mul, mul_assoc] using hp)
    exact (irreducible_of_factor q hq).not_dvd_one
      ((dvd_sub_left (dvd_mul_left q p)).1 ((dvd_of_mem_factors hq).trans this)))
  obtain ⟨p, hp⟩ := H.cyclic _ (map_dualizing t f.2)
  refine ⟨_, average_dualizing f.2, average_mem_invariants _, ?_⟩
  rw [map_average]
  refine H.of_isCoprime (average_mem_invariants _) hp
    (isCoprime_of_irreducible_dvd (fun h => hW.monic.ne_zero h.1) fun z hz hzΔ hzp => ?_)
  obtain ⟨q, hq, hzq⟩ := exists_mem_factors_of_dvd hW.monic.ne_zero hz hzΔ
  obtain ⟨r, rfl⟩ := hzq.symm.dvd.trans hzp
  exact hf ⟨q, Multiset.mem_toFinset.2 hq⟩ ⟨_, ⟨r, rfl⟩, by simpa [mul_assoc, mul_left_comm] using hp⟩

theorem exists_isAdmissible [Nontrivial A] (b : ℕ) (hh : h ∈ W.dualizing) (hi : h ∈ invariants G n A)
    (h1 : W.dualizing ≤ multiples W h W.ring.toSubmodule)
    (h2 : W.dualizing ≤ (multiples W h ((degreeLT A b).map poly.toLinearMap)).comap average)
    (h3 : ∀ c : Fin b → A, ∑ j, c j • (coord ^ j.1 * h) ∈ W.ring → c = 0) : ∃ Δ, W.IsAdmissible Δ := by
  obtain ⟨Δ, hΔ, hd, hW⟩ : ∃ Δ : A[X], Δ.Monic ∧ Δ.degree = b ∧ poly Δ * h ∈ W.ring := by
    obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := h2 (mul_dualizing (W.poly_mem (X ^ b)) hh)
    rw [average_eq (mul_mem_invariants (poly_mem_invariants _) hi)] at h
    replace hp := mem_degreeLT.1 hp
    exact ⟨_, monic_X_pow_sub hp, by rw [degree_sub_eq_left_of_degree_lt (by simpa), degree_X_pow],
      by simpa [sub_mul] using h⟩
  have hmul (q : A[X]) : poly (Δ * q) * h ∈ W.ring := by
    rw [map_mul, mul_right_comm]; exact mul_mem hW (W.poly_mem q)
  refine ⟨Δ, IsGenerator.isAdmissible ⟨hh, hi, fun p => ⟨fun hp => ?_, fun ⟨q, hq⟩ => hq ▸ hmul q⟩,
    fun f hf => ?_, h1⟩ hΔ⟩
  · have hlt := (degree_modByMonic_lt p hΔ).trans_eq hd
    have := h3 (fun j => (p %ₘ Δ).coeff j) (by
      rw [← poly_mul_eq_sum hlt, modByMonic_eq_sub_mul_div, map_sub, sub_mul]
      exact sub_mem hp (hmul _))
    exact (modByMonic_eq_zero_iff_dvd hΔ).1 ((degreeLTEquiv_eq_zero_iff_eq_zero (mem_degreeLT.2 hlt)).1 this)
  · obtain ⟨_, ⟨p, -, rfl⟩, h⟩ := h2 hf
    exact ⟨p, h⟩

theorem isAdmissible_nearby {Δ : K[X]} (hW : (W.map t).IsAdmissible Δ) : ∃ a, t a ≠ 0 ∧
    ∀ (B : Type) [CommRing B] [Nontrivial B] (φ : A →+* B), IsUnit (φ a) → ∃ Δ, (W.map φ).IsAdmissible Δ := by
  let _ := (t.comp (algebraMap ℚ A)).toAlgebra
  obtain ⟨h, hh, hi, H⟩ := exists_isGenerator_map hW
  have hd := degree_eq_natDegree hW.monic.ne_zero
  obtain ⟨a, ha, h1⟩ := spans_nearby (W := W) t (multiples W h W.ring.toSubmodule)
    (fun w hw => ⟨0, zero_mem _, by simpa using hw⟩) fun P hP hN f hf => by
      obtain ⟨w, hw, hf⟩ := H.generates _ (map_dualizing t hf)
      refine (P.sub_mem_iff_left ?_).1 (hP hf)
      exact apply_mem (W.ring_map t) (LinearMap.mulRight K (Series.map t h)) P
        (fun w hw => by simpa using hN _ (mul_dualizing hw hh) ⟨w, hw, by simp⟩) hw
  obtain ⟨b, hb, h2⟩ := spans_nearby (W := W) t
    ((multiples W h ((degreeLT A Δ.natDegree).map poly.toLinearMap)).comap average)
    (fun w hw => ⟨0, zero_mem _, by simpa using average_mem hw⟩) fun P hP hN f hf => by
      obtain ⟨p, hp⟩ := H.cyclic _ (map_dualizing t hf)
      have e1 := hN _ (sub_mem hf (average_dualizing hf)) (by simp [average_eq (average_mem_invariants f)])
      have e2 := (H.dvd_iff _).2 (dvd_modByMonic_sub p Δ)
      have e3 : poly (p %ₘ Δ) * Series.map t h ∈ P := by
        rw [poly_mul_eq_sum ((degree_modByMonic_lt p hW.monic).trans_eq hd)]
        refine sum_mem fun j _ => P.smul_mem _ ?_
        simpa using hN _ (mul_dualizing (W.poly_mem (X ^ j.1)) hh)
          ⟨_, ⟨X ^ j.1, mem_degreeLT.2 ((degree_X_pow_le _).trans_lt (by simp)), rfl⟩, by
            rw [average_eq (mul_mem_invariants (poly_mem_invariants _) hi)]; simp⟩
      convert add_mem (add_mem e1 e3) (hP (W.map t |>.ring.sub_mem hp e2)) using 1
      rw [map_sub, map_sub, map_average]
      ring
  obtain ⟨c, hc, h3⟩ := independent_nearby (W := W) (t := t) (fun j : Fin Δ.natDegree => coord ^ j.1 * h)
    fun c hc => by
      obtain ⟨⟨p, hp⟩, rfl⟩ := (degreeLTEquiv K _).surjective c
      simp only [map_mul, map_pow, map_coord] at hc
      rw [degreeLTEquiv_eq_zero_iff_eq_zero]
      exact eq_zero_of_dvd_of_degree_lt ((H.dvd_iff p).1 (by rw [poly_mul_eq_sum (mem_degreeLT.1 hp)]; exact hc))
        ((mem_degreeLT.1 hp).trans_eq hd.symm)
  refine ⟨a * b * c, by simp [ha, hb, hc], fun B _ _ φ hφ => ?_⟩
  let _ := (φ.comp (algebraMap ℚ A)).toAlgebra
  simp only [map_mul, IsUnit.mul_iff] at hφ
  refine exists_isAdmissible Δ.natDegree (map_dualizing φ hh) (map_mem_invariants φ hi) (h1 B φ hφ.1.1 _ ?_)
    (h2 B φ hφ.1.2 _ ?_) (by simpa using h3 B φ hφ.2)
  · rintro f ⟨w, hw, hf⟩
    exact ⟨_, W.map_mem φ hw, by simpa using W.map_mem φ hf⟩
  · rintro f ⟨_, ⟨p, hp, rfl⟩, hf⟩
    exact ⟨_, ⟨p.map φ, mem_degreeLT.2 (degree_map_le.trans_lt (mem_degreeLT.1 hp)), rfl⟩,
      by simpa [map_average, map_poly] using W.map_mem φ hf⟩

theorem isStable_nearby {g : ℕ} {Δ₀ : K[X]} (h : (W.map t).IsStable g Δ₀) : ∃ a, t a ≠ 0 ∧
    ∀ (B : Type) [CommRing B] [Nontrivial B] (φ : A →+* B), IsUnit (φ a) → ∃ Δ, (W.map φ).IsStable g Δ := by
  let _ := (t.comp (algebraMap ℚ A)).toAlgebra
  obtain ⟨a, ha, h1⟩ := isAdmissible_nearby h.toIsAdmissible
  let t' := Localization.awayLift t a ha.isUnit
  have := t'.domain_nontrivial
  obtain ⟨Δ, hΔ⟩ := h1 (Localization.Away a) (algebraMap A _) (IsLocalization.Away.algebraMap_isUnit a)
  have key {B : Type} [CommRing B] (φ : A →+* B) (hφ : IsUnit (φ a)) :
      (W.map φ).IsAdmissible (Δ.map (Localization.awayLift φ a hφ)) := by
    simpa [Cover.map_map] using hΔ.map (Localization.awayLift φ a hφ)
  obtain rfl := (key t ha.isUnit).unique h.toIsAdmissible
  obtain ⟨b', hb, h2⟩ := exists_C_mem hΔ.monic (Ideal.subset_span (Set.mem_insert _ _))
    ((map_span_derivatives t' Δ).trans h.nodal)
  obtain ⟨j, b, hj⟩ := IsLocalization.Away.surj a b'
  have hunit {B : Type} [CommRing B] (φ : A →+* B) (hφ : IsUnit (φ a)) :
      IsUnit (Localization.awayLift φ a hφ b') ↔ IsUnit (φ b) := by
    simpa [hφ.pow j] using congrArg (fun y => IsUnit (Localization.awayLift φ a hφ y)) hj
  obtain ⟨c, hc, h3⟩ := FibreConditions.nearby (W := W) (t := t)
    (by rw [← (W.map t).map_id]; exact ⟨h.connected K _, h.nonspecial K _, h.vectorField K _⟩) h.pos
  refine ⟨a * b * c, by simp [ha, hc, ((hunit t ha.isUnit).1 hb.isUnit).ne_zero], fun B _ _ φ hφ => ?_⟩
  simp only [map_mul, IsUnit.mul_iff] at hφ
  have hF (K : Type) [Field K] (s : B →+* K) : FibreConditions ((W.map φ).map s) := by
    rw [Cover.map_map]; exact h3 K _ (hφ.2.map s)
  refine ⟨_, key φ hφ.1.1, by simpa only [hΔ.monic.natDegree_map] using h.natDegree, ?_, h.pos,
    fun K _ s => (hF K s).1, fun K _ s => (hF K s).2, fun K _ s => (hF K s).3⟩
  rw [← map_span_derivatives]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ h2)
    (by simpa using ((hunit φ hφ.1.1).2 hφ.1.2).map C)

end Covers

namespace Cover
open Covers
variable {W : Cover G n A} [Algebra ℚ A] {g : ℕ}

theorem isStable_of_field {W : Cover G n K} {Δ : K[X]}
    (h : W.IsAdmissible Δ) (hd : Δ.natDegree + 2 = 2 * g + 2 * n)
    (hΔ : Ideal.span {Δ, Δ.derivative, Δ.derivative.derivative} = ⊤) (hn : 0 < n)
    (hc : W.ring.toSubmodule ⊓ degreeLE G n K 0 = 1)
    (hs : W.dualizing ⊓ invariants G n K ⊓ degreeLE G n K (-3) = ⊥)
    (hv : ∀ ξ ∈ degreeLE G n K 2, (∀ w ∈ W.ring, ξ * deriv w ∈ W.ring) → ξ = 0) : W.IsStable g Δ := by
  obtain ⟨a, ha, H⟩ := FibreConditions.nearby (W := W) (t := .id K) (by rw [W.map_id]; exact ⟨hc, hs, hv⟩) hn
  have hF (L : Type) [Field L] (s : K →+* L) := H L s (ha.isUnit.map s)
  exact ⟨h, hd, hΔ, hn, fun L _ s => (hF L s).1, fun L _ s => (hF L s).2, fun L _ s => (hF L s).3⟩

theorem exists_isStable_away (t : A →+* K) {Δ₀ : K[X]} (h : (W.map t).IsStable g Δ₀) :
    ∃ (a : A) (Δ : (Localization.Away a)[X]), t a ≠ 0 ∧ (W.map (algebraMap A _)).IsStable g Δ := by
  obtain ⟨a, ha, H⟩ := isStable_nearby h
  have := (Localization.awayLift t a ha.isUnit).domain_nontrivial
  obtain ⟨Δ, hΔ⟩ := H (Localization.Away a) (algebraMap A _) (IsLocalization.Away.algebraMap_isUnit a)
  exact ⟨a, Δ, ha, hΔ⟩

theorem exists_isStable_of_isLocalHom (t : A →+* K) [IsLocalHom t] {Δ₀ : K[X]}
    (h : (W.map t).IsStable g Δ₀) : ∃ Δ : A[X], W.IsStable g Δ := by
  obtain ⟨a, ha, H⟩ := isStable_nearby h
  have := t.domain_nontrivial
  simpa using H A (.id A) (ha.isUnit.of_map t a)

end Cover

end MainClauses.AnabelianReciprocity.Forms.Moduli
