import Gln.AnabelianGeometry.SectionConjecture.Examples.HyperellipticRing
import Gln.AnabelianGeometry.SectionConjecture.Examples.GlobalForms

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace SectionsAndComplements.HyperellipticExample
open CategoryTheory Limits AlgebraicGeometry Opposite SectionsAndComplements.SchemesToFields

variable (K : Type) [Field K]

abbrev B : Type := Localization.Away (x K)
def i₁ : A K →ₐ[K] B K := IsScalarTower.toAlgHom K _ _
def u : B K := IsLocalization.Away.invSelf (x K)
theorem x_mul_u : i₁ K (x K) * u K = 1 := IsLocalization.Away.mul_invSelf _
def i₂ : A K →ₐ[K] B K := lift K (u K) (i₁ K (y K) * u K ^ 3) (by
  have := map_rel (i₁ K)
  have := x_mul_u K
  grind)

variable {K} in
theorem exists_ext {R : Type} [CommRing R] [Algebra K R] (φ : A K →ₐ[K] R) (h : IsUnit (φ (x K))) :
    ∃ χ : B K →ₐ[K] R, χ.comp (i₁ K) = φ :=
  ⟨IsLocalization.Away.liftAlgHom (x K) h, AlgHom.ext fun a => IsLocalization.Away.lift_eq (x K) h a⟩

instance instIsOpenImmersionSpABToRingHomAlgHomI₁ : IsOpenImmersion (sp (i₁ K : A K →+* B K)) := IsOpenImmersion.of_isLocalization (x K)

instance instIsOpenImmersionSpABToRingHomAlgHomI₂ : IsOpenImmersion (sp (i₂ K : A K →+* B K)) := by
  obtain ⟨σ, hσ⟩ := exists_ext (i₂ K) (by rw [i₂, lift_x]; exact .of_mul_eq_one_right _ (x_mul_u K))
  have hx : σ (i₁ K (x K)) = u K := (congr($hσ (x K)) :).trans (lift_x ..)
  have hy : σ (i₁ K (y K)) = i₁ K (y K) * u K ^ 3 := (congr($hσ (y K)) :).trans (lift_y ..)
  have h1 := x_mul_u K
  have h2 := congrArg σ h1
  rw [map_mul, hx, map_one] at h2
  have hu : σ (u K) = i₁ K (x K) := by grind
  have hσσ : σ.comp σ = AlgHom.id K _ := by
    have : (σ.comp σ).comp (i₁ K) = i₁ K := hom_ext (by simp [hx, hu]) (by simp only [AlgHom.comp_apply, hy, map_mul, map_pow, hu]; grind)
    exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (.powers (x K)) (RingHom.ext fun a => congr($this a)))
  have e : sp (σ : B K →+* B K) ≫ sp (σ : B K →+* B K) = 𝟙 _ := by rw [sp_comp, ← AlgHom.comp_toRingHom, hσσ]; exact specMap_id₈ _
  haveI : IsIso (sp (σ : B K →+* B K)) := ⟨_, e, e⟩
  rw [← hσ, AlgHom.comp_toRingHom, ← sp_comp]
  infer_instance

variable {K} in
theorem specMap_comp_algebraMap₂ {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) :
    sp (φ : R →+* S) ≫ sp (algebraMap K R) = sp (algebraMap K S) := by rw [sp_comp, AlgHom.comp_algebraMap]

def curve : Over (Spec (.of K)) :=
  Over.mk (pushout.desc (f := sp (i₁ K : A K →+* B K)) (g := sp (i₂ K : A K →+* B K)) (sp (algebraMap K (A K)))
    (sp (algebraMap K (A K))) (by rw [specMap_comp_algebraMap₂, specMap_comp_algebraMap₂]))

def j₁ : Spec (.of (A K)) ⟶ (curve K).left := pushout.inl (sp (i₁ K : A K →+* B K)) (sp (i₂ K : A K →+* B K))
def j₂ : Spec (.of (A K)) ⟶ (curve K).left := pushout.inr (sp (i₁ K : A K →+* B K)) (sp (i₂ K : A K →+* B K))

instance instIsOpenImmersionJ₁ : IsOpenImmersion (j₁ K) := inferInstanceAs (IsOpenImmersion (colimit.ι (span _ _) WalkingSpan.left))
instance instIsOpenImmersionJ₂ : IsOpenImmersion (j₂ K) := inferInstanceAs (IsOpenImmersion (colimit.ι (span _ _) WalkingSpan.right))
theorem j₁_over : j₁ K ≫ (curve K).hom = sp (algebraMap K (A K)) := pushout.inl_desc _ _ _
theorem j₂_over : j₂ K ≫ (curve K).hom = sp (algebraMap K (A K)) := pushout.inr_desc _ _ _
theorem glue : sp (i₁ K : A K →+* B K) ≫ j₁ K = sp (i₂ K : A K →+* B K) ≫ j₂ K := pushout.condition

variable {K}

theorem cover (p : (curve K).left) : p ∈ Set.range (j₁ K) ∨ p ∈ Set.range (j₂ K) := by
  obtain ⟨i, q, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
    (span (sp (i₁ K : A K →+* B K)) (sp (i₂ K : A K →+* B K))) p
  rcases i with _ | _ | _
  · exact .inl ⟨_, congr($(colimit.w (span (sp (i₁ K : A K →+* B K)) (sp (i₂ K : A K →+* B K))) WalkingSpan.Hom.fst) q)⟩
  · exact .inl ⟨q, rfl⟩
  · exact .inr ⟨q, rfl⟩

theorem inter {p q : Spec (.of (A K))} (h : j₁ K p = j₂ K q) : p ∈ Set.range (sp (i₁ K : A K →+* B K)) := by
  obtain ⟨k, f, g, r, rfl, -⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
    (span (sp (i₁ K : A K →+* B K)) (sp (i₂ K : A K →+* B K))) (i := WalkingSpan.left) (j := WalkingSpan.right)).1 h
  change WidePushoutShape.Hom k _ at f g
  cases f
  · cases g
  · exact ⟨r, rfl⟩

section points
variable {R : Type} [CommRing R] [Algebra K R]

theorem glue' (χ : B K →ₐ[K] R) : sp (χ.comp (i₁ K) : A K →+* R) ≫ j₁ K = sp (χ.comp (i₂ K) : A K →+* R) ≫ j₂ K := by
  rw [AlgHom.comp_toRingHom, AlgHom.comp_toRingHom, ← specMap_comp_assoc₂, ← specMap_comp_assoc₂, glue]

theorem eq_iff (φ ψ : A K →ₐ[K] R) : sp (φ : A K →+* R) ≫ j₁ K = sp (ψ : A K →+* R) ≫ j₂ K ↔
    φ (x K) * ψ (x K) = 1 ∧ ψ (y K) = φ (y K) * ψ (x K) ^ 3 := by
  constructor
  · intro h
    obtain ⟨χ, hχ⟩ := factor (X := Over.mk (sp (algebraMap K (A K)))) (j := sp (i₁ K : A K →+* B K)) (specMap_comp_algebraMap₂ _)
      (f := sp (φ : A K →+* R)) (specMap_comp_algebraMap₂ _) (by
        rintro _ ⟨p, rfl⟩
        exact inter (q := sp (ψ : A K →+* R) p) congr($h p))
    obtain rfl : χ.comp (i₁ K) = φ := AlgHom.coe_ringHom_injective (specMap_injective₁₂ ((sp_comp _ _).symm.trans hχ))
    obtain rfl : χ.comp (i₂ K) = ψ := AlgHom.coe_ringHom_injective (specMap_injective₁₂ ((cancel_mono (j₂ K)).1 ((glue' χ).symm.trans h)))
    exact ⟨by simp [i₂, ← map_mul, x_mul_u], by simp [i₂]⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨χ, rfl⟩ := exists_ext φ (.of_mul_eq_one _ h1)
    have h3 := congrArg χ (x_mul_u K)
    rw [map_mul, map_one] at h3
    rw [AlgHom.comp_apply] at h1 h2
    have h4 : χ (u K) = ψ (x K) := by grind
    rw [glue', hom_ext (f := χ.comp (i₂ K)) (g := ψ) (by simp [i₂, h4]) (by simp [i₂, h4, h2])]

theorem chart [IsLocalRing R] {f : Spec (.of R) ⟶ (curve K).left} (hf : f ≫ (curve K).hom = sp (algebraMap K R)) :
    ∃ φ : A K →ₐ[K] R, sp (φ : A K →+* R) ≫ j₁ K = f ∨ sp (φ : A K →+* R) ≫ j₂ K = f :=
  (cover (f (IsLocalRing.closedPoint R))).elim (fun h => (factor_local (j₁_over K) hf h).imp fun _ => .inl)
    fun h => (factor_local (j₂_over K) hf h).imp fun _ => .inr

variable [IsDomain R] [ValuationRing R] {L : Type} [Field L] [Algebra R L] [IsFractionRing R L] [Algebra K L] [IsScalarTower K R L]

theorem exists_integral (φ : A K →ₐ[K] L) (h : IsLocalization.IsInteger R (φ (x K))) :
    ∃ ψ : A K →ₐ[K] R, (IsScalarTower.toAlgHom K R L).comp ψ = φ := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := R) (x := φ (y K)) two_pos (by
    rw [map_rel, ← ha, ← map_pow, ← map_add]
    exact isIntegral_algebraMap)
  exact ⟨lift K a b (IsFractionRing.injective R L (by simp [ha, hb, map_rel])), hom_ext (by simpa using ha) (by simpa using hb)⟩

variable (R) in
theorem integral_or (φ : A K →ₐ[K] L) : (∃ ψ : A K →ₐ[K] R, (IsScalarTower.toAlgHom K R L).comp ψ = φ) ∨
    ∃ ψ : A K →ₐ[K] R, φ (x K) * algebraMap R L (ψ (x K)) = 1 ∧
      algebraMap R L (ψ (y K)) = φ (y K) * algebraMap R L (ψ (x K)) ^ 3 := by
  by_cases h : IsLocalization.IsInteger R (φ (x K))
  · exact .inl (exists_integral φ h)
  have h0 : φ (x K) ≠ 0 := fun e => h (e ▸ IsLocalization.isInteger_zero)
  have hr := map_rel φ
  obtain ⟨ψ, hψ⟩ := exists_integral (R := R) (lift K (φ (x K))⁻¹ (φ (y K) * (φ (x K))⁻¹ ^ 3) (by grind))
    (by simpa using (ValuationRing.isInteger_or_isInteger R (φ (x K))).resolve_left h)
  have hx : algebraMap R L (ψ (x K)) = _ := (congr($hψ (x K)) :).trans (lift_x ..)
  have hy : algebraMap R L (ψ (y K)) = _ := (congr($hψ (y K)) :).trans (lift_y ..)
  exact .inr ⟨ψ, by rw [hx, mul_inv_cancel₀ h0], by rw [hx, hy]⟩

theorem specMap_algebraMap_comp₂ (ψ : A K →ₐ[K] R) {Z : Scheme} (j : Spec (.of (A K)) ⟶ Z) :
    sp (algebraMap R L) ≫ sp (ψ : A K →+* R) ≫ j = sp ((IsScalarTower.toAlgHom K R L).comp ψ : A K →+* L) ≫ j :=
  specMap_comp_assoc₂ _ _ _

theorem exists_lift {f : Spec (.of L) ⟶ (curve K).left} (hf : f ≫ (curve K).hom = sp (algebraMap K L)) :
    ∃ l : Spec (.of R) ⟶ (curve K).left, sp (algebraMap R L) ≫ l = f ∧ l ≫ (curve K).hom = sp (algebraMap K R) := by
  have o₁ (ψ : A K →ₐ[K] R) : (sp (ψ : A K →+* R) ≫ j₁ K) ≫ (curve K).hom = sp (algebraMap K R) := by
    rw [Category.assoc, j₁_over, specMap_comp_algebraMap₂]
  have o₂ (ψ : A K →ₐ[K] R) : (sp (ψ : A K →+* R) ≫ j₂ K) ≫ (curve K).hom = sp (algebraMap K R) := by
    rw [Category.assoc, j₂_over, specMap_comp_algebraMap₂]
  obtain ⟨φ, rfl | rfl⟩ := chart hf <;> obtain ⟨ψ, rfl⟩ | ⟨ψ, h1, h2⟩ := integral_or R φ
  · exact ⟨_, specMap_algebraMap_comp₂ _ _, o₁ ψ⟩
  · exact ⟨_, (specMap_algebraMap_comp₂ _ _).trans ((eq_iff _ _).2 ⟨h1, h2⟩).symm, o₂ ψ⟩
  · exact ⟨_, specMap_algebraMap_comp₂ _ _, o₂ ψ⟩
  · refine ⟨_, (specMap_algebraMap_comp₂ _ _).trans ((eq_iff _ _).2 ⟨(mul_comm _ _).trans h1, ?_⟩), o₁ ψ⟩
    change _ = algebraMap R L (ψ (y K)) * _
    grind

theorem lift_unique {l l' : Spec (.of R) ⟶ (curve K).left} (hl : l ≫ (curve K).hom = sp (algebraMap K R))
    (hl' : l' ≫ (curve K).hom = sp (algebraMap K R)) (h : sp (algebraMap R L) ≫ l = sp (algebraMap R L) ≫ l') : l = l' := by
  have hi := IsFractionRing.injective R L
  have same {φ ψ : A K →ₐ[K] R} {j : Spec (.of (A K)) ⟶ (curve K).left} [Mono j]
      (h : sp (algebraMap R L) ≫ sp (φ : A K →+* R) ≫ j = sp (algebraMap R L) ≫ sp (ψ : A K →+* R) ≫ j) : φ = ψ := by
    rw [specMap_algebraMap_comp₂ (K := K), specMap_algebraMap_comp₂ (K := K), cancel_mono] at h
    exact AlgHom.ext fun a => hi congr($(specMap_injective₁₂ h) a)
  have cross {φ ψ : A K →ₐ[K] R}
      (h : sp (algebraMap R L) ≫ sp (φ : A K →+* R) ≫ j₁ K = sp (algebraMap R L) ≫ sp (ψ : A K →+* R) ≫ j₂ K) :
      sp (φ : A K →+* R) ≫ j₁ K = sp (ψ : A K →+* R) ≫ j₂ K := by
    rw [specMap_algebraMap_comp₂ (K := K), specMap_algebraMap_comp₂ (K := K), eq_iff] at h
    exact (eq_iff _ _).2 ⟨hi (by simpa using h.1), hi (by simpa using h.2)⟩
  obtain ⟨φ, rfl | rfl⟩ := chart hl <;> obtain ⟨ψ, rfl | rfl⟩ := chart hl'
  · rw [same h]
  · exact cross h
  · exact (cross h.symm).symm
  · rw [same h]
end points

theorem valuative : ValuativeCriterion (curve K).hom := by
  rintro ⟨R, L, f, g, ⟨w⟩⟩
  obtain ⟨ρ, rfl⟩ := exists_specMap_eq₃ g
  letI := ρ.toAlgebra
  letI : Algebra K L := ((algebraMap R L).comp ρ).toAlgebra
  haveI : IsScalarTower K R L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨l, h1, h2⟩ := exists_lift (R := R) (L := L) (w.trans (sp_comp _ _))
  exact ⟨⟨⟨l, h1, h2⟩⟩, fun l' => CommSq.LiftStruct.ext (lift_unique (L := L) l'.fac_right h2 (l'.fac_left.trans h1.symm))⟩

instance instGeometricallyConnectedHomSchemeCurve : GeometricallyConnected (curve K).hom := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  let s := sp (algebraMap K L)
  let π := pullback.fst (curve K).hom s
  have hc {j : Spec (.of (A K)) ⟶ (curve K).left} (hj : j ≫ (curve K).hom = sp (algebraMap K (A K))) :
      _root_.IsPreconnected (π ⁻¹' Set.range j) := by
    haveI := isDomain_tensor K L
    haveI : ConnectedSpace ↥(pullback j π) := by
      rw [(pullbackRightPullbackFstIso (curve K).hom s j).hom.homeomorph.connectedSpace_iff,
        (pullback.congrHom hj rfl).hom.homeomorph.connectedSpace_iff,
        (pullbackSpecIso K (A K) L).hom.homeomorph.connectedSpace_iff]
      infer_instance
    rw [← Scheme.Pullback.range_snd]
    exact isPreconnected_range (pullback.snd j π).continuous
  haveI : IsDomain (B K) := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (x_ne K))
  obtain ⟨r⟩ : Nonempty (Spec (.of (B K))) := inferInstance
  obtain ⟨p, hp⟩ := π.surjective ((sp (i₁ K : A K →+* B K) ≫ j₁ K) r)
  have := IsPreconnected.union (s := π ⁻¹' Set.range (j₁ K)) (t := π ⁻¹' Set.range (j₂ K)) p ⟨_, hp.symm⟩
    ⟨_, (glue K ▸ hp :).symm⟩ (hc (j₁_over K)) (hc (j₂_over K))
  rw [Set.eq_univ_of_forall (s := π ⁻¹' Set.range (j₁ K) ∪ π ⁻¹' Set.range (j₂ K)) fun q => cover (π q)] at this
  exact connectedSpace_iff_univ.2 ⟨⟨p, trivial⟩, this⟩

variable [CharZero K]

instance instSmoothOfRelativeDimensionOfNatNatHomSchemeCurve : SmoothOfRelativeDimension 1 (curve K).hom := by
  have h : SmoothOfRelativeDimension 1 (sp (algebraMap K (A K))) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).2 (locally_smooth K)
  let 𝒰 : (curve K).left.OpenCover := Scheme.Cover.mkOfCovers Bool (fun _ => Spec (.of (A K))) (fun b => cond b (j₁ K) (j₂ K))
    (fun p => (cover p).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩) (by
      rintro (_ | _)
      exacts [inferInstanceAs (IsOpenImmersion (j₂ K)), inferInstanceAs (IsOpenImmersion (j₁ K))])
  haveI := HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension 1) 𝒰 ?_
  rintro (_ | _)
  · exact (j₂_over K).symm ▸ h
  · exact (j₁_over K).symm ▸ h

instance instIsProperHomSchemeCurve : IsProper (curve K).hom := by
  haveI := SmoothOfRelativeDimension.smooth 1 (curve K).hom
  haveI := isLocallyNoetherian_of_smooth (X := curve K)
  haveI : CompactSpace (curve K).left := ⟨by
    rw [← Set.eq_univ_of_forall (s := _ ∪ _) (cover (K := K))]
    exact (isCompact_range (j₁ K).continuous).union (isCompact_range (j₂ K).continuous)⟩
  exact .of_valuativeCriterion _ valuative

theorem kmap_om_eq_om_map {R : Type} [CommRing R] [Algebra K R] (φ : A K →ₐ[K] R) :
    kaehlerMap φ (om K (x K) (y K)) = om K (φ (x K)) (φ (y K)) := by
  simp only [om, map_add, kaehlerMap_smul, kaehlerMap_D, map_mul, map_neg, map_pow, map_ofNat]

theorem two_le_genus_curve : 2 ≤ genus (curve K) := by
  haveI := GeometricallyConnected.connectedSpace_of_subsingleton (curve K).hom
  obtain ⟨F, _, _, ⟨G⟩⟩ := exists_generic (X := curve K)
  obtain ⟨φ, hφ⟩ := factor_local (j₁_over K) G.overK (G.top_le (U := (j₁ K).opensRange) (Set.range_nonempty _) (Set.mem_univ _))
  obtain ⟨ψ, hψ⟩ := factor_local (j₂_over K) G.overK (G.top_le (U := (j₂ K).opensRange) (Set.range_nonempty _) (Set.mem_univ _))
  obtain ⟨h1, h2⟩ := (eq_iff _ _).1 (hφ.trans hψ.symm)
  have hk : Function.Injective (kaehlerMap φ) := by
    have hU := isAffineOpen_opensRange (j₁ K)
    have hne : ((j₁ K).opensRange : Set (curve K).left).Nonempty := Set.range_nonempty _
    obtain ⟨θ, hθ⟩ := factor (j₁_over K) (fs_over hU) hU.range_fromSpec.le
    obtain ⟨θ', hθ'⟩ := factor (fs_over hU) (j₁_over K) hU.range_fromSpec.ge
    have e1 : (evK G.overK hU (G.top_le hne)).comp θ = φ := by
      refine AlgHom.coe_ringHom_injective (specMap_injective₁₂ ((cancel_mono (j₁ K)).1 ?_))
      rw [hφ, AlgHom.comp_toRingHom, ← specMap_comp_assoc₂, hθ]
      exact specMap_ev_comp_fromSpec _ hU _
    have e2 : θ'.comp θ = AlgHom.id K _ := by
      refine AlgHom.coe_ringHom_injective (specMap_injective₁₂ ((cancel_mono (j₁ K)).1 ?_))
      rw [AlgHom.comp_toRingHom, ← specMap_comp_assoc₂, hθ, hθ', AlgHom.id_toRingHom, specMap_id₈, Category.id_comp]
    have e3 (ω : Ω[A K⁄K]) : kaehlerMap θ' (kaehlerMap θ ω) = ω := by
      rw [kaehlerMap_kaehlerMap₂, e2]
      induction ω using kaehler_induction with
      | h0 => simp
      | hadd a b ha hb => simp [ha, hb]
      | hD a b => simp [kaehlerMap_smul, kaehlerMap_D]
    intro a b h
    rw [← e1, ← kaehlerMap_kaehlerMap₂, ← kaehlerMap_kaehlerMap₂] at h
    rw [← e3 a, kmap_evK_injective_of_isAffineOpen G hU hne h, e3]
  have h0 {a : A K} (h : φ a • om K (φ (x K)) (φ (y K)) = 0) : a = 0 :=
    eq_zero_of_smul_hyperellipticForm_eq_zero (hk (by rw [kaehlerMap_smul, kmap_om_eq_om_map, h, map_zero]))
  have hω := hyperellipticForm_at_infinity (K := K) (map_rel φ) (map_rel ψ) (fun h => y_ne (h0 (by rw [h, zero_smul]))) h1 h2
  have reg {ω : Ω[F⁄K]} (r₁ : ∃ ω₀, kaehlerMap φ ω₀ = ω) (r₂ : ∃ ω₀, kaehlerMap ψ ω₀ = ω) : Reg (A K) G ω := fun p =>
    (cover p).elim (fun h => ⟨_, inferInstance, φ, h, j₁_over K, hφ, r₁⟩) fun h => ⟨_, inferInstance, ψ, h, j₂_over K, hψ, r₂⟩
  refine two_le_genus (ω := om K (φ (x K)) (φ (y K))) (ω' := φ (x K) • om K (φ (x K)) (φ (y K)))
    (reg ⟨_, kmap_om_eq_om_map φ⟩ ⟨-x K • om K (x K) (y K), ?_⟩)
    (reg ⟨x K • om K (x K) (y K), by rw [kaehlerMap_smul, kmap_om_eq_om_map]⟩ ⟨-om K (x K) (y K), ?_⟩) fun a b h => linear_eq_zero K (h0 ?_)
  · rw [kaehlerMap_smul, kmap_om_eq_om_map, hω, smul_smul, map_neg, neg_mul_neg, mul_comm, h1, one_smul]
  · rw [map_neg, kmap_om_eq_om_map, hω, neg_smul, neg_neg]
  · rw [map_add, map_mul, φ.commutes, φ.commutes, add_smul, mul_smul, algebraMap_smul, algebraMap_smul, h]

end SectionsAndComplements.HyperellipticExample

open CategoryTheory AlgebraicGeometry in
theorem SectionsAndComplements.witness_exists_smooth_proper_curve_two_le_genus (K : Type) [Field K] [CharZero K] : ∃ X : Over (Spec (.of K)), SmoothOfRelativeDimension 1 X.hom ∧
    IsProper X.hom ∧ GeometricallyConnected X.hom ∧ 2 ≤ SectionsAndComplements.genus X :=
  ⟨SectionsAndComplements.HyperellipticExample.curve K, inferInstance, inferInstance, inferInstance, SectionsAndComplements.HyperellipticExample.two_le_genus_curve⟩

open CategoryTheory AlgebraicGeometry in
theorem SectionsAndComplements.witness : ∃ X : Over (Spec (.of ℚ)), SmoothOfRelativeDimension 1 X.hom ∧ IsProper X.hom ∧
    GeometricallyConnected X.hom ∧ 2 ≤ SectionsAndComplements.genus X := SectionsAndComplements.witness_exists_smooth_proper_curve_two_le_genus ℚ
