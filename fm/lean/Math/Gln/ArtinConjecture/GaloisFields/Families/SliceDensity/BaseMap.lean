import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.SliceDensity.FiniteMaps
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble ArtinGalois.Fam ArtinGaloisProofs.F8R_O
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.SliceExistenceAndDensity

theorem sub_one_mem {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime) (P : Ideal R) [P.IsPrime] (hP : (p : R) ∈ P) {u : R} {n : ℕ}
    (hu : u ^ p ^ n = 1) : u - 1 ∈ P := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (u - 1) 1 n
  rw [sub_add_cancel, hu, one_pow, mul_one] at hr
  have e : (u - 1) ^ p ^ n = -((p : R) * (u - 1) * r) := by linear_combination -hr
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance _ (e ▸ neg_mem (P.mul_mem_right _ (P.mul_mem_right _ hP)))

theorem max_le_radical {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] {p : ℕ}
    (hp : p.Prime) (_hm : (p : R) ∈ IsLocalRing.maximalIdeal R) :
    IsLocalRing.maximalIdeal R ≤ (Ideal.span {(p : R)}).radical := fun x hx => by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) hϖ
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hϖ, Ideal.mem_span_singleton] at hx
  refine ⟨n, Ideal.mem_span_singleton.2 ?_⟩
  rw [hn, Units.mul_left_dvd]
  exact pow_dvd_pow_of_dvd hx n

theorem comp_open {p : ℕ} [Fact p.Prime] {R S G : Type} [CommRing R] [CommRing S] [CommGroup G] [TopologicalSpace G]
    (f : R →+* S) {d : ℕ} (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p])) (δ : G →* Rˣ) (h : IsOfFinOrder δ) :
    IsOpen (((Units.map f.toMonoidHom).comp δ).ker : Set G) := by
  obtain ⟨M, hM, hδ⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow e hM _ (MonoidHom.ext fun g => ?_)
  show Units.map f.toMonoidHom (δ g) ^ M = 1
  rw [← map_pow, show δ g ^ M = 1 from DFunLike.congr_fun hδ g, map_one]

section
variable {p : ℕ} {A A' G H : Type} [CommRing A] [CommRing A'] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H]

theorem ker_le_radical [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [IsLocalRing A'] [PComplete p A'] (f : A →+* A') [IsLocalHom f] (ψ : Iwasawa A G →+* Iwasawa A H)
    (φ : Iwasawa A G →+* Iwasawa A' H) (hψA : ∀ a, ψ (algebraMap A _ a) = algebraMap A _ a)
    (hφA : ∀ a, φ (algebraMap A _ a) = algebraMap A' _ (f a)) (k : G → H)
    (hψG : ∀ g, ψ (Iwasawa.of A g) = Iwasawa.of A (k g))
    (hφG : ∀ g, ∃ u : A', u - 1 ∈ IsLocalRing.maximalIdeal A' ∧
      φ (Iwasawa.of A g) = Iwasawa.of A' (k g) * algebraMap A' _ u)
    {x : Iwasawa A G} (hx : φ x = 0) : ψ x ∈ (Ideal.span {(p : Iwasawa A H)}).radical := by
  let κ := IsLocalRing.ResidueField A'
  let r : A' →+* κ := IsLocalRing.residue A'
  have hp0 : (p : κ) ∈ (⊥ : Ideal κ) := by
    rw [Ideal.mem_bot, ← map_natCast r]
    exact (IsLocalRing.residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p A')
  have : PComplete p κ := PComplete.of_mem ⊥ hp0
  have key : (Iwasawa.mapCoeff H (r.comp f)).comp ψ = (Iwasawa.mapCoeff H r).comp φ := by
    refine Iwasawa.ringHom_ext' (p := p) (Iwasawa.pIdeal p κ H) Iwasawa.natCast_mem_pIdeal (fun g => ?_) (fun a => ?_) fun g => ?_
    · rw [RingHom.comp_apply, hψG, Iwasawa.mapCoeff_of]
      exact Iwasawa.of_sub_one_mem_adicIdeal _ _
    · rw [RingHom.comp_apply, RingHom.comp_apply, hψA, hφA, Iwasawa.mapCoeff_algebraMap, Iwasawa.mapCoeff_algebraMap]
      rfl
    · obtain ⟨u, hu, e⟩ := hφG g
      have hu' : r u = 1 := sub_eq_zero.1 (by rw [← map_one r, ← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).2 hu)
      rw [RingHom.comp_apply, RingHom.comp_apply, hψG, e, map_mul, Iwasawa.mapCoeff_of, Iwasawa.mapCoeff_of,
        Iwasawa.mapCoeff_algebraMap, hu', map_one, mul_one]
  have hk : ψ x ∈ RingHom.ker (Iwasawa.mapCoeff H (r.comp f)) := (RingHom.congr_fun key x).trans (by
    rw [RingHom.comp_apply, hx, map_zero])
  rw [Iwasawa.ker_mapCoeff (p := p) _ (IsNoetherian.noetherian _)] at hk
  refine Ideal.map_le_iff_le_comap.2 (fun a ha => ?_) hk
  have ha' : a ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).2 fun hu =>
    ((hu.map f).map r).ne_zero ha
  obtain ⟨n, hn⟩ := max_le_radical (IsFiniteZpModule.prime G) (PComplete.mem_maximalIdeal p A) ha'
  refine ⟨n, ?_⟩
  rw [Ideal.mem_span_singleton] at hn ⊢
  rw [← map_pow]
  simpa using map_dvd (algebraMap A (Iwasawa A H)) hn

theorem exists_phi_gen {W Δ : Type} [CommGroup W] [TopologicalSpace W] [CommGroup Δ] [TopologicalSpace Δ]
    [IsFiniteZpModule p (W × Δ)] [IsFiniteZpModule p W] [IsFiniteZpModule p Δ] [IsFiniteZpModule p H] [PComplete p A] [PComplete p A'] [IsDomain A]
    [IsDiscreteValuationRing A] [IsDomain A'] [IsDiscreteValuationRing A'] [CharZero A] [CharZero A']
    [IsNoetherianRing (Iwasawa A' H)] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (f : A →+* A') [IsLocalHom f]
    (hres : ∀ z : A', ∃ a : A, z - f a ∈ IsLocalRing.maximalIdeal A') (χ : Δ →* A'ˣ)
    (hopen : IsOpen (χ.ker : Set Δ)) (j : W →* H) (hj : Continuous j) (hj1 : Continuous (j.comp (MonoidHom.fst W Δ)))
    (hji : Function.Injective j) (N : OpenSubgroup H) (hN : ∀ h ∈ N, h ∈ j.range) :
    ∃ φ : Iwasawa A (W × Δ) →+* Iwasawa A' H, φ.Finite ∧
      (∀ o, φ (algebraMap A _ o) = algebraMap A' _ (f o)) ∧
      (∀ w d, φ (Iwasawa.of A (w, d)) = Iwasawa.of A' (j w) * algebraMap A' _ (χ d : A')) ∧
      ∀ x, φ x = 0 →
        iwasawaAlgebraMap (RingHom.id A) (j.comp (MonoidHom.fst W Δ)) hj1 x ∈ (Ideal.span {(p : Iwasawa A H)}).radical ∧
        ∀ (K : Type) [CommRing K] (κ : A' →+* K) (η : W →* Kˣ), IsOpen (η.ker : Set W) →
          ∃ F : Iwasawa A (W × Δ) →+* K, (∀ o, F (algebraMap A _ o) = κ (f o)) ∧
            (∀ w d, F (Iwasawa.of A (w, d)) = η w * κ (χ d : A')) ∧ F x = 0 := by
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime W⟩
  obtain ⟨Fs, hFA, hFG⟩ := exists_spec (H := W) f χ hopen
  let φ : Iwasawa A (W × Δ) →+* Iwasawa A' H := (Iwasawa.push A' ⟨j, hj⟩).toRingHom.comp Fs
  have hA : ∀ o, φ (algebraMap A _ o) = algebraMap A' _ (f o) := fun o => by
    show Iwasawa.push _ _ (Fs _) = _
    rw [hFA, AlgHom.commutes]
  have hG : ∀ g : W × Δ, φ (Iwasawa.of A g) = Iwasawa.of _ (j g.1) * algebraMap A' _ (χ g.2 : A') := fun g => by
    show Iwasawa.push _ _ (Fs (Iwasawa.of A (g.1, g.2))) = _
    rw [hFG, map_mul, AlgHom.commutes, Iwasawa.push_of]
    rfl
  have hu : ∀ g, (χ g : A') - 1 ∈ IsLocalRing.maximalIdeal A' := fun g => by
    obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem (p := p) (ArtinGaloisProofs.F8_zero.kerOpenSubgroup χ hopen)
    refine sub_one_mem (IsFiniteZpModule.prime W) _ (PComplete.mem_maximalIdeal p _) (n := n) ?_
    rw [← Units.val_pow_eq_pow_val, ← map_pow, show χ (g ^ p ^ n) = 1 from hn g, Units.val_one]
  refine ⟨φ, finite_phi (p := p) f hres φ hA (fun g => ?_) N ?_, hA, fun w d => hG (w, d), fun x hx => ⟨?_, fun K _ κ η hη => ?_⟩⟩
  · rw [hG, map_mul, Iwasawa.aug_of, one_mul, AlgHom.commutes]
    exact hu g.2
  · intro h hh
    obtain ⟨w, rfl⟩ := hN h hh
    exact ⟨(w, 1), by rw [hG, map_one, Units.val_one, map_one, mul_one]⟩
  · refine ker_le_radical f _ φ (fun o => ?_) hA (fun g => j g.1) (fun g => ?_) (fun g => ⟨_, hu g.2, hG g⟩) hx
    · show Iwasawa.push _ _ (Iwasawa.mapCoeff _ _ (algebraMap A _ o)) = _
      rw [Iwasawa.mapCoeff_algebraMap, AlgHom.commutes]
      rfl
    · show Iwasawa.push _ _ (Iwasawa.mapCoeff _ _ (Iwasawa.of A g)) = _
      rw [Iwasawa.mapCoeff_of, Iwasawa.push_of]
      rfl
  · obtain ⟨E, hEA, hEG⟩ := ArtinGaloisProofs.F8_zero.exists_evalHom κ η hη
    refine ⟨E.comp Fs, fun o => ?_, fun w d => ?_, ?_⟩
    · rw [RingHom.comp_apply, hFA, hEA]
    · rw [RingHom.comp_apply, hFG, map_mul, hEG, hEA]
    · have h0 : Fs x = 0 := Iwasawa.push_injective (p := p) (φ := ⟨j, hj⟩) hji (hx.trans (map_zero _).symm)
      rw [RingHom.comp_apply, h0, map_zero]

end

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0}

omit [CanP] in
theorem charZero_wittVectorRing (c : Coef B) : CharZero c.WW :=
  ⟨fun a b h => by
    have h1 : cstQ B.p (a : Ql B.p) = cstQ B.p (b : Ql B.p) := by
      rw [map_natCast, map_natCast]
      simpa using congrArg (Subring.subtype (ArtinGalois.Fam.WW (Oof B c.Ep))) h
    exact Nat.cast_injective ((cstQ B.p).injective h1)⟩

omit [CanP] in
theorem range_open (hF10 : AxisWeightMapUnique) (j : WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j) {m : ℕ}
    (eW : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) : ∃ N : OpenSubgroup A.Wax, ∀ h ∈ N, h ∈ j.range := by
  have := ((hF10 B D A).2 j hj).2
  have : CompactSpace (WeightGroup D) := eW.toHomeomorph.symm.compactSpace
  refine ⟨⟨j.range, Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_⟩, fun _ h => h⟩
  rw [MonoidHom.coe_range]
  exact (isCompact_range hj.1).isClosed

omit [CanP] in
theorem WW_isAdicComplete_and_isUnit_iff (hO : CoefficientRingProperties) (c : Coef B) : PComplete B.p c.WW ∧ ∃ _ : IsDomain c.WW,
    ∃ _ : IsDiscreteValuationRing c.WW, IsAdicComplete (IsLocalRing.maximalIdeal c.WW) c.WW ∧
      (∀ x : c.WW, IsUnit x ↔ ‖(x : PadicComplexUltrapower B.p)‖ = 1) := by
  obtain ⟨-, -, hp⟩ := pcO hO c
  obtain ⟨⟨_, _, -, -, -, -, ⟨i, j, hc, -, -, hu⟩⟩, -⟩ := hO B c
  exact ⟨hp, i, j, hc, hu⟩

theorem exists_phi (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hF10 : AxisWeightMapUnique) (a : Axis A 𝓕) (b : FiniteOrderDiamondBase D c) :
    ∃ φ : SrW D c →+* A.IW b.c', φ.Finite ∧
      (∀ (o : c.WW) (o' : b.c'.WW), o.1 = o'.1 → φ (algebraMap c.WW _ o) = algebraMap b.c'.WW _ o') ∧
      (∀ (w : WeightGroup D) (e : Dg D), φ (Iwasawa.of c.WW (w, e)) =
        Iwasawa.of _ (a.j w) * algebraMap b.c'.WW _ (oW b.c' (b.δ e : b.c'.O))) ∧
      ∀ x, φ x = 0 → 𝓕.sW x ∈ a.ExtendedHeckeIdeal ∧ ∀ η : WeightGroup D →* (PadicComplexUltrapower B.p)ˣ, IsOpen (η.ker : Set (WeightGroup D)) →
        ∃ F : SrW D c →+* PadicComplexUltrapower B.p, (∀ o : c.WW, F (algebraMap c.WW _ o) = o) ∧
          (∀ w d, F (Iwasawa.of c.WW (w, d)) = η w * cstQ B.p ((b.δ d : b.c'.O) : Ql B.p)) ∧ F x = 0 := by
  have hw := WW_isAdicComplete_and_isUnit_iff hO c
  have hw' := WW_isAdicComplete_and_isUnit_iff hO b.c'
  have hpW := hw.1
  have hpW' := hw'.1
  have := hw.2.choose
  have := hw'.2.choose
  have := hw.2.choose_spec.choose
  have := hw'.2.choose_spec.choose
  have hcW := hw.2.choose_spec.choose_spec.1
  have hcW' := hw'.2.choose_spec.choose_spec.1
  have huW := hw.2.choose_spec.choose_spec.2
  have huW' := hw'.2.choose_spec.choose_spec.2
  have hW := (hO B c).2
  have := hcW
  have := hcW'
  have := charZero_wittVectorRing c
  have := charZero_wittVectorRing b.c'
  have eW := (hS B D c).1.choose_spec.some
  have e := (ArtinGaloisProofs.F8_zero.exists_torusEquiv (r := D.r) eW).some
  have := ArtinGaloisProofs.F8_zero.zpFinite e
  have := ArtinGaloisProofs.F8_zero.zpFinite eW
  have := ArtinGaloisProofs.F8_zero.zpFinite (ContinuousMulEquiv.refl A.Wax)
  have := ArtinGaloisProofs.F8_zero.zpFinite (ContinuousMulEquiv.refl (Dg D))
  let e2 : Dg D ≃ₜ* Multiplicative (Fin D.r → ℤ_[B.p]) := ContinuousMulEquiv.refl _
  have hle := hW b.c' b.le
  let f := wittVectorRingInclusion hle
  have : IsLocalHom f := ⟨fun x hx => (huW x).2 (by
    have := (huW' _).1 hx
    exact (congrArg norm (sub_coe _ _ hle x)).symm.trans this)⟩
  let χ : Dg D →* b.c'.WWˣ := (Units.map (oW b.c').toMonoidHom).comp b.δ
  have hopen := comp_open (oW b.c') e2 b.δ b.fin
  have : IsNoetherianRing (A.IW b.c') := isNoetherianRing_of_ringEquiv _
    (Iwasawa.coords b.c'.WW (ContinuousMulEquiv.refl A.Wax)).toRingEquiv.symm
  have hN := range_open hF10 a.j a.hj eW
  have hres : ∀ z : b.c'.WW, ∃ w : c.WW, z - f w ∈ IsLocalRing.maximalIdeal b.c'.WW := fun z => by
    obtain ⟨w, hw⟩ := wittVectorRingInclusion_residue c b.c' z
    refine ⟨w, (IsLocalRing.mem_maximalIdeal _).2 fun hz => ?_⟩
    have := (huW' _).1 hz
    have e : ((z - f w : b.c'.WW) : PadicComplexUltrapower B.p) = (z : PadicComplexUltrapower B.p) - (w : PadicComplexUltrapower B.p) := by
      show (z : PadicComplexUltrapower B.p) - ((f w : b.c'.WW) : PadicComplexUltrapower B.p) = _
      exact congrArg _ (sub_coe _ _ hle w)
    rw [e] at this
    exact hw.ne this
  obtain ⟨φ, hfin, hA, hG, hker⟩ := exists_phi_gen (p := B.p) f hres χ hopen a.j a.hj.1
    (a.hj.1.comp continuous_fst) ((hF10 B D A).2 a.j a.hj).1 hN.choose hN.choose_spec
  · refine ⟨φ, hfin, fun o o' h => ?_, fun w d => hG w d, fun x hx => ⟨?_, fun η hη => ?_⟩⟩
    · rw [hA]
      exact congrArg _ (Subtype.ext ((sub_coe _ _ hle o).trans h))
    · refine Ideal.mem_comap.2 ?_
      rw [a.αWS]
      exact (hker x hx).1
    · obtain ⟨F, hF1, hF2, hF3⟩ := (hker x hx).2 _ (ArtinGalois.Fam.WW (Oof B b.c'.Ep)).subtype η hη
      exact ⟨F, fun o => (hF1 o).trans (sub_coe _ _ hle o), fun w d => hF2 w d, hF3⟩

end ArtinGaloisProofs.SliceExistenceAndDensity
