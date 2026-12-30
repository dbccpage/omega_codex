import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Covers.GenusUniqueness

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P]
omit [Fact p.Prime] in
theorem exists_openNormalSubgroup_le_index_prime_pow (hP : IsProPGroup₃ p P) {O : Subgroup P} (o : IsOpen (O : Set P)) : ∃ (N : OpenNormalSubgroup P) (a : ℕ), N.toSubgroup ≤ O ∧ N.toSubgroup.index = p ^ a := by
  obtain ⟨N, h⟩ := exists_openNormalSubgroup_coset_subset_nhds (o.mem_nhds O.one_mem)
  obtain ⟨a, e⟩ := hP N.toOpenSubgroup
  exact ⟨N, a, fun x m => h x (by rw [map_one, eq_comm]; exact (QuotientGroup.eq_one_iff x).2 m), e⟩
variable {C : FunctionFieldGaloisData} [Algebra C.k C.Ω] [IsScalarTower C.k C.M C.Ω] {Z : Type} [Field Z] [Algebra (RatFunc C.k) Z] [FiniteDimensional (RatFunc C.k) Z] [Algebra C.k Z]
  [IsScalarTower C.k (RatFunc C.k) Z] [Algebra Z C.Ω] [IsAlgClosure Z C.Ω] [IsScalarTower C.k Z C.Ω] [Algebra C.M Z] [IsScalarTower C.M Z C.Ω]
  {π : C.H →* P} {O : Subgroup P} {ρ : (C.Ω ≃ₐ[Z] C.Ω) →* C.H} (hρ : ∀ γ z, ρ γ z = γ z) (hU : ∀ δ, π δ ∈ O ↔ ∃ γ, ρ γ = δ) (o : IsOpen (O : Set P)) (hP : IsProPGroup₃ p P)
omit [Algebra C.k C.Ω] [IsScalarTower C.k C.M C.Ω] [Algebra (RatFunc C.k) Z] [FiniteDimensional (RatFunc C.k) Z] [IsScalarTower C.k (RatFunc C.k) Z] [IsAlgClosure Z C.Ω] [IsScalarTower C.k Z C.Ω] in
theorem valuationSubring_comap_eq_place_comap {y : Place C.k Z} {X : ValuationSubring C.Ω} (h : X.comap (algebraMap Z C.Ω) = y.1) : X.comap (algebraMap C.M C.Ω) = y.1.comap (algebraMap C.M Z) := by
  rw [← h, IsScalarTower.algebraMap_eq C.M Z C.Ω]; rfl
include hρ hU o hP
omit [Algebra (RatFunc C.k) Z] [FiniteDimensional (RatFunc C.k) Z] [IsScalarTower C.k (RatFunc C.k) Z] in
theorem cover_group_eq_openSubgroup {S : Finset (Place C.k C.M)} {S' : Finset (Place C.k Z)} (hS : ∀ y, y ∈ S' ↔ ∃ V ∈ S, y.1.comap (algebraMap C.M Z) = V.1) (hπ : Grp p S π)
    (π' : (C.Ω ≃ₐ[Z] C.Ω) →* O) (h : ∀ γ, (π' γ).1 = π (ρ γ)) : Grp p S' π' := by
  have := puncturedCurve_functionField_charZero C
  have : CharZero Z := charZero_of_injective_algebraMap (algebraMap C.k Z).injective
  have := isGalois_of_isAlgClosure_charZero₂ C.M C.Ω
  have := isGalois_of_isAlgClosure_charZero₂ Z C.Ω
  have rc : Continuous ρ := continuous_algEquiv_of_eventually_eq _ fun x z => by simpa only [hρ] using (isOpen_setOf_algEquiv_apply_eq z (x z)).mem_nhds rfl
  have ri : Function.Injective ρ := fun a b e => AlgEquiv.ext fun z => by rw [← hρ, e, hρ]
  have rr : ρ.range = O.comap π := Subgroup.ext fun δ => (hU δ).symm
  refine ⟨continuous_induced_rng.2 ((hπ.1.comp rc).congr fun γ => (h γ).symm), fun x => ?_, fun γ => ?_⟩
  · obtain ⟨δ, e⟩ := hπ.2.1 x
    obtain ⟨γ, rfl⟩ := (hU δ).1 (e ▸ x.2)
    exact ⟨γ, Subtype.ext ((h γ).trans e)⟩
  rw [Subtype.ext_iff, h]
  refine (hπ.2.2 _).trans ⟨fun m N n1 n2 ⟨b, n3⟩ n4 => ?_, fun m N n1 n2 ⟨b, n3⟩ n4 => m (N.comap ρ) (n1.comap _) (n2.preimage rc) ?_ fun y X δ a c => ?_⟩
  · obtain ⟨W, a, w1, w2⟩ := exists_openNormalSubgroup_le_index_prime_pow hP o
    have : (N.map ρ).FiniteIndex := ⟨by
      rw [Subgroup.index_map_of_injective _ ri, n3, rr, Subgroup.index_comap_of_surjective _ hπ.2.1]
      have := O.quotient_finite_of_isOpen o
      exact mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) Subgroup.index_ne_zero_of_finite⟩
    obtain ⟨_, x, e⟩ := mem_of_inertia_mem_of_fixesMaxProP p (N.map ρ) (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (((N.isClosed_of_isOpen n2).isCompact.image rc).isClosed)) (e := a + b) (fun g => by
      obtain ⟨x, e⟩ := (hU (g ^ p ^ a)).1 (w1 (by rw [map_pow, ← w2]; exact Subgroup.pow_index_mem _ _))
      exact ⟨x ^ p ^ b, n3 ▸ N.pow_index_mem x, by rw [map_pow, e, pow_add, pow_mul]⟩) (fun V X δ a c => by
      obtain ⟨x, rfl⟩ := (hU δ).1 ((hπ.2.2 δ).2 (inG_of_inertia_of_not_mem p a c) ▸ O.one_mem)
      obtain ⟨y, e⟩ := exists_place_eq_comap (M := Z) (algebraMap_mem_and_ne_top_of_comap_eq_place c.1).1 (algebraMap_mem_and_ne_top_of_comap_eq_place c.1).2
      refine ⟨x, n4 y X x (fun m => ?_) ⟨e, fun z => hρ x z ▸ c.2 z⟩, rfl⟩
      obtain ⟨V', v1, v2⟩ := (hS y).1 m
      exact a (Subtype.ext (v2.symm.trans ((valuationSubring_comap_eq_place_comap e).symm.trans c.1)) ▸ v1)) m
    exact ri e ▸ x
  · rw [Subgroup.index_comap]
    exact ((Nat.dvd_prime_pow Fact.out).1 (n3 ▸ N.relIndex_dvd_index_of_normal _)).imp fun _ h => h.2
  · obtain ⟨V, e⟩ := exists_place_eq_comap (M := C.M) (algebraMap_mem_and_ne_top_of_comap_eq_place c.1).1 (algebraMap_mem_and_ne_top_of_comap_eq_place c.1).2
    exact n4 V X _ (fun m => a ((hS y).2 ⟨V, m, (valuationSubring_comap_eq_place_comap c.1).symm.trans e⟩)) ⟨e, fun z => (hρ δ z).symm ▸ c.2 z⟩
variable {ε : ℕ → C.k} {V : Place C.k C.M} {X : ValuationSubring C.Ω} {ν : C.H} (hπ : Continuous π) (hε : Eps p ε) (hν : NuO p ε V X ν)
include hπ hε hν
omit hρ hU [Algebra C.k C.Ω] [IsScalarTower C.k C.M C.Ω] in
theorem exists_conj_pow_mul_inv_pow_mem_of_Ine {δ} (h : Ine V X δ) : ∃ m : ℕ, ∀ (n : ℕ) x, x * (π δ ^ n * (π ν ^ (m * n))⁻¹) * x⁻¹ ∈ O := by
  have : IsAlgClosed C.Ω := IsAlgClosure.isAlgClosed (R := C.M)
  obtain ⟨N, a, w1, w2⟩ := exists_openNormalSubgroup_le_index_prime_pow hP o
  have hn : 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos a
  have := finite_quotient_openNormalSubgroup N
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap C.M C.Ω t) hn
  obtain ⟨m, hm⟩ := exists_apply_root_eq_pow_mul _ _ hn (hε a).1 δ r t hr ht.1
  have h1 := (inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε V hε).2.2 X ν δ t a m r (P ⧸ N.toSubgroup) ((QuotientGroup.mk' N.toSubgroup).comp π) hν h ht (dvd_of_eq w2)
    ((isLocallyConstant_quotient_mk_openNormalSubgroup N).comp_continuous hπ) hr hm
  refine ⟨m, fun n x => w1 (Subgroup.Normal.conj_mem inferInstance _ ?_ x)⟩
  rw [← QuotientGroup.ker_mk' N.toSubgroup, MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_pow, pow_mul]
  exact mul_inv_eq_one.2 (congrArg (· ^ n) h1)
theorem cover_canonical_generator_eq_prime_pow (c : Multiplicative ℤ_[p] →* P) (c1 : c (ofAdd 1) = π ν) {e : ℕ} (he : ∀ t : ℤ_[p], c (ofAdd t) ∈ O ↔ (p : ℤ_[p]) ^ e ∣ t) {y : Place C.k Z} {μ}
    (hμ : NuO p ε y X μ) : π (ρ μ) = c (ofAdd (p ^ e)) := by
  have := puncturedCurve_functionField_charZero C
  have : IsAlgClosed C.Ω := IsAlgClosure.isAlgClosed (R := C.M)
  have hy := (valuationSubring_comap_eq_place_comap hμ.1.1).symm.trans hν.1.1
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨s, hs⟩ := exists_isUnif_thm y
  have t0 := (map_ne_zero (algebraMap C.M Z)).2 ht.1
  have t1 := ((val_lt_one_iff y _).1 ((valuation_map_lt_one_iff₆ (algebraMap C.M Z) (fun z => by rw [← hy]; rfl) t).2 ht.2.1)).resolve_left t0
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans t1)
  have a5 := IsScalarTower.algebraMap_apply C.M Z C.Ω
  have k1 := puncturedCurve_key hP hπ hε hν (δ := ρ μ) (u := d) ⟨hν.1.1, fun z => (hρ μ z).symm ▸ hμ.1.2 z⟩ (fun t' n r h1 h2 => by
    have hn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
    obtain ⟨τ, h3⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap Z C.Ω s) hn
    rw [hρ, apply_root_eq_zpow_mul_of_dvd_ord_sub hμ.1 hs ((map_ne_zero (algebraMap C.M Z)).2 h1.1) hn h3 (hμ.2 s n τ hs h3) (a5 t' ▸ h2) (m := ((PadicInt.toZModPow n (d : ℤ_[p])).val : ℕ)) (by
      rw [ord_algebraMap_eq_of_uniformizers hy h1 ht, hd, map_natCast, ZMod.val_natCast]; exact (Nat.mod_modEq _ _).dvd), zpow_natCast, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]) c c1
  have cn : ∀ n : ℕ, c (ofAdd (n : ℤ_[p])) = π ν ^ n := fun n => by rw [← c1, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  suffices d = p ^ e by rw [k1, this, Nat.cast_pow]
  refine Nat.dvd_antisymm ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun q a u w => ?_) ?_
  · have := Fact.mk u
    have hn := pow_pos u.pos a
    obtain ⟨σ, x⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap Z C.Ω s) hn
    obtain ⟨τ, z⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap C.M C.Ω t) hn
    have τ0 : τ ≠ 0 := fun e => ht.1 (by simpa [e, zero_pow hn.ne'] using z.symm)
    have := pow_dvd_ord_of_Ine_fixes_root (q := q) (e := a) hν.1.1 (pow_ne_zero (p ^ e) ht.1) (r := τ ^ p ^ e) (by rw [pow_right_comm, z, map_pow]) fun δ i => by
      obtain ⟨m, hm⟩ := exists_conj_pow_mul_inv_pow_mem_of_Ine o hP hπ hε hν i
      have := mul_mem (hm (p ^ e) 1) (cn _ ▸ (he (m * p ^ e : ℕ)).2 (by simp))
      rw [one_mul, inv_one, mul_one, inv_mul_cancel_right, ← map_pow] at this
      obtain ⟨γ, g⟩ := (hU _).1 this
      have f := apply_root_eq_zpow_mul_of_dvd_ord_sub (δ := γ) ⟨hμ.1.1, fun z => by rw [← hρ, g]; exact (valuationRingStabiliser X).pow_mem i.2 _ z⟩ hs t0 hn x (div_mul_cancel₀ _ fun e => hs.1 (by simpa [e, zero_pow hn.ne'] using x.symm)).symm
        (a5 t ▸ z) (m := 0) (by rw [hd, sub_zero]; exact_mod_cast w)
      obtain ⟨v, -, hv⟩ := exists_rootOfUnity_mul_of_pow_eq (k := C.k) hn τ0 (s := δ τ) (by rw [← map_pow, z, AlgEquiv.commutes])
      rw [← hρ, g, pow_apply_eq_algebraMap_pow_mul hv, zpow_zero, mul_left_inj' τ0] at f
      rw [map_pow, hv, mul_pow, ← map_pow, f, one_mul]
    rw [ord_pow, ord_unif V ht, mul_one] at this
    exact_mod_cast this
  · have := (he d).1 (k1 ▸ (hU _).2 ⟨μ, rfl⟩)
    exact_mod_cast (PadicInt.pow_p_dvd_int_iff e d).1 (by exact_mod_cast this)
end ProPGrothendieck.OrbifoldSurfaceGroup
