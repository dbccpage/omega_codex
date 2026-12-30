import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k] {n : ℕ}
theorem map_cpow_neg_eq_of_map_unramified_eq {v : AutomorphicTensorProduct.Pl k} {Z Z' : Multiset ℂ}
    (e : Z.map (fun z => ch (nu (ptV k v) z)) = Z'.map (fun z => ch (nu (ptV k v) z))) :
    Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) = Z'.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) := by
  have := congrArg (Multiset.map fun a => (cc a (SymplecticTransfer.unif v) : ℂ)) e
  simp only [Multiset.map_map, Function.comp_def, centralChar_charClass (nu_cont _)] at this
  have h2 : ∀ z, ((nu (ptV k v) z (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-z) := fun z => SupportCharacterSeparation.nu_unif (x := ptV k v) z
  simpa only [h2] using this
variable (gl : Glob)
include gl
theorem sat_card (π : Cusp k (Fin n)) (hn : 0 < n) {v : AutomorphicTensorProduct.Pl k} (s : (π.loc v).Sph) : (sat (π.loc v)).card = n := by
  obtain ⟨Z, e, a⟩ := SupportCharacterSeparation.sat_ex gl π hn s
  have d : dm (localComponentClass π v) = n := (gl k n π v hn).2.2.2.1
  have r := rk_supp (show 0 < dm (localComponentClass π v) by omega)
  rw [a, d] at r
  simp only [rk, Multiset.map_map, Function.comp_def, dim_charClass (nu_cont _), Multiset.map_const', Multiset.sum_replicate,
    smul_eq_mul, mul_one] at r
  rw [e, Multiset.card_map, r]
theorem sat_dual (π : Cusp k (Fin n)) (hn : 0 < n) {v : AutomorphicTensorProduct.Pl k} (s : (π.loc v).Sph) (s' : (π.dual.loc v).Sph) :
    sat (π.dual.loc v) = (sat (π.loc v)).map (·⁻¹) := by
  obtain ⟨Z, e, a⟩ := SupportCharacterSeparation.sat_ex gl π hn s
  obtain ⟨Z', e', a'⟩ := SupportCharacterSeparation.sat_ex gl π.dual hn s'
  have du : localComponentClass π.dual v = mirrorClass (localComponentClass π v) := (gl k n π v hn).2.2.2.2.2.1
  have d : dm (localComponentClass π v) = n := (gl k n π v hn).2.2.2.1
  rw [du, support_classDual (show 0 < dm (localComponentClass π v) by omega), a, Multiset.map_map] at a'
  have h1 : Z.map (mirrorClass ∘ fun z => ch (nu (ptV k v) z)) = (Z.map Neg.neg).map (fun z => ch (nu (ptV k v) z)) := by
    simp only [Multiset.map_map, Function.comp_def, classDual_character, nu_neg]
  rw [h1] at a'
  have q := map_cpow_neg_eq_of_map_unramified_eq a'.symm
  rw [e', q, e, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [Complex.cpow_neg]
theorem satake_conj_of_isSplitCompletionIso (π : Cusp k (Fin n)) (hn : 0 < n) {σ : k ≃+* k} {u v : AutomorphicTensorProduct.Pl k} {e : (ptV k u).K ≃+* (ptV k v).K}
    (hs : IsSplitCompletionIso σ.toRingHom u v e) (s : (π.loc v).Sph) (s' : ((π.cj σ).loc u).Sph) :
    sat ((π.cj σ).loc u) = sat (π.loc v) := by
  obtain ⟨Z, e1, a⟩ := SupportCharacterSeparation.sat_ex gl π hn s
  obtain ⟨Z', e2, a'⟩ := SupportCharacterSeparation.sat_ex gl (π.cj σ) hn s'
  have cj : localComponentClass (π.cj σ) u = pull e.toRingHom (localComponentClass π v) := ((gl k n π v hn).2.2.2.2.2.2.2.2.1 σ).2 u e hs
  have d : dm (localComponentClass π v) = n := (gl k n π v hn).2.2.2.1
  have tp := splE_aut hs
  rw [cj, supp_pull tp (show 0 < dm (localComponentClass π v) by omega), a, Multiset.map_map] at a'
  have h1 : Z.map (pull e.toRingHom ∘ fun z => ch (nu (ptV k v) z)) = Z.map (fun z => ch (nu (ptV k u) z)) :=
    Multiset.map_congr rfl fun z _ => by simp only [Function.comp_def, pull_character_class, nu_pull tp]
  rw [h1] at a'
  have q := map_cpow_neg_eq_of_map_unramified_eq a'.symm
  rw [e2, q, e1]
  refine Multiset.map_congr rfl fun z _ => ?_
  have hq : SymplecticTransfer.qv u = SymplecticTransfer.qv v := tp.q
  rw [hq]
end BaseChangeAndInduction
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem ae_below {σ : k ≃+* k} {P : AutomorphicTensorProduct.Pl k → Prop} (H : ∀ᶠ u in cofinite, P u) :
    ∀ᶠ v in cofinite, P (below σ.toRingHom v) := by
  rw [Filter.eventually_cofinite] at *
  exact H.preimage ((below_aut_inj σ).injOn)
variable (gl : Glob)
include gl
theorem ae_sph (A : Isob k) : ∀ᶠ v in cofinite, ∀ π ∈ A, (π.f.loc v).Sph := by
  have := (Filter.eventually_all_finset A.toFinset).2 fun π _ => SupportCharacterSeparation.sph_ae gl π.f π.2
  exact this.mono fun v h π m => h π (Multiset.mem_toFinset.2 m)
theorem ae_card (A : Isob k) : ∀ᶠ v in cofinite, (satI A v).card = rank A ∧ ∀ a ∈ satI A v, a ≠ 0 := by
  filter_upwards [ae_sph gl A] with v h
  refine ⟨?_, fun a m => ?_⟩
  · rw [satI, Multiset.card_bind, rank]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun π m => sat_card gl π.f π.2 (h π m))
  · obtain ⟨π, m, ha⟩ := Multiset.mem_bind.1 m
    exact SupportCharacterSeparation.sat_ne gl π.f π.2 (h π m) a ha
theorem ae_dual (A : Isob k) : ∀ᶠ v in cofinite, satI (dualI A) v = (satI A v).map (·⁻¹) := by
  filter_upwards [ae_sph gl A, ae_sph gl (dualI A)] with v h h'
  rw [satI, satI, dualI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π m => ?_
  exact sat_dual gl π.f π.2 (h π m) (h' _ (Multiset.mem_map_of_mem _ m))
theorem ae_tw (A : Isob k) (η : Hecke k) :
    ∀ᶠ v in cofinite, satI (twI η A) v = (satI A v).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ)) := by
  filter_upwards [ae_sph gl A, ae_sph gl (twI η A)] with v h h'
  rw [satI, satI, twI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π m => ?_
  exact SupportCharacterSeparation.sat_tw gl π.f π.2 η (h π m) (h' _ (Multiset.mem_map_of_mem _ m))
theorem eventually_isobaricSatake_conj (A : Isob k) (σ : k ≃+* k) : ∀ᶠ v in cofinite, satI (cjI σ A) (below σ.toRingHom v) = satI A v := by
  filter_upwards [ae_sph gl A, ae_below (σ := σ) (ae_sph gl (cjI σ A))] with v h h'
  rw [satI, satI, cjI, Multiset.bind_map]
  refine Multiset.bind_congr fun π m => ?_
  obtain ⟨e, he⟩ := ((gl k _ π.f v π.2).2.2.2.2.2.2.2.2.1 σ).1
  exact satake_conj_of_isSplitCompletionIso gl π.f π.2 he (h π m) (h' _ (Multiset.mem_map_of_mem _ m))
end BaseChangeAndInduction
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem multiset_map_finset_sum₇ {I : Type} (s : Finset I) (F : I → Multiset ℂ) (g : ℂ → ℂ) :
    (∑ i ∈ s, F i).map g = ∑ i ∈ s, (F i).map g := map_sum (Multiset.mapAddMonoidHom g) F s
theorem char_norm_uniformizer {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und h w = v) (χ : Chr (ptV k v))
    (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (v := v) χ) : ((cN h w χ (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = ((χ (SymplecticTransfer.unif v) : ℂˣ) : ℂ) ^ fd h w := by
  subst hw
  have := (LocalCoefficients.BaseChangeRankOne.ur_norm_of_ur (pointUnder_le h w) (c := χ) u).2
  have e5 : AutomorphicRepresentationsGL.relativeResidueDegree₂ (ptU h w).k (ptV k' w).k (ptU h w).P = fd h w := inertiaDegree_eq_residueDegree h w
  rw [e5] at this
  exact (congrArg Units.val this).trans (Units.val_pow_eq_pow_val _ _)
theorem tw_const {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und h w = v) (η : Hecke k)
    (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (v := v) (η.loc v)) :
    (((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η).loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = ((η.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) ^ fd h w := by
  have e := localCharacter_nmH_eq_characterCompNorm hw η
  simp only [lch] at e
  rw [e]; exact char_norm_uniformizer hw _ u
variable (gl : Glob)
include gl
theorem isWeakInduction_dual {h : k ≤ k'} {A : Isob k} {A' : Isob k'} (H : IsWeakAutomorphicInduction h A' A) : IsWeakAutomorphicInduction h (dualI A') (dualI A) := by
  filter_upwards [H, ae_card gl A, ae_dual gl A, (eventually_iff_forall_placesOver (h := h)).1 (ae_card gl A'), (eventually_iff_forall_placesOver (h := h)).1 (ae_dual gl A'),
    ae_card gl (dualI A), (eventually_iff_forall_placesOver (h := h)).1 (ae_card gl (dualI A'))] with v e c d c' d' cd cd'
  have E := (eulerPolynomial_eq_finprod_iff_satake_eq_nthRoots c.2 fun w hw => (c' w hw).2).1 e
  refine (eulerPolynomial_eq_finprod_iff_satake_eq_nthRoots cd.2 fun w hw => (cd' w hw).2).2 ?_
  rw [d, E, multiset_map_finset_sum₇]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [d' w hw, Multiset.map_bind, Multiset.bind_map]
  exact Multiset.bind_congr fun a m => (nthRoots_inv (fd_pos h w) ((c' w hw).2 a m)).symm
theorem isWeakInduction_twist₂ {h : k ≤ k'} {A : Isob k} {A' : Isob k'} (H : IsWeakAutomorphicInduction h A' A) (η : Hecke k) :
    IsWeakAutomorphicInduction h (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) A') (twI η A) := by
  filter_upwards [H, ae_card gl A, ae_tw gl A η, (eventually_iff_forall_placesOver (h := h)).1 (ae_card gl A'),
    (eventually_iff_forall_placesOver (h := h)).1 (ae_tw gl A' (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η)), ae_card gl (twI η A),
    (eventually_iff_forall_placesOver (h := h)).1 (ae_card gl (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) A')), LocalCoefficients.BaseChangeRankOne.unr_ae η] with v e c t c' t' ct ct' u
  have E := (eulerPolynomial_eq_finprod_iff_satake_eq_nthRoots c.2 fun w hw => (c' w hw).2).1 e
  refine (eulerPolynomial_eq_finprod_iff_satake_eq_nthRoots ct.2 fun w hw => (ct' w hw).2).2 ?_
  rw [t, E, multiset_map_finset_sum₇]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [t' w hw, tw_const (mem_placesOver₆.1 hw) η u, Multiset.map_bind, Multiset.bind_map]
  exact Multiset.bind_congr fun a m => (nthRoots_mul (fd_pos h w) ((c' w hw).2 a m) (Units.ne_zero _)).symm
theorem weakBaseChange_dual {h : k ≤ k'} {A : Isob k} {A' : Isob k'} (H : WBC h A A') : WBC h (dualI A) (dualI A') := by
  filter_upwards [H, ae_dual gl A', eventually_placeUnder (h := h) (ae_dual gl A)] with w e d d0
  rw [d, e, d0, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => by simp [inv_pow]
theorem weakBaseChange_twist {h : k ≤ k'} {A : Isob k} {A' : Isob k'} (H : WBC h A A') (η : Hecke k) :
    WBC h (twI η A) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) A') := by
  filter_upwards [H, ae_tw gl A' (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η), eventually_placeUnder (h := h) (ae_tw gl A η), eventually_placeUnder (h := h) (LocalCoefficients.BaseChangeRankOne.unr_ae η)]
    with w e t t0 u
  rw [t, e, t0, tw_const rfl η u, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => by simp [mul_pow]
end BaseChangeAndInduction
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem below_aut_surj (σ : k ≃+* k) : Function.Surjective (below σ.toRingHom : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) := fun v => by
  obtain ⟨u, hu⟩ := (AutomorphicRepresentationsGL.plE σ).symm.surjective v
  refine ⟨(AutomorphicRepresentationsGL.plE σ).symm v, ?_⟩
  have e := (over_below σ ((AutomorphicRepresentationsGL.plE σ).symm v)).eq
  rw [Equiv.apply_symm_apply] at e
  exact e
theorem ae_of_below {σ : k ≃+* k} {P : AutomorphicTensorProduct.Pl k → Prop} (H : ∀ᶠ u in cofinite, P (below σ.toRingHom u)) :
    ∀ᶠ v in cofinite, P v := by
  rw [Filter.eventually_cofinite] at *
  refine (H.image (below σ.toRingHom)).subset fun v hv => ?_
  obtain ⟨u, rfl⟩ := below_aut_surj σ v
  exact ⟨u, hv, rfl⟩
theorem absNorm_below {K : Fld} [NumberField K] (σ : K ≃+* K) (w : AutomorphicTensorProduct.Pl K) :
    Ideal.absNorm (below σ.toRingHom w).asIdeal = Ideal.absNorm w.asIdeal := by
  have := (over_below σ w).residue_card_eq_of_over
  simp only [SymplecticTransfer.qv] at this
  exact_mod_cast this.symm
section
variable {h : k ≤ k'} {c : k ≃+* k} {c' : k' ≃+* k'} (hc : ∀ a, c' (incl h a) = incl h (c a))
include hc
theorem placeUnder_below_comm (w : AutomorphicTensorProduct.Pl k') : und h (below c'.toRingHom w) = below c.toRingHom (und h w) := by
  show below (incl h) (below c'.toRingHom w) = below c.toRingHom (below (incl h) w)
  rw [← below_comp, ← below_comp]
  congr 1; exact RingHom.ext hc
theorem fd_below_c (w : AutomorphicTensorProduct.Pl k') : fd h (below c'.toRingHom w) = fd h w := by
  rw [fd, fd, placeUnder_below_comm hc, absNorm_below c', absNorm_below c (und h w)]
end
variable (gl : Glob)
include gl
theorem weakBaseChange_conj {h : k ≤ k'} {A : Isob k} {A' : Isob k'} (H : WBC h A A') (c : k ≃+* k) (c' : k' ≃+* k')
    (hc : ∀ a, c' (incl h a) = incl h (c a)) : WBC h (cjI c A) (cjI c' A') := by
  refine ae_of_below (σ := c') ?_
  filter_upwards [H, eventually_isobaricSatake_conj gl A' c', eventually_placeUnder (h := h) (eventually_isobaricSatake_conj gl A c)] with w e a a0
  rw [a, e, ← a0, placeUnder_below_comm hc, fd_below_c hc]
theorem isWeakInduction_conj {h : k ≤ k'} {A : Isob k} {A' : Isob k'} (H : IsWeakAutomorphicInduction h A' A) (c : k ≃+* k) (c' : k' ≃+* k')
    (hc : ∀ a, c' (incl h a) = incl h (c a)) : IsWeakAutomorphicInduction h (cjI c' A') (cjI c A) := by
  refine ae_of_below (σ := c) ?_
  filter_upwards [H, eventually_isobaricSatake_conj gl A c, (eventually_iff_forall_placesOver (h := h)).1 (eventually_isobaricSatake_conj gl A' c')] with v e a a'
  have r : ∀ (u : AutomorphicTensorProduct.Pl k) (F : AutomorphicTensorProduct.Pl k' → Polynomial ℂ), (∏ᶠ (w) (_ : und h w = u), F w) = ∏ w ∈ ov h u, F w :=
    fun u F => by rw [← finprod_mem_coe_finset, ← setOf_placeUnder_eq_placesOver₂]; rfl
  rw [a, e]
  simp only [r]
  refine (Finset.prod_nbij (below c'.toRingHom) (fun w hw => ?_) ((below_aut_inj c').injOn) (fun w hw => ?_)
    (fun w hw => ?_))
  · rw [mem_placesOver₆] at *; rw [placeUnder_below_comm hc, hw]
  · obtain ⟨w₀, rfl⟩ := below_aut_surj c' w
    refine ⟨w₀, ?_, rfl⟩
    rw [Finset.mem_coe, mem_placesOver₆] at *
    rw [placeUnder_below_comm hc] at hw
    exact below_aut_inj c hw
  · rw [a' w hw, fd_below_c hc]
end BaseChangeAndInduction
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem card_nthRoots' {f : ℕ} (f0 : 0 < f) (a : ℂ) : (nthRoots f a).card = f := by
  obtain ⟨ζ, α, hζ, hα, -⟩ := SupportCharacterSeparation.roots_ex f0 a
  rw [hζ.card_nthRoots, if_pos ⟨α, hα⟩]
theorem card_bind_roots {f : ℕ} (f0 : 0 < f) (M : Multiset ℂ) : (M.bind (nthRoots f)).card = M.card * f := by
  rw [Multiset.card_bind]
  simp [card_nthRoots' f0, Multiset.map_const', Multiset.sum_replicate]
variable (gl : Glob)
include gl
theorem rank_eq_of_weakBaseChange {h : k ≤ k'} {A : Isob k} {A' : Isob k'} (H : WBC h A A') : rank A' = rank A := by
  have : ∀ᶠ w : AutomorphicTensorProduct.Pl k' in cofinite, rank A' = rank A := by
    filter_upwards [H, ae_card gl A', eventually_placeUnder (h := h) (ae_card gl A)] with w e c c0
    rw [← c.1, ← c0.1, e, Multiset.card_map]
  exact this.exists.choose_spec
theorem rank_eq_mul_of_isWeakInduction {h : k ≤ k'} {A : Isob k} {A' : Isob k'} (H : IsWeakAutomorphicInduction h A' A)
    (hU : ∀ᶠ v in cofinite, ∑ w ∈ ov h v, fd h w = k.relfinrank k') : rank A = rank A' * k.relfinrank k' := by
  have : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, rank A = rank A' * k.relfinrank k' := by
    filter_upwards [H, ae_card gl A, (eventually_iff_forall_placesOver (h := h)).1 (ae_card gl A'), hU] with v e c c' u
    have E := congrArg Multiset.card ((eulerPolynomial_eq_finprod_iff_satake_eq_nthRoots c.2 fun w hw => (c' w hw).2).1 e)
    rw [c.1, Multiset.card_sum] at E
    rw [E, ← u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w hw => by rw [card_bind_roots (fd_pos h w), (c' w hw).1]
  exact this.exists.choose_spec
end BaseChangeAndInduction
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
def FdSum : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k'),
  ∀ᶠ v in cofinite, ∑ w ∈ ov h v, fd h w = k.relfinrank k'
theorem wOps' (gl : Glob) (hU : FdSum) : WeakLiftFormalProperties := by
  intro k k' _ _ h A B A' B'
  exact ⟨fun H => ⟨fun H' => isWeakInduction_add H H', rank_eq_mul_of_isWeakInduction gl H (hU k k' h), isWeakInduction_dual gl H, fun η => isWeakInduction_twist₂ gl H η,
    fun c c' hc => isWeakInduction_conj gl H c c' hc⟩,
    fun H => ⟨fun H' => weakBaseChange_add₃ H H', rank_eq_of_weakBaseChange gl H, weakBaseChange_dual gl H, fun η => weakBaseChange_twist gl H η,
      fun c c' hc => weakBaseChange_conj gl H c c' hc, fun k'' _ h' A'' H' => weakBaseChange_trans₃ H H'⟩⟩
end BaseChangeAndInduction
end
end
