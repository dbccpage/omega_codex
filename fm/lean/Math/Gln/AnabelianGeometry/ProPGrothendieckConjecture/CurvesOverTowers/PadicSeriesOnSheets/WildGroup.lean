import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainStatements.BoundedCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.TowerFieldMaps.Nonvacuity.NonabelianQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.SurfaceGroupPresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.FiniteConstants

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurvesBelowTowersStatements ProPGrothendieck.HyperbolicCurves ProPGrothendieck.Birational₂ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
theorem exists_commutator_not_mem_of_genus_two (d : Algebra.trdeg K L = 1) {l : ℕ} [Fact l.Prime] (ι : AlgebraicClosure K →+* PadicAlgCl l) (hn : IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) 2) (p : ℕ) (hp : p.Prime) :
    ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L ∅ {p} := by
  have := isAlgebraic_constant_extension (L := L)
  have : CharZero (GeometricFunctionField L) := algebraRat.charZero _
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed (GeometricFunctionField L) Ω
  let ψ := geometricGroupEquiv L
  have hc : Continuous ψ := continuous_induced_rng.2 (continuous_galois_monoidHom_of_apply_eq ((Ge L).subtype.comp ψ.toMonoidHom) fun _ _ => rfl)
  have hc' : Continuous ψ.symm := (hc.homeoOfEquivCompactToT2 (f := ψ.toEquiv)).symm.continuous
  obtain ⟨E, _, _, _, ρ, α, β, h1, h2, h3, -, h5⟩ := ProSigmaSurfaceGroups.exists_surface_presentation_unramified (Ω := Ω) ⟨ι.comp (IsAlgClosed.lift : _ →ₐ[K] AlgebraicClosure K).toRingHom⟩ hn
  have := Fact.mk hp
  obtain ⟨P, _, _, hP, x, y, n⟩ := HigherDimensionalSources.exists_noncommutative_pGroup p
  obtain ⟨t, ⟨t1, t2, -⟩, -⟩ := h3.2 P (fun _ _ _ => trivial) ![x, y] 1 (by simp [ProPGrothendieck.rel])
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hP
  obtain ⟨a, ha⟩ := h2 (α 0)
  obtain ⟨b, hb⟩ := h2 (α 1)
  let f := (t.comp ρ).comp ψ.symm.toMonoidHom
  refine ⟨ψ a, ψ b, fun m => n ?_⟩
  have := Subgroup.mem_sInf.1 m f.ker ⟨inferInstance, (t1.comp_continuous (h1.comp hc')).isOpen_fiber 1, fun q hq d => (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow (n := e) (by
    rw [Subgroup.index_ker] at d
    exact he ▸ d.trans (Subgroup.card_subgroup_dvd_card _))), fun V v _ s i => show t (ρ (ψ.symm s)) = 1 by
      rw [h5 (placeBelowValuationSubring L v) V _ ⟨rfl, (mem_iff_map_mem_iff_valuation_sub_lt_one (k := algebraicClosure K Ω) V s.1.toRingEquiv (geometricGroup_fixes_algebraicClosure L s) (isRationalPlace_algebraicClosure L d v).hr).2 i⟩, map_one]⟩
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, show f (ψ a) = x by simpa [f, ha] using congrFun t2 0, show f (ψ b) = y by simpa [f, hb] using congrFun t2 1] at this
  rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
end
theorem exists_complete_hyperbolicCurve_over {l : ℕ} [Fact l.Prime] (L : Type) [Field L] [CharZero L] (ι : AlgebraicClosure L →+* PadicAlgCl l) : ∃ X : HyperbolicCurve, Nonempty (L ≃+* X.L) ∧ X.C = ∅ := by
  obtain ⟨M, _, _, h, nb⟩ := exists_function_field_of_genus (AlgebraicClosure L) 2
  let _ : Algebra L (AlgebraicClosure M) := ((algebraMap (AlgebraicClosure L) (AlgebraicClosure M)).comp (algebraMap L (AlgebraicClosure L))).toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure M) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨s, hs⟩, ht, -⟩ := fg_and_trdeg_eq_one_and_exists_nonsquare_of_genus h
  have h1 : Algebra.trdeg L (AlgebraicClosure M) = 1 := by
    rw [← trdeg_add_eq L (AlgebraicClosure L) (A := AlgebraicClosure M), ← trdeg_add_eq (AlgebraicClosure L) M (A := AlgebraicClosure M), ht, trdeg_eq_zero, trdeg_eq_zero, add_zero, zero_add]
  have hk (x : AlgebraicClosure M) : x ∈ algebraicClosure L (AlgebraicClosure M) ↔ x ∈ Set.range (algebraMap (AlgebraicClosure L) (AlgebraicClosure M)) :=
    ⟨fun hx => minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (mem_algebraicClosure_iff'.1 hx).tower_top)),
      fun ⟨c, hc⟩ => mem_algebraicClosure_iff'.2 (hc ▸ (Algebra.IsIntegral.isIntegral (R := L) c).algebraMap)⟩
  obtain ⟨u, m, t⟩ : ∃ u ∈ s, Transcendental L (algebraMap M (AlgebraicClosure M) u) := by
    by_contra! o
    refine nb (eq_bot_iff.2 (le_top.trans (hs.ge.trans (adjoin_le_iff.2 fun u m => ?_))))
    obtain ⟨c, hc⟩ := (hk _).1 (mem_algebraicClosure_iff.2 (not_not.1 (o u m)))
    exact ⟨c, (algebraMap M (AlgebraicClosure M)).injective hc⟩
  obtain ⟨tr, _⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 (adjoin L (algebraMap M (AlgebraicClosure M) '' s)) (subset_adjoin _ _ ⟨u, m, rfl⟩) t
  have : IsAlgClosed (algebraicClosure L (AlgebraicClosure M)) := IsAlgClosure.isAlgClosed L
  have : CharZero (algebraicClosure L (AlgebraicClosure M)) := charZero_of_injective_algebraMap (algebraMap L _).injective
  exact ⟨⟨⟨L, AlgebraicClosure M, _, fg_adjoin_of_finite (s.finite_toSet.image _), tr ▸ one_ne_zero⟩, ∅, Set.finite_empty, tr, exists_commutator_not_mem_of_genus_two tr ι (by rw [constantExtension_adjoin_eq_adjoin_algebraicClosure]; exact gn_adjoin_algebraicClosure hk hs h)⟩, ⟨.refl L⟩, rfl⟩
variable {p : ℕ} [hp : Fact p.Prime]
theorem inertia_fixes_rootOfUnity_of_not_dvd {σ : padicAbsGaloisGroup p} (h : σ ∈ padicInertiaSubgroup p) {m : ℕ} (n : ¬ p ∣ m) {a : PadicAlgCl p} (u : a ^ m = 1) : σ a = a :=
  padicInertiaSubgroup_fix_K0 ⟨σ, h⟩ a (subset_adjoin _ _ ⟨m, Nat.pos_of_ne_zero fun o => n (o ▸ dvd_zero p), n, u⟩)
theorem mp_sl {L : Type} [Field L] [Algebra ℚ_[p] L] (f : L →ₐ[ℚ_[p]] PadicAlgCl p) (h : HasFewCyclicDegreePExtensions f.fieldRange.fixingSubgroup) : HasBoundedOrderPCharacters p L := h.elim fun D a => ⟨_, D, ⟨(f.equivFieldRange).toRingEquiv⟩, a⟩
theorem mp_H (sm : SmallGroupProperties) (p2 : p ≠ 2) : HasFewCyclicDegreePExtensions (padicInertiaSubgroup p) := by
  simpa using ((sm p p2).2.2.2 _ (.id _) (.id _) 0 1 continuous_id continuous_id continuous_const (by rw [MonoidHom.range_eq_top.2 Function.surjective_id]; exact (sm p p2).2.2.1)).2
theorem mp_up (sm : SmallGroupProperties) (p2 : p ≠ 2) {B B' : Subgroup (padicAbsGaloisGroup p)} (h : HasFewCyclicDegreePExtensions B) (l : B ≤ B') : HasFewCyclicDegreePExtensions B' := (sm p p2).1 _ _ h (by rw [Subgroup.relIndex_eq_one.2 l]; exact one_ne_zero)
theorem small_field_of_isCyclotomicExtension (sm : SmallGroupProperties) (p2 : p ≠ 2) {L : Type} [Field L] [Algebra ℚ_[p] L] (S : Set ℕ) (c : IsCyclotomicExtension S ℚ_[p] L) : HasBoundedOrderPCharacters p L := by
  have := IsCyclotomicExtension.isGalois S ℚ_[p] L
  let f : L →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  have : CompactSpace (padicInertiaSubgroup p) := isCompact_iff_compactSpace.1 (padicInertiaSubgroup_closed p).isCompact
  refine mp_sl f (mp_up sm p2 ((sm p p2).2.2.2 _ (padicInertiaSubgroup p).subtype (padicInertiaSubgroup p).subtype 1 ((Units.map (Matrix.scalar (Fin 1)).toMonoidHom).comp (inertiaCyclotomicChar p)) continuous_subtype_val continuous_subtype_val
    ((Continuous.units_map (Matrix.scalar (Fin 1) : ℤ_[p] →+* _).toMonoidHom (continuous_pi (fun _ => continuous_id)).matrix_diagonal).comp ((cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val)) (by simpa using mp_H sm p2)).1 ?_)
  rintro _ ⟨σ, k, rfl⟩
  have e : (padicCyclotomicChar σ.1 : ℤ_[p]) = 1 := congrArg (fun g : GL (Fin 1) ℤ_[p] => g.1 0 0) (MonoidHom.mem_ker.1 k)
  refine (mem_fixingSubgroup_iff _ _).2 ?_
  rintro _ ⟨x, rfl⟩
  change σ.1 (f x) = f x
  induction c.adjoin_roots x using Algebra.adjoin_induction with
  | mem b h =>
    obtain ⟨n, -, n0, h⟩ := h
    obtain ⟨a, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p hp.out.ne_one
    replace h : f b ^ (p ^ a * m) = 1 := by rw [← map_pow, h, map_one]
    have b0 : f b ≠ 0 := fun o => by simp [o, n0] at h
    have u := inertia_fixes_rootOfUnity_of_not_dvd σ.2 nd (a := f b ^ p ^ a) (by rw [← pow_mul, h])
    have w : (f b ^ m) ^ p ^ a = 1 := by rw [← pow_mul, mul_comm, h]
    have v := padicCyclotomicChar_bar a _ w σ.1
    rw [e, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 w, pow_one] at v
    have := pow_gcd_eq_one.2 ⟨show (σ.1 (f b) / f b) ^ p ^ a = 1 by rw [div_pow, ← map_pow, u, div_self (pow_ne_zero _ b0)], show (σ.1 (f b) / f b) ^ m = 1 by rw [div_pow, ← map_pow, v, div_self (pow_ne_zero _ b0)]⟩
    rwa [((Nat.Prime.coprime_iff_not_dvd hp.out).2 nd).pow_left a, pow_one, div_eq_one_iff_eq b0] at this
  | algebraMap r => simp
  | add _ _ _ _ a b => simp only [map_add, a, b]
  | mul _ _ _ _ a b => simp only [map_mul, a, b]
theorem small_of_wildElements_mem (sm : SmallGroupProperties) (p2 : p ≠ 2) {B : Subgroup (padicAbsGaloisGroup p)} (b : ∀ σ, IsWildElement σ → σ ∈ B) : HasFewCyclicDegreePExtensions B := (mp_H sm p2).imp fun D a U => le_trans (Set.encard_le_encard fun φ ⟨c, k⟩ => And.intro c fun σ h => by
  have : CompactSpace U := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  obtain ⟨T, e⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (((isOpen_discrete {1}).preimage c).isClosed_compl.isCompact) (fun y : {y : ℕ × PadicAlgCl p // ¬ p ∣ y.1 ∧ y.2 ^ y.1 = p} => {τ : U | τ.1 y.1.2 = y.1.2})
    (fun y => (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) y.1.2)).preimage continuous_subtype_val)
    (Set.eq_empty_iff_forall_notMem.2 fun τ n => n.1 (k τ (b _ fun j y s t => Set.mem_iInter.1 n.2 ⟨(j, y), s, t⟩)))
  have q : φ (σ ^ ∏ y ∈ T, y.1.1) = 1 := by_contra fun n => Set.eq_empty_iff_forall_notMem.1 e (σ ^ ∏ y ∈ T, y.1.1) (And.intro n <| Set.mem_iInter₂.2 fun y m => by
    obtain ⟨j, w⟩ := Finset.dvd_prod_of_mem (fun y : {y : ℕ × PadicAlgCl p // ¬ p ∣ y.1 ∧ y.2 ^ y.1 = p} => y.1.1) m
    obtain ⟨⟨n, y⟩, s, t⟩ := y
    have y0 : y ≠ 0 := fun o => hp.out.ne_zero (by exact_mod_cast (t.symm.trans (by rw [o, zero_pow fun z : n = 0 => s (z ▸ dvd_zero p)]) : (p : PadicAlgCl p) = 0))
    have z : (σ.1 y / y) ^ n = 1 := by rw [div_pow, ← map_pow, t, map_natCast, ← t, div_self (pow_ne_zero _ y0)]
    have i (i : ℕ) : (σ.1 ^ i) y = (σ.1 y / y) ^ i * y := by
      induction i with
      | zero => simp
      | succ i r => rw [pow_succ', AlgEquiv.mul_apply, r, map_mul, map_pow, inertia_fixes_rootOfUnity_of_not_dvd h s z, pow_succ, mul_assoc, div_mul_cancel₀ _ y0]
    change (σ.1 ^ _) y = y
    rw [i, w, pow_mul, z, one_pow, one_mul])
  have r : φ σ ^ p = 1 := by simpa using pow_card_eq_one' (x := φ σ)
  have := pow_gcd_eq_one.2 ⟨r, (map_pow φ _ _).symm.trans q⟩
  rwa [Nat.Coprime.prod_right fun y _ => (Nat.Prime.coprime_iff_not_dvd hp.out).2 y.2.1, pow_one] at this) (a U)
theorem mp_tw {L : Type} [Field L] [a : Algebra ℚ_[p] L] (g : IsGalois ℚ_[p] L) : Birational₂.IsGaloisOrFiniteTower ℚ_[p] 1 L := ⟨ℚ_[p], _, a, .inl g, inferInstance, inferInstance⟩
theorem mp_of (sm : SmallGroupProperties) : SmallTowerExamples := by
  intro p hp p2
  refine ⟨?_, fun L _ => ⟨fun ⟨_, _⟩ => ?_, fun S c => ⟨mp_tw (IsCyclotomicExtension.isGalois S ℚ_[p] L), small_field_of_isCyclotomicExtension sm p2 S c⟩, fun n t => ?_⟩⟩
  · let E := adjoin ℚ_[p] {y : PadicAlgCl p | ∃ m, ¬ p ∣ m ∧ y ^ m = p}
    have : Normal ℚ_[p] E := normal_iff_forall_map_le.2 fun σ => by
      rw [adjoin_map]
      refine adjoin.mono _ _ _ ?_
      rintro _ ⟨y, ⟨m, a, b⟩, rfl⟩
      exact ⟨m, a, by rw [← map_pow, b, map_natCast]⟩
    refine ⟨E, _, mp_tw {}, (small_of_wildElements_mem sm p2 (B := E.fixingSubgroup) fun σ w => (mem_fixingSubgroup_iff _ _).2 fun x m => ?_).elim fun D a => ⟨E, D, ⟨.refl _⟩, a⟩, fun ⟨m, a, b⟩ => b ?_⟩
    · induction m using adjoin_induction with
      | mem y h => exact h.elim fun m h => w m y h.1 h.2
      | algebraMap c => exact σ.commutes c
      | add _ _ _ _ a b => rw [map_add, a, b]
      | inv _ _ a => rw [map_inv₀, a]
      | mul _ _ _ _ a b => rw [map_mul, a, b]
    refine .of_splits_map (algebraMap E (PadicAlgCl p)) (IsAlgClosed.splits _) fun w hw => ⟨⟨w, subset_adjoin _ _ ⟨m, a, ?_⟩⟩, rfl⟩
    simpa [sub_eq_zero] using (mem_roots'.1 hw).2
  · let f : L →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
    have : FiniteDimensional ℚ_[p] f.fieldRange := f.equivFieldRange.toLinearEquiv.finiteDimensional
    refine mp_sl f ((sm p p2).1 _ _ (sm p p2).2.2.1 ?_)
    rw [Subgroup.relIndex_top_right, ← finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  · obtain ⟨_, _⟩ := isAlgebraic_of_isGaloisOrFiniteTower _ n L t
    have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact (nonempty_algebraicClosure_ringHom_of_isAlgClosed ℚ_[p] L (PadicAlgCl p)).elim (exists_complete_hyperbolicCurve_over L)
end ProPGrothendieck.CurvesOverTowers
