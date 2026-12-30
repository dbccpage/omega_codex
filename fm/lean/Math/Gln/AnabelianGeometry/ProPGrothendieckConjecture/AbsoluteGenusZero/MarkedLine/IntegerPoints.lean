import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.CuspClassesPreserved
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
open scoped IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {C : FunctionFieldGaloisData} {P : Type} [Group P] [TopologicalSpace P] [Pf P]
theorem image_inertia_eq_range_oneParameter (hP : IsProPGroup₃ p P) {π : C.H →* P} (hπ : Continuous π) {ε : ℕ → C.k} {V O} {ν : C.H} (hε : Eps p ε) (hν : NuO p ε V O ν)
    (e : Multiplicative ℤ_[p] →* P) (ec : Continuous e) (he : e (ofAdd 1) = π ν) : π '' {δ | Ine V O δ} = Set.range e := by
  have := puncturedCurve_functionField_charZero C
  have hp : p.Prime := Fact.out
  have : IsAlgClosed C.Ω := IsAlgClosure.isAlgClosed (R := C.M)
  have : Algebra.IsAlgebraic C.M C.Ω := IsAlgClosure.isAlgebraic
  have en : ∀ m : ℕ, e (ofAdd (m : ℤ_[p])) = π (ν ^ m) := fun m => by
    rw [map_pow, ← he, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨δ, hI, rfl⟩
    by_contra n
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_coset_subset_nhds ((isCompact_range ec).isClosed.isOpen_compl.mem_nhds n)
    obtain ⟨k, hk⟩ := hP N.toOpenSubgroup
    have hn : 0 < p ^ k := pow_pos hp.pos k
    have : NeZero (p ^ k) := ⟨hn.ne'⟩
    have := finite_quotient_openNormalSubgroup N
    obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif V
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap C.M C.Ω t) hn
    have t0 : algebraMap C.M C.Ω t ≠ 0 := (map_ne_zero _).2 ht.1
    have r0 : r ≠ 0 := fun h => t0 (by rw [← hr, h, zero_pow hn.ne'])
    obtain ⟨m, -, hm⟩ := (((hε k).1.map_of_injective (algebraMap C.k C.M).injective).map_of_injective (algebraMap C.M C.Ω).injective).eq_pow_of_pow_eq_one
      (ξ := δ r / r) (by rw [div_pow, ← map_pow, hr, δ.commutes, div_self t0])
    have h1 := (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε V hε).2.2 O ν δ t k m r (P ⧸ N.toSubgroup) ((QuotientGroup.mk' N.toSubgroup).comp π) hν hI ht (dvd_of_eq hk)
      ((isLocallyConstant_quotient_mk_openNormalSubgroup N).comp_continuous hπ) hr ((eq_div_iff r0).1 hm).symm
    exact hN (π (ν ^ m)) (h1.trans (map_pow _ _ _).symm) ⟨_, en m⟩
  · have cl : IsClosed {δ : C.H | Ine V O δ} := by
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun δ hδ => ?_)
      obtain ⟨z, hz⟩ := not_forall.1 fun h => hδ ⟨hν.1.1, h⟩
      exact Filter.mem_of_superset ((AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq z (δ z)).mem_nhds rfl) fun γ (h : γ z = δ z) k => hz (h ▸ k.2 z)
    have c2 := (cl.isCompact.image hπ).isClosed
    rintro _ ⟨t, rfl⟩
    refine (PadicInt.denseRange_natCast (p := p)).induction_on (p := fun s => e (ofAdd s) ∈ π '' {δ | Ine V O δ}) (toAdd t) (c2.preimage (ec.comp continuous_ofAdd)) fun m => ⟨ν ^ m, ⟨hν.1.1, ?_⟩, (en m).symm⟩
    induction m with
    | zero => exact fun _ => Iff.rfl
    | succ m ih => exact fun z => by rw [pow_succ, AlgEquiv.mul_apply, ← ih, ← hν.1.2]
omit [Fact p.Prime] in
theorem exists_nuO_conj {ε : ℕ → C.k} {V O} {ν : C.H} (hν : NuO p ε V O ν) (g : C.H) : ∃ O', NuO p ε V O' (g * ν * g⁻¹) := by
  obtain ⟨O', h⟩ := exists_inertia_conj_of_carriesPlace (γ := geometricGaloisInclusion₃ C g) (V' := V) (δ' := g * ν * g⁻¹) hν.1 (fun z z' e => by rw [(algebraMap C.M C.Ω).injective (e.symm.trans (g.commutes z))]) rfl
  refine ⟨O', h, fun t k r ht hr => ?_⟩
  obtain ⟨r, rfl⟩ := g.surjective r
  show g (ν (g.symm (g r))) = _
  rw [g.symm_apply_apply, hν.2 t k r ht (g.injective (by rw [map_pow, hr, g.commutes])), map_mul, g.commutes]
end
theorem exists_marked_line_integer_points (p : ℕ) [Fact p.Prime] (F k : Type) [Field F] [Field k] [Algebra F k] [Normal F k] [CharZero k] [IsAlgClosed k] :
    ∃ (C : FunctionFieldGaloisData) (_ : Algebra F C.Ω) (A : IntermediateField F C.Ω) (θ : k →ₐ[F] C.Ω) (r : C.G →* (k ≃ₐ[F] k)) (b : ℕ → Place C.k C.M), Continuous r ∧ Function.Surjective r ∧
    (∀ γ, r γ = 1 ↔ ∃ δ : C.H, δ.restrictScalars C.L = γ) ∧ (∀ γ, cy p F k (r γ) = cy p C.L C.Ω γ) ∧ gen C.k C.M = 0 ∧
    Function.Injective b ∧ (∀ i (W : Place C.k C.M), (∀ y : C.L, algebraMap _ _ y ∈ (b i).1 ↔ algebraMap _ _ y ∈ W.1) → W = b i) ∧
    (∀ γ c, θ (r γ c) = γ (θ c)) ∧ (∀ z, z ∈ A ↔ ∃ y, algebraMap C.L C.Ω y = z) ∧ Cv A ∅ ∧
    (∀ z, IsAlgebraic F z ↔ ∃ c, algebraMap C.M C.Ω (algebraMap C.k C.M c) = z) ∧
    ∀ O, IsPlaceTrivialOnConstants F O → ∀ δ : C.H, (∀ z, z ∈ O ↔ δ z ∈ O) ↔ ∀ x ∈ O, O.valuation (δ x - x) < 1 := by
  let M := RatFunc k
  let L := F⟮(RatFunc.X : M)⟯
  let Ω := AlgebraicClosure M
  have := mc_normal F k
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.trans L M Ω
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois L Ω := {}
  let u := (algebraMap M Ω).comp (algebraMap k M)
  obtain ⟨r, rc, hr⟩ := exists_continuous_galois_restriction₂ (L := F) (L' := L) u fun c => ⟨algebraMap F L c, congrArg (algebraMap M Ω) (IsScalarTower.algebraMap_apply F k M c)⟩
  let C : FunctionFieldGaloisData := { k := k, M := M, Ω := Ω, L := L, kp := fun γ c => ⟨_, (hr γ c).symm⟩ }
  let x : Ω := algebraMap M Ω RatFunc.X
  have hX : ∀ γ : Ω ≃ₐ[L] Ω, γ x = x := fun γ => γ.commutes (⟨_, IntermediateField.mem_adjoin_simple_self F _⟩ : L)
  have hA : ∀ z, z ∈ F⟮x⟯ ↔ ∃ y, algebraMap L Ω y = z := fun z => by
    have := IntermediateField.adjoin_map F {(RatFunc.X : M)} (IsScalarTower.toAlgHom F M Ω)
    rw [Set.image_singleton] at this
    exact (SetLike.ext_iff.1 this z).symm.trans ⟨fun ⟨y, h, e⟩ => ⟨⟨y, h⟩, e⟩, fun ⟨y, e⟩ => ⟨y.1, y.2, e⟩⟩
  have tx : Transcendental F x := ((transcendental_algebraMap_iff (algebraMap M Ω).injective).2 RatFunc.transcendental_X).restrictScalars (algebraMap F k).injective
  have al : ∀ z : Ω, IsAlgebraic F z ↔ ∃ c, u c = z := fun z => ⟨fun h => minpoly.mem_range_of_degree_eq_one k z
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (h.tower_top k).isIntegral)), by
      rintro ⟨c, rfl⟩
      exact (Algebra.IsAlgebraic.isAlgebraic (R := F) c).algebraMap⟩
  have a1 : Algebra.IsAlgebraic F⟮x⟯ Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := L) _ fun a => (hA _).2 ⟨a, rfl⟩
  have a2 : Algebra.IsAlgebraic k⟮x⟯ Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := F⟮x⟯) _ fun a =>
    (IntermediateField.adjoin_simple_le_iff (K := k⟮x⟯.restrictScalars F)).2 (IntermediateField.mem_adjoin_simple_self k x) a.2
  choose b hb using fun i : ℕ => in_exists_zero (k := k) i
  refine ⟨C, inferInstanceAs (Algebra F Ω), F⟮x⟯, IsScalarTower.toAlgHom F k Ω, r, b, rc, fun σ => ?_, fun γ => ⟨fun h => ?_, ?_⟩, fun γ => mc_chi u γ _ (hr γ), genus_ratFunc_eq_zero,
    fun i j e => ?_, fun i W hW => ?_, hr, hA, ⟨IntermediateField.fg_adjoin_of_finite (by simp), ?_, algebraicClosure_adjoin_transcendental_eq_bot tx, a1, Set.finite_empty⟩, al, fun O hO δ =>
      mem_iff_map_mem_iff_valuation_sub_lt_one (k := k) O δ.toRingEquiv (fun c => δ.commutes (algebraMap k M c)) (rational_residue_of_isAlgebraic _ Ω x a2 ⟨O, fun c => hO.2 _ ((al _).2 ⟨c, rfl⟩), hO.1⟩)⟩
  · let s : M ≃+* M := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)
    have s1 : ∀ q, s (algebraMap _ M q) = algebraMap _ M (Polynomial.mapEquiv σ.toRingEquiv q) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
    have s2 : ∀ c, s (algebraMap k M c) = algebraMap k M (σ c) := fun c => by
      rw [IsScalarTower.algebraMap_apply k (Polynomial k) M, s1, IsScalarTower.algebraMap_apply k (Polynomial k) M]
      exact congrArg _ (Polynomial.map_C _)
    let t : M ≃ₐ[L] M := AlgEquiv.ofRingEquiv (f := s) fun y => by
      refine (Subfield.closure_le.2 ?_ : Subfield.closure _ ≤ RingHom.eqLocusField s.toRingHom (RingHom.id M)) y.2
      rintro _ (⟨c, rfl⟩ | rfl)
      · show s _ = algebraMap F M c
        rw [IsScalarTower.algebraMap_apply F k M, s2, σ.commutes]
      · exact (s1 Polynomial.X).trans (congrArg _ (Polynomial.map_X _))
    exact ⟨t.liftNormal Ω, AlgEquiv.ext fun c => u.injective ((hr _ c).trans ((t.liftNormal_commutes Ω _).trans (congrArg _ (s2 c))))⟩
  · exact ⟨AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) (mc_gen (RingHom.eqLocusField (γ.toRingEquiv.toRingHom.comp (algebraMap M Ω)) (algebraMap M Ω)) (hX γ)
      fun c => (hr γ c).symm.trans (by rw [h]; rfl)), AlgEquiv.ext fun _ => rfl⟩
  · rintro ⟨δ, rfl⟩
    exact AlgEquiv.ext fun c => u.injective ((hr _ c).trans (δ.commutes _))
  · have h := ord_add_ge (b j) (n := 1) (.inr (hb j)) (g := -(RatFunc.X - algebraMap k M i)) (.inr (by rw [ord_neg, ← e]; exact hb i))
    rw [show RatFunc.X - algebraMap k M j + -(RatFunc.X - algebraMap k M i) = algebraMap k M (i - j) by rw [map_sub]; ring, ord_const, map_eq_zero, sub_eq_zero] at h
    exact Nat.cast_injective (h.resolve_right (by decide))
  · by_contra e
    have h : (RatFunc.X - algebraMap k M i)⁻¹ ∈ (b i).1 ↔ (RatFunc.X - algebraMap k M i)⁻¹ ∈ W.1 :=
      hW ⟨_, inv_mem (sub_mem (IntermediateField.mem_adjoin_simple_self F _) (by rw [map_natCast]; exact natCast_mem _ _))⟩
    have h1 := (in_zero (hb i)).2 W e
    have h2 := hb i
    have h3 := (mem_iff_ord (b i) _).1 (h.2 ((mem_iff_ord (k := k) (F := M) W _).2 (by rw [ord_inv]; exact neg_nonneg.2 h1)))
    rw [ord_inv] at h3
    exact absurd (neg_nonneg.1 h3) (not_le.2 h2)
  · show Algebra.trdeg F F⟮x⟯ = 1
    rw [← (RatFunc.algEquivOfTranscendental x tx).trdeg_eq, ← trdeg_add_eq F (Polynomial F) (A := RatFunc F), Polynomial.trdeg_of_isDomain]
    have : Algebra.IsAlgebraic (Polynomial F) (RatFunc F) := IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial F))
    rw [trdeg_eq_zero, add_zero]
end ProPGrothendieck.AbsoluteGenusZero
