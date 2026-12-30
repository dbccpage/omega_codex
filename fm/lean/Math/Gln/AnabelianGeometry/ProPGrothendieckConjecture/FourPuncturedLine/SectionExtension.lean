import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ScalarConjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ResidueAutomorphismLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CentralisingLifts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField ProPGrothendieck.MeasureValuedCocycles

theorem exists_ringEquiv_extending_of_isAlgClosed₂ {A P : Type} [Field A] [Field P] [IsAlgClosed P] (ι : A →+* P) (g₀ : A ≃+* A) : ∃ g : P ≃+* P, ∀ z, g (ι z) = ι (g₀ z) := by
  let _ := ι.toAlgebra
  obtain ⟨v, hv⟩ := exists_isTranscendenceBasis A P
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
  let f := (hv.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv _ g₀)).trans hv.1.aevalEquiv.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv P P f, fun z => (IsAlgClosure.equivOfEquiv_algebraMap P P f (algebraMap A _ z)).trans ?_⟩
  have : f (algebraMap A _ z) = algebraMap A _ (g₀ z) := by
    refine Eq.trans (congrArg hv.1.aevalEquiv ?_) (hv.1.aevalEquiv.commutes _)
    exact (congrArg (MvPolynomial.map g₀.toRingHom) (hv.1.aevalEquiv.symm.commutes z)).trans (MvPolynomial.map_C _ _)
  rw [this]; rfl

theorem isAlgebraic_iff_mem_range_and_surjective_restriction {A P : Type} [Field A] [CharZero A] [IsAlgClosure ℚ A] [Field P] [CharZero P] [IsAlgClosed P] (ι : A →+* P) :
    (∀ c, IsAlgebraic ℚ c ↔ c ∈ ι.range) ∧ ∃ ν : (P ≃+* P) →* (A ≃ₐ[ℚ] A), Function.Surjective ν ∧ ∀ g z, ι (ν g z) = g (ι z) := by
  have := IsAlgClosure.isAlgClosed ℚ (K := A)
  have r : ∀ c, IsAlgebraic ℚ c ↔ c ∈ ι.range := fun c => ⟨fun h => by
    let _ := ι.toAlgebra
    have h' : IsIntegral A c := h.isIntegral.tower_top
    exact minpoly.mem_range_of_degree_eq_one A c (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible h')),
    by rintro ⟨z, rfl⟩; exact (Algebra.IsAlgebraic.isAlgebraic z).algHom ι.toRatAlgHom⟩
  have k : ∀ (g : P ≃+* P) z, ∃ z', ι z' = g (ι z) := fun g z => (r _).1 (((r _).2 ⟨z, rfl⟩).algHom g.toRingHom.toRatAlgHom)
  choose f hf using k
  have i := ι.injective
  let F : (P ≃+* P) → A ≃+* A := fun g => ⟨⟨f g, f g.symm, fun z => i (by simp [hf]), fun z => i (by simp [hf])⟩, fun _ _ => i (by simp [hf]), fun _ _ => i (by simp [hf])⟩
  let ν : (P ≃+* P) →* (A ≃ₐ[ℚ] A) := .mk' (fun g => .ofRingEquiv (f := F g) fun q => map_ratCast _ q) fun g g' => AlgEquiv.ext fun z => i ((hf _ _).trans (((hf _ _).trans (congrArg g (hf _ _))).symm))
  refine ⟨r, ν, fun g₀ => ?_, hf⟩
  obtain ⟨g, hg⟩ := exists_ringEquiv_extending_of_isAlgClosed₂ ι g₀.toRingEquiv
  exact ⟨g, AlgEquiv.ext fun z => i ((hf g z).trans (hg z))⟩

theorem comap_valuation_lt_one_iff₂ {K L : Type} [Field K] [Field L] (f : K →+* L) (U : ValuationSubring L) (z : K) : (U.comap f).valuation z < 1 ↔ U.valuation (f z) < 1 := by
  simp only [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ValuationSubring.mem_comap, map_inv₀]

open NumberField in
theorem eq_one_or_mem_inertia_of_valuation_sub_lt_one {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] (O : ValuationSubring A) (g : A ≃ₐ[ℚ] A) (n : ℕ) (h : (n : A)⁻¹ ∈ O) (n0 : n ≠ 0) (i : ∀ c ∈ O, O.valuation (g c - c) < 1) :
    g = 1 ∨ ∃ w : Ideal (𝓞 A), w.IsMaximal ∧ (n : 𝓞 A) ∉ w ∧ g ∈ w.inertia (A ≃ₐ[ℚ] A) := by
  have m : ∀ z : 𝓞 A, (z : A) ∈ O := fun z => by
    obtain ⟨y, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := A)).1 (z.isIntegral_coe.tower_top (A := O))
    exact (congrArg (· ∈ O) e).mp y.2
  let w := (IsLocalRing.maximalIdeal O).comap ((algebraMap (𝓞 A) A).codRestrict O m)
  have hw : ∀ z, z ∈ w ↔ O.valuation (z : A) < 1 := fun z => O.valuation_lt_one_iff _
  have gi : g ∈ w.inertia (A ≃ₐ[ℚ] A) := fun z => (hw _).2 (i _ (m z))
  by_cases b : w = ⊥
  · refine .inl (AlgEquiv.ext fun z => ?_)
    obtain ⟨y, y0, e⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ A).2 (Algebra.IsAlgebraic.isAlgebraic z)).exists_integral_multiple
    have := congrArg (algebraMap (𝓞 A) A) (sub_eq_zero.1 (b.le (gi ⟨_, e⟩)))
    exact smul_right_injective A y0 ((map_zsmul g y z).symm.trans this)
  · have : Ring.DimensionLEOne (𝓞 A) := .of_isIntegral ℤ _
    refine .inr ⟨w, Ring.DimensionLEOne.maximalOfPrime b inferInstance, fun o => ?_, gi⟩
    have := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 ((hw _).1 o)
    simp [n0, h] at this

theorem section_extension_of_arisesFromFunctionField {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {t : Ω} [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] {X j} (go : ArisesFromFunctionField (p := p) (t := t) X j) {S} (sc : IsAlmostUnramifiedSectionPreimage p t S) :
    ∃ s : (algebraicClosure ℚ Ω ≃ₐ[ℚ] algebraicClosure ℚ Ω) →* X.E, Continuous s ∧ (∀ g, X.M.π (s g) = g) ∧ (∀ γ ∈ S, s (X.M.π (j γ)) = j γ) ∧ ∃ N : ℕ, N ≠ 0 ∧
      ∀ (O : ValuationSubring (algebraicClosure ℚ Ω)) g, (N : algebraicClosure ℚ Ω)⁻¹ ∈ O → (∀ c ∈ O, O.valuation (g c - c) < 1) → ∃ δ, X.A.N.π δ = s g ∧ ∀ q, Commute δ (X.A.N.j q) := by
  obtain ⟨jc, js, jk, jπ, -, un, -⟩ := go
  obtain ⟨cl, s1, s2, N, n0, s3⟩ := sc
  have := isAlgClosure_algebraicClosure_rat Ω
  have := absoluteGaloisGroup_profinite_condition Ω
  have := isGalois_of_isAlgClosed_of_charZero ℚ⟮t⟯
  have hG := Ge_normal₃ ℚ⟮t⟯
  have ge : ∀ γ, X.M.π (j γ) = 1 ↔ γ ∈ Ge ℚ⟮t⟯ := fun γ => ⟨fun o => (mem_Ge_iff_fixes_algebraic _ _).2 fun c a => (jπ γ ⟨c, mem_algebraicClosure_iff.2 a⟩).symm.trans (by rw [o]; rfl),
    fun o => AlgEquiv.ext fun z => Subtype.ext ((jπ γ z).trans ((mem_Ge_iff_fixes_algebraic _ _).1 o _ (mem_algebraicClosure_iff.1 z.2)))⟩
  have : CompactSpace (S.map j) := isCompact_iff_compactSpace.1 (cl.isCompact.image jc)
  let f := X.M.π.toMonoidHom.comp (S.map j).subtype
  have bi : Function.Bijective f := ⟨(injective_iff_map_eq_one f).2 (by
    rintro ⟨_, γ, m, rfl⟩ o
    exact Subtype.ext (jk.ge (s1.le ⟨m, (ge γ).1 o⟩))), fun g => by
    obtain ⟨d, rfl⟩ := X.M.surj g
    obtain ⟨γ, rfl⟩ := js d
    obtain ⟨a, ma, b, mb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (s2.ge (Subgroup.mem_top γ))
    exact ⟨⟨_, a, ma, rfl⟩, by rw [map_mul, map_mul, (ge b).2 mb, mul_one]; rfl⟩⟩
  let F := MulEquiv.ofBijective f bi
  have c : Continuous F.toEquiv := X.M.π.continuous.comp continuous_subtype_val
  refine ⟨(S.map j).subtype.comp F.symm.toMonoidHom, continuous_subtype_val.comp c.homeoOfEquivCompactToT2.symm.continuous, F.apply_symm_apply,
    fun γ m => congrArg Subtype.val (F.symm_apply_apply ⟨_, γ, m, rfl⟩), N * p, mul_ne_zero n0 (NeZero.ne p), fun O g o i => ?_⟩
  obtain ⟨⟨_, γ, m, rfl⟩, rfl⟩ := bi.2 g
  rw [show ((S.map j).subtype.comp F.symm.toMonoidHom) (f ⟨_, γ, m, rfl⟩) = j γ from congrArg Subtype.val (F.symm_apply_apply ⟨_, γ, m, rfl⟩)]
  have k : ∀ a b : ℕ, a ≠ 0 → ((a * b : ℕ) : algebraicClosure ℚ Ω)⁻¹ ∈ O → (b : algebraicClosure ℚ Ω)⁻¹ ∈ O := fun a b n h => by
    have := mul_mem (natCast_mem O a) h
    rwa [Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 n)] at this
  obtain h | ⟨w, w1, w2, w3⟩ := eq_one_or_mem_inertia_of_valuation_sub_lt_one O _ p (k _ _ n0 o) (NeZero.ne p) i
  · exact ⟨1, (map_one _).trans (jk.ge (s1.le ⟨m, (ge γ).1 h⟩)).symm, fun q => Commute.one_left _⟩
  obtain ⟨d, n, h⟩ := un w (j γ) w1 w2 w3
  obtain ⟨O, rfl⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension (algebraMap (algebraicClosure ℚ Ω) Ω) O
  have cm : ∀ n', Commute (j γ) (X.M.j n') := fun n' => by
    obtain ⟨u, e⟩ := js (X.M.j n')
    have := jk.ge (s3 O (by simpa using k _ _ (NeZero.ne p) (mul_comm N p ▸ o)) γ m (fun c a b => by
      have := (comap_valuation_lt_one_iff₂ _ _ _).1 (i ⟨c, mem_algebraicClosure_iff.2 b⟩ a)
      exact (congrArg (fun w => O.valuation (w - c) < 1) (jπ γ ⟨c, mem_algebraicClosure_iff.2 b⟩)).mp this) u ((ge u).1 ((X.M.ex _).2 ⟨n', e.symm⟩)))
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, e] at this
    exact commutatorElement_eq_one_iff_commute.1 this
  obtain rfl : n = 1 := (CuspidalExtension.unitriangular_CU_holds p 0 3 X.P X.M.S (by norm_num)).1.le (Subgroup.mem_center_iff.2 fun n' => X.M.inj (by
    rw [map_mul, map_mul]
    simpa using ((cm n').inv_left.mul_left ((h 1).2.2 n')).eq.symm))
  exact ⟨d, by simpa using (h 1).1, fun q => (h q).2.1⟩

theorem section_extension_statement_holds : SmI := by
  rintro p _ Ω _ iq t _ X j V e x tr al go ⟨-, -, he, mt, et⟩
  have : CharZero Ω := algebraRat.charZero Ω
  obtain rfl : iq = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have := isAlgClosure_algebraicClosure_rat Ω
  have := IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ Ω)
  have := isGalois_of_isAlgClosed_of_charZero ℚ⟮t⟯
  have jπ := go.2.2.2.1
  have vq : ∀ c : ℚ, (c : Ω) ∈ V := fun c => pt_rat V c one_ne_zero (by_contra fun n => by
    have := (he (c.den * 1 : ℕ)).2 ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr n))
    simp at this)
  have va : ∀ c, IsAlgebraic ℚ c → c ∈ V := fun c a => mem_valuationSubring_of_isIntegral_base V vq a.isIntegral
  let ι := e.comp ((algebraMap (algebraicClosure ℚ Ω) Ω).codRestrict V fun z => va _ (mem_algebraicClosure_iff.1 z.2))
  have i := ι.injective
  obtain ⟨r, ν, su, hν⟩ := isAlgebraic_iff_mem_range_and_surjective_restriction ι
  refine ⟨ν, ⟨su, fun g => ⟨(CurvesBelowTowersStatements.chi_eq p ι _ g (hν g)).symm, fun γ c => ⟨AlgEquiv.ext fun z => i ?_, ?_⟩, fun o => ?_, fun a γ o b z => ⟨(o _).2 z.2, ?_⟩,
    fun o => AlgEquiv.ext fun z => i ((hν g z).trans (o _ ((r _).2 ⟨z, rfl⟩))), fun n ζ h => ⟨fun o => (MarkedSurfaceGroups.cyclotomicCharacter_eq_one_iff g).1 o n ζ h.pow_eq_one, fun o z b => i ?_⟩⟩⟩, fun S sc => ?_⟩
  · exact ((congrArg e (Subtype.ext (jπ γ z))).trans (c ⟨z.1, _⟩).2).trans (hν g z).symm
  · rw [← et, ← (c ⟨t, mt⟩).2]
    exact congrArg e (Subtype.ext (γ.commutes ⟨t, mem_adjoin_simple_self _ t⟩))
  · exact exists_lift_residue_automorphism e he g.toRingHom fun y ⟨a, b⟩ => residue_fixed_of_mem_adjoin e he g.toRingHom (t := ⟨t, mt⟩) (by rw [et]; exact o) y (b ▸ a.2)
  · obtain ⟨y, hy⟩ := (r _).1 (a.algHom (algebraMap ℚ_[p] (PadicAlgCl p)).toRatAlgHom)
    have l : V.valuation (t - y) < 1 := (he (⟨t, mt⟩ - ⟨y.1, va _ (mem_algebraicClosure_iff.1 y.2)⟩)).1 (by rw [map_sub, et, sub_eq_zero]; exact hy.symm)
    have v : IsPlaceTrivialOnConstants ℚ V := ⟨fun o => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).elim (fun z => tr (sub_eq_zero.1 z ▸ mem_algebraicClosure_iff.1 y.2)) (· (o ▸ ValuationSubring.mem_top _)), va⟩
    obtain ⟨c, ca, cl⟩ := NumberFieldCase₂.W.exists_isAlgebraic_valuation_sub_lt_one (pt_tr tr) v z.2
    have e1 := (he (z - ⟨c, va c ca⟩)).2 cl
    have e2 := (he (⟨γ z, (o _).2 z.2⟩ - ⟨γ c, (o _).2 (va c ca)⟩)).2 (by
      rw [← FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V γ o, map_sub] at cl; exact cl)
    rw [map_sub, sub_eq_zero] at e1 e2
    rw [e1, e2]
    have := hν g ⟨c, mem_algebraicClosure_iff.2 ca⟩
    rw [← b] at this
    exact Eq.trans (congrArg e (Subtype.ext (jπ γ ⟨c, mem_algebraicClosure_iff.2 ca⟩).symm)) this
  · have := NeZero.mk (pow_ne_zero n (NeZero.ne p))
    have z0 := h.ne_zero (NeZero.ne _)
    have g0 : g ζ ≠ 0 := by simpa using z0
    obtain ⟨k, -, hk⟩ := h.eq_pow_of_pow_eq_one (ξ := ι z) (by rw [← map_pow, b, map_one])
    rw [map_add, map_inv₀] at o
    have : (g ζ - ζ) * (g ζ - ζ⁻¹) = 0 := by
      have : (g ζ - ζ) * (g ζ - ζ⁻¹) = g ζ * (g ζ + (g ζ)⁻¹ - (ζ + ζ⁻¹)) := by field
      rw [this, o, sub_self, mul_zero]
    rw [hν, map_add, map_inv₀, ← hk, map_add, map_inv₀, map_pow]
    rcases mul_eq_zero.1 this with q | q <;> rw [sub_eq_zero.1 q]
    rw [inv_pow, inv_inv, add_comm]
  obtain ⟨s, c, s1, s2, N, n0, s3⟩ := section_extension_of_arisesFromFunctionField go sc
  refine ⟨s.comp ν, fun g => ⟨s1 _, fun γ m o => (congrArg s o.symm).trans (s2 γ m)⟩, fun W w => ?_, N, n0, fun O g o b => s3 (O.comap ι) _ (by simpa using o) fun z m => ?_⟩
  · classical
    obtain ⟨L, _, l⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (c.continuousAt.preimage_mem_nhds (by rwa [map_one]))
    let β := Module.finBasis ℚ L
    refine ⟨Finset.univ.image fun k => ι (β k), fun g o => l fun z => ?_⟩
    exact DFunLike.congr_fun (β.ext (f₁ := (ν g).toLinearMap ∘ₗ L.val.toLinearMap) (f₂ := L.val.toLinearMap) fun k => i ((hν g _).trans (o _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))) z
  · rw [comap_valuation_lt_one_iff₂, map_sub, hν]
    exact b _ m ((r _).2 ⟨z, rfl⟩)
end ProPGrothendieck.FourPuncturedLine
