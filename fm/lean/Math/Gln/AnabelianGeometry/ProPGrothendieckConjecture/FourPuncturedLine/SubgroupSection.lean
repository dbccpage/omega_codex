import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Assembly
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.DecompositionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.KummerMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.FiniteExtensionRestriction

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField Polynomial NumberField ProPGrothendieck.FinitelyGeneratedFields ProPGrothendieck.HigherDimensionalSources ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
theorem exists_algEquiv_conj_embeddings_of_normal {F k C : Type} [Field F] [Field k] [Algebra F k] [Normal F k] [Field C] (τ τ' : k →+* C) (h : ∀ a, τ' (algebraMap F k a) = τ (algebraMap F k a)) :
    ∃ g : k ≃ₐ[F] k, ∀ x, τ (g x) = τ' x := by
  let := (τ.comp (algebraMap F k)).toAlgebra
  let := τ.toAlgebra
  have : IsScalarTower F k C := IsScalarTower.of_algebraMap_eq' rfl
  let ψ : k →ₐ[F] C := { τ' with commutes' := h }
  exact ⟨AlgHom.restrictNormal' ψ k, AlgHom.restrictNormal_commutes ψ k⟩
section
variable {Ω : Type} [Field Ω]
theorem isIntegral_of_mem_all_valuationSubring {x : Ω} (h : ∀ U : ValuationSubring Ω, x ∈ U) : IsIntegral ℤ x := by_contra fun n =>
  let ⟨U, _, u⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℤ Ω).toSubring) n
  u (h U)
variable [Algebra ℚ Ω]
theorem exists_integral_unit_denominator₄ (O : ValuationSubring Ω) {x : Ω} (a : IsAlgebraic ℚ x) (hx : x ∈ O) : ∃ s, IsIntegral ℤ s ∧ IsIntegral ℤ (s * x) ∧ ¬ O.valuation s < 1 := by
  have : CharZero Ω := algebraRat.charZero Ω
  obtain ⟨P, p0, hp⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ Ω).2 a
  set q : Polynomial Ω := P.primPart.map (algebraMap ℤ Ω) with hqd
  have hq : q.eval x = 0 := by rw [hqd, eval_map_algebraMap, aeval_primPart_eq_zero p0 hp]
  have hc : ∀ (U : ValuationSubring Ω) i, q.coeff i ∈ U := fun U i => by rw [hqd, coeff_map, eq_intCast]; exact intCast_mem U _
  have hs := fun k U => eval_divX_iterate_mem_of_root₂ q x hq U (hc U) k
  by_contra hn
  have h1 : ∀ k, O.valuation ((divX^[k] q).eval x) < 1 := by
    rintro (_ | k)
    · simp [hq]
    · by_contra h
      exact hn ⟨_, isIntegral_of_mem_all_valuationSubring (hs _), isIntegral_of_mem_all_valuationSubring fun U => by rw [eval_divX_iterate_succ_mul]; exact sub_mem (hs _ U) (hc U _), h⟩
  have h2 : ∀ j, P.primPart.coeff j ∈ (IsLocalRing.maximalIdeal O).comap (Int.castRingHom O) := fun j => by
    have : O.valuation ((divX^[j + 1] q).eval x * x) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff x).2 hx)) (h1 _)
    have := O.valuation.map_sub_lt (h1 j) this
    rw [eval_divX_iterate_succ_mul, sub_sub_cancel, hqd, coeff_map] at this
    exact (O.valuation_lt_one_iff _).2 (by simpa using this)
  exact Ideal.comap_ne_top (Int.castRingHom O) (IsLocalRing.maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _ (Submodule.IsPrincipal.generator_mem _)
    (P.isPrimitive_primPart _ ((C_dvd_iff_dvd_coeff _ _).2 fun j => (Submodule.IsPrincipal.mem_iff_generator_dvd _).1 (h2 j))))
theorem exists_valuationSubring_over_prime₂ (q : Ideal (𝓞 (algebraicClosure ℚ Ω))) (m : q.IsMaximal) : ∃ O : ValuationSubring Ω, (∀ n : ℕ, (n : 𝓞 _) ∉ q → (n : Ω)⁻¹ ∈ O) ∧
    ∀ γ : Ω →+* Ω, (∀ a : 𝓞 (algebraicClosure ℚ Ω), ∃ b ∈ q, γ a.1.1 - a.1.1 = b.1.1) → ∀ c ∈ O, IsAlgebraic ℚ c → O.valuation (γ c - c) < 1 := by
  let f : 𝓞 (algebraicClosure ℚ Ω) →+* Ω := (algebraMap (algebraicClosure ℚ Ω) Ω).comp (algebraMap _ _)
  have fi : Function.Injective f := (algebraMap (algebraicClosure ℚ Ω) Ω).injective.comp RingOfIntegers.coe_injective
  have fb : Function.Bijective f.rangeRestrict := ⟨fun a b e => fi (congrArg (fun z : f.range => z.1) e :), f.rangeRestrict_surjective⟩
  obtain ⟨O, o1, o2⟩ := Ideal.image_subset_nonunits_valuationSubring (q.map f.rangeRestrict)
    (mt (Ideal.map_eq_top_of_bijective f.rangeRestrict fb).1 m.ne_top)
  have lt : ∀ b ∈ q, O.valuation (f b) < 1 := fun b h => O.mem_nonunits_iff.1 (o2 ⟨_, Ideal.mem_map_of_mem _ h, rfl⟩)
  have le : ∀ b, O.valuation (f b) ≤ 1 := fun b => (O.valuation_le_one_iff _).2 (o1 ⟨b, rfl⟩)
  refine ⟨O, fun n h => by_contra fun k => ?_, fun γ h x hx a => ?_⟩
  · obtain ⟨y, i, hi, e⟩ := m.exists_inv h
    have : O.valuation (f (y * n)) < 1 := by
      rw [map_mul, map_mul, map_natCast]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (le y)) ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ O _).2 (.inr k))
    have := O.valuation.map_add_lt this (lt i hi)
    rw [← map_add, e, map_one, map_one] at this
    exact lt_irrefl _ this
  have key : ∀ s, IsIntegral ℤ s → O.valuation (γ s - s) < 1 := fun s i => by
    obtain ⟨b, b1, b2⟩ := h ⟨⟨s, mem_algebraicClosure_iff'.2 i.tower_top⟩, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap (algebraicClosure ℚ Ω) Ω).injective).1 i⟩
    exact (congrArg O.valuation b2).trans_lt (lt b b1)
  obtain ⟨u, hu, h2, h1⟩ := exists_integral_unit_denominator₄ O a hx
  have h3 : 1 ≤ O.valuation (γ u) := not_lt.1 fun e => h1 (by simpa using O.valuation.map_sub_lt e (key u hu))
  have h4 : O.valuation ((γ u - u) * x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff x).2 hx)) (key u hu)
  have h5 := O.valuation.map_sub_lt (key _ h2) h4
  rw [show γ (u * x) - u * x - (γ u - u) * x = γ u * (γ x - x) by rw [map_mul]; ring, map_mul] at h5
  exact lt_of_le_of_lt (le_mul_of_one_le_left' h3) h5
variable {p : ℕ} [Fact p.Prime] {V : ValuationSubring Ω} {e : V →+* PadicAlgCl p} (he : ∀ y, e y = 0 ↔ V.valuation y < 1)
include he
theorem algebraMap_rat_mem_place (r : ℚ) : algebraMap ℚ Ω r ∈ V := by
  rw [eq_ratCast, Rat.cast_def, div_eq_mul_inv]
  refine mul_mem (intCast_mem V _) (by_contra fun k => ?_)
  have := (he r.den).2 ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).2 (.inr (by simpa using k)))
  simp at this
theorem mem_place_of_isAlgebraic {z : Ω} (a : IsAlgebraic ℚ z) : z ∈ V := by
  let _ : Algebra ℚ V := ((algebraMap ℚ Ω).codRestrict V (algebraMap_rat_mem_place he)).toAlgebra
  have : IsScalarTower ℚ V Ω := .of_algebraMap_eq fun _ => rfl
  exact mem_valuationSubring_of_isIntegral₄ a.isIntegral.tower_top
variable {t : Ω} (ht : t ∈ V) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (hσ : σ (e ⟨t, ht⟩) = e ⟨t, ht⟩)
include hσ
theorem local_aut_fixes_residue_of_mem_adjoin (y : V) (m : y.1 ∈ ℚ⟮t⟯) : σ (e y) = e y := by
  classical
  have ev : ∀ P : ℚ[X], ∃ h : aeval t P ∈ V, σ (e ⟨_, h⟩) = e ⟨_, h⟩ := fun P => by
    let φ := (algebraMap ℚ Ω).codRestrict V (algebraMap_rat_mem_place he)
    have a : (P.eval₂ φ ⟨t, ht⟩).1 = aeval t P := hom_eval₂ P φ V.subtype _
    refine ⟨a ▸ Subtype.prop _, ?_⟩
    simp only [← a]
    change ((σ : PadicAlgCl p →+* PadicAlgCl p).comp e) (P.eval₂ φ ⟨t, ht⟩) = e (P.eval₂ φ ⟨t, ht⟩)
    rw [hom_eval₂, hom_eval₂, Subsingleton.elim (RingHom.comp _ φ) (e.comp φ)]
    exact congrArg (P.eval₂ (e.comp φ)) hσ
  choose mv ev using ev
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff _ _).1 m
  obtain ⟨r', s', h1, h2, u⟩ := extract_gcd r s
  obtain ⟨a, b, ab⟩ := (gcd_isUnit_iff _ _).1 u
  generalize gcd r s = d at h1 h2
  subst h1 h2
  by_cases z : aeval t (d * s') = 0
  · rw [show y = 0 from Subtype.ext (by rw [h, z, div_zero]; rfl), map_zero, map_zero]
  rw [map_mul, mul_eq_zero, not_or] at z
  have k : y * ⟨_, mv s'⟩ = ⟨_, mv r'⟩ := Subtype.ext (by
    change y.1 * _ = _
    rw [h, map_mul, map_mul, mul_div_mul_left _ _ z.1, div_mul_cancel₀ _ z.2])
  have o : (⟨_, mv a⟩ * ⟨_, mv r'⟩ + ⟨_, mv b⟩ * ⟨_, mv s'⟩ : V) = 1 := Subtype.ext (by simpa using congrArg (aeval t) ab)
  have k1 := congrArg e k
  have k2 := congrArg σ k1
  rw [map_mul] at k1
  rw [map_mul, map_mul, ev, ev, ← k1] at k2
  refine mul_right_cancel₀ (fun n => ?_) k2
  have := congrArg e o
  rw [map_add, map_mul, map_mul, ← k1, n] at this
  simp at this
theorem exists_algEquiv_lifting_local_aut [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] : ∃ γ : Ω ≃ₐ[ℚ⟮t⟯] Ω, ∀ y : V, ∃ h : γ y ∈ V, e ⟨γ y, h⟩ = σ (e y) := by
  have : IsAlgClosure ℚ⟮t⟯ Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois ℚ⟮t⟯ Ω := {}
  let r := IsLocalRing.residue V
  have hr : Function.Surjective r := IsLocalRing.residue_surjective
  let ε : IsLocalRing.ResidueField V →+* PadicAlgCl p := Ideal.Quotient.lift _ e fun y m => (he y).2 ((V.valuation_lt_one_iff y).1 m)
  let F : Subfield (IsLocalRing.ResidueField V) := { ((algebraMap ℚ⟮t⟯ Ω).range.comap V.subtype).map r with
    inv_mem' := by
      rintro _ ⟨z, ⟨a, ha⟩, rfl⟩
      by_cases n : r z = 0
      · rw [n, inv_zero]; exact ⟨0, ⟨0, map_zero _⟩, map_zero r⟩
      have := (not_congr ((residue_eq_zero_iff_valuation_lt_one₇ hr z).trans (valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _))).1 n
      push Not at this
      refine ⟨⟨_, this.2⟩, ⟨a⁻¹, by rw [map_inv₀, ha]; rfl⟩, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← map_mul, ← map_one r]
      exact congrArg r (Subtype.ext (inv_mul_cancel₀ this.1)) }
  have h : ∀ y, (∃ a, algebraMap F _ a = y) ↔ ∃ z : V, (∃ a, algebraMap ℚ⟮t⟯ Ω a = z) ∧ r z = y := fun y => ⟨fun ⟨a, b⟩ => b ▸ a.2, fun m => ⟨⟨y, m⟩, rfl⟩⟩
  obtain ⟨h1, h2⟩ := residue_automorphism_lifts_decomposition hr h
  have := isAlgClosed_residue_of_surjective₂ hr
  have : IsAlgClosure F (IsLocalRing.ResidueField V) := ⟨inferInstance, inferInstance⟩
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_conj_embeddings_of_normal (F := F) ε ((σ : PadicAlgCl p →+* PadicAlgCl p).comp ε) (by
    rintro ⟨_, z, ⟨a, ha⟩, rfl⟩
    exact local_aut_fixes_residue_of_mem_adjoin he ht σ hσ z ((show a.1 = z.1 from ha) ▸ a.2))
  obtain ⟨g, g1, g2⟩ := h2 ψ
  obtain ⟨τ, hτ⟩ := exists_residue_algEquiv_of_stabilizes hr (fun a => (h _).1 ⟨a, rfl⟩) g g1
  refine ⟨g, fun y => ⟨(g1 _).2 y.2, ?_⟩⟩
  obtain ⟨z, z', a, b, c⟩ := g2 (r y)
  change ε (r _) = _
  rw [hτ y _ rfl, ← a, ← hτ z z' b, c]
  exact hψ (r y)
end
theorem decomposition_fixes_locally_rational {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ K] [IsAlgClosure ℚ K] {ι : K →+* PadicAlgCl p} {w : Ideal (𝓞 K)} (o : IsPlaceOfEmbedding₃ ((algebraMap _ ℂ_[p]).comp ι) w)
    {g : K ≃ₐ[ℚ] K} (hg : g • w = w) {a : K} (h : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ (ι a) = ι a) : g a = a := by
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) (ι a)).2 h
  have k : ∀ y : ℚ_[p], ‖ι (g a) - algebraMap _ _ y‖ = ‖ι a - algebraMap _ _ y‖ := fun y => by
    refine (Padic.denseRange_ratCast p).induction_on (p := fun y => ‖ι (g a) - algebraMap _ _ y‖ = ‖ι a - algebraMap _ _ y‖) y (isClosed_eq (by fun_prop) (by fun_prop)) fun q => ?_
    have := RestrictedRamification.norm_apply_eq_of_smul_place_eq o hg (a - q)
    simp only [RingHom.comp_apply] at this
    rw [show ∀ z, ‖algebraMap (PadicAlgCl p) ℂ_[p] z‖ = ‖z‖ from PadicComplex.norm_extends p, show ∀ z, ‖algebraMap (PadicAlgCl p) ℂ_[p] z‖ = ‖z‖ from PadicComplex.norm_extends p] at this
    simpa using this
  have := k x
  rw [hx, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at this
  exact ι.injective this
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω} {X : MovingFourthPointWithInvolution (cy p ℚ (algebraicClosure ℚ Ω))} {j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* X.E} (go : ArisesFromFunctionField X j)
include go
theorem mem_geometric_iff_map_projection_eq_one (γ) : γ ∈ Ge ℚ⟮t⟯ ↔ X.M.π (j γ) = 1 := by
  refine (_root_.mem_fixingSubgroup_iff _).trans ⟨fun h => AlgEquiv.ext fun z => Subtype.ext ((go.2.2.2.1 γ z).trans (h _ (mem_algebraicClosure_iff.1 z.2))), fun h y m => ?_⟩
  have := go.2.2.2.1 γ ⟨y, mem_algebraicClosure_iff.2 m⟩
  rw [h] at this
  exact this.symm
theorem exists_section_commuting_on_inertia [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] {S} (sc : IsAlmostUnramifiedSectionPreimage p t S) : ∃ s : (algebraicClosure ℚ Ω ≃ₐ[ℚ] algebraicClosure ℚ Ω) →ₜ* X.E,
    (∀ γ ∈ S, s (X.M.π (j γ)) = j γ) ∧ (∀ g, ∃ γ ∈ S, X.M.π (j γ) = g) ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ q : Ideal (𝓞 (algebraicClosure ℚ Ω)), q.IsMaximal → (N : 𝓞 _) ∉ q →
      ∀ g ∈ q.inertia (algebraicClosure ℚ Ω ≃ₐ[ℚ] algebraicClosure ℚ Ω), ∀ n, Commute (s g) (X.M.j n) := by
  have : IsAlgClosure ℚ⟮t⟯ Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois ℚ⟮t⟯ Ω := {}
  have := isAlgClosure_algebraicClosure_rat Ω
  have : CompactSpace S := isCompact_iff_compactSpace.1 sc.1.isCompact
  let ρ := X.M.π.toMonoidHom.comp j
  have k : Ge ℚ⟮t⟯ = ρ.ker := Subgroup.ext (mem_geometric_iff_map_projection_eq_one go)
  have su : ∀ g, ∃ γ ∈ S, X.M.π (j γ) = g := fun g => by
    obtain ⟨γ, rfl⟩ := (X.M.surj.comp go.2.1) g
    exact ((Subgroup.comap_map_eq ρ S).trans (k ▸ sc.2.2.1)).ge (Subgroup.mem_top γ)
  obtain ⟨s, s1, s2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift (ρ.comp S.subtype) (j.comp S.subtype) ((X.M.π.continuous.comp go.1).comp continuous_subtype_val)
    (fun g => let ⟨γ, m, e⟩ := su g; ⟨⟨γ, m⟩, e⟩) (go.1.comp continuous_subtype_val) fun γ h => go.2.2.1.ge (sc.2.1.le ⟨γ.2, (mem_geometric_iff_map_projection_eq_one go _).2 h⟩)
  obtain ⟨N, n0, hN⟩ := sc.2.2.2
  refine ⟨⟨s, s1⟩, fun γ m => s2 ⟨γ, m⟩, su, N, n0, fun q m n g i a => ?_⟩
  obtain ⟨O, o1, o2⟩ := exists_valuationSubring_over_prime₂ q m
  obtain ⟨γ, c, rfl⟩ := su g
  obtain ⟨u, hu⟩ := go.2.1 (X.M.j a)
  have := go.2.2.1.ge (hN O (o1 N n) γ c (o2 (γ : Ω →+* Ω) fun b => ⟨_, i b, (congrArg (· - b.1.1) (go.2.2.2.1 γ b.1)).symm⟩) u ((mem_geometric_iff_map_projection_eq_one go u).2 ((X.M.ex _).2 ⟨a, hu.symm⟩)))
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hu] at this
  change Commute (s (X.M.π (j γ))) _
  rw [show s (X.M.π (j γ)) = j γ from s2 ⟨γ, c⟩]
  exact commutatorElement_eq_one_iff_commute.1 this
end
theorem nearSectionsComparison_of (p : ℕ) [Fact p.Prime] (en : ProPGrothendieck.FourPuncturedLine.HigherStepsStatement) : ProPGrothendieck.FourPuncturedLine.NearSectionsComparison p := by
  intro Ω _ _ t _ S V e x hp _ _ sc ⟨_, _, he, ht, hx⟩ dl _ X j S' go sc' dl' ne
  have := isAlgClosure_algebraicClosure_rat Ω
  have : IsGalois ℚ (algebraicClosure ℚ Ω) := {}
  obtain ⟨s, s1, s2, N, n0, s3⟩ := exists_section_commuting_on_inertia go sc
  obtain ⟨s', s1', s2', N', n0', s3'⟩ := exists_section_commuting_on_inertia go sc'
  have kv : ∀ z : algebraicClosure ℚ Ω, z.1 ∈ V := fun z => mem_place_of_isAlgebraic he (mem_algebraicClosure_iff.1 z.2)
  let ι := e.comp ((algebraMap (algebraicClosure ℚ Ω) Ω).codRestrict V kv)
  have o := Ov_olI_one ((algebraMap _ ℂ_[p]).comp ι)
  have E : s' = s := by
    refine en p _ X s s' _ (N * N') hp (fun g => ?_) (isMaximal_and_prime_mem_of_embedding o).1 (isMaximal_and_prime_mem_of_embedding o).2 (fun g hg => ?_) (mul_ne_zero n0 n0') (fun q m n g i a => ?_) fun g hg => ?_
    · obtain ⟨γ, m, rfl⟩ := s2 g
      obtain ⟨γ', m', e'⟩ := s2' (X.M.π (j γ))
      exact ⟨by rw [s1 γ m], by rw [← e', s1' γ' m']⟩
    · refine (InfiniteGalois.fixingSubgroup_fixedField ⟨s'.toMonoidHom.eqLocus s.toMonoidHom, isClosed_eq s'.continuous s.continuous⟩).le
        ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => decomposition_fixes_locally_rational o hg fun σ => ?_)
      obtain ⟨γ, hγ⟩ := exists_algEquiv_lifting_local_aut he ht σ (by rw [hx, σ.commutes])
      have := congrArg Subtype.val (ha ⟨X.M.π (j γ), (s1' γ (dl' ⟨σ, hγ⟩)).trans (s1 γ (dl ⟨σ, hγ⟩)).symm⟩)
      obtain ⟨m, k⟩ := hγ ⟨a, kv a⟩
      exact k.symm.trans (congrArg e (Subtype.ext ((go.2.2.2.1 γ a).symm.trans this)))
    · rw [Nat.cast_mul] at n
      exact ⟨s3 q m (fun k => n (q.mul_mem_right _ k)) g i a, s3' q m (fun k => n (q.mul_mem_left _ k)) g i a⟩
    · obtain ⟨γ, m, rfl⟩ := s2 g
      obtain ⟨γ', m', e'⟩ := s2' (X.M.π (j γ))
      rw [s1 γ m, ← e', s1' γ' m']
      exact ne γ m γ' m' e' hg
  subst E
  have le : ∀ {T T'}, IsAlmostUnramifiedSectionPreimage p t T → (∀ γ ∈ T, s' (X.M.π (j γ)) = j γ) → (∀ g, ∃ γ ∈ T, X.M.π (j γ) = g) → (∀ γ ∈ T', s' (X.M.π (j γ)) = j γ) → T' ≤ T := fun c a b d γ m => by
    obtain ⟨δ, k, f⟩ := b (X.M.π (j γ))
    have : γ * δ⁻¹ ∈ j.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, ← d γ m, ← f, a δ k, mul_inv_cancel]
    simpa using mul_mem (c.2.1.ge (go.2.2.1.le this)).1 k
  exact le_antisymm (le sc s1 s2 s1') (le sc' s1' s2' s1)
end ProPGrothendieck.FourPuncturedLine
