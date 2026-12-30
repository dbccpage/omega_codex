import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part42
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.SplitPrime.CharacterOfUnit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Inertia

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem eventually_not_isOfFinOrder_near_one : ∀ᶠ ξ in 𝓝 (1 : ℂ_[p]), IsOfFinOrder ξ → ξ = 1 := by
  filter_upwards [Metric.ball_mem_nhds 1 (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.1.ne_zero : (p : ℂ_[p]) ≠ 0))] with ξ m f
  by_contra n
  obtain ⟨q, hq, k, e⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 n)
  have le : ∀ i : ℕ, ‖1 - ξ ^ i‖ ≤ ‖1 - ξ‖ := fun i => i.rec (by simp) fun i ih => (congrArg norm (by rw [pow_succ]; ring)).trans_le ((IsUltrametricDist.norm_add_le_max (1 - ξ) (ξ * (1 - ξ ^ i))).trans (max_le le_rfl (by rwa [norm_mul, f.norm_eq_one, one_mul])))
  have := (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range q) (norm_nonneg _) fun i _ => le (k * i)).trans_lt (mem_ball_iff_norm'.1 m)
  simp only [Finset.sum_sub_distrib, pow_mul, ((IsPrimitiveRoot.orderOf ξ).pow f.orderOf_pos (e.trans (mul_comm q k))).geom_sum_eq_zero hq.one_lt, Finset.sum_const, Finset.card_range, nsmul_one, sub_zero] at this
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', norm_algebraMap'] at this
  exact this.ne (by rw [← (Nat.prime_dvd_prime_iff_eq hp.1 hq).1 (Padic.norm_natCast_lt_one_iff.1 (this.trans Padic.norm_p_lt_one))])
variable {g n : ℕ} {K Ω P E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
omit [NumberField K] [IsAlgClosure K Ω] in
theorem eventually_restriction_mem_nhds_one (ι : Ω →+* Qb p) {U} (u : U ∈ 𝓝 (1 : Ω ≃ₐ[K] Ω)) : ∀ᶠ σ in 𝓝 (1 : padicAbsGaloisGroup p), ∀ g : Ω ≃ₐ[K] Ω, (∀ y, ι (g y) = σ (ι y)) → g ∈ U := by
  obtain ⟨F, _, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 u
  filter_upwards [eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (ι (Module.finBasis K F i))).mem_nhds (one_mem _)] with σ o g e
  exact h fun x => LinearMap.congr_fun ((Module.finBasis K F).ext (f₁ := g.toLinearMap ∘ₗ F.val.toLinearMap) (f₂ := F.val.toLinearMap) fun i => ι.injective ((e _).trans (o i))) x
omit [NumberField K] in
theorem eventually_exists_local_with_same_cy (p2 : p ≠ 2) (ι : Ω →+* Qb p) {W} (w : W ∈ 𝓝 (1 : padicAbsGaloisGroup p)) : ∀ᶠ g in 𝓝 (1 : Ω ≃ₐ[K] Ω), ∃ σ ∈ W, ∀ g' : Ω ≃ₐ[K] Ω, (∀ y, ι (g' y) = σ (ι y)) → cy p K Ω g' = cy p K Ω g := by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have : CharZero Ω := ι.charZero
  have := (isOpenMap_of_surjective_of_compact (cy p ℚ_[p] (Qb p)) (cyclotomicCharacter.continuous p ℚ_[p] _) (FreeQuotientUniqueCurveFinGen.A.localCyclotomicSurjectiveBound_holds p p2).1).image_mem_nhds w
  rw [map_one] at this
  filter_upwards [((show Continuous (cy p K Ω) from cyclotomicCharacter.continuous p K Ω).tendsto' 1 1 (map_one _)).eventually this] with g ⟨σ, m, e⟩
  exact ⟨σ, m, fun g' o => (CurvesBelowTowersStatements.chi_eq p ι (MulSemiringAction.toRingAut _ Ω g') σ.toRingEquiv o).symm.trans e⟩
theorem eventually_cusp_conj_cyclotomic_pow [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] (X : Mx (cy p K Ω) g n P E) (z : Multiplicative ℤ_[p] →ₜ* P) (m : z (ofAdd 1) ∈ ⋃₀ CuspGroups₄ X.S) (O : OpenSubgroup P) :
    ∀ᶠ e in 𝓝 1, ∃ o ∈ O, KernelConj X e (z (ofAdd 1)) = o * z (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) * o⁻¹ := by
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have k : ∀ e q, X.j (KernelConj X e q) = e * X.j q * e⁻¹ := j_kernelConj X
  refine (eventually_conjugator_mem_layer X sh_holds z O ?_).mono fun e o => o.imp fun q w => ⟨w.1, X.inj ((k _ _).trans w.2)⟩
  obtain ⟨_, rfl | ⟨i, q, rfl⟩, m⟩ := m
  · exact .of_forall fun e => ⟨1, by rw [show z (ofAdd 1) = 1 from m, conj_ofAdd_eq_ofAdd_mul_of_one z z 1 0 (by simpa using m)]; simp⟩
  obtain ⟨t, m⟩ := m
  filter_upwards [W.eventually_cusp_class_isConj (cyclotomicCharacter.continuous p K Ω) X (KernelConj X ·) k] with e w
  obtain ⟨s, w⟩ := isConj_iff.1 (w i)
  have a := conj_ofAdd_eq_ofAdd_mul_of_one z (X.S.c i) q⁻¹ t.toAdd (by simp [← m, mul_assoc]) (cy p K Ω (X.π e))
  have b : (X.j s)⁻¹ * e * X.j (X.S.c i t) * ((X.j s)⁻¹ * e)⁻¹ = X.j (X.S.c i _) := conj_ofAdd_eq_ofAdd_mul_of_one (X.j.comp (X.S.c i)) (X.j.comp (X.S.c i)) ((X.j s)⁻¹ * e) (cy p K Ω (X.π e)) (show _ * X.j (X.S.c i (ofAdd 1)) * _ = X.j (X.S.c i (ofAdd (cy p K Ω (X.π e) : ℤ_[p]))) by
    rw [show X.S.c i (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) = _ from eq_inv_mul_of_mul_eq (eq_mul_of_mul_inv_eq w), map_mul, map_mul, k, map_inv]; group) t.toAdd
  rw [mul_comm _ t.toAdd, ← a] at b
  refine ⟨KernelConj X e q * s * q⁻¹, ?_⟩
  rw [show KernelConj X e q * s * q⁻¹ * z (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) * (KernelConj X e q * s * q⁻¹)⁻¹ = KernelConj X e q * s * (q⁻¹ * z (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) * q⁻¹⁻¹) * (KernelConj X e q * s)⁻¹ by group, map_mul, map_mul, ← b, ← m]
  simp only [map_mul, map_inv, k]
  group
omit [NumberField K] in
theorem exists_inertia_element_moving_rational_root (ku : TwoKummerClasses) (p2 : p ≠ 2) (ι : Ω →+* Qb p) : ∃ᶠ σ in 𝓝 (1 : padicAbsGaloisGroup p), (∀ g : Ω ≃ₐ[K] Ω, (∀ y, ι (g y) = σ (ι y)) → cy p K Ω g = 1) ∧ (∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) ∧ (∀ m w, w ^ p ^ m = 1 → σ w = w) ∧
    ∃ (m : ℕ) (w : Qb p) (c : ℚ), w ^ p ^ m = c ∧ σ w ≠ w := frequently_iff.2 fun {W} w => by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := ι.charZero
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 w)
  obtain ⟨I, i⟩ : ∃ I : Subgroup (padicAbsGaloisGroup p), ∀ σ, σ ∈ I ↔ σ ∈ U.toOpenSubgroup ∧ (∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) ∧ ∀ m w, w ^ p ^ m = 1 → σ w = w :=
    ⟨U.toSubgroup ⊓ (padicInertiaSubgroup p ⊓ ⨅ (m) (w : Qb p) (_ : w ^ p ^ m = 1), MulAction.stabilizer (padicAbsGaloisGroup p) w), fun σ => and_congr_right' (and_congr (ProPGrothendieck.mem_padicInertiaSubgroup_iff σ) (by simp only [SetLike.mem_coe, Subgroup.mem_toSubmonoid, Subgroup.mem_iInf]; rfl))⟩
  obtain ⟨σ, -, o⟩ := ku p U.toOpenSubgroup I 1 p2 i continuous_const
  obtain ⟨a, b, c⟩ := (i σ).1 σ.2
  refine ⟨σ, interior_subset (u a), fun g e => Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ?_), b, c, o⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ m)
  have := (cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ Ω g) ζ z.pow_eq_one).symm.trans ((ι.injective ((e ζ).trans (c m _ (by rw [← map_pow, z.pow_eq_one, map_one])))).trans (pow_one ζ).symm)
  rw [(z.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← z.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at this
  exact this.trans (by simp)
end ProPGrothendieck.MotivicMarkedExtensions.G
