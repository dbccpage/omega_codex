import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.ClassFieldTheory.CyclotomicCharacter
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.ClassFieldTheory.TateWeightFormula
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.ClassFieldTheory.AbelianProPQuotient
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Hartogs
noncomputable section
open PadicHodge Filter Topology
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢]

namespace ClassFieldTheory₂
omit [FiniteDimensional ℚ_[p] K] in
theorem on_unit (χ : Char p 𝒢) (art : Kˣ →ₜ* 𝒢) (a : Kˣ) : χ.on art a = algebraMap (Qp p) ℂ_[p] (χ (art a)) := by
  simp [Char.on, WithZero.withZeroUnitsEquiv]; rfl

theorem norm_sub_one (χ : Char p 𝒢) (g : 𝒢) : ‖χ.toC g - 1‖ = ‖(χ g : Qp p) - 1‖ := ClassFieldsTheory.LA.norm_padicComplexEmbedding_sub_one _

theorem hasWts_iff {χ : Char p 𝒢} {art : Kˣ →ₜ* 𝒢} {k : Emb p K → ℤ} : HasIntegerWeights (χ.on art) k ↔ ∀ᶠ a in 𝓝 1, χ (art a) = algebraicCharacterUnits k a := by
  have := FiniteDimensional.complete ℚ_[p] K
  rw [HasIntegerWeights, EventuallyEq, ← Units.val_one, ← Units.isOpenEmbedding_val.map_nhds_eq, eventually_map]
  simp only [on_unit, ← coe_algebraicCharacterUnits, (algebraMap (Qp p) ℂ_[p]).injective.eq_iff, Units.val_inj]

theorem exists_unit (U : Unif p K) (a : Kˣ) : ∃ (n : ℤ) (u : Kˣ), ‖(u : K)‖ = 1 ∧ ‖(a : K)‖ = ‖U.π‖ ^ n ∧ a = u * .mk0 U.π U.ne ^ n :=
  (U.exists_zpow a.ne_zero).imp fun n h => ⟨a / .mk0 U.π U.ne ^ n, by
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow, Units.val_mk0, ← h, div_self (norm_ne_zero_iff.2 a.ne_zero)], h, by simp⟩

variable (K) in
theorem exists_gens : ∃ s : Finset Kˣ, ∀ V : Subgroup Kˣ, (∀ a ∈ s, a ∈ V) → (∀ a : Kˣ, a ^ p ∈ V) → ∀ a, a ∈ V := by
  classical
  obtain ⟨U⟩ : Nonempty (Unif p K) := inferInstance
  have := FiniteDimensional.proper ℚ_[p] K
  have o : Set.range (fun a : Kˣ => a ^ p) ∈ 𝓝 1 := by
    let _ : NontriviallyNormedField K := ⟨⟨U.π⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 U.ne)).2 U.lt⟩⟩
    have h := ((hasStrictDerivAt_pow p (1 : K)).map_nhds_eq (by simpa using hp.out.ne_zero)).ge range_mem_map
    filter_upwards [Units.continuous_val.tendsto' (1 : Kˣ) _ (one_pow p).symm h] with a ⟨b, e⟩
    exact ⟨.mk0 b (ne_zero_pow hp.out.ne_zero (e.trans_ne a.ne_zero)), Units.ext e⟩
  obtain ⟨s, hs⟩ := compact_covered_by_mul_left_translates (Units.isEmbedding_val₀.isInducing.isCompact_preimage' (isCompact_sphere (0 : K) 1)
    fun a h => ⟨.mk0 a (by rintro rfl; simp at h), rfl⟩) ⟨1, mem_interior_iff_mem_nhds.2 o⟩
  refine ⟨insert (.mk0 U.π U.ne) s, fun V h1 h2 a => ?_⟩
  obtain ⟨n, u, hu, -, rfl⟩ := exists_unit U a
  obtain ⟨b, hb, c, e⟩ := Set.mem_iUnion₂.1 (hs (mem_sphere_zero_iff_norm.2 hu))
  exact mul_mem ((V.mul_mem_cancel_left (h1 b (by simp [hb]))).1 ((congrArg (· ∈ V) e).mp (h2 c))) (zpow_mem (h1 _ (by simp)) n)

theorem epsL_mem_principal {ζ : K} (h : IsPrimitiveRoot ζ p) (g : K.fixingSubgroup) : epsL g.1 ∈ principalUnits₃ p := by
  have hz : IsPrimitiveRoot (ζ : Qp p) (p ^ 1) := by simpa using h
  have e := cyclotomicCharacter.spec p g.1.toRingEquiv _ hz.pow_eq_one
  change ‖algebraMap ℚ_[p] (Qp p) (cyclotomicCharacter (Qp p) p g.1.toRingEquiv).1 - 1‖ < 1
  generalize (cyclotomicCharacter (Qp p) p g.1.toRingEquiv).1 = c at e
  have k := hz.pow_inj (j := 1) (ZMod.val_lt _) (by simpa using hp.out.one_lt) (e.symm.trans ((g.2 ζ).trans (pow_one _).symm))
  have : c - 1 ∈ RingHom.ker (PadicInt.toZModPow 1) := by
    rw [RingHom.mem_ker, map_sub, ← ZMod.natCast_zmod_val (PadicInt.toZModPow 1 c), k]; simp
  rw [PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd] at this
  rwa [← map_one (algebraMap ℚ_[p] (Qp p)), ← map_sub, norm_algebraMap']
end ClassFieldTheory₂
open ClassFieldTheory₂

theorem Model.exists_gal (X : Model K) (η : Kˣ →ₜ* (Qp p)ˣ) (h : ∀ a, ‖(η a : Qp p)‖ = 1) :
    ∃ f : K.fixingSubgroup →ₜ* (Qp p)ˣ, ∀ g a, (g, a) ∈ X.R → f g = η a := by
  obtain ⟨U⟩ : Nonempty (Unif p K) := inferInstance
  obtain ⟨_, ψ, -, -, hψ, -⟩ := X.exists_lt
  obtain ⟨φ, hφ⟩ := X.surj (.mk0 U.π U.ne)
  obtain ⟨χ, hχ⟩ := X.exists_unr U (h (.mk0 U.π U.ne / ψ φ))
  refine ⟨η.comp ψ * χ, fun g a m => show η (ψ g) * χ g = _ from ?_⟩
  obtain ⟨n, u, hu, hn, e⟩ := ClassFieldTheory₂.exists_unit U a
  rw [hχ g a n m hn, ← map_zpow, ← map_mul, e, ← hψ (g / φ ^ n) u (by simpa [e] using div_mem m (zpow_mem hφ n)) hu, map_div ψ, map_zpow ψ,
    div_zpow, mul_comm_div]

theorem Model.exists_ab (X : Model K) (odd : p ≠ 2) {ζ : K} (h : IsPrimitiveRoot ζ p) :
    ∃ (𝒢 : Type) (_ : CommGroup 𝒢) (_ : TopologicalSpace 𝒢) (_ : IsFiniteZpModule p 𝒢), Nonempty (Ab K 𝒢) := by
  classical
  have := P.PadicPeriodWeights.compactSpace K.fixingSubgroup_isOpen
  obtain ⟨𝒢, _, _, _, _, _, π, s, fin, univ⟩ := exists_abelian_proP_quotient p K.fixingSubgroup
  obtain ⟨r, hr⟩ := X.exists_hom π
  obtain ⟨S, hS⟩ := exists_gens K
  have ch (f : K.fixingSubgroup →ₜ* (Qp p)ˣ) (h : ∀ g, f g ∈ principalUnits₃ p) : ∃ χ : Char p 𝒢, ∀ g, χ (π g) = f g :=
    (univ _ f sep_units fun V g => exists_pow_mem (h g) V).imp fun _ => DFunLike.congr_fun
  obtain ⟨ε, hε⟩ := ch (P.PadicPeriodWeights.hom P.PadicPeriodWeights.isChar_eps) (epsL_mem_principal h)
  have d : DenseRange r := (s.denseRange.dense_image (map_continuous π) X.dense).mono (by rintro _ ⟨g, ⟨a, m⟩, rfl⟩; exact ⟨a, hr g a m⟩)
  refine ⟨𝒢, _, _, fin ⟨S.image r, fun V h1 h2 g => d.induction_on g V.isClosed (hS (V.toSubgroup.comap r.toMonoidHom)
    (fun a h => h1 _ (Finset.mem_image_of_mem _ h)) fun a => by simpa using h2 (r a))⟩,
    ⟨odd, r, π, fun U g h => (hr _ _ (X.mem_of_isSymbol U h)).symm, d, s, fun η h => ?_,
    fun G _ _ _ η => univ G η (fun _ => IsFiniteZpModule.eq_one) fun V _ => IsFiniteZpModule.pow_mem V _, ε, hε, fun U a n hn => ?_⟩⟩
  · obtain ⟨f, hf⟩ := X.exists_gal η fun a => norm_of_near (h a)
    refine (ch f (X.dense.induction (fun g ⟨a, m⟩ => hf g a m ▸ h a) ((principalUnits₃ p).isClosed.preimage (map_continuous f)))).imp fun χ e =>
      ContinuousMonoidHom.ext fun a => ?_
    obtain ⟨g, m⟩ := X.surj a
    exact (congrArg χ (hr g a m)).trans ((e g).trans (hf g a m))
  · lift a to Kˣ using (norm_ne_zero_iff.1 (hn.trans_ne (zpow_ne_zero _ (norm_ne_zero_iff.2 U.ne)))).isUnit
    obtain ⟨g, m⟩ := X.surj a
    rw [on_unit, hr g a m, hε]; exact X.eps m U hn

variable [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢)

theorem Ab.art_eq_gal_of_mem_R (X : Model K) {g a} (m : (g, a) ∈ X.R) : A.art a = A.gal g := by
  obtain ⟨r, hr⟩ := X.exists_hom A.gal
  have e (U : Unif p K) : A.art (.mk0 U.π U.ne) = r (.mk0 U.π U.ne) :=
    let ⟨g, m⟩ := X.surj (.mk0 U.π U.ne); ((hr _ _ m).trans (A.symbol U g (X.isSymbol U m))).symm
  obtain ⟨U⟩ : Nonempty (Unif p K) := inferInstance
  obtain ⟨n, u, hu, -, rfl⟩ := ClassFieldTheory₂.exists_unit U a
  have k : ‖u * U.π‖ = ‖U.π‖ := by rw [norm_mul, hu, one_mul]
  obtain ⟨V, hV⟩ := exists_unif (p := p) (π := u * U.π) (k ▸ U.lt) (k ▸ U.max)
  have := e V
  rw [show Units.mk0 V.π V.ne = u * .mk0 U.π U.ne from Units.ext hV, map_mul, map_mul, e, mul_left_inj] at this
  simp only [← hr _ _ m, map_mul, map_zpow, e, this]

theorem Ab.art_eq_gal_of_recL {x : WeilDeligneTheory.Pt} {j} {e : x.K →+* Qp p} (h : ClassFieldsTheory.T.Emb x j e) (eq : localGaloisComap j x.k x.P = K.fixingSubgroup) (w : x.W)
    {g : K.fixingSubgroup} {a : Kˣ} (hg : w.1 = PadicHodge.res j g) (ha : e (WeilDeligneTheory.weilReciprocityMap x w) = (a : K)) : A.art a = A.gal g :=
  A.art_eq_gal_of_mem_R ⟨x, j, e, h, eq⟩ ((Model.mem_R _).2 ⟨w, hg, ha⟩)

variable (K) in
theorem ClassFieldTheory₂.exists_two (h : 2 ≤ Module.finrank ℚ_[p] K) : ∃ (γ δ : K.fixingSubgroup) (π ρ : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p]),
    π γ = .ofAdd 1 ∧ π δ = 1 ∧ ρ γ = 1 ∧ ρ δ = .ofAdd 1 := by
  obtain ⟨X⟩ : Nonempty (Model K) := inferInstance
  have o := K.fixingSubgroup_isOpen
  have := P.PadicPeriodWeights.compactSpace o
  obtain ⟨L, ψ, e, n, -, hL, wt⟩ := X.exists_logs
  let f (g : K.fixingSubgroup) : K := ⟨L K.val g, mem_of_fix fun s hs => by
    rw [e]; exact (P.padicLogarithm_galois (n g) s).symm.trans (congrArg _ (hs (ψ g).1))⟩
  have hf : ∀ τ (g : K.fixingSubgroup), L τ g = τ (f g) := embeddingOfGalois_surjective.forall.2 fun s g =>
    (e _ g).trans ((P.padicLogarithm_galois (n g) s).trans (congrArg s (e K.val g).symm))
  have key (y : K) (y0 : y ≠ 0) : ∃ (γ : K.fixingSubgroup) (π : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p]),
      π γ = .ofAdd 1 ∧ ∀ g, f g ∈ ℚ_[p] ∙ y → π g = 1 := by
    obtain ⟨g, hg⟩ : ∃ g, f g ∉ ℚ_[p] ∙ y := by
      by_contra! H
      obtain ⟨τ, hτ⟩ := Fintype.exists_ne_of_one_lt_card (by rw [AlgHom.card]; exact h) (embeddingOfGalois K 1)
      have := ((wt (embeddingOfGalois K 1) 1).const_mul (τ y)).unique (((wt τ 1).const_mul (embeddingOfGalois K 1 y)).congr ((ClassFieldsTheory.LA.ev_open o).mono fun g hg => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (H ⟨g, hg⟩)
        rw [hf _ ⟨g, hg⟩, hf _ ⟨g, hg⟩, ← hc, Algebra.smul_def]; simp only [map_mul, AlgHom.commutes]; ring))
      simp [hτ.symm, y0] at this
    obtain ⟨l, l0, le⟩ := Submodule.exists_le_ker_of_notMem hg
    obtain ⟨γ, π, h1, h2⟩ := exists_onto (fun g => l (f g)) (l.continuous_of_finiteDimensional.comp (continuous_induced_rng.2 (hL K.val).2.restrict))
      (fun a b => (congrArg l (Subtype.ext ((hL K.val).1 a a.2 b b.2))).trans (l.map_add (f a) (f b))) l0
    exact ⟨γ, π, h1, fun g h => h2 g (le h)⟩
  obtain ⟨γ, π, h1, h2⟩ := key 1 one_ne_zero
  obtain ⟨δ, ρ, h3, h4⟩ := key (f γ) fun e => by simpa [h1] using h2 γ (e ▸ zero_mem _)
  replace h4 := h4 γ (Submodule.mem_span_singleton_self _)
  obtain ⟨m, hm⟩ : ∃ m : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p], m (.ofAdd 1) = (π δ)⁻¹ :=
    ⟨⟨(AddMonoidHom.mulRight (π δ)⁻¹.toAdd).toMultiplicative, continuous_mul_const (M := ℤ_[p]) _⟩, one_mul (M := ℤ_[p]) _⟩
  exact ⟨γ, δ, π * m.comp ρ, ρ, show π γ * m (ρ γ) = _ by simp [h1, h4], show π δ * m (ρ δ) = _ by simp [h3, hm], h4, h3⟩

end ArtinSoluble.C.Rec
