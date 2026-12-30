import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.LargeMonodromyPartners.Independence
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Periods.Columns
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnsAndPeriodBound

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Periods
open Filter Matrix PadicInt ProP.Family ProP.Family.Varieties ProP.Count ProP.Index.Package
open ProP.Index (Specialisations decompositionSet)

variable {ι : ℂ ≃+* ℂ_[2]} {S G : Set ℂ} {Ψ : Specialisations ι S} {g n l : ℕ} [Fact l.Prime] {Ω Ω' : Mat g ℂ}
  {σ τ : ℂ ≃+* ℂ} {t : Mat (g + g) ℤ_[l]} (hl : l ≠ 2) (hΩ : IsPeriodMatrix Ω)

include hl in
theorem cyclotomicCharacter_eq_one (hτ : IsInertial ι τ) : (cyclotomicCharacter ℂ l τ : ℤ_[l]) = 1 := by
  refine ext_of_toZModPow.1 fun a => ?_
  have root := Complex.isPrimitiveRoot_exp (l ^ a) (NeZero.ne _)
  have := cyclotomicCharacter.spec l τ _ root.pow_eq_one
  rw [inertial_apply_of_pow_eq_one hτ ((Fact.out : l.Prime).odd_of_ne_two hl).pow.not_two_dvd_nat root.pow_eq_one]
    at this
  have := (root.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.1 ((pow_one _).trans this).symm
  rw [← root.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at this
  simpa using this

include hΩ

theorem isConjugate_conj (k : IsConjugate τ Ω Ω') (h : IsConjugate σ Ω' Ω') : IsConjugate (τ⁻¹ * σ * τ) Ω Ω :=
  isConjugate_mul (isConjugate_mul (isConjugate_inv hΩ k) h) k

include hl

theorem tate_mul_isTateMatrix (hΩ' : IsPeriodMatrix Ω') (k : IsConjugate τ Ω Ω') (ht : IsTateMatrix τ Ω Ω' t)
    (h : IsConjugate σ Ω' Ω') : tate l Ω' σ * t = t * tate l Ω (τ⁻¹ * σ * τ) :=
  isTateMatrix_unique hl hΩ hΩ' (isTateMatrix_mul (isTateMatrix_tate l hΩ' h) ht) <| by
    simpa [mul_assoc] using isTateMatrix_mul ht (isTateMatrix_tate l hΩ (isConjugate_conj hΩ k h))

theorem hasMultiplier_tate_cyclotomicCharacter (k : IsConjugate σ Ω Ω) : HasMultiplier (tate l Ω σ) (cyclotomicCharacter ℂ l σ) :=
  multiplier_of_isTateMatrix hl hΩ hΩ k (isTateMatrix_tate l hΩ k)

theorem HasColumnBound.boundsColumns {E : Type} {source target : E → Fin (n + 1)} {Z : E → Mat g ℂ}
    {L : E → Mat (g + g) ℤ_[l]} {P Q : E → Mat (g + g) ℂ} {f : ℕ → Mat (g + g) ℂ} {d Θ' : ℕ}
    (H : HasColumnBound Ψ G Ω (fun e σ => fromRows (tate l (Z e) σ * L e) (shift τ (target e) (tate l Ω) σ))
      (fun e => shift τ (source e) (tate l Ω)) (fun e => fromRows (P e) (Q e)) (fun e => f (source e)) d)
    (hG : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ G, σ c = c) → FixesConjugates Ω τ n σ) (hZ : ∀ e, IsRational G (Z e))
    (hL : ∀ e, HasMultiplier (L e) 1) {M : Monodromy l Ω n} (filter : M.filter = Ψ.filter) (scale : M.scale = Ψ.scale)
    (image : ∀ᶠ j in Ψ.filter, ∀ γ ∈ M.group j, ∃ σ ∈ decompositionSet G (Ψ.map j),
      ∀ i, (γ i).val = shift τ i (tate l Ω) σ)
    (independent : ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → ∀ᶠ j in Ψ.filter, ∃ c : ℕ,
      l ^ c ≤ Ψ.scale j ^ Θ' ∧ ∀ (v : E → Fin (g + g) → ℤ_[l]) (a : E → ℤ_[l]) (N : ℕ),
      ∃ σ ∈ decompositionSet G (Ψ.map j), (∀ z ∈ K, σ z = z) ∧
        (∀ i : Fin (n + 1), (shift τ i (tate l Ω) σ).map (toZModPow N) = 1) ∧
        ∀ e, (tate l (Z e) σ).map (toZModPow N) = (symplecticTransvection (v e) (l ^ c * a e)).map (toZModPow N)) :
    BoundsColumns M f d source target P Q := fun Θ => by
  obtain ⟨C, hC⟩ := H (Θ + Θ' * width g + 1)
  refine ⟨C, fun δ t e φ hφ => ?_⟩
  obtain ⟨K, finite, hK⟩ := hC δ t e φ hφ
  obtain ⟨m, pos, fixes⟩ := ProP.Count.Periods.exists_pow_fixes K
  refine ⟨m, pos, fun ρ s orbit => hK ρ s ?_⟩
  rw [filter, scale] at orbit
  refine eventually_hasExponent (denominator_ne_zero (width g * δ)) orbit ?_
  filter_upwards [image, independent K finite] with j image ⟨c, hc, independent⟩
  refine ⟨c * width g, by grw [pow_mul, pow_mul, hc], ?_⟩
  let D := decompositionGroup G (Ψ.map j)
  let Γ := (fixingSubgroup (ℂ ≃+* ℂ) (K : Set ℂ)).subgroupOf D
  have hD (σ) (h : σ ∈ D) := hG σ h.choose_spec.1
  have partner (σ) (h : σ ∈ D) (e) := (hZ e).2 σ h.choose_spec.1
  have le : M.powers m j ≤ Γ.map (action hl hΩ D hD) := by
    refine (Subgroup.closure_le _).2 (Set.image_subset_iff.2 fun γ hγ => ?_)
    obtain ⟨σ, hσ, e⟩ := image γ hγ
    refine ⟨⟨σ, hσ⟩ ^ m, fun c => fixes σ c c.2, ?_⟩
    rw [map_pow]
    exact congrArg (· ^ m) (funext fun i => Units.ext (e i).symm)
  rintro _ ⟨γ, hγ, u, hu, rfl⟩
  obtain ⟨σ, hσ, rfl⟩ := le hγ
  rw [mul_assoc c, pow_mul]
  simp only [ProP.Count.map_intCast_mul]
  refine smul_tensor_mem_of_limits ((action hl hΩ D hD).comp Γ.subtype)
    ((Partners.jointAction hl (fun e => (hZ e).1) D partner).comp Γ.subtype) (y := l ^ c) (fun v a N => ?_)
    source target L (e := e) (φ := fun b a => (φ b a).map Int.cast) (u := fun x => (u x).map (Int.castRingHom _))
    (U := .comap (LinearMap.funLeft _ _ s) (.span _ _)) (fun σ => ?_) ⟨σ, hσ⟩
    (fun i b a => tate_mul_hom hl hΩ hΩ (hD σ σ.2 i) (hD σ σ.2 i) (hφ b a)) (fun x => ?_)
    fun x => by simpa using (hu x).map (Int.castRingHom ℤ_[l])
  · obtain ⟨σ, mem, fixes, h⟩ := independent v a N
    exact ⟨⟨⟨σ, mem⟩, fun c => fixes c c.2⟩, h⟩
  · exact Submodule.subset_span ⟨σ, ⟨σ.1.2, fun c hc => σ.2 ⟨c, hc⟩⟩, rfl⟩
  have := ((hasMultiplier_tate_cyclotomicCharacter hl (hZ x).1 (partner σ σ.2 x)).mul (hL x)).mul
    ((hasMultiplier_tate_cyclotomicCharacter hl hΩ (hD σ σ.2 (source x))).inv (Units.inv_mul _))
  rwa [map_mul, map_mul, map_inv, inv_mul_cancel_comm, mul_one, Units.mul_inv] at this

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Periods
