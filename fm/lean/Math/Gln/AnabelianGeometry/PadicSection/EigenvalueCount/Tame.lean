import Gln.AnabelianGeometry.PadicSection.Basic.Sections
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Inertia
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Statements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Count
open SectionsAndComplements.FunctionField₂ Curve Filter Topology Inertia
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

namespace Tame
variable {X : Curve p} {l : ℕ} [Fact l.Prime] {S K : X.Cover} {z : ValuationSubring X.Ω}
  (R : X.TwistedLocalSystem l K z)

theorem scalar_of_inertial (hz : X.IsRational ⊥ z) (hK : K ≤ X.geometric)
    {w : ValuationSubring X.Ω} (hw : IsPlace X.k w) {σ : K.fixingSubgroup} (hσ : Inertial w σ.1) :
    ∃ c : ℚ_[l], c ^ p = 1 ∧ R.ρ σ = c • 1 := by
  by_cases h : w ∈ X.fibre ⊥ z
  · rw [← hz.isGaloisFixed.fibre_eq, bot_sup_eq, mem_fibre_comm] at h
    obtain ⟨g, hg, e⟩ := mem_fibre_iff_smul.1 (fibre_anti hK _ h)
    lift g to K.fixingSubgroup using hg
    obtain ⟨c, hc, h⟩ := R.scalar (g * σ * g⁻¹) (e ▸ inertial_conj hσ g.1)
    refine ⟨c, hc, ?_⟩
    rw [show σ = g⁻¹ * (g * σ * g⁻¹) * g by group, map_mul, map_mul, h]
    simp [← map_mul]
  · exact ⟨1, by simp [R.unramified w σ hw h hσ]⟩

theorem pow_eq_one (hz : X.IsRational ⊥ z) (hK : K ≤ X.geometric) {σ : K.fixingSubgroup}
    (hσ : σ.1 ∈ X.universalCover.fixingSubgroup) : R.ρ σ ^ p = 1 := by
  let H : Subgroup K.fixingSubgroup := ((rootsOfUnity p ℚ_[l]).map
    (Units.map (algebraMap ℚ_[l] _).toMonoidHom)).comap R.ρ.toHomUnits
  have hμ : (rootsOfUnity p ℚ_[l] : Set ℚ_[l]ˣ).Finite :=
    inferInstanceAs (Finite (rootsOfUnity p ℚ_[l]))
  have hH : IsClosed (H : Set K.fixingSubgroup) :=
    (hμ.image _).isClosed.preimage (Continuous.of_coeHom_comp (f := R.ρ.toHomUnits) R.continuous)
  let N : ClosedSubgroup X.Galois :=
    ⟨H.map K.fixingSubgroup.subtype, hH.trans (InfiniteGalois.fixingSubgroup_isClosed K)⟩
  have hN : IntermediateField.fixedField N.1 ≤ X.universalCover := by
    refine le_universalCover_iff.2 fun w τ hw hτ => ?_
    lift τ to K.fixingSubgroup using
      IntermediateField.fixingSubgroup_antitone hK ((inertial_iff hw).1 hτ).2
    obtain ⟨c, hc, h⟩ := scalar_of_inertial R hz hK hw hτ
    rw [InfiniteGalois.fixingSubgroup_fixedField]
    exact ⟨τ, ⟨_, (rootsOfUnity.mkOfPowEq c hc).2,
      Units.ext ((Algebra.algebraMap_eq_smul_one c).trans h.symm)⟩, rfl⟩
  replace hσ := IntermediateField.fixingSubgroup_antitone hN hσ
  rw [InfiniteGalois.fixingSubgroup_fixedField] at hσ
  obtain ⟨τ, ⟨c, hc : c ^ p = 1, h⟩, e⟩ := hσ
  obtain rfl := Subtype.ext e
  exact congrArg Units.val (show R.ρ.toHomUnits τ ^ p = 1 by rw [← h, ← map_pow, hc, map_one])

theorem isProElement (hS : X.IsSection S) (hz : X.IsRational ⊥ z) (hK : K ≤ X.geometric)
    {σ : (S ⊔ K).fixingSubgroup}
    (hσ : ∀ a, ∀ᶠ j : ℕ in atTop, (X.restrictConstants σ ^ p ^ j) a = a) :
    IsProElement p (alongSection R S σ) := by
  have : CompactSpace (S ⊔ K).fixingSubgroup :=
    isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed _).isCompact
  refine (tendsto_add_atTop_iff_nat 1).1 ((tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_)
  obtain ⟨τ, hτ⟩ : ∃ τ, Tendsto (fun j : ℕ => σ ^ p ^ j) U (𝓝 τ) :=
    ⟨_, (U.map fun j : ℕ => σ ^ p ^ j).le_nhds_lim⟩
  have h : alongSection R S τ ^ p = 1 := by
    refine pow_eq_one R hz hK ?_
    rw [← hS.sup, mem_fixingSubgroup_sup, mem_fixingSubgroup_geometric]
    refine ⟨(mem_fixingSubgroup_sup.1 τ.2).1, fun a ha => ?_⟩
    refine (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral a)).mem_of_tendsto
      (x := τ.1) (tendsto_subtype_rng.1 hτ) ?_
    filter_upwards [hU (hσ ⟨a, mem_algebraicClosure_iff.2 ha⟩)] with j hj
    rwa [← map_pow, Subtype.ext_iff, coe_restrictConstants] at hj
  have hρ : Continuous (alongSection R S) := R.continuous.comp
    (continuous_inclusion (IntermediateField.fixingSubgroup_antitone le_sup_right))
  simpa only [h, Function.comp_apply, map_pow, pow_succ, pow_mul] using
    ((hρ.tendsto τ).comp hτ).pow p

end Tame

variable (X : Curve p)

theorem hasFrobenius : HasFrobenius X := by
  obtain ⟨ν, -, hp, φ, f, hf, hφ⟩ := exists_valuation_actsByPower X.k X.constants p
  obtain ⟨φ, rfl⟩ := X.restrictConstants_surjective φ
  refine ⟨φ, f, hf, fun n ζ hn hζ => ?_⟩
  lift ζ to X.constants using
    mem_algebraicClosure_iff.2 (isAlgebraic_of_pow_eq_one (by rintro rfl; simp at hn) hζ)
  rw [← coe_restrictConstants, hφ.apply_eq_pow (hp n hn) (Subtype.ext hζ)]
  rfl

theorem sectionsAreTame : SectionsAreTame X := by
  intro l _ S K z R hS hz hK _
  have : IsAlgClosed X.constants := IsAlgClosure.isAlgClosed X.k
  have hp1 : 1 < p := Nat.Prime.one_lt Fact.out
  obtain ⟨ν, hν, hp, φ, f, hf, hφ⟩ := exists_valuation_actsByPower X.k X.constants p
  obtain ⟨ψ, rfl⟩ := X.restrictConstants_surjective φ
  obtain ⟨φ, hφS, e⟩ := hS.exists_eqOn ψ
  rw [← restrictConstants_eq_iff.2 e] at hφ
  obtain ⟨n, hn, hφK⟩ := exists_pow_mem_of_isOpen K.fixingSubgroup_isOpen φ
  let r := X.restrictConstants.toMonoidHom.comp (S ⊔ K).fixingSubgroup.subtype
  let I := (fixingSubgroup _ {ζ : X.constants | IsOfFinOrder ζ}).comap r
  have hI {τ} (hτ : τ ∈ I) : ActsByPower ν (r τ) 1 :=
    actsByPower_one hφ (one_lt_pow₀ hp1 hf.ne') (hν _) fun ζ hζ => hτ ⟨ζ, hζ⟩
  have key {σ q} (hσ : ActsByPower ν (r σ) q) (τ) (hτ : τ ∈ I) :
      IsProElement p (alongSection R S (σ * τ * σ⁻¹ * (τ ^ q)⁻¹)) := by
    have : IsWild ν (r (σ * τ * σ⁻¹ * (τ ^ q)⁻¹)) := by
      simpa only [map_mul, map_inv, map_pow] using hσ.isWild (hI hτ)
    exact Tame.isProElement R hS hz hK (this.eventually_apply_eq hp1.ne' hp)
  refine ⟨I, ⟨φ ^ n, mem_fixingSubgroup_sup.2 ⟨pow_mem hφS n, hφK⟩⟩, (p ^ f) ^ n,
    one_lt_pow₀ (one_lt_pow₀ hp1 hf.ne') hn.ne', fun g h ζ => ?_, fun σ hσ => ?_, key ?_⟩
  · rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    exact commutator_apply_of_isOfFinOrder _ _ ζ.2
  · simpa only [pow_one] using key (hI hσ)
  · have := hφ.pow n
    rwa [← map_pow] at this

end MainClauses.AnabelianReciprocity.PadicSection.Count
