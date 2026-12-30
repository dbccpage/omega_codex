import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open IntermediateField
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A L : IntermediateField K Ω) [Normal K A]

theorem gh_cont [Algebra.IsAlgebraic L Ω] : Continuous (restrictRestrictAlgEquivMapHom K A L Ω) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hU⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  let b := Module.finBasis K E
  have : ∀ᶠ s : Ω ≃ₐ[L] Ω in nhds 1, ∀ i, s (b i).1.1 = (b i).1.1 :=
    Filter.eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := L) (b i).1.1).mem_nhds (one_mem _)
  refine this.mono fun s hs => hU ?_
  have e : (restrictRestrictAlgEquivMapHom K A L Ω s).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => Subtype.ext ((restrictRestrictAlgEquivMapHom_apply A L s (b i).1).trans (hs i))
  intro x
  exact LinearMap.congr_fun e x

theorem gh_surj [IsGalois L Ω] [IsGalois K A] (h : algebraicClosure K L = ⊥) :
    Function.Surjective (restrictRestrictAlgEquivMapHom K A L Ω) := by
  let H : ClosedSubgroup (A ≃ₐ[K] A) := ⟨(restrictRestrictAlgEquivMapHom K A L Ω).range, (isCompact_range (gh_cont A L)).isClosed⟩
  have e : fixedField H.1 = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨y, hy⟩ : x.1 ∈ (⊥ : IntermediateField L Ω) := by
      refine (InfiniteGalois.mem_bot_iff_fixed _).2 fun φ => ?_
      rw [← restrictRestrictAlgEquivMapHom_apply A L φ x]
      exact congrArg Subtype.val ((mem_fixedField_iff _ _).1 hx _ ⟨φ, rfl⟩)
    have hy' : y.1 = x.1 := hy
    have : y ∈ algebraicClosure K L := by
      rw [mem_algebraicClosure_iff, isAlgebraic_iff, hy', ← isAlgebraic_iff]
      exact Algebra.IsAlgebraic.isAlgebraic x
    rw [h] at this
    obtain ⟨z, rfl⟩ := this
    exact ⟨z, Subtype.ext hy'⟩
  have := InfiniteGalois.fixingSubgroup_fixedField H
  rw [e, fixingSubgroup_bot] at this
  exact MonoidHom.range_eq_top.1 this.symm
end

theorem gh_lc {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (p : ℕ) [Fact p.Prime] (hf : IsFinitelyGeneratedField K)
    (ι : algebraicClosure K Ω →+* PadicAlgCl p) : Lc p ι := by
  obtain ⟨S, hS⟩ := hf
  let φ : K →+* PadicAlgCl p := ι.comp (algebraMap K _)
  let E := adjoin ℚ_[p] (φ '' S)
  have : Finite (φ '' S) := (S.finite_toSet.image φ).to_subtype
  have : FiniteDimensional ℚ_[p] E := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hle : Subfield.closure (S : Set K) ≤ E.toSubfield.comap φ :=
    Subfield.closure_le.2 fun x hx => subset_adjoin ℚ_[p] _ ⟨x, hx, rfl⟩
  have h2 : adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K _ c)) ≤ E := by
    rw [adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    exact hle (hS ▸ Subfield.mem_top c)
  exact Module.Finite.of_injective (inclusion h2).toLinearMap (inclusion_injective h2)

theorem gh_pow {p : ℕ} [Fact p.Prime] (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (h : ∀ z, ‖z‖ ≤ 1 → ‖σ z - z‖ < 1) (n : ℕ) :
    ∀ z, ‖z‖ ≤ 1 → ‖(σ ^ n) z - z‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro z hz
    have h1 : ‖σ z‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (σ z - z) z
      rw [sub_add_cancel] at this
      exact this.trans (max_le (h z hz).le hz)
    have := IsUltrametricDist.norm_add_le_max ((σ ^ n) (σ z) - σ z) (σ z - z)
    rw [sub_add_sub_cancel] at this
    rw [pow_succ, AlgEquiv.mul_apply]
    exact this.trans_lt (max_lt (ih _ h1) (h z hz))
end FinitelyGeneratedFields
end ProPGrothendieck
