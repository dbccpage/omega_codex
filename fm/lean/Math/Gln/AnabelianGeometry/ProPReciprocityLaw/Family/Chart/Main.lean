import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Chart.Construction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Chart.Residue

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open Matrix MvPolynomial IsLocalRing MumfordTateTateForms.LG

namespace Charts
variable {g p b D : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])

theorem localizedIntegers_le_integers (K : IntermediateField ℚ ℂ) (hb : ¬p ∣ b) :
    IntegersAwayFrom₂ K b ≤ (integers ι).toSubring := by
  have := charP_residueField ι
  refine Subring.closure_le.2 (Set.insert_subset ((mem_integers ι).2 ?_)
    fun x hx => mem_of_isIntegral (integers ι) hx.2.tower_top)
  have : ‖ι b‖ = 1 := (residue_ne_zero ι (x := b)).1 <| by
    rwa [map_natCast, Ne, CharP.cast_eq_zero_iff _ p]
  rw [map_inv₀, norm_inv, this, inv_one]

theorem exists_numberField (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hb : ¬p ∣ b)
    {T : Set (ResidueField (integers ι))} (hT : T.Finite) :
    ∃ K₀ ≥ K, FiniteDimensional ℚ K₀ ∧ ∃ j : IntegersAwayFrom₂ K₀ b →+* integers ι,
      (∀ x, (j x : ℂ) = x) ∧ T ⊆ Set.range ((residue _).comp j) := by
  choose s hs e using fun x => exists_isIntegral_lift _ (isIntegral_residue ι x)
  let L := IntermediateField.adjoin ℚ ((fun x => (s x : ℂ)) '' T)
  have := hT.to_subtype
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin <| by
    rintro _ ⟨x, -, rfl⟩
    exact (hs x).tower_top
  refine ⟨K ⊔ L, le_sup_left, inferInstance, Subring.inclusion (localizedIntegers_le_integers ι _ hb),
    fun _ => rfl, fun x hx => ⟨⟨s x, Subring.subset_closure (.inr ⟨?_, hs x⟩)⟩, e x⟩⟩
  exact (le_sup_right : L ≤ K ⊔ L) (IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩)

theorem eval_smul_eq_zero {k σ : Type} [Field k] {t : MvPolynomial σ k} (ht : t.IsHomogeneous D)
    {x : σ → k} (h : eval x t = 0) (c : k) : eval (c • x) t = 0 := by
  rw [← mul_zero (c ^ D), ← h, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← ht.degree_eq_sum_deg_support hu]
  ring

end Charts

open Charts in
theorem chartExists (projection : ProjectionExists) : ChartExists := by
  intro g p b _ ι K θ hp hb hK hθ hint hnd
  have := charP_residueField ι
  have := isAlgClosed_residueField (integers ι)
  obtain ⟨θ, rfl⟩ : ∃ x : Level g 16 → integers ι, (integers ι).subtype ∘ x = θ :=
    ⟨fun a => ⟨θ a, hint a⟩, rfl⟩
  have hnull := (hθ.of_map Subtype.val_injective).map (residue _)
  have hnd : ∀ c χ, ∃ a, classPart (residue _ ∘ θ) c χ a ≠ 0 := by
    simp only [classPart_map, residue_ne_zero] at hnd ⊢
    exact hnd
  obtain ⟨F, D, hD, ht, hF⟩ := projection g p _ _ Fact.out hp hnull (isNondegenerate_iff.2 hnd)
  have hne : residue _ ∘ θ ≠ 0 := fun e => by
    rw [e] at hnd
    simpa [classPart] using hnd 0 0
  have he := (hF _ hnull hne fun j => (ht j).2).1
  obtain ⟨T, hT, hlift⟩ := IsProjection.exists_lift_chart hF
    (Ring.two_ne_zero (by rwa [ringChar.eq _ p])) hD fun j => (ht j).1
  obtain ⟨K₀, hle, hK₀, j, hj, hT⟩ := exists_numberField ι K hb hT
  obtain ⟨U, rfl, hU⟩ := hlift _ _ hT
  have he : residue _ ((j ∘ U.e) ⬝ᵥ θ) ≠ 0 := by rwa [RingHom.map_dotProduct]
  have hs : U.scale ((integers ι).subtype ∘ θ) = (integers ι).subtype ((j ∘ U.e) ⬝ᵥ θ) := by
    simp [Chart.scale, dotProduct, hj]
  refine ⟨K₀, hle, hK₀, U, hs ▸ (residue_ne_zero ι).1 he, ?_⟩
  obtain ⟨c, hc⟩ := ((residue_ne_zero_iff_isUnit _).1 he).exists_right_inv
  have hn : U.normalise ((integers ι).subtype ∘ θ) = (integers ι).subtype ∘ (c • θ) := by
    rw [Chart.normalise, hs, inv_eq_of_mul_eq_one_right (b := (integers ι).subtype c)
      (by rw [← map_mul, hc, map_one])]
    rfl
  have key {σ : Type} (x : σ → integers ι) (P : MvPolynomial σ (IntegersAwayFrom₂ K₀ b)) :
      aeval ((integers ι).subtype ∘ x) P = (integers ι).subtype (eval₂ j x P) := by
    rw [eval₂_comp_left, aeval_def]
    congr 1
    exact RingHom.ext fun x => (hj x).symm
  have hy : U.y ((integers ι).subtype ∘ θ) =
      (integers ι).subtype ∘ fun i => eval₂ j (c • θ) (U.t i) :=
    funext fun i => by rw [Chart.y, hn, key]; rfl
  have h0 : (residue _ ∘ fun i => eval₂ j (c • θ) (U.t i)) = 0 := funext fun i => by
    rw [Function.comp_apply, eval₂_comp_left, ← eval_map]
    exact eval_smul_eq_zero (ht i).1 (ht i).2 (residue _ c)
  rw [hy, key]
  exact (residue_ne_zero ι).1 (by rwa [eval₂_comp_left, h0])

end MainClauses.AnabelianReciprocity.ProP.Family
