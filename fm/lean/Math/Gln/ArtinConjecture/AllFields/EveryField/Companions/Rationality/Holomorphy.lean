import Gln.ArtinConjecture.AllFields.EveryField.Companions.Rationality.Defs
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.Companions₂.OrderRationality
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve Model)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers Pole)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {M : Model 𝔈 K} {𝒯 : Torus K} {t : Bool}
  {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ} {𝒱 : ArtinSoluble.L.Loc.Weight N} {I : Type}

variable {f : GL (Fin N) K → Z2 p} (h : IsRow M t m 𝒱 f)
include h

theorem IsRow.under_on {U} (le : U ⊆ 𝒯.hyp t C m) (af : Chars.Affinoid U) : ∃ k c, ∀ χ ∈ U, An.Under (An.doms N K t k) c (quo f χ) := by
  obtain ⟨Φ, n, eq⟩ := (show An.ClassicalWeights.HasNebentypus₂ M 𝒱 1 ⟨f, h.mem⟩ from An.ClassicalWeights.hasNebentypus_iff.2 h.neb).coef (ι := Vec.inc) fun _ => rfl
  have a := Loc.isAlg_algHom m
  obtain ⟨⟨k, c, d⟩, -⟩ := An.ClassicalWeights.T1.coef (F := M) (s := t) (y := ⟨0, 1, _⟩) a.1 (fun σ s => (h.pos σ s).trans (congrFun a.2 σ).ge) n.cc ⟨1, fun _ => one_pos (α := ℚ)⟩
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) C := .of_algebraMap_eq' rfl
  have inv (χ : Chars 𝒯.G C) : χ.comp 𝒯.S.π⁻¹ = (χ.comp 𝒯.S.π)⁻¹ := ContinuousMonoidHom.ext fun _ => map_inv χ _
  obtain ⟨l, kl, u⟩ := ((eventually_ge_atTop k).and (An.under_char (N := N) (s := t) (af.affine (∏ σ, LocalCharacterWeights.char C σ ^ m σ) 𝒯.S.π⁻¹) <| by
    rintro _ ⟨χ, mem, rfl⟩ σ s
    beta_reduce; rw [inv, ← div_eq_mul_inv, wt_div, wt_prod_char, le mem σ s, sub_self])).exists
  refine ⟨l, _, fun χ mem => An.BoundedFunctionSets.of_eq ((u _ ⟨χ, mem, rfl⟩).under_doms_mul ((d.under_doms_mono kl).map (algebraMapCLM ℂ_[p] C))) fun x => ?_⟩
  rw [← eq]
  change _ * algebraMap ℂ_[p] C ((Loc.algHom m x.det).val⁻¹ * Vec.inc (f x)) = _ * algebraMap ℂ_[p] C (Vec.inc (f x))
  by_cases z : f x = 0
  · simp only [z, map_zero, mul_zero]
  have e : ((∏ σ, LocalCharacterWeights.char C σ ^ m σ) x.det).val = algebraMap ℂ_[p] C (Loc.algHom m x.det) := by
    rw [LocalCharacterWeights.coe_prod_char, Loc.algHom_apply, IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C, map_prod (algebraMap _ ℂ_[p])]
    simp only [map_zpow₀]; rfl
  beta_reduce
  rw [Set.indicator_of_mem (An.ClassicalWeights.supp_lat h.mem z), inv, map_mul, map_inv₀, ← e]
  change ((∏ σ, LocalCharacterWeights.char C σ ^ m σ) x.det).val * (χ (𝒯.S.π x.det))⁻¹.val * _ = _
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (Units.ne_zero _), one_mul, Units.val_inv_eq_inv_val]

theorem IsRow.under {r : ℝ} (lt : r < 1) : ∃ k c, ∀ χ ∈ 𝒯.hyp t C m ∩ Chars.ball C .univ r, An.Under (An.doms N K t k) c (quo f χ) :=
  letI : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  h.under_on Set.inter_subset_left ((Chars.affinoid_ball (p := p) lt).mono Set.inter_subset_right)
theorem IsRow.under_at {χ} (mem : χ ∈ 𝒯.hyp t C m) : ∃ k c, An.Under (An.doms N K t k) c (quo f χ) :=
  have ⟨k, c, u⟩ := h.under_on (Set.singleton_subset_iff.2 mem) (.singleton χ)
  ⟨k, c, u χ rfl⟩
theorem IsRow.hol (α) : An.HolOn (𝒯.hyp t C m) (vec M t f α) := fun U le a => by
  obtain ⟨k, c, u⟩ := h.under_on le a
  refine (UnifLim.of_approx c fun ε e => ?_).approx
  obtain ⟨n, near⟩ := (An.tt_approx N k M t C e).exists
  refine ⟨_, .sum _ fun x _ => ?_, fun χ mem => near c _ (u χ mem) α⟩
  simp only [quo, Algebra.smul_def, ← Units.val_inv_eq_inv_val, ← map_inv]
  exact ((Chars.Approx.const _).mul a (.mul a (.apply _) (.const _))).unif
theorem IsRow.null {U} (le : U ⊆ 𝒯.hyp t C m) (a : Chars.Affinoid U) : ∃ b : _ → ℝ, Tendsto b cofinite (𝓝 0) ∧ ∀ χ ∈ U, ∀ α, ‖vec M t f α χ‖ ≤ b α :=
  have ⟨k, c, u⟩ := h.under_on le a
  have ⟨b, lim, bd⟩ := An.tt_null N k M t C
  ⟨(c * b ·), by simpa using lim.const_mul c, fun χ mem => bd c _ (u χ mem)⟩

end ArtinAllFields.EF.Companions₂.OrderRationality
