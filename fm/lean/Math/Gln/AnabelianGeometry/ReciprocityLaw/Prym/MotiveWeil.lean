import Gln.AnabelianGeometry.ReciprocityLaw.Prym.MotiveAction
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.MotiveFrobenius
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.WeilTrace
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Composition

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Motive
open NumberField Filter Topology Subgroup

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {Y : X.Level} {v : Place K}
  {S T : Set (Place K)}

theorem naturalDensityOne_mono (density : Step.Density) (hS : NaturalDensityOne S)
    (h : ∀ᶠ v in cofinite, v ∈ S → v ∈ T) : NaturalDensityOne T :=
  density.natural K K S T hS <| h.mono fun w hw ⟨v, hv, hvw⟩ =>
    hw ((IsDedekindDomain.HeightOneSpectrum.ext hvw.over : v = w) ▸ hv)

theorem naturalDensityOne_inter (density : Step.Density) (hS : NaturalDensityOne S)
    (hT : NaturalDensityOne T) : NaturalDensityOne (S ∩ T) := by
  have := (hS.add hT).sub (naturalDensityOne_mono (T := S ∪ T) density hS (.of_forall fun _ => .inl))
  rw [add_sub_cancel_right] at this
  refine this.congr fun x => ?_
  obtain finite | infinite := {v : Place K | v.asIdeal.absNorm ≤ x}.finite_or_infinite
  · have h (S : Set (Place K)) : {v ∈ S | v.asIdeal.absNorm ≤ x}.Finite :=
      finite.subset fun _ => And.right
    rw [← add_div, ← Nat.cast_add, ← Set.ncard_union_add_ncard_inter _ _ (h S) (h T),
      ← Set.sep_union, ← Set.sep_inter, Nat.cast_add, add_div]
    exact add_sub_cancel_left _ _
  · simp [infinite.ncard]

theorem dense_isFrobenius (density : Step.Density) (chebotarev : Step.Chebotarev) (X : Extension K)
    (hS : NaturalDensityOne S) : Dense {e : X.E | ∃ v ∈ S, IsFrobenius v (X.proj e)} :=
  (chebotarev K S (density.dirichlet_of_natural K S hS)).preimage X.isOpenMap_proj

omit [NumberField K] in
theorem natCast_mem_iff {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {w : Place Y.L}
    (h : w.asIdeal.LiesOver v.asIdeal) (n : ℕ) :
    (n : 𝓞 Y.L) ∈ w.asIdeal ↔ (n : 𝓞 K) ∈ v.asIdeal := by
  rw [Ideal.mem_of_liesOver w.asIdeal v.asIdeal, map_natCast]

def goodBelow (Y : X.Level) : Set (Place K) :=
  {v | v ∈ X.curvePlaces ∧ ((2 : ℕ) : 𝓞 K) ∉ v.asIdeal ∧
    ∀ (V : Y.Layer 2) (r : Y.R), IsInertia v (X.proj r) → V.ρ (Y.proj r) = 1}

theorem naturalDensityOne_goodBelow (density : Step.Density) (hX : X.IsHyperbolic)
    (h : X.HasGoodPlaces) (Y : X.Level) : NaturalDensityOne (goodBelow Y) := by
  obtain ⟨V⟩ := hX.nonempty_layer Y 2
  refine naturalDensityOne_mono density (h Y V) <|
    (eventually_natCast_notMem K 2).mono fun v h₂ hv => ⟨hv.1, h₂, fun V' r hr => ?_⟩
  obtain ⟨w, hw, hr⟩ := (isInertia_proj_iff Y r).1 hr
  exact (V.eq_one_iff V' _).1 (hv.2 w hw _ hr)

variable (good : Reduction.LocalGoodReduction) (hX : X.IsHyperbolic)
include good hX

theorem mem_goodPlaces (hv : v ∈ goodBelow Y) {w : Place Y.L} (hw : w.asIdeal.LiesOver v.asIdeal) :
    w ∈ Y.goodPlaces := by
  obtain ⟨V⟩ := hX.nonempty_layer Y 2
  obtain ⟨M⟩ := Y.mem_curvePlaces hX hv.1 hw
  obtain ⟨P, hP, h⟩ := good Y.L w M.C M.θ 2 _ V.ρ M.θ_algebraMap (mt (natCast_mem_iff hw 2).1 hv.2.1)
    (Reduction.isHomology_of_model V M)
    (Y.surjective.forall.2 fun r hr => hv.2.2 V r ((isInertia_proj_iff Y r).2 ⟨w, hw, hr⟩))
  exact ⟨P, hP, fun ℓ _ V' hℓ => h ℓ _ V'.ρ hℓ (Reduction.isHomology_of_model V' M)⟩

theorem exists_rat_trace (hc : X.cuspGroups = ∅) (hv : v ∈ goodBelow Y) {e : X.E}
    (he : e ∈ normalizer Y.geom) {m : ℕ} (hm : m ≠ 0)
    (h : IsPowerAt v (v.asIdeal.absNorm ^ m) (X.proj e)) :
    ∃ t t' : ℚ, ∀ (p : ℕ) [Fact p.Prime], (p : 𝓞 K) ∉ v.asIdeal →
      (action ℂ_[p] Y.geom e).trace _ _ = t ∧ (action ℂ_[p] Y.geom e⁻¹).trace _ _ = t' := by
  obtain ⟨Y', he', w, geom, -, hw, frobenius, inertia⟩ := exists_level_isFrobenius Y he hm h
  obtain ⟨V₂⟩ := hX.nonempty_layer Y 2
  obtain ⟨P, hP, hw'⟩ := mem_goodPlaces good hX ⟨hv.1, hv.2.1, fun V' r hr =>
    layer_eq_one V₂ V' geom r (inertia r r.2 hr) (hv.2.2 V₂ _ hr)⟩ hw
  refine ⟨-P.nextCoeff / w.asIdeal.absNorm, -P.nextCoeff, fun p _ hp => ?_⟩
  obtain ⟨V⟩ := hX.nonempty_layer Y' p
  obtain ⟨Φ, -, -, trace, level, -⟩ := exists_transpose hX hc V
  have polynomial := (hw' p V (mt (natCast_mem_iff hw p).1 hp)).2
  obtain ⟨t, ht, inverse⟩ := Motives.trace_inv_of_weil V.ρ hP polynomial frobenius
  have direct : (V.ρ (Y'.proj ⟨e, he'⟩)).val.trace = -P.nextCoeff := by
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff, polynomial _ frobenius,
      Polynomial.nextCoeff_map (RingHom.injective_int _), eq_intCast]
  have level' : Φ _ = action ℂ_[p] Y'.geom e⁻¹ := level ⟨e, he'⟩⁻¹
  rw [← geom, ← level ⟨e, he'⟩, ← level', trace, trace, map_inv Y'.proj, inv_inv, inverse, ← ht, direct]
  simp

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Motive
