import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Steps
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.MotiveCyclic
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.MotiveWeil

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open NumberField Filter Topology

namespace Motive
variable {K : Type} [Field K] [NumberField K] {X : Extension K} {p : ℕ} [Fact p.Prime]
  {O N : Subgroup X.E} {θ : X.E → ℂ_[p]} (hX : X.IsHyperbolic) (hc : X.cuspGroups = ∅)
include hX hc

theorem IsCyclicCover.trace_part {d e : X.E} {n : ℕ} (h : IsCyclicCover θ O N d n) (hN : X.IsCover N)
    (he : conj e θ = θ) :
    trace θ e = ∑ k ∈ Finset.range n, θ d ^ k / n * (action ℂ_[p] N (e * d ^ k)).trace _ _ := by
  have := finiteDimensional_cohomology p hX hc hN
  simp only [action_mul (h.mem_normalizer he) (h.le_normalizer (pow_mem h.generator_mem _))]
  exact (trace_eq he).trans <|
    h.trace_eq_sum fun l => (coe_action (h.mem_normalizer he) ⟨l.1, h.part_le l.2⟩).symm

theorem eventually_continuousAt_trace (hO : X.IsCover O) (hθ : IsCharacter O θ) :
    ∀ᶠ e in 𝓝 1, ContinuousAt (trace θ) e := by
  obtain ⟨N, d, n, hN, h⟩ := exists_isCyclicCover hθ hO
  filter_upwards [(hθ.eventually_conj_eq hO).eventually_nhds] with e he
  refine (continuousAt_congr (he.mono fun _ => h.trace_part hX hc hN)).2
    (tendsto_finsetSum _ fun k _ => .const_mul _ ?_)
  exact (continuousAt_trace_action p hX hc hN (mul_mem (h.mem_normalizer he.self_of_nhds)
    (h.le_normalizer (pow_mem h.generator_mem k)))).tendsto.comp (tendsto_id.mul_const _)

theorem exists_trace_frobenius (density : Step.Density) (good : Reduction.LocalGoodReduction)
    (places : X.HasGoodPlaces) {C : Type} [Field C] {η : X.E → C} (hO : X.IsCover O)
    (hη : IsCharacter O η) : ∃ S : Set (Place K), NaturalDensityOne S ∧ ∀ v ∈ S, ∀ e, conj e η = η →
      IsFrobenius v (X.proj e) → ∃ a : C, ∀ (p : ℕ) [Fact p.Prime] (i : C →+* ℂ_[p]),
        (p : 𝓞 K) ∉ v.asIdeal → trace (i ∘ η) e = i a := by
  obtain ⟨N, d, n, hN, h⟩ := exists_isCyclicCover hη hO
  obtain ⟨Y, rfl⟩ := exists_level_geom_eq hN
  refine ⟨_, naturalDensityOne_goodBelow density hX places Y, fun v hv e he frobenius => ?_⟩
  have hd := pow_mem h.generator_mem
  choose t _ ht using fun k => exists_rat_trace good hX hc hv
    (mul_mem (h.mem_normalizer he) (h.le_normalizer (hd k))) one_ne_zero
    (by rwa [map_mul, MonoidHom.mem_ker.1 (hO.le_Δ (hd k)), mul_one, pow_one])
  refine ⟨∑ k ∈ Finset.range n, η d ^ k / n * t k, fun p _ i hp => ?_⟩
  rw [(h.comp i).trace_part hX hc hN (by rw [conj_comp, he])]
  simp [(ht _ p hp).1]

end Motive

open Motive in
theorem traceTransfer (density : Step.Density) (chebotarev : Step.Chebotarev)
    (good : Reduction.LocalGoodReduction) : TraceTransfer := by
  intro K _ _ X p ℓ _ _ i j O η η' hX hc places hO hη hη' h
  obtain ⟨S, hS, value⟩ := exists_trace_frobenius hX hc density good places hO hη
  obtain ⟨S', hS', value'⟩ := exists_trace_frobenius hX hc density good places hO hη'
  have dense := dense_isFrobenius density chebotarev X <| naturalDensityOne_mono
    (T := {v | ((p : 𝓞 K) ∉ v.asIdeal ∧ (ℓ : 𝓞 K) ∉ v.asIdeal) ∧ v ∈ S ∩ S'}) density
    (naturalDensityOne_inter density hS hS')
    (((eventually_natCast_notMem K p).and (eventually_natCast_notMem K ℓ)).mono fun _ => And.intro)
  filter_upwards [eventually_continuousAt_trace hX hc hO (hη.comp j),
    eventually_continuousAt_trace hX hc hO (hη'.comp j),
    (h.and ((hη.eventually_conj_eq hO).and (hη'.eventually_conj_eq hO))).eventually_nhds]
    with e continuous continuous' near
  refine tendsto_nhds_unique_of_frequently_eq continuous continuous'
    (((mem_closure_iff_frequently.1 (dense e)).and_eventually near).mono ?_)
  rintro x ⟨⟨v, ⟨⟨hp, hℓ⟩, hv⟩, frobenius⟩, equal, hx, hx'⟩
  obtain ⟨a, ha⟩ := value v hv.1 x hx frobenius
  obtain ⟨a', ha'⟩ := value' v hv.2 x hx' frobenius
  rw [ha p i hp, ha' p i hp] at equal
  rw [ha ℓ j hℓ, ha' ℓ j hℓ, i.injective equal]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
