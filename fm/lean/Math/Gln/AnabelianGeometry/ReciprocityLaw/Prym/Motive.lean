import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Steps
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.MotiveCorrespondence
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.MotiveSummand
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.CohomologyTrace
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Kummer

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open NumberField Filter Topology Module Subgroup ProPGrothendieck

namespace Motive
variable {K : Type} [Field K] [NumberField K] {X : Extension K} {p : ℕ} [Fact p.Prime]
  {O N Γ : Subgroup X.E}

theorem isOpen_range (hΓ : IsOpen (Γ : Set X.E)) :
    IsOpen ((X.proj.comp Γ.subtype).range : Set (GaloisGroup K)) :=
  (X.isOpenMap_proj.comp hΓ.isOpenMap_subtype_val).isOpen_range

omit [NumberField K] in
theorem profinite (hΓ : IsOpen (Γ : Set X.E)) : MeasureValuedCocycles.Pf Γ :=
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 (Γ.isClosed_of_isOpen hΓ).isCompact
  {}

theorem IsRationalSummand.mf (density : Step.Density) (chebotarev : Step.Chebotarev)
    (abelian : Step.AbelianOfWeil) (good : Reduction.LocalGoodReduction)
    (rational : Motives.RationalCombination) (faltings : MonodromyTensorLemmas.V.CurveAuxiliaryStatement₂ p) (hX : X.IsHyperbolic)
    (hc : X.cuspGroups = ∅) (places : X.HasGoodPlaces) {ε : End ℂ_[p] (cohomology ℂ_[p] N)}
    (h : IsRationalSummand N ε) (hN : X.IsCover N) (hΓ : IsOpen (Γ : Set X.E)) (le : N ≤ Γ)
    (normal : Γ ≤ normalizer N) (commute : ∀ e ∈ Γ, Commute ε (action ℂ_[p] N e)) :
    MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun e : Γ => ⇑(X.proj e)) fun e => (ε * action ℂ_[p] N e).trace _ _ := by
  have := profinite hΓ
  have := finiteDimensional_cohomology p hX hc hN
  obtain ⟨Y₀, geom₀, le₀⟩ : ∃ Y : X.Level, Y.geom = N ∧ Y.R.toSubgroup ≤ Γ := by
    obtain ⟨R, rfl⟩ := hN
    obtain ⟨Y, hY⟩ := X.exists_level (⟨Γ, hΓ⟩ ⊓ R)
    refine ⟨Y, ?_⟩
    rw [Extension.Level.geom, hY]
    exact ⟨(inf_assoc _ _ _).trans (inf_eq_right.2 le), inf_le_left⟩
  refine prym_lemma4 (π := X.proj.comp Γ.subtype) faltings
    (X.continuous.comp continuous_subtype_val) (isOpen_range hΓ)
    ⟨⟨fun e => action ℂ_[p] N e, action_of_mem N.one_mem⟩,
      fun e e' => action_mul (normal e.2) (normal e'.2)⟩
    h.idempotent (fun e => commute e e.2) (fun _ => rfl)
    (((dense_isFrobenius density chebotarev X (density.univ K)).preimage
      hΓ.isOpenMap_subtype_val).mono ?_)
  rintro e ⟨v, -, frobenius⟩
  obtain ⟨Y, he, -, geom, hY, -⟩ := exists_level_isFrobenius (v := v) Y₀ (geom₀ ▸ normal e.2)
    one_ne_zero (by rwa [pow_one])
  obtain rfl := geom.trans geom₀
  obtain ⟨m, ρ, ramified, weil, traces⟩ := h.exists_representation density good hX hc places
    fun r hr => commute r (sup_le (zpowers_le.2 e.2) le₀ (hY hr))
  let U := Y.R.comap Γ.subtype continuous_subtype_val
  let φ : U →* Y.R := Γ.subtype.subgroupComap Y.R.toSubgroup
  have := prym_lemma3 (prym_lemma5 density chebotarev rational
    (Motives.cohomologyTrace MotivicMarkedExtensions.ProPCurves.L.kummer_cyclotomic) faltings
    (abelian _ _ _ ρ _ ramified weil (.of_forall fun _ => id)) weil) (Y.proj.comp φ)
    (Y.continuous_proj.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  simp only [MonoidHom.comp_apply, Y.restrict_proj, ← traces] at this
  exact ⟨U, he, this⟩

theorem IsCyclicCover.exists_isRationalSummand {θ : X.E → ℂ_[p]} {d : X.E} {n : ℕ}
    (h : IsCyclicCover θ O N d n) (hO : X.IsCover O)
    (ramified : ∀ θ' : X.E → ℂ_[p], IsCyclicCover θ' O N d n → X.PartFinitelyRamified θ') :
    ∃ ε : End ℂ_[p] (cohomology ℂ_[p] N), IsRationalSummand N ε ∧ (∀ l, l.1 ∈ part θ → ε l = l) ∧
      ∀ e, conj e θ = θ → Commute ε (action ℂ_[p] N e) := by
  obtain ⟨m, c, ε, s, hε, idempotent, identity, finite, hs, fixes⟩ := h.exists_idempotent
  have hd := pow_mem h.generator_mem
  choose! U hU using fun θ' hθ' => ramified θ' (hs θ' hθ')
  obtain ⟨V, hV⟩ :=
    X.exists_openNormal_of_eventually (finite.eventually_all.2 fun θ' _ => (U θ').mem_nhds_one)
  refine ⟨ε, ⟨⟨_, c, (d ^ ·), fun k => ⟨h.le_normalizer (hd k), hO.le_Δ (hd k)⟩, hε⟩, idempotent,
    V.toOpenSubgroup, ?_⟩, identity, fun e he => ?_⟩
  · filter_upwards [finite.eventually_all.2 hU] with v hv e he inertia normal
    exact fixes e normal fun θ' hθ' => hv θ' hθ' e (hV e he θ' hθ') inertia
  · exact hε ▸ Commute.sum_left _ _ _ fun k _ => (h.commute_action (hd k) he).smul_left _

end Motive

open Motive in
theorem motivicOfRamification (density : Step.Density) (chebotarev : Step.Chebotarev)
    (abelian : Step.AbelianOfWeil) (good : Reduction.LocalGoodReduction)
    (rational : Motives.RationalCombination) (semisimple : FW.F1) (tate : FW.F2) :
    MotivicOfRamification := by
  intro K _ _ X p _ O θ hX hc places _ hO hθ ramified Γ η hΓ hη nonzero irreducible
  obtain ⟨N, d, n, hN, h⟩ := exists_isCyclicCover hθ hO
  obtain ⟨ε, summand, identity, commute⟩ := h.exists_isRationalSummand hO fun θ' h' =>
    ramified θ' h'.isCharacter fun x => (h'.mem_iff x).symm.trans (h.mem_iff x)
  have faltings : MonodromyTensorLemmas.V.CurveAuxiliaryStatement₂ p := faltings_cohomology semisimple tate
  have isOpen : IsOpen (Γ : Set X.E) :=
    Γ.isOpen_of_mem_nhds ((hθ.eventually_conj_eq hO).mono fun e => (hΓ e).2)
  have keeps (e : Γ) := (hΓ e).1 e.2
  have normal (e : Γ) := h.mem_normalizer (keeps e)
  have mul (e e' : Γ) : action ℂ_[p] N (e * e' : Γ) = _ := action_mul (normal e) (normal e')
  have le : O ≤ Γ := fun x hx => (hΓ x).2 (h.conj_eq hx)
  have hd := pow_mem h.generator_mem
  have hπ : Continuous (X.proj.comp Γ.subtype) := X.continuous.comp continuous_subtype_val
  have := profinite isOpen
  have := finiteDimensional_cohomology p hX hc hN
  have := Submodule.finiteDimensional_of_le h.part_le
  have := Submodule.nontrivial_iff_ne_bot.2 nonzero
  have whole := summand.mf density chebotarev abelian good rational faltings hX hc places hN isOpen
    (fun x hx => le (hθ.mem_of_eq_one ((h.mem_iff x).1 hx))) (fun e he => normal ⟨e, he⟩)
    fun e he => commute e (keeps ⟨e, he⟩)
  refine prym_lemma7 faltings hπ (isOpen_range isOpen) η irreducible (s := .range n)
    (c := fun k => θ d ^ k / n)
    (fun k => div_mem (pow_mem (Subfield.subset_closure (Set.mem_range_self d)) k) (natCast_mem _ n))
    (fun k => prym_lemma6 faltings hπ (isOpen_range isOpen) whole (d := ⟨_, le (hd k)⟩)
      (hO.le_Δ (hd k)) fun e e' => ?_) fun e => ?_
  · simp only [mul, ← mul_assoc]
    rw [((commute e (keeps e)).mul_left (h.commute_action (hd k) (keeps e))).eq,
      mul_assoc (action ℂ_[p] N e), LinearMap.trace_mul_comm]
  · refine (h.trace_eq_sum (g := ε * action ℂ_[p] N e) fun l => ?_).trans
      (Finset.sum_congr rfl fun k _ => ?_)
    · rw [commute e (keeps e), End.mul_apply, identity _ l.2, coe_action (normal e), hη]
    · rw [mul, mul_assoc ε, h.commute_action (hd k) (keeps e)]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
