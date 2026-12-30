import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.BigImage.IntertwinerTensor
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.BigImage.MixedSlotWeights
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.BigImage.SecondDiscWithSplitMaps
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.IntertwinerTensor
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.CountForExpectedOrders
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.MixedSlotWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.SecondDiscWithSplitMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.BigMonodromy.MagnusRepresentationOverIwasawaAlgebra
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.BigMonodromy.BigImageOfMagnusRepresentation
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
open Filter Topology Matrix Multiplicative
open Eigenforms.Big (HasBigImage torelliPart)

variable {p : ℕ} [hp : Fact p.Prime]

theorem hasBigImage_of_spans_of_traces {P G : Type} [Group P] [TopologicalSpace P] [Group G] {α : G →* MulAut P}
    (spans : ProPGrothendieck.BigImage₂.BigImageAtGeneralCharacters p α) (traces : ProPGrothendieck.BigImage₂.NoLineKeepsTraces p α) : HasBigImage p α := by
  have torelli (N : Subgroup G) : ProPGrothendieck.BigImage₂.ActsByTorelliElements p α N ↔ N ≤ torelliPart p α :=
    ⟨fun h γ hγ l y => l.toMonoidHom.eq_iff.2 (h γ hγ y l.toMonoidHom l.continuous),
      fun h γ hγ y l hl => l.eq_iff.1 (h hγ ⟨l, hl⟩ y)⟩
  obtain ⟨S, hS, spans⟩ := spans _ ((torelli _).2 le_rfl) fun N => (torelli N).1
  refine ⟨⟨S, fun y hy => not_forall.1 fun h => hS y hy fun l hl => h ⟨l, hl⟩, fun ψ hψ ne r ρ hρ => ?_⟩,
    fun N l normal le => traces N l normal ((torelli N).2 le)⟩
  simpa only [ProPGrothendieck.BigImage₂.HasBigAdjointSpan, Fintype.card_fin] using spans ψ hψ ne r ρ hρ

theorem hasBigImage_of_root (Y : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p) {G : Type} [Group G] [TopologicalSpace G] [ProPGrothendieck.MeasureValuedCocycles.Pf G]
    {α : G →* MulAut Y.Q} (cont : Continuous fun z : G × Y.Q => α z.1 z.2) (weights : ProPGrothendieck.MonodromyTensorLemmas.Kw p α) (genus : 7 ≤ Y.g)
    {a : G} {n : ℕ} (hn : n ≠ 0) {y : Y.Q} (root : α (a ^ n) = MulAut.conj y) {l : Y.Q →* Multiplicative ℤ_[p]}
    (hl : Continuous l) (fixed : ∀ z, l (α a z) = l z) (ne : ¬(n : ℤ_[p]) ∣ 2 * (l y).toAdd) : HasBigImage p α := by
  refine hasBigImage_of_spans_of_traces (fun N torelli largest => ?_) <| ProPGrothendieck.BigImage₂.noLineKeepsTracesUnderWeights_of_premises_atEveryPrime exists_magnusMatrices
    ProPGrothendieck.BigImage₂.matricesAtTorsionPoint_holds_atEveryPrime ProPGrothendieck.BigImage₂.count_for_any_expected_orders ProPGrothendieck.BigImage₂.existsSecondDiscWithSplitMaps_holds_atEveryPrime ProPGrothendieck.BigImage₂.existsIntertwinerTensor_holds_atEveryPrime ProPGrothendieck.BigImage₂.weightsAndOrdersOfMixedSlots_holds_atEveryPrime
    p Y G α cont weights genus
  obtain ⟨W, τ, χ, g, σ, x, ρ, d, J, u, ok, -, -, kernel, disc, iff, forms⟩ :=
    exists_magnusMatrices p Y G α cont weights genus
  obtain rfl := ((iff N).1 torelli).antisymm (largest _ ((iff _).2 le_rfl))
  obtain ⟨ξ, hξ⟩ := forms l hl
  obtain ⟨S, hS, big⟩ := torelli_big_image_at_generic_characters ⟨Y, 2 * Y.g, α, τ, χ, g, σ, x, ρ, d, J, u, ok⟩ weights genus rfl fun keeps =>
    ne <| hξ y ▸ keeps.dvd hn root (ξ := ξ) fun v => by
      obtain ⟨z, rfl⟩ : ∃ z, (τ z).toAdd = v := ok.2.2.1 (ofAdd v)
      show ξ ⬝ᵥ g a _ = _
      rw [← (ok.2.2.2.1 z).2, ← hξ, fixed, hξ]
  exact ⟨S, kernel ▸ hS, fun ψ hψ => big ψ hψ (disc ψ hψ)⟩

theorem eventually_exists_quotient {P : Type} [Group P] [TopologicalSpace P] {l : P →* Multiplicative ℤ_[p]}
    (hl : Continuous l) {D : ℤ_[p]} (ne : D ≠ 0) : ∀ᶠ V : OpenNormalSubgroup P in atBot,
    ∃ m : V.toSubgroup →* Multiplicative ℤ_[p], Continuous m ∧ ∀ z : V.toSubgroup, (l z).toAdd = D * (m z).toAdd := by
  have : IsOpen (Ideal.span {D} : Set ℤ_[p]) := IsDiscreteValuationRing.isOpen_iff.2 (by simpa)
  filter_upwards [eventually_le_atBot
    (⟨⟨(Ideal.span {D}).toAddSubgroup.toSubgroup.comap l, this.preimage hl⟩, Subgroup.normal_comap l⟩ :
      OpenNormalSubgroup P)] with V le
  choose m hm using fun z : V.toSubgroup => show D ∣ (l z).toAdd from Ideal.mem_span_singleton.1 (le z.2)
  refine ⟨.mk' (fun z => ofAdd (m z)) fun x y => congrArg ofAdd (mul_left_cancel₀ ne (c := m x + m y) ?_), ?_, hm⟩
  · simp [mul_add, ← hm]
  · exact ((continuous_const_mul D).isClosedEmbedding (mul_right_injective₀ ne)).continuous_iff.2 <|
      (continuous_toAdd.comp (hl.comp continuous_subtype_val)).congr hm

theorem eventually_hasBigImage (Y : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p) {E : Type} [Group E] [TopologicalSpace E] [ProPGrothendieck.MeasureValuedCocycles.Pf E]
    {κ : E →* MulAut Y.Q} (cont : Continuous fun z : E × Y.Q => κ z.1 z.2) (weights : ProPGrothendieck.MonodromyTensorLemmas.Kw p κ)
    {l : Y.Q →* Multiplicative ℤ_[p]} (hl : Continuous l) (ne : l ≠ 1) : ∀ᶠ V : OpenNormalSubgroup Y.Q in atBot,
    6 ≤ V.toSubgroup.index → ∀ (G : OpenSubgroup E) (α : G.toSubgroup →* MulAut V.toSubgroup),
    (∀ q, ∃ e : G.toSubgroup, κ e = MulAut.conj q) → (∀ e y, (α e y).1 = κ e y) → HasBigImage p α := by
  obtain ⟨a, ha : (l a).toAdd ≠ 0⟩ := DFunLike.ne_iff.1 ne
  have hD : 2 * p * (l a).toAdd ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero PadicInt.prime_p.ne_zero) ha
  filter_upwards [eventually_exists_quotient hl hD] with V ⟨m, hm, quotient⟩ six G α inner hα
  have : ProPGrothendieck.MeasureValuedCocycles.Pf G.toSubgroup := ProPGrothendieck.CuspidalExtension.profinite_openSubgroup G
  obtain ⟨presented, genus⟩ := ProPGrothendieck.SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds_atEveryPrime p Y V.toSubgroup
  obtain ⟨h, x, generators⟩ := presented V.isOpen
  replace genus : 7 ≤ h := (genus h x generators).1 ▸
    Nat.succ_le_succ (six.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt Y.sf.1)))
  obtain ⟨-, z, -, surface⟩ := generators
  let Z : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p :=
    { Q := V.toSubgroup, q4 := isCompact_iff_compactSpace.1 V.isClosed.isCompact, g := h, a := _, b := _, odd := Y.odd,
      pro := ProPGrothendieck.SurfaceActionWeightCriterion.exists_index_eq_prime_pow_of_isOpen_atEveryPrime Y _ V.isOpen, sf := surface }
  replace cont : Continuous fun z : G.toSubgroup × V.toSubgroup => α z.1 z.2 := continuous_induced_rng.2 <|
    (cont.comp (continuous_subtype_val.prodMap continuous_subtype_val)).congr fun z => (hα z.1 z.2).symm
  obtain ⟨e, he⟩ := inner a
  have hn : V.toSubgroup.index ≠ 0 := by omega
  let y : V.toSubgroup := ⟨_, V.toSubgroup.pow_index_mem a⟩
  have root : α (e ^ V.toSubgroup.index) = MulAut.conj y := MulEquiv.ext fun z => Subtype.ext <| by
    rw [hα, Subgroup.coe_pow, map_pow, he, ← map_pow]
    rfl
  have fixed (z) : m (α e z) = m z := toAdd.injective <| mul_left_cancel₀ hD <| by
    rw [← quotient, ← quotient, hα, he]
    simp
  have value : V.toSubgroup.index * (l a).toAdd = 2 * p * (l a).toAdd * (m y).toAdd := by simp [← quotient, y]
  refine hasBigImage_of_root Z (α := α) cont (ProPGrothendieck.MonodromyTensorLemmas.M.weight_condition_restrict_open (U := V.toOpenSubgroup) hα weights) genus hn root hm fixed ?_
  rintro ⟨k, hk : 2 * (m y).toAdd = _⟩
  exact PadicInt.prime_p.not_dvd_one ⟨k, mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 hn) ha) <| by
    linear_combination value + p * (l a).toAdd * hk⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
