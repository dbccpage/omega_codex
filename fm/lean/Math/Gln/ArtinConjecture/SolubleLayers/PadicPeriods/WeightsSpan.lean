import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.ClassFieldTheory.ZpExtensions
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DecompositionGroups
noncomputable section
namespace ArtinSoluble.P
open scoped NumberField
open PadicHodge (Γ Qp)
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)}

open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R CFT in
theorem exists_homs_inertia (o : IsOpen (H : Set (Γ p))) : ∃ (l : Fin H.index → H →ₜ* Multiplicative ℤ_[p]),
    ∀ j, ∃ g : H, PadicHodge.Deg g.1 0 0 ∧ ∀ i, l i g = 1 ↔ i ≠ j := by
  obtain ⟨x, j, e, h, eH⟩ := PeriodModule.OpenSubgroupDecompositionGroup.setup H o
  obtain ⟨π, ψ, _, _, c, rc, -⟩ := LocalCoefficients.Gal.lt_char h
  rw [eH] at c
  rw [((PadicHodge.trans p).op x.P j x.k h.1 inferInstance).2.1] at eH
  have lt : ∀ a : x.K, ‖e a‖ = 1 → 1 ≤ Valued.v a := fun a ha => not_lt.1 fun k => by
    simpa [Function.comp_def, ha] using (h.2.1.norm.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := a) (Valued.toNormedField.norm_lt_one_iff.2 k))
  have ex : ∀ g : H, ∃ u : CompletionUnits x.v, u.1.1 = ψ g := fun g => by
    have n : ‖e (ψ g)‖ = 1 := PeriodModule.CrystallineCharacterPower.nrm_one o c g.2
    have := lt (ψ g)⁻¹ (by simp [n])
    rw [map_inv₀, one_le_inv_iff₀] at this
    exact ⟨⟨.mk0 (ψ g) fun h => by simp [h] at n, mem_completionUnits_iff_valued.2 (this.2.antisymm (lt _ n))⟩, rfl⟩
  choose f hf using ex
  have : CompactSpace (CompletionUnits x.v) := isCompact_iff_compactSpace.1 (isCompact_completionUnits x.v)
  have emb : Topology.IsClosedEmbedding fun u : CompletionUnits x.v => e u.1.1 :=
    (h.2.1.comp (Units.continuous_val.comp continuous_subtype_val)).isClosedEmbedding fun _ _ h => Subtype.ext (Units.ext (e.injective h))
  let F : H →* CompletionUnits x.v := .mk' f fun a b => emb.injective (by simpa [hf] using c.mul a a.2 b b.2)
  have cF : Continuous f := emb.continuous_iff.2 (c.cont.restrict.congr fun g => congrArg e (hf g).symm)
  have hp : (p : 𝓞 x.k) ∈ x.v.asIdeal := let ⟨_, _, a, b⟩ := (PadicHodge.trans p).ind j; (WeilDeligneTheory.R.mem_over x.ov).1 ((h.1 _).2 ((b _).1 a))
  have rg := (PadicHodge.trans p).range x.P j h.1
  obtain ⟨u, l, hl, d⟩ := CFT.local_rank (n := H.index) hp (le_trans (by rw [← eH, Subgroup.index_comap, rg])
    ((NormFunctor.RationalBaseGalois.degree_eq₂ hp x.max x.ov).trans (Subgroup.inf_relIndex_left _ _)).ge)
  refine ⟨fun i => ⟨(l i).comp F, (hl i).comp cF⟩, fun k => ?_⟩
  obtain ⟨⟨g, hg⟩, hI, eg⟩ := inertiaReciprocity_surjective x.v x.P x.max x.ov (u k)
  obtain ⟨s, rfl⟩ := rg.ge (WeilDeligneTheory.localInertiaGroup_le_loc (k := x.k) (P := x.P) ⟨hI, hg⟩).1
  refine ⟨⟨s, eH.le hg⟩, ((PadicHodge.trans p).ine _ _ _ h.1).1 hI, fun i => .trans (iff_of_eq (congrArg (l i · = 1) ?_)) (d i k)⟩
  have := x.max
  rw [← eg]
  exact Subtype.ext (Units.ext ((hf _).trans (PeriodModule.OpenSubgroupDecompositionGroup.lubinTate_eq_reciprocity_on_inertia rc s ⟨_, WeilDeligneTheory.localInertiaGroup_le_weilGroup ⟨hI, hg⟩⟩ rfl ⟨hI, hg⟩)))

theorem exists_sum_weightHom_eq (o : IsOpen (H : Set (Γ p))) (a : Γ p → Qp p) (ha : ∀ s, ∀ g ∈ H, a (s * g) = a s) :
    ∃ (l : Fin H.index → Γ p → ℤ_[p]) (c : Fin H.index → Qp p), (∀ i, IsHom H (l i)) ∧
      ∀ s, ∑ i, c i * wtHom (fun g => algebraMap ℚ_[p] (Qp p) (l i g)) s = a s := by
  obtain ⟨f, hf⟩ := exists_homs_inertia o
  obtain ⟨l, e⟩ : ∃ l : Fin H.index → Γ p → ℤ_[p], ∀ i (g : H), l i g = (f i g).toAdd :=
    ⟨_, fun i => Subtype.val_injective.extend_apply (fun g => (f i g).toAdd) 0⟩
  have h : ∀ i, IsHom H (l i) := fun i => ⟨fun a ha b hb => (e i (⟨a, ha⟩ * ⟨b, hb⟩)).trans (by rw [map_mul, toAdd_mul, ← e, ← e]),
    continuousOn_iff_continuous_restrict.2 ((continuous_toAdd.comp (f i).continuous).congr fun g => (e i g).symm)⟩
  obtain ⟨c, hc⟩ := exists_wt_comb o (fun i g => l i g) (fun i => ⟨fun a ha b hb => congrArg Subtype.val ((h i).1 a ha b hb),
    continuous_subtype_val.comp_continuousOn (h i).2⟩) (Fintype.card_fin _) (fun c hc j => by
      obtain ⟨g, d, k⟩ := hf j
      have := hc g g.2 d
      rw [Fintype.sum_eq_single j fun i hi => by simp [e, (k i).2 hi]] at this
      simpa [e, k] using this) a ha
  exact ⟨l, c, h, hc⟩

end ArtinSoluble.P
