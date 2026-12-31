import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.GaloisSequence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.PQuotientDescent
open ArtinSoluble ArtinSoluble.CA Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {lev : ℕ → D.K.Lev}

theorem descend (st : MC.Stages S lev) {G : Type} [Group G] {f : 𝔾 p → G} (h : IsQuo D.k S.set f) : ∃ f' : ℕ → 𝔾 p → G,
    (∀ᶠ m in NatHyperfilter, IsQuo D.k (lev m).set (f' m)) ∧ ∀ s, ofSeq p s ∈ D.k → ∀ᶠ m in NatHyperfilter, f' m (ofAbsGaloisRat p (s m)) = f (ofSeq p s) := by
  have fx : IsFixedField (D.k : Subgroup (𝔾 p)) := fun g e => D.K_le_k (D.fixed_K g e)
  have oseq : ∀ {s : ℕ → GQ}, ofSeq p s ∈ (D.k : Subgroup (𝔾 p)) ↔ ∀ᶠ m in NatHyperfilter, ofAbsGaloisRat p (s m) ∈ (D.k : Subgroup (𝔾 p)) := by
    intro s
    have o := FixedSeq.isOpen_comap fx
    rw [← FixedSeq.ofAbsGaloisRat_mem fx, toAbsGaloisRat_ofSeq]
    exact ⟨fun e => tendsto_ultralimit s (o.mem_nhds e), (Subgroup.isClosed_of_isOpen _ o).mem_of_tendsto (tendsto_ultralimit s)⟩
  have smem : ∀ a : ℕ → (D.k : Subgroup (𝔾 p)), ofSeq p (fun m => toAbsoluteGalois p (a m).1) ∈ (D.k : Subgroup (𝔾 p)) :=
    fun a => oseq.2 (.of_forall fun m => (FixedSeq.ofAbsGaloisRat_mem fx).2 (a m).2)
  obtain ⟨f₀, lc, hf⟩ := ArtinSoluble.Z.exists_locallyConstant_seq h.lc
  have mul : ∀ᶠ m in NatHyperfilter, ∀ a b : (D.k : Subgroup (𝔾 p)), f₀ m (toAbsoluteGalois p (a.1 * b.1)) = f₀ m (toAbsoluteGalois p a.1) * f₀ m (toAbsoluteGalois p b.1) :=
    ArtinSoluble.Z.los fun a => ArtinSoluble.Z.los fun b => by
      have e : ofSeq p ((fun m => toAbsoluteGalois p (a m).1) * fun m => toAbsoluteGalois p (b m).1) =
          ofSeq p (fun m => toAbsoluteGalois p (a m).1) * ofSeq p (fun m => toAbsoluteGalois p (b m).1) := map_mul _ _ _
      have k := hf _ (e ▸ mul_mem (smem a) (smem b))
      filter_upwards [hf _ (smem a), hf _ (smem b), k] with m x y z
      rw [map_mul, x, y]
      refine z.trans ?_
      simp only [e]
      exact h.mul _ (smem a) _ (smem b)
  have unr : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, Place.ofQ p v ∉ (lev m).set → ∀ a : (D.k : Subgroup (𝔾 p)), toAbsoluteGalois p a.1 ∈ v.I →
      f₀ m (toAbsoluteGalois p a.1) = 1 := ArtinSoluble.Z.los_eventually_forall fun v n => ArtinSoluble.Z.los_eventually_forall fun a k => by
    have n' : Place.ofSeq p v ∉ S.set := fun hv => (((st.set v).1 hv).and n).exists.elim fun _ x => x.2 x.1
    exact (hf _ (smem a)).mono fun m e => e.trans (h.unr _ n' _ ⟨ArtinSoluble.Z.ofSeq_mem_I k, smem a⟩)
  refine ⟨fun m g => f₀ m (toAbsoluteGalois p g), ?_, fun s hs => (hf s hs).mono fun m e => by simpa only [toAbsGaloisRat_ofAbsGaloisRat] using e⟩
  filter_upwards [mul, unr] with m mul unr
  have one : f₀ m 1 = 1 := by
    have := mul 1 1
    simp only [OneMemClass.coe_one, mul_one, map_one] at this
    exact (mul_eq_left.1 this.symm)
  refine ⟨fun g hg g' hg' => mul ⟨g, hg⟩ ⟨g', hg'⟩, (lc m).comp_continuous ((map_continuous (toAbsoluteGalois p)).comp continuous_subtype_val),
    fun w n g ⟨k, hg⟩ => ?_⟩
  by_cases hw : w.IsFixed
  · obtain ⟨v, -, ⟨x, hx, e⟩, -, hI, -⟩ := hw.exists_qPlace
    exact unr v (fun h' => n (e ▸ (lev m).isLevel.stable x (D.fixed_K x hx) _ h')) ⟨g, hg⟩ (hI.1 k)
  · show f₀ m (toAbsoluteGalois p g) = 1
    rw [Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia hw k]; exact one

end ArtinAllFields.EF.MC.ParallelDensity.PQuotientDescent
