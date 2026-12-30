import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.Levels
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.OpenSubgroups

namespace AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : BaseAtEveryPrime p}

theorem exists_level_subgroup_index_eq_atEveryPrime (c : CapAtEveryPrime p B) (hc : c.n = 1) (k : ℕ) :
    ∃ M : Subgroup c.F, LevAtEveryPrime c k M ∧ M.index = p ^ (2 * c.g * k) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let A := Fin (c.g * 2) → ZMod (p ^ k)
  have hcard : Nat.card (Multiplicative A) = p ^ (2 * c.g * k) := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
    congr 1; ring
  obtain ⟨t, ⟨h1, h2⟩, -⟩ := (JetDuality₂.isFreeProPBasis_of_markSys_one_cusp hc c.hyp.2.1).1 (Multiplicative A) (IsPGroup.of_card hcard)
    fun r => Multiplicative.ofAdd (Pi.single r 1)
  let s : c.F →* Multiplicative A := t.comp Subgroup.topEquiv.symm.toMonoidHom
  have hs : IsLocallyConstant s := h1.comp_continuous (continuous_id.subtype_mk fun _ => Subgroup.mem_top _)
  have hr : s.range = ⊤ := by
    rw [eq_top_iff]
    intro a _
    have e : a = ∏ r, Multiplicative.ofAdd (Pi.single r (1 : ZMod (p ^ k)) : A) ^ (a.toAdd r).val := by
      apply Multiplicative.toAdd.injective
      funext j
      simp only [toAdd_prod, toAdd_pow, toAdd_ofAdd]
      rw [Finset.sum_apply, Finset.sum_eq_single j (fun r _ hr => by
        rw [Pi.smul_apply, Pi.single_eq_of_ne hr.symm, smul_zero]) (by simp), Pi.smul_apply, Pi.single_eq_same,
        nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [e]
    exact prod_mem fun r _ => pow_mem (MonoidHom.mem_range.2 ⟨(surfaceBasisTop (gn c.α c.β) r : c.F), h2 r⟩) _
  refine ⟨s.ker, ⟨⟨inferInstance, hs {1}, fun r hr => ?_⟩, fun u v => ?_, fun u => ?_⟩, ?_⟩
  · letI : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    exact additive_eq_zero_of_pr_eq_one_atEveryPrime c hc (fun y => (s y).toAdd) (hs.comp Multiplicative.toAdd).continuous
      (fun u v => by rw [map_mul, toAdd_mul]) r ((c.pr_ker r).2 hr)
  · rw [MonoidHom.mem_ker]
    simp only [map_mul, map_inv]
    rw [mul_inv_cancel_comm, mul_inv_cancel]
  · rw [MonoidHom.mem_ker, map_pow]
    apply Multiplicative.toAdd.injective
    funext j
    rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  · rw [Subgroup.index_ker, hr, Subgroup.card_top, hcard]
variable (p)

theorem levelsExist_surfaceGroup_atEveryPrime : LevelPropertiesAtEveryPrime p := by
  intro B c
  refine ⟨fun hc k => exists_level_subgroup_index_eq_atEveryPrime c hc.1 k, fun V hV d => ?_⟩
  have hp : p.Prime := Fact.out
  obtain ⟨c1, hc1, -⟩ := exists_cap_one_cusp_genus_eq_atEveryPrime p B
  obtain ⟨M, ⟨hM, -⟩, hi⟩ := exists_level_subgroup_index_eq_atEveryPrime c1 hc1.1 d
  have hn : (M.map c1.pr).Normal := hM.1.map _ c1.pr_surjective₅
  have hn1 := hV.1
  have ho : IsOpen ((V ⊓ (M.map c1.pr).comap c.pr : Subgroup c.F) : Set c.F) :=
    hV.2.1.inter ((DepthThreeHypothesesOverSubgroupAtEveryPrime.isOpen_map_proj c1 hM.2.1).preimage c.pr_cont)
  refine ⟨V ⊓ (M.map c1.pr).comap c.pr, ⟨inferInstance, ho, le_inf hV.2.2 fun r hr => ?_⟩, inf_le_left, ?_⟩
  · rw [Subgroup.mem_comap, (c.pr_ker r).2 hr]; exact one_mem _
  · have := Subgroup.quotient_finite_of_isOpen _ ho
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.index_dvd_of_le (inf_le_right : V ⊓ (M.map c1.pr).comap c.pr ≤ _))
    rw [Subgroup.index_comap_of_surjective _ c.pr_surjective₅,
      Subgroup.index_map_eq M c1.pr_surjective₅ fun y hy => hM.2.2 ((c1.pr_ker y).1 hy), hi] at h1
    have h2 : d ≤ 2 * c1.g * d := Nat.le_mul_of_pos_left _ (by have := c1.hyp.1.2.2.2.2.2; omega)
    exact h2.trans ((Nat.lt_pow_self hp.one_lt).le.trans h1)

end

end AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
