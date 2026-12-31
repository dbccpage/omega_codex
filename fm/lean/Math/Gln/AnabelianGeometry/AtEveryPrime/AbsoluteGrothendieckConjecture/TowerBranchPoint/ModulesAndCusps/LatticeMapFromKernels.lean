import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.LatticeMapFromKernels
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.AdditiveFunctionForm

namespace AbsoluteGrothendieck.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem module_ab_one_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : M.ab 1 = 0 := by
  have h1 := AbsoluteGrothendieck.TowerFormsPoints.CU.ab_mul₃_atEveryPrime M M.V.one_mem M.V.one_mem
  rw [mul_one] at h1
  exact left_eq_add.mp h1

theorem module_ab_inv_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {v : X.F} (hv : v ∈ M.V) : M.ab v⁻¹ = - M.ab v := by
  have h1 := AbsoluteGrothendieck.TowerFormsPoints.CU.ab_mul₃_atEveryPrime M (M.V.inv_mem hv) hv
  rw [inv_mul_cancel, module_ab_one_atEveryPrime] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

theorem exists_linearMap_of_ker_le_atEveryPrime {X : CtxAtEveryPrime p} (M1 M2 : ModAtEveryPrime X) (hV : M1.V = M2.V)
    (hk : ∀ v ∈ M1.V, M1.ab v = 0 → M2.ab v = 0) :
    ∃ f : M1.B →ₗ[ℤ_[p]] M2.B, ∀ v ∈ M1.V, M2.ab v = f (M1.ab v) := by
  have hV2 : ∀ {v}, v ∈ M1.V → v ∈ M2.V := fun hv => hV ▸ hv
  have hwell : ∀ v ∈ M1.V, ∀ v' ∈ M1.V, M1.ab v = M1.ab v' → M2.ab v = M2.ab v' := by
    intro v hv v' hv' he
    have hm : v'⁻¹ * v ∈ M1.V := M1.V.mul_mem (M1.V.inv_mem hv') hv
    have h0 : M2.ab (v'⁻¹ * v) = 0 := hk _ hm (by
      rw [AbsoluteGrothendieck.TowerFormsPoints.CU.ab_mul₃_atEveryPrime M1 (M1.V.inv_mem hv') hv, module_ab_inv_atEveryPrime M1 hv', he, neg_add_cancel])
    have e : v = v' * (v'⁻¹ * v) := by group
    rw [e, AbsoluteGrothendieck.TowerFormsPoints.CU.ab_mul₃_atEveryPrime M2 (hV2 hv') (hV2 hm), h0, add_zero]
  choose wa hwa hwa' using fun a : M1.B => AbsoluteGrothendieck.TowerFormsPoints.CU.exists_mem_ab_eq₅_atEveryPrime M1 a
  let f : M1.B → M2.B := fun a => M2.ab (wa a)
  have hf : ∀ v ∈ M1.V, f (M1.ab v) = M2.ab v := fun v hv => hwell _ (hwa _) v hv (hwa' _)
  have hadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    have hab : M1.ab (wa a * wa b) = a + b := by
      rw [AbsoluteGrothendieck.TowerFormsPoints.CU.ab_mul₃_atEveryPrime M1 (hwa a) (hwa b), hwa', hwa']
    calc f (a + b) = f (M1.ab (wa a * wa b)) := by rw [hab]
      _ = M2.ab (wa a * wa b) := hf _ (M1.V.mul_mem (hwa a) (hwa b))
      _ = f a + f b := AbsoluteGrothendieck.TowerFormsPoints.CU.ab_mul₃_atEveryPrime M2 (hV2 (hwa a)) (hV2 (hwa b))
  have : CompactSpace M1.V :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen M1.V M1.ex.1).isCompact
  have hg : Continuous fun w : M1.V => M1.ab w :=
    continuous_pi fun i => continuousOn_iff_continuous_domRestrict.1 (AbsoluteGrothendieck.TowerFormsPoints.CU.isHom_ab_apply₅_atEveryPrime M1 i).1
  have hq : IsQuotientMap (fun w : M1.V => M1.ab w) :=
    IsClosedMap.isQuotientMap hg.isClosedMap hg (fun a => ⟨⟨wa a, hwa a⟩, hwa' a⟩)
  have hfc : Continuous f := by
    rw [hq.continuous_iff]
    have e : f ∘ (fun w : M1.V => M1.ab w) = fun w : M1.V => M2.ab w :=
      funext fun w => hf w w.2
    rw [e]
    have hV' : (M1.V : Set X.F) ⊆ M2.V := fun v hv => hV2 hv
    exact continuous_pi fun i => ((AbsoluteGrothendieck.TowerFormsPoints.CU.isHom_ab_apply₅_atEveryPrime M2 i).1.mono hV').comp_continuous
      continuous_subtype_val fun w => w.2
  have hsmul : ∀ (c : ℤ_[p]) (a : M1.B), f (c • a) = c • f a := by
    intro c a
    have hz : ∀ n : ℤ, f ((n : ℤ_[p]) • a) = (n : ℤ_[p]) • f a := by
      intro n
      have h1 := map_zsmul (AddMonoidHom.mk' f hadd) n a
      simp only [AddMonoidHom.mk'_apply] at h1
      simp only [Int.cast_smul_eq_zsmul]
      exact h1
    have h1 : Continuous fun c : ℤ_[p] => f (c • a) := hfc.comp (continuous_id.smul continuous_const)
    have h2 : Continuous fun c : ℤ_[p] => c • f a := continuous_id.smul continuous_const
    exact congrFun (PadicInt.denseRange_intCast.equalizer h1 h2 (funext hz)) c
  exact ⟨{ toFun := f, map_add' := hadd, map_smul' := hsmul }, fun v hv => (hf v hv).symm⟩

end

end AbsoluteGrothendieck.W82.Md
