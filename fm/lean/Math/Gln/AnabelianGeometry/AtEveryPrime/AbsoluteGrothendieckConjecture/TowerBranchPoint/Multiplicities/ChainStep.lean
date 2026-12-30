import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Multiplicities.ChainStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.CoverMultiplicities.ScaledModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.DepthZeroSteps.QuotientLatticePoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.DepthZeroSteps.DividedLattices
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.KernelChains
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Multiplicities.ClassCount
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Multiplicities.KernelIndex

namespace AbsoluteGrothendieck.W82.Mu
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Th

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}

open Classical in
theorem mu_one_atEveryPrime (h : InAtEveryPrime p) {A : ArithAtEveryPrime X} {M MA : ModAtEveryPrime X} (z : PtAtEveryPrime M) {k : ℕ} {W : Subgroup X.F} (hz : z.Alg A)
    (hF : MA.IsFull) (hV : MA.V = M.V) (hk : MA.IsModPowerKernel k W) :
    ∃ (M1 : ModAtEveryPrime X) (z1 : PtAtEveryPrime M1) (j : M1.B →ₗ[ℤ_[p]] M.B) (ι : Fin (M.d + 1) ≃ Fin (M1.d + 1))
      (φ : z.G.CC ≃+* z1.G.CC), M1.V = W ∧ z1.Alg A ∧ SubAtEveryPrime z z1 j ι φ ∧ ∀ κ XX, z1.Reps XX →
        ∑ x ∈ XX.filter (fun x => ∃ a, x = φ (κ + z.β a)), z1.m x = W.relIndex M.V * z.m κ := by
  have hEx := h.h.ex
  have hchn : IsKernelChainAtEveryPrime M.V W := IsKernelChainAtEveryPrime.step MA k W (by rw [hV]; exact IsKernelChainAtEveryPrime.refl) hF hk
  have hWo : IsOpen (W : Set X.F) := (AbsoluteGrothendieck.W82.Md.isOpen_le_normal_of_kernelChain_atEveryPrime M.ex.1 hchn).1
  obtain ⟨M', e, -⟩ := (hEx.2.2.2 X).1 W hWo
  obtain ⟨π, hπ⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.1 MA hV.le hF
  have hon := AbsoluteGrothendieck.W80.Mult.lattice_map_surjective_of_level_eq_atEveryPrime hV hπ
  have hk' : MA.IsModPowerKernel k M'.V := by rw [e]; exact hk
  have hleA : M'.V ≤ MA.V := fun v hv => ((hk' v).mp hv).1
  have hle : M'.V ≤ M.V := fun v hv => hV ▸ hleA hv
  obtain ⟨ab0, D, T, hab, hM⟩ := AbsoluteGrothendieck.W80.Mult.mpr_mod_atEveryPrime hEx M MA M' hk' hle (fun v hv => by
      obtain ⟨hv1, hv2⟩ := (hk' v).mp hv
      choose t ht using hv2
      refine ⟨π t, ?_⟩
      rw [← map_smul, hπ v hv1]
      congr 1
      funext i
      rw [ht i]
      rfl) (fun a => by
      obtain ⟨aA, rfl⟩ := hon a
      obtain ⟨v, hv, e2⟩ := AbsoluteGrothendieck.W80.Mult.mpr_onto_atEveryPrime hk' aA
      exact ⟨v, hv, by rw [hπ v (hleA hv), e2, map_smul]⟩)
  have hβ : ∀ a, (AbsoluteGrothendieck.W80.Mu.scaledLatticeModulePointAtEveryPrime hM z hle hab).β a = z.β ((p : ℤ_[p]) ^ k • a) :=
    AbsoluteGrothendieck.W80.Mu.scaledLatticePoint_beta_atEveryPrime hM z hle hab
  let j : M.B →ₗ[ℤ_[p]] M.B := (p : ℤ_[p]) ^ k • LinearMap.id
  have hj : ∀ v ∈ M'.V, M.ab v = j (ab0 v) := fun v hv => (hab v hv).symm
  have hm : ∀ y, (AbsoluteGrothendieck.W80.Mu.scaledLatticeModulePointAtEveryPrime hM z hle hab).m y = p ^ (k * (MA.h - M.h)) * z.m y := fun y => by
    rw [← h.mult X MA M (AbsoluteGrothendieck.W80.Mu.scaledLatticeModuleAtEveryPrime hM) z k j hF hV hk' hj y]
    unfold PtAtEveryPrime.m PtAtEveryPrime.K PtAtEveryPrime.T
    rw [funext hβ]
    rfl
  have hh : M.h ≤ MA.h := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective (R := ℤ_[p]) hon
  obtain ⟨U, hU, hUz⟩ := hz
  obtain ⟨U2, hU2⟩ := AbsoluteGrothendieck.CrossedProductTowers.CP.exists_openSubgroup_action_mapsTo_open p A.G1_open A.ρ1 A.cont W hWo
  refine ⟨AbsoluteGrothendieck.W80.Mu.scaledLatticeModuleAtEveryPrime hM, AbsoluteGrothendieck.W80.Mu.scaledLatticeModulePointAtEveryPrime hM z hle hab, j, Equiv.refl _, RingEquiv.refl _, e,
    ⟨U ⊓ (U2 : Subgroup _), hU.inter U2.isOpen, fun u hu v hv => ?_⟩,
    ⟨hle, hj, fun i a => th_form_smul _ _ _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun κ XX hX => ?_⟩
  · have hw : A.ρ1 u v ∈ M'.V := by
      rw [e] at hv ⊢
      exact hU2 u hu.2 v hv
    refine ⟨hw, fun i => ?_⟩
    show form ((p : ℂ_[p]) ^ k • z.c i) (ab0 (A.ρ1 u v)) =
      chi p u * (u : padicAbsGaloisGroup p) • form ((p : ℂ_[p]) ^ k • z.c i) (ab0 v)
    rw [th_form_smul, th_form_smul, hab _ hw, hab v hv]
    exact (hUz u hu.1 v (hle hv)).2 i
  · have hc := mu_cnt_atEveryPrime h.h.cl z k (p ^ (k * (MA.h - M.h))) (pow_pos (Fact.out : p.Prime).pos _) _ hm XX
      (fun x hx x' hx' ⟨a, ha⟩ => hX.2.1 x hx x' hx' ⟨a, ha.trans (by rw [hβ])⟩)
      (fun x hx => by
        obtain ⟨x0, hx0, a, ha⟩ := hX.2.2 x hx
        exact ⟨x0, hx0, a, ha.trans (by rw [hβ])⟩) κ
    rw [← hV, AbsoluteGrothendieck.W82.Mu.mu_idx_atEveryPrime MA hk, ← Nat.add_sub_cancel' hh, mul_add, pow_add, ← hc]
    rfl

end

end AbsoluteGrothendieck.W82.Mu
