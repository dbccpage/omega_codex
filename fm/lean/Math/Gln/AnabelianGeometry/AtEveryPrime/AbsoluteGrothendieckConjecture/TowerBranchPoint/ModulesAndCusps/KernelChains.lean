import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.KernelChains
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.WeightOneKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationSymmetry
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.BaseLevel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement

namespace AbsoluteGrothendieck.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isOpen_le_normal_of_kernelChain_atEveryPrime {X : CtxAtEveryPrime p} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {W : Subgroup X.F}
    (hW : IsKernelChainAtEveryPrime V W) : IsOpen (W : Set X.F) ∧ W ≤ V ∧ ∀ v ∈ V, ∀ w ∈ W, v * w * v⁻¹ ∈ W := by
  induction hW with
  | refl => exact ⟨hV, le_rfl, fun v hv w hw => V.mul_mem (V.mul_mem hv hw) (V.inv_mem hv)⟩
  | step M k W _ hF hk ih =>
    obtain ⟨-, hle, hn⟩ := ih
    have hW : ∀ v, v ∈ W ↔ v ∈ AbsoluteGrothendieck.TransportRankOne.Cof.abModPowKernel₃AtEveryPrime M k := fun v => by
      rw [hk v, AbsoluteGrothendieck.TransportRankOne.Cof.isModPowerKernel_modPowerKernel_atEveryPrime M k v]
    refine ⟨?_, fun v hv => hle ((hk v).1 hv).1, fun v hv w hw => ?_⟩
    · have e : (W : Set X.F) = AbsoluteGrothendieck.TransportRankOne.Cof.abModPowKernel₃AtEveryPrime M k := Set.ext hW
      rw [e]
      exact AbsoluteGrothendieck.TransportRankOne.Cof.isOpen_modPowerKernel_atEveryPrime M k
    · obtain ⟨hwM, hwd⟩ := (hk w).1 hw
      have hN : ∀ u, u ∈ M.V ↔ v * u * v⁻¹ ∈ M.V := fun u => ⟨fun hu => hn v hv u hu, fun hu => by
        have h1 := hn v⁻¹ (V.inv_mem hv) _ hu
        rwa [show v⁻¹ * (v * u * v⁻¹) * v⁻¹⁻¹ = u by group] at h1⟩
      obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
      obtain ⟨f, hf⟩ := AbsoluteGrothendieck.TransportRankOne.Pair.exists_linearMap_ab_conj₃_atEveryPrime p X M act hP hF v hN
      refine (hk _).2 ⟨hn v hv w hwM, fun i => ?_⟩
      choose a ha using hwd
      have e : M.ab w = (p : ℤ_[p]) ^ k • a := funext fun i => by rw [Pi.smul_apply, smul_eq_mul, ha i]
      rw [← hf w hwM, e, map_smul, Pi.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _

theorem chainOpenNormalCofinal_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) : ChainOpenNormalCofinalAtEveryPrime p := by
  intro X A V
  refine ⟨fun W hV hW => isOpen_le_normal_of_kernelChain_atEveryPrime hV hW, fun M z hMV hF hL hA N hN => ?_⟩
  let S := {q : (M : ModAtEveryPrime X) × PtAtEveryPrime M // q.1.IsFull ∧ q.2.Level ∧ q.2.Alg A}
  have key : ∀ q : S, ∃ q' : S, q.1.1.IsModPowerKernel 1 q'.1.1.V := by
    rintro ⟨⟨M0, z0⟩, hF0, hL0, hA0⟩
    obtain ⟨M', z', s, hk, hM', hz', -⟩ := h.h.stepEx X A M0 z0 hA0 1
    obtain ⟨N0, hN0⟩ := ((h.h.step X M0 M' z0 z' s).2.2 hL0).exists
    exact ⟨⟨⟨M', s.pt N0⟩, hM', hN0, AbsoluteGrothendieck.W77.ScAtEveryPrime.sc_alg_scale z' _ N0 hz'⟩, by
      have h1 := s.hV
      rw [hk] at h1
      exact h1⟩
  choose nxt hnxt using key
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℕ → S, q 0 = ⟨⟨M, z⟩, hF, hL, hA⟩ ∧ ∀ j, q (j + 1) = nxt (q j) :=
    ⟨fun j => nxt^[j] ⟨⟨M, z⟩, hF, hL, hA⟩, rfl, fun j => Function.iterate_succ_apply' nxt j _⟩
  have hstep : ∀ j, (q j).1.1.IsModPowerKernel 1 (q (j + 1)).1.1.V := fun j => by
    rw [hq]
    exact hnxt (q j)
  obtain ⟨j, hj⟩ := h.cof X (fun j => (q j).1.1) (fun _ => 1)
    (fun j => ⟨(q j).2.1, ⟨(q j).1.2, (q j).2.2.1⟩, le_rfl, hstep j⟩) N hN
  have hchn : ∀ j, IsKernelChainAtEveryPrime V (q j).1.1.V := by
    intro j
    induction j with
    | zero =>
      rw [hq0]
      show IsKernelChainAtEveryPrime V M.V
      rw [hMV]
      exact IsKernelChainAtEveryPrime.refl
    | succ j ih => exact IsKernelChainAtEveryPrime.step (q j).1.1 1 _ ih (q j).2.1 (hstep j)
  exact ⟨_, hchn j, hj⟩

end

end AbsoluteGrothendieck.W82.Md
