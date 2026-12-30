import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.Chain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions.MM Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem isHom_ab_apply {X : Ctx p} (M : Mod X) : ∀ i, IsHom p M.V fun y => M.ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  exact hP.2.2.1

theorem exists_mem_ab_eq₄ {X : Ctx p} (M : Mod X) (a : M.B) : ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  exact hP.2.2.2.1 a

theorem ab_one_apply {X : Ctx p} (M : Mod X) (i : Fin M.h) : M.ab 1 i = 0 := by
  have h := (isHom_ab_apply M i).2 1 M.V.one_mem 1 M.V.one_mem
  rw [one_mul] at h
  exact left_eq_add.mp h

theorem ab_mul_apply {X : Ctx p} (M : Mod X) {x y : X.F} (hx : x ∈ M.V) (hy : y ∈ M.V) (i : Fin M.h) :
    M.ab (x * y) i = M.ab x i + M.ab y i := (isHom_ab_apply M i).2 x hx y hy

theorem ab_inv_apply {X : Ctx p} (M : Mod X) {x : X.F} (hx : x ∈ M.V) (i : Fin M.h) :
    M.ab x⁻¹ i = - M.ab x i := by
  have h := ab_mul_apply M (M.V.inv_mem hx) hx i
  rw [inv_mul_cancel, ab_one_apply] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem pow_dvd_iff_toZModPow_eq_zero₃ (j : ℕ) (x : ℤ_[p]) : (p : ℤ_[p]) ^ j ∣ x ↔ PadicInt.toZModPow j x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

def abModPowKernel₃ {X : Ctx p} (M : Mod X) (j : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ M.V ∧ ∀ i, PadicInt.toZModPow j (M.ab v i) = 0}
  mul_mem' := fun {x y} hx hy => ⟨M.V.mul_mem hx.1 hy.1, fun i => by
    rw [ab_mul_apply M hx.1 hy.1, map_add, hx.2 i, hy.2 i, add_zero]⟩
  one_mem' := ⟨M.V.one_mem, fun i => by rw [ab_one_apply, map_zero]⟩
  inv_mem' := fun {x} hx => ⟨M.V.inv_mem hx.1, fun i => by rw [ab_inv_apply M hx.1, map_neg, hx.2 i, neg_zero]⟩

theorem mem_modPowerKernel_iff {X : Ctx p} (M : Mod X) (j : ℕ) (v : X.F) :
    v ∈ abModPowKernel₃ M j ↔ v ∈ M.V ∧ ∀ i, PadicInt.toZModPow j (M.ab v i) = 0 := Iff.rfl

theorem isModPowerKernel_modPowerKernel {X : Ctx p} (M : Mod X) (j : ℕ) : M.IsModPowerKernel j (abModPowKernel₃ M j) := fun v => by
  rw [mem_modPowerKernel_iff]; simp only [pow_dvd_iff_toZModPow_eq_zero₃]

theorem modPowerKernel_le {X : Ctx p} (M : Mod X) (j : ℕ) : abModPowKernel₃ M j ≤ M.V := fun _ hv => hv.1

theorem modPowerKernel_antitone {X : Ctx p} (M : Mod X) {j j' : ℕ} (h : j ≤ j') : abModPowKernel₃ M j' ≤ abModPowKernel₃ M j := by
  intro v hv
  refine ⟨hv.1, fun i => ?_⟩
  rw [← pow_dvd_iff_toZModPow_eq_zero₃]
  exact (pow_dvd_pow _ h).trans ((pow_dvd_iff_toZModPow_eq_zero₃ j' _).2 (hv.2 i))

theorem isOpen_modPowerKernel {X : Ctx p} (M : Mod X) (j : ℕ) : IsOpen (abModPowKernel₃ M j : Set X.F) := by
  have hS : IsOpen (⋂ i, {v : M.V | PadicInt.toZModPow j (M.ab v i) = 0}) :=
    isOpen_iInter_of_finite fun i =>
      ((isLocallyConstant_toZModPow₄ p j).comp_continuous (isHom_ab_apply M i).1.domRestrict).isOpen_fiber 0
  have h := M.ex.1.isOpenMap_subtype_val _ hS
  convert h using 1
  ext v
  simp only [Set.mem_image, Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]
  constructor
  · intro hv; exact ⟨⟨v, hv.1⟩, hv.2, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩

def weightOneKernel {X : Ctx p} (M : Mod X) : Set X.F :=
  (M.V : Set X.F) ∩ ⋂ i, ((M.V : Set X.F) ∩ (fun y => M.ab y i) ⁻¹' {0})

theorem mem_weightOneKernel_iff {X : Ctx p} (M : Mod X) (y : X.F) : y ∈ weightOneKernel M ↔ y ∈ M.V ∧ M.ab y = 0 := by
  simp only [weightOneKernel, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
    SetLike.mem_coe, funext_iff, Pi.zero_apply]
  constructor
  · intro h; exact ⟨h.1, fun i => (h.2 i).2⟩
  · intro h; exact ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩

theorem Y_closed {X : Ctx p} (M : Mod X) : IsClosed (weightOneKernel M) := by
  have hV : IsClosed (M.V : Set X.F) := M.V.isClosed_of_isOpen M.ex.1
  exact hV.inter (isClosed_iInter fun i => (isHom_ab_apply M i).1.preimage_isClosed_of_isClosed hV isClosed_singleton)

theorem Y_anti {X : Ctx p} {M M' : Mod X} (hM : M.IsFull) (hM' : M'.IsFull) (hle : M'.V ≤ M.V)
    {y : X.F} (hy : y ∈ weightOneKernel M') : y ∈ weightOneKernel M := by
  rw [mem_weightOneKernel_iff] at hy ⊢
  refine ⟨hle hy.1, ?_⟩
  have h0 := (hM' ⟨y, hy.1⟩).1 hy.2
  refine (hM ⟨y, hle hy.1⟩).2 fun φ hφ => ?_
  exact h0 _ (restrict_mem_weightHom_of_le X.ρ hle 1 φ hφ)

end AbsoluteGrothendieck.TransportRankOne.Cof
