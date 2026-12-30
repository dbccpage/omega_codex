import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.KernelSpan

noncomputable section

namespace PadicSections
namespace G
namespace UniversalCocycleSubgroupAction

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.FiniteLevelTraceDefs Classical

variable {l : ℕ} [Fact l.Prime] {D : Type} [Group D] {U : Subgroup D} [U.Normal] {d : ℕ}

section
variable [TopologicalSpace D]

def homExtendByZero (m : ℕ) (φ : ContinuousHomToZMod U (l ^ m)) (y : D) : ZMod (l ^ m) :=
  if h : y ∈ U then φ.1 ⟨y, h⟩ else 0

omit [U.Normal] in
lemma homExtendByZero_mul (m : ℕ) (φ : ContinuousHomToZMod U (l ^ m)) (a b : D) (ha : a ∈ U) (hb : b ∈ U) :
    homExtendByZero m φ (a * b) = homExtendByZero m φ a + homExtendByZero m φ b := by
  unfold homExtendByZero
  rw [dif_pos (U.mul_mem ha hb), dif_pos ha, dif_pos hb]
  exact φ.2.1 ⟨a, ha⟩ ⟨b, hb⟩

def zC (m : ℕ) (φ : ContinuousHomToZMod U (l ^ m)) (g : D) (q : D ⧸ U) : ZMod (l ^ m) :=
  homExtendByZero m φ ((tSec q)⁻¹ * g * tSec ((g : D ⧸ U)⁻¹ * q))

omit [TopologicalSpace D] in
lemma tSec_inv_mul_mul_tSec_mem (g : D) (q : D ⧸ U) : (tSec q)⁻¹ * g * tSec ((g : D ⧸ U)⁻¹ * q) ∈ U := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    tSec_mk, tSec_mk]
  group

lemma zC_cocycle (m : ℕ) (φ : ContinuousHomToZMod U (l ^ m)) (g h : D) :
    zC m φ (g * h) = zC m φ g + leftTranslationModPowRep l U m g (zC m φ h) := by
  funext q
  show zC m φ (g * h) q = zC m φ g q + zC m φ h (((g : D ⧸ U))⁻¹ * q)
  unfold zC
  have e : ((g * h : D) : D ⧸ U)⁻¹ * q = ((h : D ⧸ U))⁻¹ * (((g : D ⧸ U))⁻¹ * q) := by
    rw [QuotientGroup.mk_mul]; group
  rw [e, ← homExtendByZero_mul m φ _ _ (tSec_inv_mul_mul_tSec_mem g q) (tSec_inv_mul_mul_tSec_mem h _)]
  congr 1; group

end

section
variable [TopologicalSpace D] [IsTopologicalGroup D]

def CoinducedCocycleVanishingSubgroup (V : Subgroup D) : Subgroup D :=
  U ⊓ ⨅ q : D ⧸ U, V.comap (MulAut.conj (tSec q)⁻¹).toMonoidHom

lemma isOpen_Vz [Finite (D ⧸ U)] (hU : IsOpen (U : Set D)) (V : Subgroup D)
    (hV : IsOpen (V : Set D)) : IsOpen ((CoinducedCocycleVanishingSubgroup (U := U) V : Subgroup D) : Set D) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  unfold CoinducedCocycleVanishingSubgroup
  rw [Subgroup.coe_inf, Subgroup.coe_iInf]
  apply Filter.inter_mem (hU.mem_nhds U.one_mem)
  apply Filter.iInter_mem.2
  intro q
  refine IsOpen.mem_nhds ?_ (Subgroup.one_mem _)
  rw [Subgroup.coe_comap]
  apply hV.preimage
  show Continuous (fun v : D => (tSec q)⁻¹ * v * ((tSec q)⁻¹)⁻¹)
  exact (continuous_const.mul continuous_id).mul continuous_const

lemma zC_eq_zero_of_mem_Vz (m : ℕ) (φ : ContinuousHomToZMod U (l ^ m)) (V : Subgroup D)
    (hV' : ∀ u : U, (u : D) ∈ V → φ.1 u = 0) (v : D) (hv : v ∈ CoinducedCocycleVanishingSubgroup (U := U) V) :
    zC m φ v = 0 := by
  funext q
  have hvU : v ∈ U := hv.1
  have h1 : ((v : D ⧸ U)) = 1 := (QuotientGroup.eq_one_iff v).2 hvU
  have hq : (tSec q)⁻¹ * v * tSec q ∈ V := by
    have := (Subgroup.mem_iInf.1 hv.2) q
    simpa [MulAut.conj_apply] using this
  have hmem : (tSec q)⁻¹ * v * tSec q ∈ U := by
    simpa using ‹U.Normal›.conj_mem v hvU (tSec q)⁻¹
  show zC m φ v q = 0
  simp only [zC, h1, inv_one, one_mul, homExtendByZero, dif_pos hmem]
  exact hV' ⟨_, hmem⟩ hq

end

section
variable [Fintype (D ⧸ U)]

def equivariantMapOfValues (m : ℕ) (w : Fin d → (D ⧸ U → ZMod (l ^ m))) (p : (D ⧸ U) × Fin d → ℤ_[l])
    (q : D ⧸ U) : ZMod (l ^ m) :=
  ∑ c, PadicInt.toZModPow m (p c) * w c.2 (c.1⁻¹ * q)

lemma equivariantMapOfValues_add (m : ℕ) (w : Fin d → (D ⧸ U → ZMod (l ^ m))) (p p' : (D ⧸ U) × Fin d → ℤ_[l]) :
    equivariantMapOfValues m w (p + p') = equivariantMapOfValues m w p + equivariantMapOfValues m w p' := by
  funext q; simp [equivariantMapOfValues, Finset.sum_add_distrib, add_mul]

lemma equivariantMapOfValues_equivariant (m : ℕ) (w : Fin d → (D ⧸ U → ZMod (l ^ m))) (g : D)
    (p : (D ⧸ U) × Fin d → ℤ_[l]) :
    equivariantMapOfValues m w (quotientTranslationRep ℤ_[l] U d g p) = leftTranslationModPowRep l U m g (equivariantMapOfValues m w p) := by
  funext q
  show ∑ c, PadicInt.toZModPow m (quotientTranslationRep ℤ_[l] U d g p c) * w c.2 (c.1⁻¹ * q) =
    ∑ c, PadicInt.toZModPow m (p c) * w c.2 (c.1⁻¹ * (((g : D ⧸ U))⁻¹ * q))
  rw [← (Equiv.prodCongr (Equiv.mulLeft (g : D ⧸ U)) (Equiv.refl (Fin d))).sum_comp]
  simp [quotientTranslationRep_apply, mul_assoc, mul_inv_rev]

lemma equivariantMapOfValues_single (m : ℕ) (w : Fin d → (D ⧸ U → ZMod (l ^ m))) (i : Fin d) :
    equivariantMapOfValues m w (Pi.single ((1 : D ⧸ U), i) 1) = w i := by
  funext q
  unfold equivariantMapOfValues
  rw [Finset.sum_eq_single ((1 : D ⧸ U), i)]
  · simp
  · intro c _ hc; simp [Pi.single_apply, hc]
  · simp

lemma equivariantMapOfValues_eq_zero (m : ℕ) (w : Fin d → (D ⧸ U → ZMod (l ^ m))) (p : (D ⧸ U) × Fin d → ℤ_[l])
    (hp : ∀ c, PadicInt.toZModPow m (p c) = 0) : equivariantMapOfValues m w p = 0 := by
  funext q; simp [equivariantMapOfValues, hp]

variable [TopologicalSpace D] [IsTopologicalGroup D]

theorem hom_apply_eq_equivariantMapOfValues {x : Fin d → D} (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (hU : IsOpen (U : Set D)) (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l])) (hD : IsUniversalCocycle l U x Dc)
    (m : ℕ) (φ : ContinuousHomToZMod U (l ^ m)) :
    ∀ u : U, φ.1 u = equivariantMapOfValues m (fun i => zC m φ (x i)) (Dc u) 1 := by
  obtain ⟨hc, hxi, hVm⟩ := hD
  obtain ⟨_, V, hV, hV'⟩ := φ.2
  obtain ⟨Vm, hVmo, hVmz⟩ := hVm m
  have key := cocycle_eq_of_dense_generators (leftTranslationModPowRep l U m) hx (zC m φ) (fun g => equivariantMapOfValues m (fun i => zC m φ (x i)) (Dc g))
    (zC_cocycle m φ) ?_ (CoinducedCocycleVanishingSubgroup (U := U) V ⊓ Vm) ((isOpen_Vz hU V hV).inter hVmo) ?_ ?_
  · intro u
    have := congrFun (congrFun key u) 1
    rw [← this]
    have h1 : (((u : D)) : D ⧸ U) = 1 := (QuotientGroup.eq_one_iff _).2 u.2
    simp [zC, h1, tSec, homExtendByZero, u.2]
  · intro g h
    rw [hc, equivariantMapOfValues_add, equivariantMapOfValues_equivariant]
  · intro v hv
    rw [zC_eq_zero_of_mem_Vz m φ V hV' v hv.1, equivariantMapOfValues_eq_zero]
    intro c; exact hVmz v hv.2 c
  · intro i
    rw [hxi, equivariantMapOfValues_single]

end

end UniversalCocycleSubgroupAction
end G
end PadicSections
