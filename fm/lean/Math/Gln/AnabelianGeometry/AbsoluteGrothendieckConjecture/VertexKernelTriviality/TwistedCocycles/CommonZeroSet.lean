import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.TwistedCocycles.Cardinality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.TwistedCocycles.FaithfulCharacter

namespace AbsoluteGrothendieck.VertexKernelTriviality.TwistedCocycles₂
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
noncomputable section
variable {F : Type} [Group F] {K : Type} [Field K]

structure isCharacterWithKernel (N N1 : Subgroup F) (L : F → K) : Prop where
  le : N1 ≤ N
  mul : ∀ g ∈ N, ∀ h ∈ N, L (g * h) = L g * L h
  ne : ∀ g ∈ N, L g ≠ 0
  ker : ∀ g ∈ N, L g = 1 ↔ g ∈ N1
  conj : ∀ g ∈ N, ∀ s ∈ N1, g * s * g⁻¹ ∈ N1

theorem le_normaliser_of_conj_mem (N B : Subgroup F) (h : ∀ g ∈ N, ∀ s ∈ B, g * s * g⁻¹ ∈ B) : N ≤ SubgroupNormaliser B := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  refine fun s => ⟨h g hg s, fun hs => ?_⟩
  have := h g⁻¹ (N.inv_mem hg) _ hs
  simpa [mul_assoc] using this

theorem chr_L (N N1 : Subgroup F) (h1 : N1 ≤ N) (h2 : N ≤ SubgroupNormaliser N1) (t : N →* Kˣ)
    (ht : ∀ u : N, t u = 1 ↔ (u : F) ∈ N1) : isCharacterWithKernel N N1 (characterExtendByZero N t) where
  le := h1
  mul g hg h hh := by
    have := L_coe N t (⟨g, hg⟩ * ⟨h, hh⟩)
    rw [map_mul, Units.val_mul, ← L_coe, ← L_coe] at this
    exact this
  ne g hg := by rw [L_coe N t ⟨g, hg⟩]; exact Units.ne_zero _
  ker g hg := by rw [L_coe N t ⟨g, hg⟩, Units.val_eq_one]; exact ht ⟨g, hg⟩
  conj g hg s hs := (Subgroup.mem_normalizer_iff.1 (h2 hg) s).1 hs

variable {N N1 : Subgroup F} {L : F → K} (hL : isCharacterWithKernel N N1 L)
include hL

theorem twistedCocycle_apply_one {c : F → K} (hc : isTwistedCocycleOn N L c) : c 1 = 0 := by
  have := hc 1 N.one_mem 1 N.one_mem
  rw [mul_one, left_eq_add] at this
  exact (mul_eq_zero.1 this).resolve_left (hL.ne 1 N.one_mem)

theorem twistedCocycle_add_mul_inv {c : F → K} (hc : isTwistedCocycleOn N L c) (g : F) (hg : g ∈ N) : c g + L g * c g⁻¹ = 0 := by
  rw [← hc g hg g⁻¹ (N.inv_mem hg), mul_inv_cancel, twistedCocycle_apply_one hL hc]

theorem twistedCocycle_mul_of_mem_kernel {c : F → K} (hc : isTwistedCocycleOn N L c) (s : F) (hs : s ∈ N1) (g : F) (hg : g ∈ N) :
    c (s * g) = c s + c g := by
  rw [hc s (hL.le hs) g hg, (hL.ker s (hL.le hs)).2 hs, one_mul]

theorem twistedCocycle_conj {c : F → K} (hc : isTwistedCocycleOn N L c) (g : F) (hg : g ∈ N) (s : F) (hs : s ∈ N1) :
    c (g * s * g⁻¹) = L g * c s := by
  have hs' := hL.le hs
  rw [hc _ (N.mul_mem hg hs') _ (N.inv_mem hg), hc g hg s hs', hL.mul g hg s hs', (hL.ker s hs').2 hs]
  linear_combination twistedCocycle_add_mul_inv hL hc g hg

theorem twistedCocycle_commutator₂ {c : F → K} (hc : isTwistedCocycleOn N L c) (g : F) (hg : g ∈ N) (s : F) (hs : s ∈ N1) :
    c (g * s * g⁻¹ * s⁻¹) = (L g - 1) * c s := by
  have hs' := hL.le hs
  have h := twistedCocycle_add_mul_inv hL hc s hs'
  rw [(hL.ker s hs').2 hs] at h
  rw [twistedCocycle_mul_of_mem_kernel hL hc _ (hL.conj g hg s hs) _ (N.inv_mem hs'), twistedCocycle_conj hL hc g hg s hs]
  linear_combination h

def twistedCocycleZeroSet {c : F → K} (hc : isTwistedCocycleOn N L c) : Subgroup F where
  carrier := {g | g ∈ N ∧ c g = 0}
  one_mem' := ⟨N.one_mem, twistedCocycle_apply_one hL hc⟩
  mul_mem' := fun {g h} hg hh => ⟨N.mul_mem hg.1 hh.1, by rw [hc g hg.1 h hh.1, hg.2, hh.2]; simp⟩
  inv_mem' := fun {g} hg => ⟨N.inv_mem hg.1, by
    have := twistedCocycle_add_mul_inv hL hc g hg.1
    rw [hg.2, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left (hL.ne g hg.1)⟩

variable [TopologicalSpace F]
def twistedCocyclesCommonZeroSet : Subgroup F := N1 ⊓ ⨅ c : locallyConstantTwistedCocycles N L, twistedCocycleZeroSet hL c.2.1

theorem mem_commonZeroSubgroup_iff (s : F) : s ∈ twistedCocyclesCommonZeroSet hL ↔ s ∈ N1 ∧ ∀ c ∈ locallyConstantTwistedCocycles N L, c s = 0 := by
  unfold twistedCocyclesCommonZeroSet
  rw [Subgroup.mem_inf, Subgroup.mem_iInf]
  exact and_congr_right fun hs => ⟨fun h c hc => (h ⟨c, hc⟩).2, fun h c => ⟨hL.le hs, h c.1 c.2⟩⟩

theorem isOpen_commonZeroSubgroup [Finite (locallyConstantTwistedCocycles N L)] (hN : IsOpen (N : Set F)) (hN1 : IsOpen (N1 : Set F)) :
    IsOpen (twistedCocyclesCommonZeroSet hL : Set F) := by
  unfold twistedCocyclesCommonZeroSet
  rw [Subgroup.coe_inf, Subgroup.coe_iInf]
  refine hN1.inter (isOpen_iInter_of_finite fun c => ?_)
  have := hN.isOpenMap_subtype_val _ (c.2.2.2.isOpen_fiber 0)
  convert this using 1
  ext g
  exact ⟨fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩, fun ⟨u, hu, hg⟩ => hg ▸ ⟨u.2, hu⟩⟩

theorem le_normaliser_commonZeroSubgroup : N ≤ SubgroupNormaliser (twistedCocyclesCommonZeroSet hL) := le_normaliser_of_conj_mem _ _ fun g hg s hs => by
  rw [mem_commonZeroSubgroup_iff] at hs ⊢
  exact ⟨hL.conj g hg s hs.1, fun c hc => by rw [twistedCocycle_conj hL hc.1 g hg s hs.1, hs.2 c hc, mul_zero]⟩

theorem commutator_mem_commonZeroSubgroup (s : F) (hs : s ∈ N1) (t : F) (ht : t ∈ N1) : s * t * s⁻¹ * t⁻¹ ∈ twistedCocyclesCommonZeroSet hL := by
  rw [mem_commonZeroSubgroup_iff]
  exact ⟨N1.mul_mem (hL.conj s (hL.le hs) t ht) (N1.inv_mem ht), fun c hc => by
    rw [twistedCocycle_commutator₂ hL hc.1 s (hL.le hs) t ht, (hL.ker s (hL.le hs)).2 hs, sub_self, zero_mul]⟩

theorem mem_commonZeroSubgroup_of_commutator_mem (y : F) (hy : y ∈ N) (hy1 : y ∉ N1) (s : F) (hs : s ∈ N1)
    (h : y * s * y⁻¹ * s⁻¹ ∈ twistedCocyclesCommonZeroSet hL) : s ∈ twistedCocyclesCommonZeroSet hL := by
  rw [mem_commonZeroSubgroup_iff] at h ⊢
  refine ⟨hs, fun c hc => ?_⟩
  have := h.2 c hc
  rw [twistedCocycle_commutator₂ hL hc.1 y hy s hs] at this
  exact (mul_eq_zero.1 this).resolve_left fun h0 => hy1 ((hL.ker y hy).1 (sub_eq_zero.1 h0))

theorem exists_relIndex_commonZeroSubgroup_eq_pow [Finite (locallyConstantTwistedCocycles N L)] (l m : ℕ) (hl : l.Prime) (hK : Nat.card K = l ^ m) :
    ∃ a : ℕ, (twistedCocyclesCommonZeroSet hL).relIndex N1 = l ^ a := by
  let φ : N1 →* Multiplicative (locallyConstantTwistedCocycles N L → K) := MonoidHom.mk' (fun s => Multiplicative.ofAdd fun c => c.1 s)
    fun s t => by
      rw [← ofAdd_add]
      congr 1
      funext c
      exact twistedCocycle_mul_of_mem_kernel hL c.2.1 s s.2 t (hL.le t.2)
  have hk : (twistedCocyclesCommonZeroSet hL).subgroupOf N1 = φ.ker := by
    ext s
    rw [Subgroup.mem_subgroupOf, mem_commonZeroSubgroup_iff, MonoidHom.mem_ker]
    exact ⟨fun h => congrArg Multiplicative.ofAdd (funext fun c => h.2 c.1 c.2),
      fun h => ⟨s.2, fun c hc => congrFun (Multiplicative.ofAdd.injective h) ⟨c, hc⟩⟩⟩
  have hd : (twistedCocyclesCommonZeroSet hL).relIndex N1 ∣ l ^ (m * Nat.card (locallyConstantTwistedCocycles N L)) := by
    rw [Subgroup.relIndex, hk, Subgroup.index_ker, pow_mul, ← hK, ← Nat.card_fun,
      Nat.card_congr (Multiplicative.ofAdd (α := locallyConstantTwistedCocycles N L → K))]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hl).1 hd
  exact ⟨a, ha⟩

end
end AbsoluteGrothendieck.VertexKernelTriviality.TwistedCocycles₂
