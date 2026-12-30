import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G
namespace KernelFrattiniClosed

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
set_option linter.unusedSectionVars false
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem t2 [TotallyDisconnectedSpace E] : T2Space E := by infer_instance

def kc {K₁ K₂ : Subgroup E} (h : K₁ = K₂) : K₁ ≃ₜ* K₂ where
  toMulEquiv := MulEquiv.subgroupCongr h
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
  continuous_invFun := continuous_induced_rng.2 continuous_subtype_val

@[simp] theorem coe_subgroup_congr_apply {K₁ K₂ : Subgroup E} (h : K₁ = K₂) (x : K₁) : ((kc h x : K₂) : E) = x := rfl

@[simp] theorem coe_kc_symm_apply {K₁ K₂ : Subgroup E} (h : K₁ = K₂) (x : K₂) : (((kc h).symm x : K₁) : E) = x := rfl

theorem closure_map (φ : E ≃ₜ* H) (Z : Subgroup E) :
    Z.topologicalClosure.map φ.toMulEquiv.toMonoidHom = (Z.map φ.toMulEquiv.toMonoidHom).topologicalClosure := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe, Subgroup.coe_map]
  exact φ.toHomeomorph.image_closure (Z : Set E)

theorem isClosed_frattini_one (l : ℕ) : IsClosed (FrattiniFrame.frattiniSeries₂ E l 1 : Set E) := by
  rw [FrattiniFrame.frattiniSeries₂]; exact Subgroup.isClosed_topologicalClosure _

theorem pow_mem (l : ℕ) (y : E) : y ^ l ∈ FrattiniFrame.frattiniSeries₂ E l 1 := by
  rw [FrattiniFrame.frattiniSeries₂]
  apply Subgroup.le_topologicalClosure
  apply Subgroup.subset_normalClosure
  left
  exact ⟨y, by rw [FrattiniFrame.frattiniSeries₂]; trivial, rfl⟩

theorem comm_mem (l : ℕ) (a c : E) : a * c * a⁻¹ * c⁻¹ ∈ FrattiniFrame.frattiniSeries₂ E l 1 := by
  rw [FrattiniFrame.frattiniSeries₂]
  apply Subgroup.le_topologicalClosure
  apply Subgroup.subset_normalClosure
  right
  exact ⟨a, by rw [FrattiniFrame.frattiniSeries₂]; trivial, c, by rw [FrattiniFrame.frattiniSeries₂]; trivial, rfl⟩

theorem frattini_one_le_of_pow_commutator_mem (l : ℕ) (K : Subgroup E) [K.Normal] (hK : IsClosed (K : Set E))
    (hp : ∀ y : E, y ^ l ∈ K) (hc : ∀ a c : E, a * c * a⁻¹ * c⁻¹ ∈ K) : FrattiniFrame.frattiniSeries₂ E l 1 ≤ K := by
  rw [FrattiniFrame.frattiniSeries₂]
  apply Subgroup.topologicalClosure_minimal _ _ hK
  apply Subgroup.normalClosure_le_normal
  rintro x (⟨y, -, rfl⟩ | ⟨a, -, c, -, rfl⟩)
  · exact hp y
  · exact hc a c

theorem frattini_one_le_comap (l : ℕ) (f : E →* H) (hf : Continuous f) :
    FrattiniFrame.frattiniSeries₂ E l 1 ≤ (FrattiniFrame.frattiniSeries₂ H l 1).comap f :=
  frattini_one_le_of_pow_commutator_mem l _ ((isClosed_frattini_one l).preimage hf) (fun y => by simpa using pow_mem l (f y))
    (fun a c => by simpa using comm_mem l (f a) (f c))

theorem frattini_one_le_map (l : ℕ) [CompactSpace E] [T2Space H] (f : E →* H) (hf : Continuous f)
    (hs : Function.Surjective f) : FrattiniFrame.frattiniSeries₂ H l 1 ≤ (FrattiniFrame.frattiniSeries₂ E l 1).map f := by
  have : ((FrattiniFrame.frattiniSeries₂ E l 1).map f).Normal := Subgroup.Normal.map inferInstance f hs
  apply frattini_one_le_of_pow_commutator_mem l _ _
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x ^ l, pow_mem l x, by simp⟩
  · intro a c
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨w, rfl⟩ := hs c
    exact ⟨x * w * x⁻¹ * w⁻¹, comm_mem l x w, by simp⟩
  · rw [Subgroup.coe_map]
    exact (((isClosed_frattini_one l).isCompact).image hf).isClosed

theorem map_mem_frattini_one_iff (l : ℕ) (φ : E ≃ₜ* H) (x : E) : φ x ∈ FrattiniFrame.frattiniSeries₂ H l 1 ↔ x ∈ FrattiniFrame.frattiniSeries₂ E l 1 := by
  constructor
  · intro h
    have := frattini_one_le_comap l φ.symm.toMulEquiv.toMonoidHom φ.symm.continuous h
    rw [Subgroup.mem_comap] at this
    have h2 : (φ.symm.toMulEquiv.toMonoidHom) (φ x) = x := φ.symm_apply_apply x
    rwa [h2] at this
  · intro h
    exact frattini_one_le_comap l φ.toMulEquiv.toMonoidHom φ.continuous h

def zk (K : Subgroup E) [K.Normal] (z : E) : Subgroup E where
  carrier := {x | ∃ k : ℤ, (z ^ k)⁻¹ * x ∈ K}
  one_mem' := ⟨0, by simp [K.one_mem]⟩
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    have e1 : (z ^ (a + b))⁻¹ * (x * y) = (z ^ b)⁻¹ * ((z ^ a)⁻¹ * x) * ((z ^ b)⁻¹)⁻¹ * ((z ^ b)⁻¹ * y) := by
      group
    rw [e1]
    exact K.mul_mem (Subgroup.Normal.conj_mem inferInstance _ ha _) hb
  inv_mem' := by
    rintro x ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    have e1 : (z ^ (-a))⁻¹ * x⁻¹ = (z ^ a) * ((z ^ a)⁻¹ * x)⁻¹ * (z ^ a)⁻¹ := by group
    rw [e1]
    exact Subgroup.Normal.conj_mem inferInstance _ (K.inv_mem ha) _

theorem mem_zpowersExtension_iff (K : Subgroup E) [K.Normal] (z x : E) : x ∈ zk K z ↔ ∃ k : ℤ, (z ^ k)⁻¹ * x ∈ K := Iff.rfl

theorem le_zpowersExtension (K : Subgroup E) [K.Normal] (z : E) : K ≤ zk K z := fun x hx => ⟨0, by simpa using hx⟩

theorem isClosed_zk_of_pow_mem (K : Subgroup E) [K.Normal] (hK : IsClosed (K : Set E)) (z : E) (l : ℕ) (hl : 0 < l)
    (hz : z ^ l ∈ K) : IsClosed (zk K z : Set E) := by
  have hs : (zk K z : Set E) = ⋃ k ∈ (Finset.range l : Set ℕ), (fun x => (z ^ k)⁻¹ * x) ⁻¹' (K : Set E) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Finset.coe_range, Set.mem_Iio, exists_prop, SetLike.mem_coe]
    constructor
    · rintro ⟨a, ha⟩
      have hl' : (0 : ℤ) < l := by exact_mod_cast hl
      have h2 : 0 ≤ a % (l : ℤ) := Int.emod_nonneg _ (by omega)
      have h1 : a % (l : ℤ) < l := Int.emod_lt_of_pos a hl'
      refine ⟨(a % (l : ℤ)).toNat, (Int.toNat_lt h2).2 h1, ?_⟩
      have hr : (((a % (l : ℤ)).toNat : ℕ) : ℤ) = a % l := Int.toNat_of_nonneg h2
      have hza : z ^ a = z ^ (a % (l : ℤ)) * (z ^ l) ^ (a / (l : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add, add_comm, Int.mul_ediv_add_emod]
      have e1 : (z ^ ((a % (l : ℤ)).toNat))⁻¹ * x = (z ^ l) ^ (a / (l : ℤ)) * ((z ^ a)⁻¹ * x) := by
        rw [← zpow_natCast z ((a % (l : ℤ)).toNat), hr, hza]; group
      rw [e1]
      exact K.mul_mem (K.zpow_mem hz _) ha
    · rintro ⟨k, -, hk⟩
      exact ⟨k, by simpa using hk⟩
  rw [hs]
  exact (Finset.range l).finite_toSet.isClosed_biUnion
    (fun k _ => hK.preimage (continuous_const.mul continuous_id))

theorem closure_zpowers_le_zpowersExtension (K : Subgroup E) [K.Normal] (hK : IsClosed (K : Set E)) (z : E) (l : ℕ) (hl : 0 < l)
    (hz : z ^ l ∈ K) : (Subgroup.zpowers z).topologicalClosure ≤ zk K z := by
  apply Subgroup.topologicalClosure_minimal _ _ (isClosed_zk_of_pow_mem K hK z l hl hz)
  intro x hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  exact ⟨k, by simp [K.one_mem]⟩
