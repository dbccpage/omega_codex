import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.LocallyConstantFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.TateGroups

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound
open Classical
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {G : Type} [Group G]
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]

def subgroupInvariants (U : Subgroup G) (ρ : Representation (ZMod p) G X) : Submodule (ZMod p) X where
  carrier := {v | ∀ u ∈ U, ρ u v = v}
  add_mem' ha hb u hu := by rw [map_add, ha u hu, hb u hu]
  zero_mem' u _ := map_zero _
  smul_mem' c v hv u hu := by rw [map_smul, hv u hu]

def conjPreservesSubgroup (U : Subgroup G) (x : G) : Prop := ∀ u ∈ U, x⁻¹ * u * x ∈ U

variable {p}
variable {U : Subgroup G} {x : G}

theorem Nor_of {χ : G → ZMod p} (h : isCharacterWithKernel₂ p U x χ) : conjPreservesSubgroup U x := fun u hu => by
  have := conj_mem_of_isCharacterWithKernel h x⁻¹ hu; rwa [inv_inv] at this

theorem apply_mem_invariants_of_Nor (ρ : Representation (ZMod p) G X) (hn : conjPreservesSubgroup U x) (v : X) (hv : v ∈ subgroupInvariants p U ρ) :
    ρ x v ∈ subgroupInvariants p U ρ := by
  intro u hu
  have : u * x = x * (x⁻¹ * u * x) := by group
  rw [← Module.End.mul_apply, ← map_mul, this, map_mul, Module.End.mul_apply, hv _ (hn u hu)]

def actionOnInvariants (ρ : Representation (ZMod p) G X) (hn : conjPreservesSubgroup U x) : Module.End (ZMod p) (subgroupInvariants p U ρ) :=
  (ρ x).restrict (apply_mem_invariants_of_Nor ρ hn)

theorem invariantsAction_apply (ρ : Representation (ZMod p) G X) (hn : conjPreservesSubgroup U x) (v : subgroupInvariants p U ρ) :
    ((actionOnInvariants ρ hn) v).1 = ρ x v.1 := rfl

theorem actionOnInvariants_pow_apply (ρ : Representation (ZMod p) G X) (hn : conjPreservesSubgroup U x) (n : ℕ) (v : subgroupInvariants p U ρ) :
    (((actionOnInvariants ρ hn) ^ n) v).1 = ρ (x ^ n) v.1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, invariantsAction_apply, ih, ← Module.End.mul_apply, ← map_mul, ← pow_succ']

theorem actionOnInvariants_pow_prime (ρ : Representation (ZMod p) G X) (hn : conjPreservesSubgroup U x) (hxp : x ^ p ∈ U) :
    (actionOnInvariants ρ hn) ^ p = 1 :=
  LinearMap.ext fun v => Subtype.ext (by rw [actionOnInvariants_pow_apply]; exact v.2 _ hxp)

theorem operatorPowSum_actionOnInvariants (ρ : Representation (ZMod p) G X) (hn : conjPreservesSubgroup U x) (v : subgroupInvariants p U ρ) :
    (operatorPowSum p (actionOnInvariants ρ hn) v).1 = ∑ j ∈ Finset.range p, ρ (x ^ j) v.1 := by
  simp only [operatorPowSum, Submodule.coe_sum, actionOnInvariants_pow_apply]

def invariantsMap₂ (ρX : Representation (ZMod p) G X) (ρY : Representation (ZMod p) G Y) (f : X →ₗ[ZMod p] Y)
    (hf : ∀ y v, f (ρX y v) = ρY y (f v)) : subgroupInvariants p U ρX →ₗ[ZMod p] subgroupInvariants p U ρY :=
  f.restrict (fun v hv u hu => by rw [← hf, hv u hu])

theorem Im_app (ρX : Representation (ZMod p) G X) (ρY : Representation (ZMod p) G Y) (f : X →ₗ[ZMod p] Y)
    (hf : ∀ y v, f (ρX y v) = ρY y (f v)) (v : subgroupInvariants p U ρX) : (invariantsMap₂ ρX ρY f hf v).1 = f v.1 := rfl

theorem Im_t (ρX : Representation (ZMod p) G X) (ρY : Representation (ZMod p) G Y) (f : X →ₗ[ZMod p] Y)
    (hf : ∀ y v, f (ρX y v) = ρY y (f v)) (hn : conjPreservesSubgroup U x) (v : subgroupInvariants p U ρX) :
    invariantsMap₂ ρX ρY f hf (actionOnInvariants ρX hn v) = actionOnInvariants ρY hn (invariantsMap₂ ρX ρY f hf v) :=
  Subtype.ext (hf x v.1)

theorem Im_inj (ρX : Representation (ZMod p) G X) (ρY : Representation (ZMod p) G Y) (f : X →ₗ[ZMod p] Y)
    (hf : ∀ y v, f (ρX y v) = ρY y (f v)) (h : Function.Injective f) :
    Function.Injective (invariantsMap₂ (U := U) ρX ρY f hf) :=
  fun a b e => Subtype.ext (h (congrArg Subtype.val e))

theorem Im_exact {Z : Type} [AddCommGroup Z] [Module (ZMod p) Z] (ρX : Representation (ZMod p) G X)
    (ρY : Representation (ZMod p) G Y) (ρZ : Representation (ZMod p) G Z) (f : X →ₗ[ZMod p] Y)
    (g : Y →ₗ[ZMod p] Z) (hf : ∀ y v, f (ρX y v) = ρY y (f v)) (hg : ∀ y v, g (ρY y v) = ρZ y (g v))
    (hi : Function.Injective f) (hex : Function.Exact f g) :
    Function.Exact (invariantsMap₂ (U := U) ρX ρY f hf) (invariantsMap₂ ρY ρZ g hg) := by
  intro v
  constructor
  · intro h0
    obtain ⟨w, hw⟩ := (hex v.1).1 (congrArg Subtype.val h0)
    have hwI : w ∈ subgroupInvariants p U ρX := fun u hu => hi (by rw [hf, hw]; exact v.2 u hu)
    exact ⟨⟨w, hwI⟩, Subtype.ext hw⟩
  · rintro ⟨w, rfl⟩
    exact Subtype.ext ((hex _).2 ⟨w.1, rfl⟩)

theorem sum_inv_pow_eq_sum_pow (ρ : Representation (ZMod p) G X) (hxp : x ^ p ∈ U) (v : X) (hv : v ∈ subgroupInvariants p U ρ) :
    ∑ j ∈ Finset.range p, ρ (x ^ j)⁻¹ v = ∑ j ∈ Finset.range p, ρ (x ^ j) v := by
  have hxv : ρ (x ^ p) v = v := hv _ hxp
  have h1 : ∀ j ∈ Finset.range p, ρ (x ^ j)⁻¹ v = (fun i => ρ (x ^ (i + 1)) v) (p - 1 - j) := by
    intro j hj
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
    have hk2 : p - 1 - j = k := by omega
    simp only [hk2]
    have e : (x ^ j)⁻¹ = x ^ (k + 1) * (x ^ p)⁻¹ := by rw [hk]; group
    have hxv' : ρ (x ^ p)⁻¹ v = v := by
      conv_lhs => rw [← hxv]
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [e, map_mul, Module.End.mul_apply, hxv']
  rw [Finset.sum_congr rfl h1, Finset.sum_range_reflect (fun i => ρ (x ^ (i + 1)) v) p]
  cases p with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j => ρ (x ^ j) v), hxv]
    simp

theorem apply_sum_pow_sub_eq_pow_sub {R : Type*} [Ring R] {Z : Type*} [AddCommGroup Z] [Module R Z] (t : Module.End R Z) (w : Z) (j : ℕ) :
    t (∑ i ∈ Finset.range j, (t ^ i) w) - ∑ i ∈ Finset.range j, (t ^ i) w = (t ^ j) w - w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, map_add, ← Module.End.mul_apply t (t ^ j), ← pow_succ']
    have e : ∀ (A B a b : Z), A + a - (B + b) = (A - B) + a - b := by intros; abel
    rw [e, ih]; abel

theorem hasE_TT {χ : G → ZMod p} (hc : isCharacterWithKernel₂ p U x χ) (ρ : Representation (ZMod p) G X)
    (h : IdIsNormOfEndomorphism p U x ρ) : tateGroupsVanish p (actionOnInvariants ρ (Nor_of hc)) := by
  obtain ⟨e, he, hs⟩ := h
  have hxp := pow_prime_mem_of_indexCharacter hc
  have heu : ∀ u ∈ U, ∀ v, e (ρ u v) = ρ u (e v) := fun u hu v => by
    rw [← Module.End.mul_apply, he u hu, Module.End.mul_apply]
  have heI : ∀ v ∈ subgroupInvariants p U ρ, e v ∈ subgroupInvariants p U ρ := fun v hv u hu => by rw [← heu u hu, hv u hu]
  have hsum : ∀ v, ∑ j ∈ Finset.range p, ρ (x ^ j) (e (ρ (x ^ j)⁻¹ v)) = v := fun v => by
    have := congrArg (fun F : Module.End (ZMod p) X => F v) hs
    simpa [LinearMap.sum_apply] using this
  have hxI : ∀ n, ∀ v ∈ subgroupInvariants p U ρ, ρ (x ^ n) v ∈ subgroupInvariants p U ρ := fun n v hv => by
    have := (((actionOnInvariants ρ (Nor_of hc)) ^ n) ⟨v, hv⟩).2
    rwa [actionOnInvariants_pow_apply] at this
  have hxiI : ∀ n, ∀ v ∈ subgroupInvariants p U ρ, ρ (x ^ n)⁻¹ v ∈ subgroupInvariants p U ρ := fun n v hv u hu => by
    have e1 : u * (x ^ n)⁻¹ = (x ^ n)⁻¹ * ((x ^ n) * u * (x ^ n)⁻¹) := by group
    rw [← Module.End.mul_apply, ← map_mul, e1, map_mul, Module.End.mul_apply, hv _ (conj_mem_of_isCharacterWithKernel hc _ hu)]
  constructor
  · intro v hv
    have hfix : ∀ n, ρ (x ^ n) v.1 = v.1 := fun n => by
      rw [← actionOnInvariants_pow_apply ρ (Nor_of hc), Module.End.pow_apply]
      have : ∀ m, (actionOnInvariants ρ (Nor_of hc))^[m] v = v := fun m => Function.iterate_fixed hv m
      rw [this]
    have hinv : ∀ n, ρ (x ^ n)⁻¹ v.1 = v.1 := fun n => by
      conv_lhs => rw [← hfix n]
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    refine ⟨⟨e v.1, heI v.1 v.2⟩, Subtype.ext ?_⟩
    rw [operatorPowSum_actionOnInvariants]
    conv_lhs => rw [← hsum v.1]
    simp only [hinv]
  · intro v hv
    have hN : ∑ j ∈ Finset.range p, ρ (x ^ j) v.1 = 0 := by rw [← operatorPowSum_actionOnInvariants ρ (Nor_of hc), hv]; rfl
    let y : ℕ → subgroupInvariants p U ρ := fun j => ⟨e (ρ (x ^ j)⁻¹ v.1), heI _ (hxiI j _ v.2)⟩
    let t := actionOnInvariants ρ (Nor_of hc)
    have ht : ∀ n (w : subgroupInvariants p U ρ), ((t ^ n) w).1 = ρ (x ^ n) w.1 := actionOnInvariants_pow_apply ρ (Nor_of hc)
    refine ⟨∑ j ∈ Finset.range p, ∑ i ∈ Finset.range j, (t ^ i) (y j), ?_⟩
    have h2 : t (∑ j ∈ Finset.range p, ∑ i ∈ Finset.range j, (t ^ i) (y j)) -
        ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range j, (t ^ i) (y j) =
        ∑ j ∈ Finset.range p, (t ^ j) (y j) - ∑ j ∈ Finset.range p, y j := by
      rw [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => apply_sum_pow_sub_eq_pow_sub t (y j) j)
    rw [h2]
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_sum, ht]
    show v.1 = ∑ j ∈ Finset.range p, ρ (x ^ j) (e (ρ (x ^ j)⁻¹ v.1)) - ∑ j ∈ Finset.range p, e (ρ (x ^ j)⁻¹ v.1)
    rw [hsum, ← map_sum, sum_inv_pow_eq_sum_pow ρ hxp v.1 v.2, hN, map_zero, sub_zero]

end
end AbsoluteGrothendieck.UniformWeights.TateGroupBound
