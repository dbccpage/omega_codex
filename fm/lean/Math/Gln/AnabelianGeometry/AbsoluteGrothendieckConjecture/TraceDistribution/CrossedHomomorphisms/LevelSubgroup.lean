import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.Defs

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lev_zmod_eq_zero (a : ℤ_[p]) (n : ℕ) :
    PadicInt.toZModPow n a = 0 ↔ ‖a‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]

theorem lev_isOpen_ker (n : ℕ) : IsOpen {a : ℤ_[p] | PadicInt.toZModPow n a = 0} := by
  have : {a : ℤ_[p] | PadicInt.toZModPow n a = 0} = Metric.ball 0 ((p : ℝ) ^ (-(n : ℤ) + 1)) := by
    ext a
    simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
    rw [lev_zmod_eq_zero, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
  rw [this]
  exact Metric.isOpen_ball

theorem lev_toZModPow_natCast_val (n : ℕ) (q : ZMod (p ^ n)) :
    PadicInt.toZModPow n ((q.val : ℕ) : ℤ_[p]) = q := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem lev_hom_one (V : Subgroup F) (lam : F → ℤ_[p]) (h : IsHom p V lam) : lam 1 = 0 := by
  have := h.2 1 V.one_mem 1 V.one_mem
  simp only [mul_one] at this
  linear_combination -this

theorem lev_hom_inv (V : Subgroup F) (lam : F → ℤ_[p]) (h : IsHom p V lam) (x : F)
    (hx : x ∈ V) : lam x⁻¹ = -lam x := by
  have := h.2 x hx x⁻¹ (V.inv_mem hx)
  rw [mul_inv_cancel, lev_hom_one p V lam h] at this
  linear_combination -this

variable {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}

theorem lev_bar_mul (hπ : ∀ i, IsHom p V (π i)) (n : ℕ) (x : F) (hx : x ∈ V) (y : F)
    (hy : y ∈ V) : levelClass₂ p π n (x * y) = levelClass₂ p π n x + levelClass₂ p π n y := by
  funext i
  simp only [levelClass₂, Pi.add_apply, (hπ i).2 x hx y hy, map_add]

theorem lev_bar_one (hπ : ∀ i, IsHom p V (π i)) (n : ℕ) : levelClass₂ p π n 1 = 0 := by
  funext i
  simp only [levelClass₂, Pi.zero_apply, lev_hom_one p V _ (hπ i), map_zero]

theorem lev_bar_inv (hπ : ∀ i, IsHom p V (π i)) (n : ℕ) (x : F) (hx : x ∈ V) :
    levelClass₂ p π n x⁻¹ = -levelClass₂ p π n x := by
  funext i
  simp only [levelClass₂, Pi.neg_apply, lev_hom_inv p V _ (hπ i) x hx, map_neg]

theorem lev_bar_surj (hc : isAbelianizationCoords p V h π) (n : ℕ) (q : levelQuotientGroup₂ p h n) :
    ∃ x ∈ V, levelClass₂ p π n x = q := by
  obtain ⟨x, hx, hxq⟩ := hc.2.1 (fun i => (((q i).val : ℕ) : ℤ_[p]))
  refine ⟨x, hx, funext fun i => ?_⟩
  simp only [levelClass₂, hxq, lev_toZModPow_natCast_val]

theorem lev_mem_NN (hc : isAbelianizationCoords p V h π) (n : ℕ) (x : F) :
    x ∈ NN p n V ↔ x ∈ V ∧ levelClass₂ p π n x = 0 := by
  constructor
  · rintro ⟨hx, hl⟩
    exact ⟨hx, funext fun i => (lev_zmod_eq_zero p _ n).2 (hl _ (hc.1 i))⟩
  · rintro ⟨hx, hb⟩
    refine ⟨hx, fun lam hlam => ?_⟩
    obtain ⟨c, hlc⟩ := hc.2.2 lam hlam
    rw [hlc x hx, PadicInt.norm_le_pow_iff_mem_span_pow]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact congr_fun hb i

def levelKernelSubgroup (hc : isAbelianizationCoords p V h π) (n : ℕ) : Subgroup F where
  carrier := NN p n V
  one_mem' := (lev_mem_NN p hc n 1).2 ⟨V.one_mem, lev_bar_one p hc.1 n⟩
  mul_mem' := by
    intro x y hx hy
    rw [lev_mem_NN p hc] at hx hy ⊢
    exact ⟨V.mul_mem hx.1 hy.1, by rw [lev_bar_mul p hc.1 n x hx.1 y hy.1, hx.2, hy.2, add_zero]⟩
  inv_mem' := by
    intro x hx
    rw [lev_mem_NN p hc] at hx ⊢
    exact ⟨V.inv_mem hx.1, by rw [lev_bar_inv p hc.1 n x hx.1, hx.2, neg_zero]⟩

theorem NS_eq_levelSubgroup (hc : isAbelianizationCoords p V h π) (n : ℕ) : LevelKernelClosure p n V = levelKernelSubgroup p hc n := by
  unfold LevelKernelClosure
  exact Subgroup.closure_eq (levelKernelSubgroup p hc n)

theorem mem_NS_iff_mem_NN (hc : isAbelianizationCoords p V h π) (n : ℕ) (x : F) : x ∈ LevelKernelClosure p n V ↔ x ∈ NN p n V := by
  rw [NS_eq_levelSubgroup p hc n]
  rfl

theorem lev_NN_sub (n : ℕ) : NN p n V ⊆ (V : Set F) := fun _ hx => hx.1

theorem lev_isOpen (hV : IsOpen (V : Set F)) (hc : isAbelianizationCoords p V h π) (n : ℕ) :
    IsOpen (NN p n V) := by
  have : NN p n V = (V : Set F) ∩ ⋂ i, ((V : Set F) ∩
      π i ⁻¹' {a : ℤ_[p] | PadicInt.toZModPow n a = 0}) := by
    ext x
    rw [lev_mem_NN p hc]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq,
      SetLike.mem_coe]
    constructor
    · rintro ⟨hx, hb⟩
      exact ⟨hx, fun i => ⟨hx, congr_fun hb i⟩⟩
    · rintro ⟨hx, hb⟩
      exact ⟨hx, funext fun i => (hb i).2⟩
  rw [this]
  exact hV.inter (isOpen_iInter_of_finite fun i =>
    (hc.1 i).1.isOpen_inter_preimage hV (lev_isOpen_ker p n))

def levelClassHom (hc : isAbelianizationCoords p V h π) (n : ℕ) : V →* Multiplicative (levelQuotientGroup₂ p h n) where
  toFun x := Multiplicative.ofAdd (levelClass₂ p π n x)
  map_one' := by simp [lev_bar_one p hc.1 n]
  map_mul' x y := by
    simp only [Subgroup.coe_mul]
    rw [lev_bar_mul p hc.1 n _ x.2 _ y.2]
    rfl

theorem lev_index (hc : isAbelianizationCoords p V h π) (n : ℕ) :
    (LevelKernelClosure p n V).index = V.index * p ^ (n * h) := by
  have hle : LevelKernelClosure p n V ≤ V := by
    intro x hx
    exact ((mem_NS_iff_mem_NN p hc n x).1 hx).1
  rw [← Subgroup.relIndex_mul_index hle, mul_comm]
  congr 1
  have hker : (levelClassHom p hc n).ker = (LevelKernelClosure p n V).subgroupOf V := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_NS_iff_mem_NN p hc, lev_mem_NN p hc]
    simp only [levelClassHom, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro hx
      exact ⟨x.2, by simpa using hx⟩
    · rintro ⟨_, hx⟩
      simp [hx]
  have hsurj : Function.Surjective (levelClassHom p hc n) := by
    intro q
    obtain ⟨x, hx, hxq⟩ := lev_bar_surj p hc n (Multiplicative.toAdd q)
    exact ⟨⟨x, hx⟩, by simp [levelClassHom, hxq]⟩
  rw [Subgroup.relIndex, ← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
    Subgroup.card_top, Nat.card_eq_fintype_card]
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  simp [levelQuotientGroup₂, Fintype.card_fun, ZMod.card, ← pow_mul]

end Group

theorem levelSubgroupIsKernel_holds : levelSubgroupIsKernel p := by
  intro F _ _ _ _ _ _ V h π hV hc n
  exact ⟨lev_mem_NN p hc n, mem_NS_iff_mem_NN p hc n, lev_isOpen p hV hc n,
    lev_index p hc n⟩

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
