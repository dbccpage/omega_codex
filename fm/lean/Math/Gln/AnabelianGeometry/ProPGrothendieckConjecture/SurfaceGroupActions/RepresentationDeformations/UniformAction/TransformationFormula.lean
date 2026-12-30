import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace

theorem map_one_eq_zero_of_additive_on_subgroup {Q A : Type} [Group Q] [AddCommGroup A] (S : Subgroup Q) (g : Q → A)
    (hg : ∀ x ∈ S, ∀ y ∈ S, g (x * y) = g x + g y) : g 1 = 0 := by
  have h1 := hg 1 S.one_mem 1 S.one_mem
  simp only [mul_one] at h1
  simpa using h1

theorem map_pow_eq_nsmul_of_additive_on_subgroup {Q A : Type} [Group Q] [AddCommGroup A] (S : Subgroup Q) (g : Q → A)
    (hg : ∀ x ∈ S, ∀ y ∈ S, g (x * y) = g x + g y) {x : Q} (hx : x ∈ S) (k : ℕ) :
    g (x ^ k) = k • g x := by
  induction k with
  | zero => rw [pow_zero, zero_smul]; exact map_one_eq_zero_of_additive_on_subgroup S g hg
  | succ k ih => rw [pow_succ, hg _ (S.pow_mem hx k) _ hx, ih, succ_nsmul]

theorem map_mul_pow_index_div_index {Q A : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    [NormedField A] [CharZero A] (N O : Subgroup Q) (f : Q → A) (hN : IsOpen (N : Set Q)) (hn : N.Normal)
    (_hNO : N ≤ O) (hf : IsZeroExtendedHom N f) (hc : ∀ y ∈ O, ∀ x, f (y * x * y⁻¹) = f x) :
    ∀ x ∈ O, ∀ y ∈ O, f ((x * y) ^ N.index) / N.index = f (x ^ N.index) / N.index + f (y ^ N.index) / N.index := by
  classical
  have : Finite (Q ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hhom := hf.2.2
  let H : Subgroup O := N.subgroupOf O
  have : H.FiniteIndex := Subgroup.instFiniteIndex_subgroupOf N O
  have : Finite (O ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let ϕ : H →* Multiplicative A :=
    { toFun := fun h => Multiplicative.ofAdd (f ((h : O) : Q))
      map_one' := by
        simp only [OneMemClass.coe_one]
        rw [map_one_eq_zero_of_additive_on_subgroup N f hhom, ofAdd_zero]
      map_mul' := fun a b => by
        simp only [Subgroup.coe_mul]
        rw [hhom _ (Subgroup.mem_subgroupOf.mp a.2) _ (Subgroup.mem_subgroupOf.mp b.2), ofAdd_add] }
  let T : O →* Multiplicative A := ϕ.transfer
  have hT : ∀ z : O, (z : Q) ∈ N → (T z).toAdd = H.index • f z := by
    intro z hz
    have : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers z) (O ⧸ H))) := Fintype.ofFinite _
    rw [show T z = _ from MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot ϕ z, toAdd_prod,
      Subgroup.index_eq_sum_minimalPeriod H z, Finset.sum_smul]
    refine Finset.sum_congr rfl fun q _ => ?_
    show f ((((q.out.out)⁻¹ * z ^ _ * q.out.out : O)) : Q) = _
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
    have hy : ((q.out.out : O) : Q)⁻¹ ∈ O := O.inv_mem (q.out.out).2
    have := hc _ hy ((z : Q) ^ Function.minimalPeriod (fun x => z • x) q.out)
    rw [inv_inv] at this
    rw [this, map_pow_eq_nsmul_of_additive_on_subgroup N f hhom hz]
  have hm0 : (H.index : A) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have hn0 : (N.index : A) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have key : ∀ x (hx : x ∈ O), f (x ^ N.index) / N.index = (T ⟨x, hx⟩).toAdd / H.index := by
    intro x hx
    have h1 := hT (⟨x, hx⟩ ^ N.index) (by simpa using Subgroup.pow_index_mem N x)
    rw [map_pow, toAdd_pow] at h1
    simp only [Subgroup.coe_pow, nsmul_eq_mul] at h1
    rw [div_eq_div_iff hn0 hm0]
    linear_combination -h1
  intro x hx y hy
  rw [key x hx, key y hy, key (x * y) (O.mul_mem hx hy)]
  rw [show (⟨x * y, O.mul_mem hx hy⟩ : O) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, toAdd_mul, add_div]

theorem invariantHomomorphismsExtend_holds : InvariantHomomorphismsExtend := by
  intro Q A _ _ _ _ _ _ N O f hN hn hNO hf hc
  classical
  have : Finite (Q ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have hn0 : (N.index : A) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have hO : IsOpen (O : Set Q) := Subgroup.isOpen_mono hNO hN
  have hOc : IsClosed (O : Set Q) := Subgroup.isClosed_of_isOpen O hO
  have hfr : frontier {x | x ∈ O} = ∅ := IsClopen.frontier_eq ⟨hOc, hO⟩
  have hpow : ∀ x, x ^ N.index ∈ N := fun x => Subgroup.pow_index_mem N x
  refine ⟨fun x => if x ∈ O then f (x ^ N.index) / N.index else 0, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · apply Continuous.if
    · intro a ha
      rw [hfr] at ha
      simp at ha
    · exact (hf.1.comp (continuous_pow _)).div_const _
    · exact continuous_const
  · intro x hx
    exact if_neg hx
  · intro x hx y hy
    dsimp only
    rw [if_pos (O.mul_mem hx hy), if_pos hx, if_pos hy]
    exact map_mul_pow_index_div_index N O f hN hn hNO hf hc x hx y hy
  · intro x hx
    dsimp only
    rw [if_pos (hNO hx), map_pow_eq_nsmul_of_additive_on_subgroup N f hf.2.2 hx, nsmul_eq_mul]
    exact mul_div_cancel_left₀ (f x) hn0
  · rintro h' ⟨⟨_, h0, hh⟩, heq⟩
    funext x
    by_cases hx : x ∈ O
    · rw [if_pos hx, ← heq _ (hpow x), map_pow_eq_nsmul_of_additive_on_subgroup O h' hh hx, nsmul_eq_mul]
      exact (mul_div_cancel_left₀ (h' x) hn0).symm
    · rw [if_neg hx]
      exact h0 x hx

end ProPGrothendieck.SurfaceGroupOuterActions.C
