import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.PerfectForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.Basic
import Mathlib.NumberTheory.Multiplicity

namespace AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem padicInt_eq_one_of_pow_prime_eq_one₂ (hp : p ≠ 2) (s : ℤ_[p]) (hs : s ^ p = 1) : s = 1 := by
  have hpp : p.Prime := Fact.out
  have h1 : PadicInt.toZMod (s - 1) = 0 := by
    have := congrArg PadicInt.toZMod hs
    rw [map_pow, ZMod.pow_card, map_one] at this
    rw [map_sub, this, map_one, sub_self]
  have h2 : s - 1 ∈ Ideal.span {(p : ℤ_[p])} := by
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    exact h1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 h2
  have hst : s = 1 + p * t := by linear_combination ht
  by_contra hne
  have h3 : ∑ i ∈ Finset.range p, s ^ i = 0 := by
    have := mul_geom_sum s p
    rw [hs, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have h4 := odd_sq_dvd_geom_sum₂_sub (R := ℤ_[p]) (1 : ℤ_[p]) t (hpp.odd_of_ne_two hp)
  simp only [one_pow, mul_one, ← hst, h3, zero_sub, dvd_neg] at h4
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have h5 : (p : ℤ_[p]) ∣ 1 := by
    rw [pow_two] at h4
    exact (mul_dvd_mul_iff_left hp0).1 (by simpa using h4)
  exact PadicInt.prime_p.not_dvd_one h5

theorem padicInt_eq_one_of_pow_prime_pow_eq_one (hp : p ≠ 2) (k : ℕ) : ∀ s : ℤ_[p], s ^ p ^ k = 1 → s = 1 := by
  induction k with
  | zero => intro s hs; simpa using hs
  | succ k ih =>
    intro s hs
    rw [pow_succ', pow_mul] at hs
    exact padicInt_eq_one_of_pow_prime_eq_one₂ p hp s (ih _ hs)

variable {G : Type} [Group G] [TopologicalSpace G]

theorem isHom_map_pow₃ {U : Subgroup G} {l : G → ℤ_[p]} (hl : IsHom p U l) {x : G} (hx : x ∈ U) (n : ℕ) :
    l (x ^ n) = n * l x := by
  induction n with
  | zero => simp [padicHom_map_one p hl]
  | succ n ih => rw [pow_succ, hl.2 _ (U.pow_mem hx n) _ hx, ih]; push_cast; ring

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem exists_isHom_corestriction_eq_mul (hP : ProP p G) {g : ℕ} {a0 b0 : Fin g → (⊤ : Subgroup G)} (hS : SurfSys p ⊤ g a0 b0)
    {U W : Subgroup G} (hU : IsOpen (U : Set G)) (hW : IsOpen (W : Set G)) (hWU : W ≤ U) (hn : W.Normal)
    (n : ℕ) (hpow : ∀ u ∈ U, u ^ n ∈ W) [Fintype (U ⧸ W.subgroupOf U)] {l : G → ℤ_[p]} (hl : IsHom p U l) :
    ∃ m : G → ℤ_[p], IsHom p W m ∧ ∀ x ∈ W,
      ∑ q : U ⧸ W.subgroupOf U, m (((q.out : U) : G)⁻¹ * x * (q.out : U)) = n * l x := by
  classical
  obtain ⟨g1, a, b, hSU⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p G hP ⟨g, a0, b0, hS⟩ U hU
  obtain ⟨g2, a', b', hSW⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p G hP ⟨g, a0, b0, hS⟩ W hW
  obtain ⟨ε, hε⟩ := intersectionProjectionFormula_holds p G hP U W hU hW hWU g1 g2 a b a' b' hSU hSW
  obtain ⟨⟨h, π, hπ, hsur, hrep⟩, -⟩ := (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.ab_and_fr_of_isOpen p hP hS U hU).1
  obtain ⟨w, hwU, hw⟩ := hsur fun i => om p a b l (π i)
  have hw2 : ∀ γ, IsHom p U γ → γ w = om p a b l γ := by
    intro γ hγ
    obtain ⟨cc, hcc⟩ := hrep γ hγ
    rw [hcc w hwU]
    simp only [hw, om, hcc _ (a _).2, hcc _ (b _).2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨z, hz, hze⟩ := exists_surfaceForm_eq_eval p hSW (hpow w hwU)
  have hm : IsHom p W fun x => (ε : ℤ_[p]) * z x :=
    ⟨continuousOn_const.mul hz.1, fun x hx y hy => by simp only [hz.2 x hx y hy]; ring⟩
  have hc := homCorestriction_isHom p (U := U) hW hm
  have hd : IsHom p U fun x => homCorestriction p U W (fun x => (ε : ℤ_[p]) * z x) x - n * l x :=
    ⟨hc.1.sub (continuousOn_const.mul hl.1), fun x hx y hy => by
      simp only [hc.2 x hx y hy, hl.2 x hx y hy]; ring⟩
  have h0 := eq_zero_of_surfaceForm_eq_zero p hSU hd fun γ hγ => by
    have e1 := hε γ _ hγ hm
    have e2 := hze γ (padicHom_restrict_of_le p hWU hγ)
    rw [isHom_map_pow₃ p hγ hwU, hw2 γ hγ] at e2
    rw [surfaceForm_mul_right] at e1
    have e3 := ε.isUnit.mul_left_cancel e1
    have e4 : om p a' b' γ z = - om p a' b' z γ := by
      simp only [om, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e4, e2] at e3
    simp only [om, Finset.mul_sum, ← Finset.sum_neg_distrib] at e3 ⊢
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e3
    rw [← e3]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨_, hm, fun x hx => ?_⟩
  have e := h0 x (hWU hx)
  have e5 := homCorestriction_apply p (U := U) (W := W) (m := fun x => (ε : ℤ_[p]) * z x) ⟨x, hWU hx⟩
  rw [sub_eq_zero] at e
  rw [← e]
  refine Eq.trans ?_ e5.symm
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq : (⟨x, hWU hx⟩ : U)⁻¹ • q = q := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rw [smul_mk_subgroupOf]
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using hn.conj_mem x hx ((q.out : U) : G)⁻¹
  rw [hq]
  rfl
end
end AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
