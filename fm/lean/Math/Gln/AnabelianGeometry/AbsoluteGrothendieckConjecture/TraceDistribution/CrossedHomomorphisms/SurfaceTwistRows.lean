import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.SurfaceSystem
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LiftConstantModulo
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.AugmentationRows

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Sig
variable {h N : ℕ}

theorem coeff_groupRingTwist (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (r : levelGroupRing p h N) (q : levelQuotientGroup₂ p h N) :
    (groupRingTwist₂ p A r).coeff q = r.coeff (A.symm q) := by
  rw [show (groupRingTwist₂ p A r).coeff = Finsupp.mapDomain A r.coeff from rfl]
  conv_lhs => rw [← A.apply_symm_apply q]
  exact Finsupp.mapDomain_apply_of_injective A.injective _ _

theorem groupRingTwist_groupRingTwist_symm (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (r : levelGroupRing p h N) :
    groupRingTwist₂ p A (groupRingTwist₂ p A.symm r) = r := by
  ext q
  rw [coeff_groupRingTwist, coeff_groupRingTwist, AddEquiv.symm_symm, AddEquiv.apply_symm_apply]

theorem groupRingTwist_symm_groupRingTwist (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (r : levelGroupRing p h N) :
    groupRingTwist₂ p A.symm (groupRingTwist₂ p A r) = r := by
  ext q
  rw [coeff_groupRingTwist, coeff_groupRingTwist, AddEquiv.symm_symm, AddEquiv.symm_apply_apply]

theorem groupRingTwist_groupRingOf (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (q : levelQuotientGroup₂ p h N) :
    groupRingTwist₂ p A (groupRingOf p q) = groupRingOf p (A q) := s2_sig_single p A q 1

theorem groupRingTwist_mul (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (r s : levelGroupRing p h N) :
    groupRingTwist₂ p A (r * s) = groupRingTwist₂ p A r * groupRingTwist₂ p A s := by
  rw [← s2_sigR_apply, map_mul, s2_sigR_apply, s2_sigR_apply]

theorem groupRingTwist_add (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (r s : levelGroupRing p h N) :
    groupRingTwist₂ p A (r + s) = groupRingTwist₂ p A r + groupRingTwist₂ p A s := by
  rw [← s2_sigR_apply, map_add, s2_sigR_apply, s2_sigR_apply]

theorem groupRingTwist_sum (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) {ι : Type} (s : Finset ι)
    (f : ι → levelGroupRing p h N) : groupRingTwist₂ p A (∑ i ∈ s, f i) = ∑ i ∈ s, groupRingTwist₂ p A (f i) := by
  rw [← s2_sigR_apply, map_sum]
  rfl

theorem coeff_groupRingTwist_symm_iterate (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) :
    ∀ (k : ℕ) (r : levelGroupRing p h N) (q : levelQuotientGroup₂ p h N),
      ((groupRingTwist₂ p A.symm)^[k] r).coeff q = r.coeff ((⇑A)^[k] q)
  | 0, r, q => rfl
  | k + 1, r, q => by
    rw [Function.iterate_succ_apply, coeff_groupRingTwist_symm_iterate A k, coeff_groupRingTwist, AddEquiv.symm_symm,
      Function.iterate_succ_apply]
    congr 1
    exact (Function.Commute.iterate_self (⇑A) k).eq q |>.symm

theorem groupRingTwist_symm_iterate_eq_self (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (K : ℕ) (hK : ∀ q, (⇑A)^[K] q = q)
    (r : levelGroupRing p h N) : (groupRingTwist₂ p A.symm)^[K] r = r := by
  ext q
  rw [coeff_groupRingTwist_symm_iterate, hK]

end Sig

section Cr
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ}
  {π : Fin h → F → ℤ_[p]} {N : ℕ}

theorem levelCrossedHom_pointwise_add {c c' : F → levelGroupRing p h N} (hc : isContinuousCrossedHom p V π N c) (hc' : isContinuousCrossedHom p V π N c') :
    isContinuousCrossedHom p V π N (fun x => c x + c' x) := by
  refine ⟨fun q => ?_, fun x hx y hy => ?_⟩
  · have e : (fun x => (c x + c' x).coeff q) = fun x => (c x).coeff q + (c' x).coeff q := by
      funext x; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [e]
    exact (hc.1 q).add (hc'.1 q)
  · simp only
    rw [hc.2 x hx y hy, hc'.2 x hx y hy]
    ring

theorem continuousOn_coeff_mul_left (s : levelGroupRing p h N) {c : F → levelGroupRing p h N}
    (hc : ∀ q, ContinuousOn (fun x => (c x).coeff q) (V : Set F)) :
    ∀ q, ContinuousOn (fun x => (s * c x).coeff q) (V : Set F) := by
  induction s using AddMonoidAlgebra.induction_linear with
  | zero => intro q; simp only [zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply]; exact continuousOn_const
  | add s s' hs hs' =>
    intro q
    have e : (fun x => ((s + s') * c x).coeff q) = fun x => (s * c x).coeff q + (s' * c x).coeff q := by
      funext x; rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [e]
    exact (hs q).add (hs' q)
  | single q' r =>
    intro q
    have e : (fun x => (AddMonoidAlgebra.single q' r * c x).coeff q) =
        fun x => r * (c x).coeff (-q' + q) := by
      funext x; rw [AddMonoidAlgebra.coeff_single_mul_apply]
    rw [e]
    exact continuousOn_const.mul (hc (-q' + q))

theorem levelCrossedHom_const_mul (s : levelGroupRing p h N) {c : F → levelGroupRing p h N} (hc : isContinuousCrossedHom p V π N c) :
    isContinuousCrossedHom p V π N (fun x => s * c x) := by
  refine ⟨continuousOn_coeff_mul_left p s hc.1, fun x hx y hy => ?_⟩
  simp only
  rw [hc.2 x hx y hy]
  ring

theorem levelCrossedHom_twist (S : F → F) (hSV : ∀ x ∈ V, S x ∈ V)
    (hSm : ∀ x ∈ V, ∀ y ∈ V, S (x * y) = S x * S y) (hSc : ContinuousOn S (V : Set F))
    (B : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (hB : ∀ x ∈ V, levelClass₂ p π N (S x) = B (levelClass₂ p π N x))
    {c : F → levelGroupRing p h N} (hc : isContinuousCrossedHom p V π N c) :
    isContinuousCrossedHom p V π N (fun x => groupRingTwist₂ p B.symm (c (S x))) := by
  refine ⟨fun q => ?_, fun x hx y hy => ?_⟩
  · have e : (fun x => (groupRingTwist₂ p B.symm (c (S x))).coeff q) = fun x => (c (S x)).coeff (B q) := by
      funext x; rw [coeff_groupRingTwist, AddEquiv.symm_symm]
    rw [e]
    exact (hc.1 (B q)).comp hSc (fun x hx => hSV x hx)
  · simp only
    rw [hSm x hx y hy, hc.2 _ (hSV x hx) _ (hSV y hy), groupRingTwist_add, groupRingTwist_mul,
      groupRingTwist_groupRingOf, hB x hx, AddEquiv.symm_apply_apply]

end Cr

section Rows
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ}
  {π : Fin h → F → ℤ_[p]} {g : ℕ} {a b : Fin g → V}

theorem surfaceGenerators_mem (i : Fin (g + g)) : surfaceGenerators a b i ∈ V := by
  induction i using Fin.addCases with
  | left i => simp only [surfaceGenerators, Fin.append_left]; exact (a i).2
  | right i => simp only [surfaceGenerators, Fin.append_right]; exact (b i).2

theorem exists_rows_twist_surfaceRelatorRow (hc : isAbelianizationCoords p V h π) (hS : SurfSys p V g a b) (T : F → F)
    (hTV : ∀ x ∈ V, T x ∈ V) (hTm : ∀ x ∈ V, ∀ y ∈ V, T (x * y) = T x * T y)
    (hTc : ContinuousOn T (V : Set F)) (N : ℕ) (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N)
    (hA : ∀ y ∈ V, A (levelClass₂ p π N y) = levelClass₂ p π N (T y))
    (hgen : ∀ t : levelGroupRing p h N, groupRingAug p t = 0 →
      ∃ u : Fin (g + g) → levelGroupRing p h N, groupRingDot₂ p u (surfaceRelatorRow p π N a b) = t) :
    ∃ (U : Fin (g + g) → Fin (g + g) → levelGroupRing p h N) (y : levelGroupRing p h N),
      (∀ c, isContinuousCrossedHom p V π N c → ∀ i,
        c (T (surfaceGenerators a b i)) = groupRingDot₂ p (U i) (crossedHomCoords p (surfaceGenerators a b) c)) ∧
      ∀ j, ∑ i, groupRingTwist₂ p A (surfaceRelatorRow p π N a b i) * U i j = y * surfaceRelatorRow p π N a b j := by
  classical
  obtain ⟨hR1, hR2⟩ := exists_row_and_annihilator_eq_multiples p (surfaceRelatorRow p π N a b) (fun i => s2_aug_rho p N i) hgen
  have hex := fun z (hz : groupRingDot₂ p (surfaceRelatorRow p π N a b) z = 0) => r1s_exists p hc hS N z hz
  let cz : (Fin (g + g) → levelGroupRing p h N) → F → levelGroupRing p h N := fun z =>
    if hz : groupRingDot₂ p (surfaceRelatorRow p π N a b) z = 0 then Classical.choose (hex z hz) else 0
  have hcz : ∀ z, groupRingDot₂ p (surfaceRelatorRow p π N a b) z = 0 →
      isContinuousCrossedHom p V π N (cz z) ∧ crossedHomCoords p (surfaceGenerators a b) (cz z) = z := fun z hz => by
    simp only [cz, dif_pos hz]
    exact Classical.choose_spec (hex z hz)
  have hcc : ∀ c, isContinuousCrossedHom p V π N c → ∀ y ∈ V, c y = cz (crossedHomCoords p (surfaceGenerators a b) c) y :=
    fun c hc' y hy => by
      have hz := r1s_fwd p hc.1 hS N c hc'
      exact r1s_uniq p hc.1 hS N c _ hc' (hcz _ hz).1 (hcz _ hz).2.symm y hy
  have hTx : ∀ i, T (surfaceGenerators a b i) ∈ V := fun i => hTV _ (surfaceGenerators_mem i)
  have hU0 : ∀ i, ∃ U : Fin (g + g) → levelGroupRing p h N, ∀ z, groupRingDot₂ p (surfaceRelatorRow p π N a b) z = 0 →
      cz z (T (surfaceGenerators a b i)) = groupRingDot₂ p U z := by
    intro i
    refine hR1 (fun z => cz z (T (surfaceGenerators a b i))) (fun z z' hz hz' => ?_) (fun s z hz => ?_)
    · have hsum := levelCrossedHom_pointwise_add p (hcz z hz).1 (hcz z' hz').1
      have hcs : crossedHomCoords p (surfaceGenerators a b) (fun x => cz z x + cz z' x) = z + z' := by
        funext k
        simp only [crossedHomCoords, Pi.add_apply]
        rw [← congrFun (hcz z hz).2 k, ← congrFun (hcz z' hz').2 k]
        rfl
      have hz2 : groupRingDot₂ p (surfaceRelatorRow p π N a b) (z + z') = 0 := by
        rw [← hcs]; exact r1s_fwd p hc.1 hS N _ hsum
      exact r1s_uniq p hc.1 hS N _ _ (hcz _ hz2).1 hsum ((hcz _ hz2).2.trans hcs.symm) _ (hTx i)
    · have hm := levelCrossedHom_const_mul p s (hcz z hz).1
      have hcs : crossedHomCoords p (surfaceGenerators a b) (fun x => s * cz z x) = s • z := by
        funext k
        simp only [crossedHomCoords, Pi.smul_apply, smul_eq_mul]
        rw [← congrFun (hcz z hz).2 k]
        rfl
      have hz2 : groupRingDot₂ p (surfaceRelatorRow p π N a b) (s • z) = 0 := by
        rw [← hcs]; exact r1s_fwd p hc.1 hS N _ hm
      exact r1s_uniq p hc.1 hS N _ _ (hcz _ hz2).1 hm ((hcz _ hz2).2.trans hcs.symm) _ (hTx i)
  choose U hU using hU0
  have hrow : ∀ c, isContinuousCrossedHom p V π N c → ∀ i,
      c (T (surfaceGenerators a b i)) = groupRingDot₂ p (U i) (crossedHomCoords p (surfaceGenerators a b) c) := fun c hc' i => by
    rw [hcc c hc' _ (hTx i), hU i _ (r1s_fwd p hc.1 hS N c hc')]
  have hkill : ∀ z, groupRingDot₂ p (surfaceRelatorRow p π N a b) z = 0 →
      groupRingDot₂ p (fun j => ∑ i, groupRingTwist₂ p A (surfaceRelatorRow p π N a b i) * U i j) z = 0 := by
    intro z hz
    have hcr := (hcz z hz).1
    have htw := levelCrossedHom_twist p T hTV hTm hTc A (fun x hx => (hA x hx).symm) hcr
    have h0 := congrArg (groupRingTwist₂ p A) (r1s_fwd p hc.1 hS N _ htw)
    rw [show groupRingTwist₂ p A 0 = 0 from map_zero (groupRingMapDomainRingHom p A)] at h0
    simp only [groupRingDot₂, crossedHomCoords, groupRingTwist_sum, groupRingTwist_mul, groupRingTwist_groupRingTwist_symm] at h0
    have e : groupRingDot₂ p (fun j => ∑ i, groupRingTwist₂ p A (surfaceRelatorRow p π N a b i) * U i j) z =
        ∑ i, groupRingTwist₂ p A (surfaceRelatorRow p π N a b i) * groupRingDot₂ p (U i) z := by
      simp only [groupRingDot₂, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [e]
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hU i z hz]
  obtain ⟨y, hy⟩ := hR2 _ hkill
  exact ⟨U, y, hrow, hy⟩

end Rows
end
end AbsoluteGrothendieck.SecondMomentModules.Mod
