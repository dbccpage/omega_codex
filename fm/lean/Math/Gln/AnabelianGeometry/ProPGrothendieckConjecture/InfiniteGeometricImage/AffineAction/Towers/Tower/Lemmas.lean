import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NaturalOperators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.UnipotentLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PowerOfP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.BoundedFunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.KernelDomain

namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
def hsB (H U : Subgroup Y.Q) : Subgroup Y.Q := ⟨⟨⟨{y ∈ U | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ b ∈ H, l b = 0) → l y = 0}, fun a b => ⟨mul_mem a.1 b.1, fun l h z => by rw [h.2.2 _ a.1 _ b.1, a.2 l h z, b.2 l h z, add_zero]⟩⟩,
  one_mem U, fun _ _ z => z 1 (one_mem H)⟩, fun a => ⟨inv_mem a.1, fun l h z => by simpa [a.2 l h z, z 1 (one_mem H)] using (h.2.2 _ a.1 _ (inv_mem a.1)).symm⟩⟩
theorem hs_st {H U : Subgroup Y.Q} (le : H ≤ U) : H ≤ hsB H U ∧ IsSaturatedLatticePreimage U (hsB H U) := ⟨fun b m => ⟨le m, fun _ _ z => z b m⟩, fun _ => and_congr_right' (forall₂_congr fun l h => ⟨fun a z => a fun b m => z b ⟨le m, fun _ _ z => z b m⟩, fun a z => a fun _ m => m.2 l h z⟩)⟩
theorem exists_mul_conj_pow_eq_pow_mul_conj {κ : MulAut Y.Q} {U : Subgroup Y.Q} (e : IsOpenInvariant κ U) {c} (m : c ∈ U) (a : ℕ) : ∃ d ∈ U, (κ * conj c) ^ a = κ ^ a * conj d := a.rec ⟨1, one_mem U, by simp⟩ fun a ⟨d, n, o⟩ =>
  ⟨κ⁻¹ d * c, mul_mem ((e.inv.2 d).2 n) m, by rw [pow_succ, o, pow_succ, map_mul, mul_assoc, mul_assoc, ← mul_assoc κ, mul_conj_eq_conj_mul κ (κ⁻¹ d), MulAut.apply_inv_self, mul_assoc]⟩
omit [Fact p.Prime] in
theorem hs_of (fr : AffineActionFrame) (ro : RootsMapOntoRoots) (tx : RootTowerProperties) : HS := by
  intro p _ Y τ s q u₀ a b c d k bk O dp U le oU hU
  obtain ⟨tw, ks, -, xp, -⟩ := tx p Y τ s q u₀ a b c d k bk
  obtain ⟨-, -, vu, -⟩ := fr p Y τ s q u₀ a b c d
  replace a := a.2.2.2.2
  obtain ⟨G, g1, -, g2, g3⟩ := gr_ad Y
  generalize τ (.ofAdd 1) = t at *
  generalize ImageRootWeightZeroSubgroup t s = X at *
  have rt := rootsOfFiniteOrder_of VirtuallySolubleAction.sectionsFoxVectorsFibres_holds (VirtuallySolubleAction.boundedFunctionRingProperties_of_noetherianFactorial VirtuallySolubleAction.boundedRingNoetherianFactorial_holds VirtuallySolubleAction.mk_holds)
  obtain ⟨n, n0, w, -, h⟩ := SO.U.t1_of rt auxiliary_proposition_of SO.U.t0_of p Y X O t tw dp.1 c.1 vu ks xp
  obtain ⟨ku, un⟩ := h _ rfl
  obtain ⟨n₁, n1, vp⟩ := auxiliary_proposition_of p Y t c.1 vu
  obtain ⟨M, M0, e, y, yU, hM⟩ := t1_P oU c.1 n w n1
  rw [← pow_mul] at hM
  have e0 : n₁ * e ≠ 0 := fun z => a (n * M) (mul_ne_zero n0 M0) (by
    obtain ⟨w', o⟩ := t1_c1 (t ^ n) ((t ^ n) w) M
    rw [← mul_conj_eq_conj_mul, hM, z, pow_zero, one_mul, ← pow_mul] at o
    exact ⟨w'⁻¹ * y, by rw [map_mul, o, map_inv, inv_mul_cancel_left]⟩)
  have mv : (t ^ n * conj w) ^ M ∈ Subgroup.zpowers (t ^ n₁) ⊔ In Y := hM ▸ Subgroup.mul_mem_sup (pow_mul t n₁ e ▸ Subgroup.npow_mem_zpowers _ e) ⟨y, rfl⟩
  replace ku := trivialOnQuotient_pow ku M
  replace un := fun i => isUnipotentOnForms_pow (isUnipotentOnForms_iff_exists_log.2 (un i)) M
  generalize (t ^ n * conj w) ^ M = v at *
  have kb : ∀ {κ V}, Kb O κ (FrattiniTowerIntersection X O) → V ≤ O → FrattiniTowerIntersection X O ≤ V → Kb V κ (hsB (FrattiniTowerIntersection X O) V) := fun k a b => ⟨k.1, fun y => ⟨⟨fun m => inv_mem_iff.1 ((mul_mem_cancel_left m).1 (b ((k.2 y).2 ((k.2 y).1.1 (a m))))),
    fun m => (mul_mem_cancel_right (inv_mem m)).1 (b ((k.2 y).2 (a m)))⟩, fun m => (hs_st b).1 ((k.2 y).2 (a m))⟩⟩
  have te : t ^ (n₁ * e) = v * conj y⁻¹ := by rw [hM, map_inv, mul_inv_cancel_right]
  have l0 : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ y ∈ FrattiniTowerIntersection X O, l y = 0) → ∀ κ ∈ Subgroup.zpowers t, lg κ l = 0 := fun l h z _ ⟨j, o⟩ => by
    have f : ∀ x, l ((t ^ (n₁ * e)) x) = l x := congrFun (show pb _ l = l by rw [te, pullback_mul₂, Module.End.mul_apply, t1_kl (kb ku le hU) h fun _ m => m.2 l h z, t1_ci (inv_mem yU) h])
    replace f : ∀ (j : ℤ) x, l (((t ^ (n₁ * e)) ^ j) x) = l x := fun j => (Subgroup.zpowers_le (H := ⟨⟨⟨{g : MulAut Y.Q | ∀ x, l (g x) = l x}, fun a b x => (a _).trans (b x)⟩, fun _ => rfl⟩, fun a x => (a _).symm.trans (by simp)⟩)).2 f ⟨j, rfl⟩
    refine o ▸ (smul_eq_zero.1 ((g3 _ (zpow_mem (g1 t c) j) l _ (growth_property_of_homomorphism g2 oU h)).symm.trans (funext fun x => Filter.Tendsto.limUnder_eq ?_))).resolve_left (Nat.cast_ne_zero.2 e0)
    have : ∀ i : ℕ, ((t ^ j) ^ (n₁ * e)) ^ i = (t ^ (n₁ * e)) ^ (j * i) := fun i => by simp only [← zpow_natCast, ← zpow_mul]; ring_nf
    simp [this, f]
  refine fun l h z => ⟨l0 l h z t (Subgroup.mem_zpowers t), ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, r, x, i, i', -, k1, R, rfl⟩
  have bn : SaturatedLogarithmImage (.zpowers t) U ≤ hsB (FrattiniTowerIntersection X O) U := (Subgroup.closure_le _).2 fun y m => ⟨m.1, fun l h z => m.2 l h (l0 l h z)⟩
  by_cases ne : hsB (FrattiniTowerIntersection X O) U = U
  · exact (ne.ge (x i * (x i')⁻¹).2).2 l h z
  have an : Antitone (FrattiniTowerStep X O) := antitone_nat_of_succ_le frattiniTowerStep_succ_le
  have cl := fun i => (FrattiniTowerStep X O i).isClosed_of_isOpen (SO.U.t0_op dp.1 i)
  obtain ⟨m, hm⟩ := CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => (FrattiniTowerStep X O i : Set Y.Q)) an.directed_ge cl fun y o => oU.mem_nhds (hU (Subgroup.mem_iInf.2 (Set.mem_iInter.1 o)))
  have tr : ∀ κ, Kb O κ (FrattiniTowerIntersection X O) → (∀ i, isUnipotentOnForms (FrattiniTowerStep X O i) κ) → PrimePowerUnipotentOnLayers κ → ∃ r, SO.U.HasRootsOnCharacters U κ (hsB (FrattiniTowerIntersection X O) U) fun _ : Fin r => 1 := fun κ k un vp => by
    have K := fun i => kb k (an i.zero_le) (iInf_le _ i)
    obtain ⟨r, c, R⟩ := rt p Y U _ κ _ oU (hs_st hU).2 (kb k le hU) (isUnipotentOnForms_iff_exists_log.1 (t1_up k.1 (preserves_of_trivialOnQuotient oU (kb k le hU)) (preserves_of_trivialOnQuotient (SO.U.t0_op dp.1 m) (K m)) hm (un m))).choose_spec vp
    refine ⟨r, fun k' ψ A a b1 b2 b3 b4 b5 => (R k' ψ A a b1 b2 b3 b4 b5).trans (Finset.prod_congr rfl fun i _ => congrArg (a - ·) (Eq.trans (b4 ⟨(c i).2, fun l h z => ?_⟩) ψ.map_one.symm))⟩
    obtain ⟨y, o⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun j => (FrattiniTowerStep X O (m + j) : Set Y.Q) ∩ {y | l y = l (c i)}) (fun j => Set.inter_subset_inter_left _ (frattiniTowerStep_succ_le _)) (fun j => by
      have lj : FrattiniTowerStep X O (m + j) ≤ U := (an (m.le_add_right j)).trans hm
      obtain ⟨N, g⟩ := isUnipotentOnForms_iff_exists_log.1 (un (m + j))
      obtain ⟨r', c', R'⟩ := rt p Y _ _ κ N (SO.U.t0_op dp.1 _) (hs_st (iInf_le _ _)).2 (K _) g vp
      obtain ⟨i', o⟩ := (ro p Y κ U _ (hsB _ U) (hsB (FrattiniTowerIntersection X O) _) lj (fun y o => ⟨lj o.1, fun l h z => (Set.indicator_of_mem o.1 l).symm.trans (o.2 _ (Ho_indicator_and_eq_zero_of_restrict h (SO.U.t0_op dp.1 _) lj).1 fun b n => Set.indicator_apply_eq_zero.2 fun _ => z b n)⟩) (SO.U.t0_op dp.1 _)
        (hs_st hU).2 (hs_st (iInf_le _ _)).2 vp N r r' c c' g (kb k le hU) (K _) R R' ne).1 i
      exact ⟨c' i', (c' i').2, by simpa [o.2 l h z] using h.2.2 _ (c i).2 _ o.1⟩) ((cl _).inter (isClosed_eq h.1 continuous_const)).isCompact fun j => (cl _).inter (isClosed_eq h.1 continuous_const)
    rw [Set.mem_iInter] at o
    exact (o 0).2.symm.trans (z y (Subgroup.mem_iInf.2 fun j => an (j.le_add_left m) (o j).1))
  obtain ⟨κ, a, k2, ⟨r', R'⟩, g, gU, o⟩ : ∃ κ, ∃ a : ℕ, Kb O κ (FrattiniTowerIntersection X O) ∧ (∃ r, SO.U.HasRootsOnCharacters U κ (hsB (FrattiniTowerIntersection X O) U) fun _ : Fin r => 1) ∧ ∃ g ∈ U, (t ^ j) ^ (n₁ * e) = (κ * conj g) ^ a := by
    obtain ⟨a, rfl | rfl⟩ := j.eq_nat_or_neg
    · exact ⟨v, a, ku, tr v ku un (vp v mv), _, inv_mem yU, by rw [zpow_natCast, pow_right_comm, te]⟩
    have ki : Kb O v⁻¹ (FrattiniTowerIntersection X O) := ⟨continuous_inv_mulAut_of_t2 ku.1, fun y => ⟨(preserves_of_trivialOnQuotient dp.1 ku).inv.2 y, fun m => by simpa using inv_mem ((ku.2 _).2 (((preserves_of_trivialOnQuotient dp.1 ku).inv.2 y).2 m))⟩⟩
    refine ⟨v⁻¹, a, ki, tr _ ki (fun i => (un i).imp fun m o l h => ?_) (vp _ (inv_mem mv)), v y, ((kb ku le hU).2 y).1.2 yU, by
      rw [zpow_neg, zpow_natCast, inv_pow, pow_right_comm, ← inv_pow, te, mul_inv_rev, ← map_inv, inv_inv, mul_conj_eq_conj_mul, MulAut.inv_apply_self]⟩
    have i1 : pb v⁻¹ * pb v = 1 := (pullback_mul₂ _ _).symm.trans (by rw [mul_inv_cancel]; rfl)
    rw [show pb v⁻¹ - 1 = -pb v⁻¹ * (pb v - 1) by rw [mul_sub, neg_mul, i1]; simp [neg_add_eq_sub], Commute.mul_pow ((Commute.sub_right (i1.trans ((pullback_mul₂ _ _).symm.trans (by rw [inv_mul_cancel]; rfl)).symm) (.one_right _)).neg_left), Module.End.mul_apply, o l h]
    exact map_zero _
  obtain ⟨g', n', o'⟩ := exists_mul_conj_pow_eq_pow_mul_conj (preserves_of_trivialOnQuotient oU (kb k2 le hU)) gU a
  obtain ⟨y₀, hy⟩ := t1_one oU (hs_st hU).2 ⟨k1.1, fun y => (k1.2 y).imp_right fun a b => bn (a b)⟩ (kb k2 le hU) e0 n' (o.trans o') (fun k' ψ A a b1 b2 b3 b4 => R k' ψ A a b1 b2 b3 ((Subgroup.comap_mono bn).trans b4)) R'
  simpa [mul_assoc] using (mul_mem (hy i) (inv_mem (hy i'))).2 l h z
end ProPGrothendieck.SO.A.B
