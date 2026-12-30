import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CurveCriterionTop
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Uniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.GroupsAndFields

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.NodalSurfaceGroup in
theorem exists_hom_h2_iff_eq_one {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) : ∃ η : Z.E →* ℤ_[p], Continuous η ∧ ∀ e, Z.H2 e ↔ η e = 1 := by
  have hS := isProPSurfaceGroup_surfaceSystem_top Y.sf
  choose z hz using fun e => CharacterOnH2FromWeights.SecondHomologyWeight.wt_by p hS (Z.κ e)
  have hm (l) (hl : IsHom p ⊤ l) (e) : IsHom p ⊤ fun q => l (Z.κ e q) :=
    ⟨((continuousOn_univ.1 hl.1).comp (continuous_kappa₂ e)).continuousOn, fun x _ y _ => by beta_reduce; rw [map_mul]; exact hl.2 _ trivial _ trivial⟩
  have z1 : z 1 = 1 := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS (hz 1) fun l l' _ _ => by simp
  have zm (e f) : z (e * f) = z e * z f := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS (hz _) fun l l' a b => by
    have := hz f _ _ (hm l a e) (hm l' b e)
    rw [hz e l l' a b] at this
    simp only [map_mul, MulAut.mul_apply]
    rw [this]; ring
  have kc (q) : Continuous fun e => Z.κ e q := by
    rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isEmbedding.continuous_iff]
    have : (Z.j ∘ fun e => Z.κ e q) = fun e => e * Z.j q * e⁻¹ := funext fun e => (Z.inn e q).1
    rw [this]; fun_prop
  have zc : Continuous z := by
    obtain ⟨l, m, a, b, o⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hS
    have : z = fun e => SecondMomentModules.om p (tp Y.a) (tp Y.b) (fun q => l (Z.κ e q)) fun q => m (Z.κ e q) := funext fun e => by rw [hz e l m a b, o, mul_one]
    rw [this]
    have a1 (q) := (continuousOn_univ.1 a.1).comp (kc q)
    have b1 (q) := (continuousOn_univ.1 b.1).comp (kc q)
    exact continuous_finsetSum _ fun i _ => ((a1 _).mul (b1 _)).sub ((a1 _).mul (b1 _))
  refine ⟨⟨⟨fun e => z e * (padicCyclotomicChar (Z.pr e⁻¹) : ℤ_[p]ˣ), by simp [z1]⟩, fun e f => by simp only [zm, mul_inv_rev, map_mul, Units.val_mul]; ring⟩,
    zc.mul (padicCyclotomicChar_cont.comp (Z.con.2.2.comp continuous_inv)), fun e => ?_⟩
  show _ ↔ z e * (padicCyclotomicChar (Z.pr e⁻¹) : ℤ_[p]ˣ) = 1
  rw [map_inv, map_inv, Units.mul_inv_eq_one]
  exact ⟨fun h => CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS (hz e) h, fun h => show ActsOnSecondHomologyBy p _ _ _ _ from h ▸ hz e⟩
theorem toZMod_eq_one_iff_norm_sub_one_lt_one (u : ℤ_[p]) : PadicInt.toZMod u = 1 ↔ ‖u - 1‖ < 1 := by
  rw [← sub_eq_zero, ← map_one PadicInt.toZMod, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
theorem kodairaSpencer_ET : W0 → SystemActionOnSecondHomology → SecondHomologyCharacter := by
  intro w _ p _ Y Z W
  have hp : p.Prime := Fact.out
  obtain ⟨η, ec, eh⟩ := exists_hom_h2_iff_eq_one Z
  have h1 (e) : (p : ℤ_[p]) ∣ η e ^ (p - 1) - 1 := by
    rw [← PadicInt.norm_lt_one_iff_dvd, ← toZMod_eq_one_iff_norm_sub_one_lt_one, map_pow]
    exact ZMod.pow_card_sub_one_eq_one (((Group.isUnit e).map η).map PadicInt.toZMod).ne_zero
  choose L l1 l2 l3 using fun e => exp_log w.ex Y.odd (h1 e)
  have ex := (w.ex p ℚ_[p] Y.odd (by simp)).1
  have lm (e f) : L (e * f) = L e + L f := by
    have a := (ex _ _ (norm_coe_le_inv_prime_of_norm_lt_one (l1 (e * f))) (norm_coe_le_inv_prime_of_norm_lt_one ((IsUltrametricDist.norm_add_le_max (L e) (L f)).trans_lt (max_lt (l1 e) (l1 f))))).2.1
    rw [PadicInt.coe_add, (ex _ _ (norm_coe_le_inv_prime_of_norm_lt_one (l1 e)) (norm_coe_le_inv_prime_of_norm_lt_one (l1 f))).2.2 (Commute.all _ _), l2, l2, l2, map_mul, mul_pow, PadicInt.coe_mul, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at a
    exact Subtype.ext a
  have l0 (e) (h : η e = 1) : L e = 0 := by rw [← norm_eq_zero, l3, h]; simp
  have k0 (e) (h : W.π e = 1) : L e = 0 := by
    obtain ⟨q, rfl⟩ : e ∈ Z.j.range := W.rng.2.1 ▸ h
    exact l0 _ ((eh _).1 (by simpa using h2_j_mul q 1 ((eh 1).2 (map_one η))))
  have k1 (e) : L (Function.invFun W.π (W.π e)) = L e := by
    have := lm e (e⁻¹ * Function.invFun W.π (W.π e))
    rwa [mul_inv_cancel_left, k0 (e⁻¹ * _) (by rw [map_mul, Function.invFun_eq (f := W.π) ⟨e, rfl⟩, map_inv, inv_mul_cancel]), add_zero] at this
  refine ⟨fun s => L (Function.invFun W.π s), ⟨W.fin.1, fun s a s' b => ?_, fun ε e0 => ?_⟩, fun e h => (k1 e).trans (l0 e ((eh e).1 h)),
    ⟨⟨(PadicInt.toZMod.toMonoidHom.comp η).ker, ?_⟩, fun e _ m h => (eh e).2 ?_⟩⟩
  · rw [← W.rng.1] at a b
    obtain ⟨e, rfl⟩ := a
    obtain ⟨f, rfl⟩ := b
    simp only [← map_mul, k1, lm]
  · obtain ⟨T, hT⟩ := (isClosed_le (continuous_const (y := ε)) ((ec.pow (p - 1)).sub (continuous_const (y := 1))).norm).isCompact.elim_finite_subcover
      (fun z => {e | W.π e z ≠ z}) (fun z => isLocallyConstant_pi_apply W z {y | y ≠ z}) fun e m => by
        by_contra n
        have : ε ≤ ‖L e‖ := l3 e ▸ m
        rw [k0 e (AlgEquiv.ext fun z => by by_contra k; exact n (Set.mem_iUnion.2 ⟨z, k⟩)), norm_zero] at this
        linarith
    refine ⟨W.S ∪ T, W.fin.1.union T.finite_toSet, fun s a => ?_⟩
    obtain ⟨e, rfl⟩ : s ∈ W.π.range := W.rng.1 ▸ Fx_le_Fx_of_subset Set.subset_union_left a
    by_contra n
    simp only [k1, l3] at n
    obtain ⟨z, m, k⟩ := Set.mem_iUnion₂.1 (hT (not_le.1 n).le)
    exact k (mem_Fx_iff_forall_apply_eq.1 a z (.inr m))
  · have : ((PadicInt.toZMod.toMonoidHom.comp η).ker : Set Z.E) = {e | ‖η e - 1‖ < 1} := Set.ext fun e => toZMod_eq_one_iff_norm_sub_one_lt_one (η e)
    show IsOpen ((PadicInt.toZMod.toMonoidHom.comp η).ker : Set Z.E)
    rw [this]
    exact isOpen_lt (ec.sub continuous_const).norm continuous_const
  · have m : PadicInt.toZMod (η e) = 1 := m
    have a : η e ^ (p - 1) - 1 = 0 := by rw [← norm_eq_zero, ← l3, ← k1, norm_eq_zero]; exact h
    rw [← geom_sum_mul, mul_eq_zero, sub_eq_zero] at a
    refine a.resolve_left fun b => ?_
    have := congrArg PadicInt.toZMod b
    simp [map_sum, m, Nat.cast_sub hp.one_le] at this
end ProPGrothendieck.SurfaceActionWeightCriterion
