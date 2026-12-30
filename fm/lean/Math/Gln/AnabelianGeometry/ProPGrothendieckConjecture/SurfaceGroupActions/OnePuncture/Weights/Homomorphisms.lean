import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WeightDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.EigenvalueSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.WeightEigenfunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.UniformNeighbourhoods

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open ProPGrothendieck.SurfaceGroupOuterActions.C
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (padicInertiaSubgroup p)} (o : IsOpen (H : Set (padicInertiaSubgroup p)))
include o
theorem exists_isRigidFamily_of_section {Γ E : Type} [Group Γ] [TopologicalSpace Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {r} {B : Subgroup Γ} {In} {X : SurfaceGroupOuterActions.Fr p} {pr : E →* X.E} {π rb}
    (D : isFrameBelow r B In pr π rb) {s : H →* X.E} (c : Continuous s) (hs : ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B) : ∃ Θ, SurfaceGroupOuterActions.IsInertiaSectionWithSenOperators s Θ ∧ SurfaceGroupOuterActions.IsRigidFamily₂ Θ := by
  obtain ⟨Θ, a, b⟩ := se_holds₂ p H X.odd o
  have x : ∀ t, X.χ (s t) = cH t := fun t => by rw [D.chi, (hs t).1]; rfl
  refine ⟨fun ι _ _ ρ => Θ ι (ρ.comp s), ⟨o, c, x, ⟨fun ρ e => a.1 _ fun t => by rw [← x, ← e]; rfl, fun ι κ _ _ _ _ ρ ρ' u v => ⟨fun A e => (a.2 ι κ _ _ (u.comp c) (v.comp c)).1 A
    (c.tendsto' 1 1 (map_one _) e), fun r e => (a.2 ι κ _ _ (u.comp c) (v.comp c)).2 _ fun t => e _⟩⟩, fun ι _ _ ρ u => ((b ι _ (u.comp c)).1 _).2 rfl⟩, fun ι _ _ ρ Φ h l y m => ?_⟩
  obtain ⟨T, t1, -, t3⟩ := eval_eq_of_isHiggsFieldIndependent D h
  obtain rfl := ((b ι _ (h.1.comp c)).1 _).1 (isSenOperator_comp_section D h c hs t1)
  obtain ⟨e, rfl⟩ := D.sj y
  refine t3 (π e) _ ?_ Φ l
  obtain ⟨P, t1⟩ := t1
  let u : GL ι ℂ_[p] := ((algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ).toHomUnits (pr e)
  refine ⟨u * P, ?_⟩
  filter_upwards [Continuous.tendsto' (f := fun y => e⁻¹ * y * e) (by fun_prop) 1 1 (by simp) t1] with y k k' l l1 l2
  have r1 : r (π (e⁻¹ * y * e)) = r (π y) := by simp [← D.cm e, D.geo _ m]
  have := k (by simpa using k') l l1
  simp only [Function.comp, r1] at this l2 ⊢
  have f := exp_conj_mul_eq_mul_exp u (zC p l • Θ ι (ρ.comp s))
  rw [mul_smul_comm, smul_mul_assoc] at f
  rw [Units.val_mul, ← mul_assoc]
  erw [f, map_smul_bc_mul]
  rw [mul_assoc, ← this l2, ← mul_assoc, ← mul_assoc]
  congr 1
  change _ = bc (ρ (pr e)) * _
  simp [bc, ← Matrix.map_mul, ← map_mul, mul_assoc]
theorem senOperator_mul_self_eq_neg {X : Fr p} {s : H →* X.E} (cs : Continuous s) (h1 : FreeProPHodgeTateWeights.openSubgroupHomologyHodgeTate p H X.Q (X.κ.comp s)) (h2 : CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p (X.κ.comp s)) {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {O : Subgroup X.Q} (hT : TransformsBy₂ ρ φ) (oO : IsOpen (O : Set X.Q)) (inj : Function.Injective (cb φ)) (hb : ∀ f, (∃ c, f = cb φ c) ↔ IsZeroExtendedHom O f)
    {A} (sn : IsSenOperator (ρ.comp s) A) : A * A = -A := by
  obtain ⟨H', o', l', kp, h1⟩ := h1 O oO
  refine toLin'.injective (LinearMap.ext fun c => show c ∈ LinearMap.eqLocus _ _ from ?_)
  have hc := (hb _).mp ⟨c, rfl⟩
  obtain ⟨n, a, ψ, k, he, e⟩ := h1 (fun u => cb φ c u) ⟨hc.1.comp continuous_subtype_val, fun u v => hc.2.2 _ u.2 _ v.2⟩
  choose F hF eF using fun i => exists_isZeroExtendedHom_restrict O O oO le_rfl (ψ i) (he i).1.1 (he i).1.2
  choose u hu using fun i => (hb _).mpr (hF i)
  obtain rfl : ψ = fun i (v : O) => F i v := funext₂ fun i v => (eF i v v.2).symm
  have z : ∀ x y, (∀ v : O, K.ntL φ x v = K.ntL φ y v) → x = y := fun x y h => inj (funext fun q => by
    by_cases m : q ∈ O
    exacts [h ⟨q, m⟩, (((hb _).1 ⟨x, rfl⟩).2.1 q m).trans (((hb _).1 ⟨y, rfl⟩).2.1 q m).symm])
  rw [z c (∑ i, a i • u i) fun v => (congrFun e v).trans (by simp only [map_sum, map_smul, Finset.sum_apply, hu]; rfl)]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  by_cases h0 : u i = 0
  · rw [h0]; exact zero_mem _
  have hk := h2 O H' (k i) _ oO o' l' (fun h => h0 (z _ _ fun v => by rw [map_zero]; exact (congrFun (hu i) v).symm.trans (congrFun h v))) (he i)
  have w := senEigenvectors_of_senTheoryOnInertia se_holds₂ p H ι (ρ.comp s) A (-k i) (u i) X.odd o (hT.1.comp cs) sn (by
    filter_upwards [(o'.preimage continuous_subtype_val).mem_nhds H'.one_mem] with t ht
    refine z _ _ fun q => ?_
    rw [map_smul]
    refine (K.combination_rep_mulVec_apply hT _ _ q).trans (.trans ?_ (congrFun (hu i ▸ (K.sa_eq_cyclotomic_zpow_smul s O H' (k i) (F i) (hF i) kp).mp (he i) t ht :) q))
    have : ∀ a, galoisExtendCompletion t.1.1 (algebraMap ℚ_[p] ℂ_[p] a) = algebraMap ℚ_[p] ℂ_[p] a := padicAbsGalois_smul_algebraMap t.1.1
    change K.cb φ (fun j => galoisExtendCompletion t.1.1 _) _ = galoisExtendCompletion t.1.1 _
    simp only [K.cb, map_sum, Algebra.smul_def, map_mul, this])
  change (A * A) *ᵥ _ = (-A) *ᵥ _
  rw [← mulVec_mulVec, neg_mulVec, w, mulVec_smul, w]
  rcases hk with h | h <;> simp [h]
omit o
theorem weightsFromThreeFrames_of_weightsFromOperators (ha : LayerCohomologyBasis) (pt : SectionOperators) (ww : WW) (zw : WeightsFromOperators) : WeightsFromThreeFrames := by
  intro p _ X M Γ E E₁ _ _ _ _ _ _ _ _ _ _ r B In ι π s₁ s₂ s₃ r₁ r₂ r₃ D₁ D₂ D₃ e₂ e₃
  obtain ⟨⟨H, s, o, c, hs⟩, a⟩ := pt p X Γ E₁ r B In s₁ _ r₁ D₁
  obtain ⟨Θ, a1, a2, -⟩ := a H s o c hs
  have k : ∀ {G : Type} [Group G] (f : X.E →* G) (s' : E →* G) (r' : G →* _), f.comp s₁ = s'.comp ι → (∀ e, r' (s' e) = r (π e)) → ∀ t, r' (f.comp s t) = t ∧ ∃ e, s' e = f.comp s t ∧ π e ∈ B :=
    fun f s' r' u v t => by
      obtain ⟨x, e, y, z⟩ := hs t
      have w : s' (ι e) = f.comp s t := (DFunLike.congr_fun u e).symm.trans (congrArg f y)
      exact ⟨by rw [← w, v, ← x, ← y]; exact (D₁.2.2.2.2.2.2.1 e).symm, _, w, z⟩
  obtain ⟨Θ', b1, b2, b3⟩ := (pt p _ Γ E r B In s₂ _ r₂ D₂).2 H _ o (M.con.2.2.2.2.comp c) (k _ _ _ e₂ D₂.2.2.2.2.2.2.1)
  obtain ⟨Ξ, c1, c2⟩ := exists_isRigidFamily_of_section o D₃ (M.con.2.2.1.comp c) (k _ _ _ e₃ D₃.cm)
  obtain ⟨w1, w2⟩ := ww p X M H s Θ Θ' Ξ a1 a2 b1 b2 c1 c2
  refine zw p _ _ M.auxiliaryFullCondition.1 E s₂ _ _ Θ' D₂.2.1 (fun n _ _ ρ φ O tf hm => ?_) b3
  obtain ⟨-, i, g, -⟩ := ha.2 p _ n ρ φ O tf hm
  have cf := M.con.2.2.2.1
  refine senOperator_mul_self_eq_neg o c w1 w2 (ρ := ρ.comp M.φ) (φ := fun i => φ i ∘ M.f) (O := O.comap M.f.toMonoidHom) ⟨tf.1.comp M.con.2.2.2.2, fun i => ⟨(tf.2 i).1.comp cf, fun e y => by
    simpa only [Function.comp, MonoidHom.comp_apply, M.auxiliaryFullCondition.2.1, map_inv M.φ] using (tf.2 i).2 (M.φ e) _⟩⟩ (hm.1.preimage cf)
    (fun x y h => i (M.f.surjective.right_cancellable.1 h)) (fun f => ?_) (b1.2.2.2.2 n ρ tf.1)
  obtain ⟨f, rfl⟩ : ∃ f' : M.B.F, f' ∘ M.f = f := ⟨f ∘ M.f.symm, by ext; simp⟩
  refine (exists_congr fun x => M.f.surjective.right_cancellable).trans ((g f).trans (and_congr (cf.isClosedMap.isQuotientMap cf M.f.surjective).continuous_iff (and_congr M.f.surjective.forall ?_)))
  simp only [M.f.surjective.forall, Function.comp, map_mul]; rfl
end ProPGrothendieck.SurfaceGroupOuterActions.K
