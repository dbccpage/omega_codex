import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.HomomorphismForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.BranchPlacesFinite
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.KummerStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.LogarithmicDerivativeAtPoint

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

set_option maxHeartbeats 800000 in
theorem exists_logFormPullbackAt_of_isHom₈_atEveryPrime (hHy : EtaExistsUnique p) (hEta : AbsoluteGrothendieck.GaussFieldAbelConverse.EtaFormProperties) (hFld : EtaBoundByIndex p) (apply_eq_root_pow_mul : kummerFunctionsExistAtEveryPrime p)
    (hOrd : kummerFunctionOrderAtEveryPrime p) (hGal : GaloisTheoryStatementAtEveryPrime p)
    (hPnt : Pnt_Cut_atEveryPrime p) (T : PreAtEveryPrime A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) (m : ℕ) (g : Fin m → T.M V) (hgi : LinearIndependent (Qb p) g)
    (hgs : ∀ z : T.M V,
      z ∈ Submodule.span (Qb p) (Set.range g) ↔ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z))
    (l : X.F → ℤ_[p]) (hl : IsHom p V l) : ∃ a : Fin m → ℂ_[p],
        LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) ![1] (fun v => ![l v]) a (fun i => (g i : T.KK)) ∧
        ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
          O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
          ∑ i, a i * algebraMap (Qb p) ℂ_[p] (placeResidue b (g i)) = GaussFieldAbelConverse.zc p (l ν) := by
  classical
  choose f s hf using apply_eq_root_pow_mul X A T.toPre0AtEveryPrime V hV l hl
  have ho := fun j => hOrd X A T.toPre0AtEveryPrime V hV l hl j (f j) (s j) (hf j).1 (hf j).2.1 (hf j).2.2
  have hl1 : l 1 = 0 := by
    have := hl.2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    exact left_eq_add.1 this
  let S := (branch_places_finite_atEveryPrime T V hV).toFinset
  have hS : ∀ b, b ∈ S ↔ b ∈ deBAtEveryPrime T.toPre0AtEveryPrime V := fun b => Set.Finite.mem_toFinset _
  have hoff : ∀ j, ∀ Q ∉ S, ‖(FunctionFieldAdelesRiemannRoch.ord Q (f j) : Qb p)‖ ≤ ((p : ℝ)⁻¹) ^ j := by
    intro j Q hQ
    obtain ⟨O, hO⟩ := exists_place_comap_fixed_field_eq_atEveryPrime T V Q
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2
    obtain rfl : ν = 1 := by_contra fun h => hQ ((hS Q).2 ⟨O, ν, hO, hν, h⟩)
    have := norm_sub_zc_le_of_toZModPow_eq (ho j Q O 1 hO hν)
    rwa [hl1, map_zero, sub_zero, norm_algebraMap_padicComplex₃] at this
  obtain ⟨W1, ξ1, f1, p1, r1, b1⟩ := logDerivModFiniteDimAtPlaces_liesOverInfty₂ (k := Qb p) (F := T.M V) S
  obtain ⟨W2, ξ2, f2, p2, r2, b2⟩ := logDerivModFiniteDimAtPlaces_placeInInvertedCoord_zero (k := Qb p) (F := T.M V) S
  have hW : W1 ⊓ W2 ≤ Submodule.span (Qb p) (Set.range g) := by
    intro z hz
    refine (hgs z).2 fun b O ν hO hν => ?_
    have hb : ν = 1 → b ∉ S := fun h hb => gen_ne_one_of_mem_branch_places₂_atEveryPrime hGal hV ((hS b).1 hb) hO hν h
    by_cases hI : LiesOverInfty b
    · have := p2 z hz.2 b fun h => not_liesOverInfty_of_placeInInvertedCoord₂ 0 b h hI
      exact ⟨this.1, fun h => this.2 (hb h)⟩
    · have := p1 z hz.1 b hI
      exact ⟨this.1, fun h => this.2 (hb h)⟩
  have hsl : ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) →
      isSemilinearOverExtension (Qb p) ℂ_[p] (io.comp (algebraMap (T.M V) T.KK)).toAddMonoidHom := by
    intro n G io hs c z
    show io (algebraMap (T.M V) T.KK (c • z)) = G.io _ * io _
    rw [Algebra.smul_def, map_mul, map_mul, ← hs]
    rfl
  obtain ⟨n0, G0, io0, q0, L0, x0, F0, hL0, D0, hs0, hx0, hxL0, hD0, hEv0⟩ := (hPnt X A T.toPre0AtEveryPrime).1 V hV
  obtain ⟨hi0, h0⟩ := (hPnt X A T.toPre0AtEveryPrime).2 n0 G0 io0 hs0 hx0
  obtain ⟨k0, hk0⟩ := (h0 L0 x0 F0 hL0 D0 hxL0 hD0).1
  have t0 := ((gHom_and_tendsto_logDeriv_at_point₂_atEveryPrime hHy hFld hEta hPnt T.toPre0AtEveryPrime V l hl f s hf n0 G0 io0 q0 L0 x0 F0 hL0 D0 hs0 hx0 hxL0 hD0
    hEv0).2 k0).div_const (D0 k0 (io0 T.x))
  simp only [mul_div_cancel_right₀ _ hk0] at t0
  have t1 := t0.sub (norm_logDeriv_sub_le_of_norm_ord_le G0 (io0.comp (algebraMap (T.M V) T.KK)) hs0 hx0 S ξ1 b1 f (fun j => (hf j).1) hoff)
  have t2 := t0.sub (norm_logDeriv_sub_le_of_norm_ord_le G0 (io0.comp (algebraMap (T.M V) T.KK)) hs0 hx0 S ξ2 b2 f (fun j => (hf j).1) hoff)
  obtain ⟨a, ha⟩ := @isSemilinearOverExtension_tendsto_common_limit (Qb p) ℂ_[p] (T.M V) _ _ _ _ _ _ G0.CC _ (gaussFieldNormedSpace G0) _ (hsl n0 G0 io0 hs0)
    (fun n c y hy h => hi0 n c (fun i => (y i : T.KK))
      (hy.map' ((T.M V).val.toLinearMap.restrictScalars (Qb p)) (LinearMap.ker_eq_bot.2 Subtype.val_injective)) h)
    W1 W2 f1 f2 m g hgi hW (fun j => ξ1 (f j)) (fun j => ξ2 (f j)) (fun j => (r1 _ (hf j).1).1)
    (fun j => (r2 _ (hf j).1).1) _ (t1.congr fun j => sub_sub_cancel _ _) (t2.congr fun j => sub_sub_cancel _ _)
  refine ⟨a, fun n G io q L x1 F hL D hs hx hxL hD hEv => ?_, fun b O ν hO hν => ?_⟩
  · obtain ⟨h1, h2⟩ := gHom_and_tendsto_logDeriv_at_point₂_atEveryPrime hHy hFld hEta hPnt T.toPre0AtEveryPrime V l hl f s hf n G io q L x1 F hL D hs hx hxL hD hEv
    refine ⟨h1, fun k => ?_⟩
    have u1 := (norm_logDeriv_sub_le_of_norm_ord_le G (io.comp (algebraMap (T.M V) T.KK)) hs hx S ξ1 b1 f (fun j => (hf j).1) hoff).add
      (@ha G.CC _ (gaussFieldNormedSpace G) _ (hsl n G io hs)).1
    have u2 := tendsto_nhds_unique (h2 k) ((u1.congr fun j => sub_add_cancel _ _).mul_const (D k (io T.x)))
    rw [zero_add] at u2
    unfold GaussField₂.frm
    rw [Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul]
    exact u2
  · by_cases hb : b ∈ S
    · have v : Tendsto (fun j => algebraMap (Qb p) ℂ_[p] (FunctionFieldAdelesRiemannRoch.ord b (f j) : Qb p)) atTop (𝓝 (GaussFieldAbelConverse.zc p (l ν))) :=
        tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun j => norm_sub_zc_le_of_toZModPow_eq (ho j b O ν hO hν)) tendsto_prime_inv_pow_zero)
      obtain ⟨w1, w2⟩ := ha ℂ_[p] (padicComplexResidue b) (isSemilinearOverExtension_padicComplexResidue₂ b)
      by_cases hI : LiesOverInfty b
      · exact tendsto_nhds_unique w2 (v.congr fun j =>
          congrArg (algebraMap (Qb p) ℂ_[p]) ((r2 _ (hf j).1).2 b hb fun h => not_liesOverInfty_of_placeInInvertedCoord₂ 0 b h hI).symm)
      · exact tendsto_nhds_unique w1 (v.congr fun j => congrArg (algebraMap (Qb p) ℂ_[p]) ((r1 _ (hf j).1).2 b hb hI).symm)
    · obtain rfl : ν = 1 := by_contra fun h => hb ((hS b).2 ⟨O, ν, hO, hν, h⟩)
      rw [hl1, map_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dlog_resF_eq_zero_of_isRegularAt b ((FunctionFieldAdelesRiemannRoch.regular_iff b _).2
        (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩) b O 1 hO hν).2 rfl)), map_zero, mul_zero]

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
