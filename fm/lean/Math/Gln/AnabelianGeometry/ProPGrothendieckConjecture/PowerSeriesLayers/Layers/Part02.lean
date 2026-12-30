import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.Part01

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (SurfacePowerSeriesRing IsUniversalSurfaceCharacter IsSurfaceFoxVector ContinuousTwistedCocycles ActsIrreduciblyOnLayer cs IsSurfaceCohomologyMatrix HomologyTrivialStabilizer₂ symplecticRow mu_eq_symplecticRow_dotProduct)
open scoped MvPowerSeries.WithPiTopology
open ProPGrothendieck.IR (onePlusXMulPderiv)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} (c : IsOpenCharacteristicSubgroup O) (L : LayerMatrixData p O)
include c
theorem dt (k) {J t δ} (j : IsSurfaceCohomologyMatrix L.x L.χ (rt c k) J t δ) : (L.ρ k⁻¹).1.det = ge p _ δ := by
  obtain ⟨j1, -, m, m1, m2, -, m4⟩ := j
  obtain ⟨π, s, z, a, tt⟩ := IR.middle_homology_trace_det (ge p L.h ∘ X) ⟨.inl ⟨0, zero_lt_two.trans_le L.uv.2.1.1⟩, (gn (xn _)).isUnit⟩
  have jx : J.map (ge p _) *ᵥ (ge p _ ∘ X) = ge p _ ∘ X := funext fun i => by
    have := j1 i _ (.id _) continuous_id (fun y => L.χ y - 1) (IR.character_sub_one_mem_Zc L.uv.2.2.1)
    simp only [character_rt_eq c L.uv, L.uv.2.2.2, add_sub_cancel_left, RingHom.id_apply] at this
    rw [← RingHom.map_mulVec]
    exact congrArg (ge p _) this.symm
  obtain ⟨M, hM⟩ := a (.id _) _ jx
  have d := (tt _ _ M jx (IR.s1_mu _ m2) hM).2
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← m4, map_mul, mul_right_inj' (gn (by rintro rfl; simp at m1))] at d
  have b : ∀ w, mu (ge p _ ∘ X) w = 0 → (LinearMap.toMatrix' π * L.Φ.s) *ᵥ L.Φ.π *ᵥ w = π w := fun w o => by
    obtain ⟨t, e⟩ := (L.Φ.bas.2.2 w).1 o
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, eq_sub_of_add_eq e.symm, map_sub, map_smul, z, smul_zero, sub_zero]
  have u := (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun v => let ⟨w, o, e⟩ := s v; ⟨_, (b w o).trans e⟩)
  have := congrArg det (Matrix.ext_of_mulVec_single (M := LinearMap.toMatrix' π * L.Φ.s * (L.Φ.π * J.map (ge p _) * L.Φ.s)) (N := Mᵀ * (LinearMap.toMatrix' π * L.Φ.s)) fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (L.Φ.π * _), ← mulVec_mulVec _ L.Φ.π, b _ (by rw [IR.s1_mu _ m2, so, mul_zero]), ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, mulVec_transpose]
    exact hM _ (so _ _))
  rw [det_mul, det_mul Mᵀ, det_transpose, mul_comm, mul_left_inj' u.ne_zero] at this
  rw [L.mat k (fun i => rt c k (L.x i)) J fun i => ⟨rfl, j1 i⟩, this, d]
theorem exists_semilinear_conj_layer_rep (τ : ContinuousMulAut Y) {G : RingAut (SurfacePowerSeriesRing p L.h)} (cg : Continuous G) (cg' : Continuous G.symm) (g : ∀ y, G (L.χ y) = L.χ (rs c τ y)) : ∃ (γ : RingAut (LayerCoefficientField p L.h)) (S : GL _ (LayerCoefficientField p L.h)), (∀ a, γ (ge p _ a) = ge p _ (G a)) ∧
    ∀ k k' : HomologyTrivialAutomorphisms p O, k'.1 = τ.1 * k.1 * τ.1⁻¹ → S.1 * (L.ρ k⁻¹).1.map γ * (S⁻¹).1 = (L.ρ k'⁻¹).1 := by
  have u := L.uv
  choose α a1 a2 using (fx c u).1
  have g' : ∀ y, G (L.χ (rs c τ⁻¹ y)) = L.χ y := fun y => by rw [g, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  let γ : RingAut (LayerCoefficientField p L.h) := IsFractionRing.ringEquivOfRingEquiv G
  have e : ∀ a, γ (ge p _ a) = ge p _ (G a) := IsFractionRing.ringEquivOfRingEquiv_algebraMap G
  obtain ⟨S, pa⟩ : ∃ S : Matrix _ _ _, ∀ z ∈ ContinuousTwistedCocycles L.χ, S *ᵥ (γ ∘ pc L.Φ L.x z) = pc L.Φ L.x (G ∘ z ∘ rs c τ⁻¹) :=
    ⟨_, fun z w => cocycle_class_semilinear_action c u L.Φ (γ := G.toRingHom) (τ := γ.toRingHom) e (J := of fun i => α (rs c τ⁻¹ (L.x i))) (fun _ => a1 _) g' w⟩
  obtain ⟨S, rfl⟩ : IsUnit S := vecMul_injective_iff_isUnit.1 fun v v' e => congrFun (matrix_eq_of_mulVec_pc_eq c u L.Φ (.refl _) (M := of fun _ : Unit => v) (M' := of fun _ => v') fun z w => funext fun _ => by
    have := pa _ (IR.tt_ac (σ := G.symm.toRingHom) (continuous_rs₃ c τ) (map_mul _) cg' (fun y => G.symm_apply_eq.2 (g y).symm) w)
    rw [show G ∘ (G.symm.toRingHom ∘ z ∘ rs c τ) ∘ rs c τ⁻¹ = z from funext fun y => by simp] at this
    show v ⬝ᵥ pc L.Φ L.x _ = v' ⬝ᵥ pc L.Φ L.x _
    rw [← this, dotProduct_mulVec, dotProduct_mulVec]
    exact congrArg (· ⬝ᵥ _) e) ()
  refine ⟨γ, S, e, fun k k' e => ?_⟩
  rw [Units.mul_inv_eq_iff_eq_mul]
  refine matrix_eq_of_mulVec_pc_eq c u L.Φ γ fun z w => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, pa z w, show _ *ᵥ pc _ _ (G ∘ z ∘ _) = _ from act c L k' (IR.tt_ac (σ := G.toRingHom) (continuous_rs₃ c _) (map_mul _) cg g' w),
    show (L.ρ k⁻¹).1.map γ *ᵥ (γ ∘ pc L.Φ L.x z) = γ ∘ ((L.ρ k⁻¹).1 *ᵥ pc L.Φ L.x z) from funext fun i => (RingHom.map_mulVec γ.toRingHom _ _ i).symm, act c L k w, pa _ (comp_rt_mem_zc c u _ (ev := .id _) w)]
  refine congrArg (pc L.Φ L.x) (funext fun y => congrArg (G ∘ z) (Subtype.ext ?_))
  show k.1 (τ.1⁻¹ y) = τ.1⁻¹ (k'.1 y)
  rw [e, ← MulAut.mul_apply, ← MulAut.mul_apply]
  congr 1
  group
omit c L in
theorem _root_.ProPGrothendieck.PowerSeriesLayers.layer_statement_of_proSigmaHomLevels (le : LayerMatrixDataExists) (kl : IR.SurfaceDirectionsInSeriesRing) (t2 : IR.T2) (t3 : IR.T3) : FT := by
  intro p _ Y G g O n c ph ir cn H
  lift n to ContinuousMulAut Y using cn
  obtain ⟨L⟩ := le p Y O c
  have u := L.uv
  obtain ⟨Γ, hΓ⟩ := exists_continuous_substitution_action u c
  obtain ⟨μ, mc, ma, mx, dχ, -, hμ⟩ := co_ex u c
  obtain ⟨m, m0, hm⟩ := xn_one u c n
  obtain ⟨γ, S, e, hS⟩ := exists_semilinear_conj_layer_rep c L n (hΓ n).1 (by have := (hΓ n⁻¹).1; rwa [map_inv] at this) (hΓ n).2
  let A : ContinuousMulAut Y → Matrix _ _ ℤ_[p] := fun s => (of fun j => μ (rs c s (L.x j)))ᵀ
  have Ap : ∀ j : ℕ, A (n ^ j) = A n ^ j := fun j => by
    induction j with
    | zero => exact (congrArg transpose mx).trans transpose_one
    | succ j ih =>
      rw [pow_succ' (A n), ← ih, pow_succ', ← transpose_mul]
      exact Matrix.ext fun i l => hμ _ (.id _) (fun y => μ (rs c n y) i) continuous_id ((mc i).comp (continuous_rs₃ c n)) (fun u v => by simp [ma]) (rs c (n ^ j) (L.x l))
  let T := toLin' ((A n).map (zC p))
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨fun j => LinearMap.eqLocus (T ^ (m * p ^ j)) 1, monotone_nat_of_le_succ fun j v (w : _ = v) => by
    show _ = v
    rw [pow_succ, ← mul_assoc, pow_mul, Module.End.pow_apply]
    exact Function.iterate_fixed w p⟩
  have tA : ∀ j v, (T ^ j) v = (A (n ^ j)).map (zC p) *ᵥ v := fun j v => by rw [← toLin'_pow, ← Matrix.map_pow, Ap, toLin'_apply]
  have key : ∀ f, Γ n f = f → ∀ i, ∑ l, C (A (n ^ (m * p ^ N)) i l - μ (L.x l) i) * onePlusXMulPderiv l f = 0 := fun f w i => IR.eq_zero_of_finiteOrderPoint_vanishing fun ev ⟨ce, j, t⟩ => by
    have t : IsPointOfLevel₂ (N + j) ev := ⟨ce, fun i => by rw [pow_add, mul_comm, pow_mul, t, one_pow]⟩
    have fix : ∀ f, ev (Γ (n ^ (m * p ^ (N + j))) f) = ev f := DFunLike.congr_fun (IR.continuous_eval_mvPowerSeries_ext (e := ev.comp (Γ _).toRingHom) (ce.comp (hΓ _).1) ce fun i => by
      have : ev (L.χ _) = ev (L.χ _) := xn_pow c _ hm _ _ (xn_ev u t) (L.x i)
      rw [← pow_mul, ← (hΓ _).2, u.2.2.2] at this
      simpa [-map_pow] using this)
    have : (T ^ (m * p ^ N)) _ = _ := (hN _ (N.le_add_right j)).ge (show (T ^ (m * p ^ (N + j))) (fun l => ev (onePlusXMulPderiv l f)) = _ from (tA _ _).trans (funext fun i => by
      have := congrArg ev (IR.onePlusXMulPderiv_chain_rule (σ := (Γ (n ^ (m * p ^ (N + j)))).toRingHom) (hΓ _).1 i (fun l => C (A (n ^ (m * p ^ (N + j))) i l)) (fun l => by
        rw [← u.2.2.2]; exact (congrArg _ ((hΓ _).2 _)).trans ((dχ _ _).trans (congrArg _ ((hΓ _).2 _).symm))) f)
      rw [show (Γ (n ^ (m * p ^ (N + j)))).toRingHom f = f from by rw [map_pow]; exact (MulAction.stabilizer (RingAut (SurfacePowerSeriesRing p L.h)) f).pow_mem (x := Γ n) w _, map_sum] at this
      exact (Finset.sum_congr rfl fun l _ => by rw [map_mul, IR.continuous_ringHom_apply_C ce]; exact congrArg _ (fix _).symm).trans this.symm))
    rw [tA] at this
    have x1 : ∀ l, μ (L.x l) i = (1 : Matrix _ _ ℤ_[p]) l i := fun l => congrFun₂ mx l i
    simp only [map_sum, map_mul ev, IR.continuous_ringHom_apply_C ce, map_sub, sub_mul, Finset.sum_sub_distrib, x1, one_apply, apply_ite (zC p), map_one, map_zero, boole_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact sub_eq_zero.2 (congrFun this i)
  have z : ∀ i y, μ (rs c (n ^ (m * p ^ N)) y) i = μ y i := fun i y => by
    obtain ⟨l, l1, l2⟩ := IR.exists_extension_of_continuous_additive₂ c.1 (f := fun y => zC p (μ (rs c (n ^ (m * p ^ N)) y) i - μ y i)) (IR.continuous_padicInt_to_padicComplex₂.comp (((mc i).comp (continuous_rs₃ c _)).sub (mc i))) fun a b => by
      rw [map_mul, ma, ma, ← map_add]; exact congrArg _ (add_sub_add_comm _ _ _ _)
    have := layer_property_of_ac t3 g c c le_rfl u ir (layer_property_of_ac t2 g c c le_rfl u ir ph) l l1 ((layer_property_of_as kl _ (le_inf (inner_le_and_le_continuousMulAut g).1 inner_le_homologyTrivialAutomorphisms_top) inf_le_right O _ _ _ c u (L.x i) l (by simpa [u.2.2.2] using xn i)
      (by rwa [Set.indicator_eq_self.2 fun y => not_imp_comm.1 (l1.2.1 y)])).2.1.2 fun k w J t δ f d j e' => by
        obtain ⟨k, w', rfl⟩ := exists_homologyTrivial_eq_restrict c u (inf_le_left.trans (inner_le_and_le_continuousMulAut g).2) w
        obtain ⟨s, hs⟩ := squareMatrixCondition_of_isScalarOnTwistedCohomology c L (⟨_, conj_mem_homologyTrivialAutomorphisms c n.2 k.2⟩ * k⁻¹) (H _ ⟨w'.1, k.2⟩)
        rw [_root_.mul_inv_rev, inv_inv, map_mul, Units.val_mul, ← hS k _ rfl, ← Units.eq_inv_mul_iff_mul_eq, ← map_inv, mul_smul_comm, mul_one] at hs
        have a := congrArg trace hs
        have b := congrArg det hs
        rw [trace_units_conj, ← AddMonoidHom.map_trace, trace_smul, tr c L k j, e] at a
        rw [det_units_conj, show ((L.ρ k⁻¹).1.map γ).det = γ _ from (γ.toRingHom.map_det _).symm, det_smul, dt c L k j, e, Fintype.card_fin] at b
        have := congrArg (fun f => zC p (coeff d f)) (key f (mul_right_cancel₀ ((IR.isUnit_of_isSurfaceCohomologyMatrix j).map (Γ n)).ne_zero (gi (by
          rw [← map_mul, e', map_pow, map_pow, a, map_mul, b, mul_left_comm, ← map_mul, e', map_pow, smul_eq_mul, mul_pow]))) i)
        simp only [map_sum, coeff_C_mul, IR.kl_co, map_mul (zC p), map_zero] at this
        exact (Finset.sum_congr rfl fun a _ => congrArg (· * _) (l2 _)).trans this)
    exact sub_eq_zero.1 (IR.padicInt_to_padicComplex_injective ((l2 y).symm.trans ((congrFun this _).trans (map_zero _).symm)))
  refine ⟨m * p ^ N, mul_ne_zero m0 (pow_pos (Fact.out : p.Prime).pos N).ne', mem_homologyTrivialAutomorphisms_iff.2 ⟨(n ^ (m * p ^ N)).2, fun l o => funext fun y => ?_⟩⟩
  by_cases w : y ∈ O
  · have := hμ _ (zC p) (fun y => l y) IR.continuous_padicInt_to_padicComplex₂ (o.1.comp continuous_subtype_val) fun a b => o.2.2 _ a.2 _ b.2
    exact (this (rs c (n ^ (m * p ^ N)) ⟨y, w⟩)).trans ((Finset.sum_congr rfl fun i _ => by rw [z]).trans (this ⟨y, w⟩).symm)
  · rw [o.2.1 y w]; exact (hom_comp_continuousMulAut c (n ^ (m * p ^ N)) o).2.1 y w
end ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
