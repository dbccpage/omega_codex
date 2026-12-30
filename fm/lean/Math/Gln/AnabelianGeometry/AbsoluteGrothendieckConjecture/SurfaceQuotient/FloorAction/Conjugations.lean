import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.Chains

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.UniformWeightSurfaceGroups MvPowerSeries Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {W : Subgroup F}
  {L : SurfaceTowerFloor p ρ W}

theorem ac_push_cont {h : ℕ} (M : Matrix (Fin h) (Fin h) ℤ_[p]) : Continuous (DeterminantFactorization.push p M) :=
  ac_cont_S _ fun I => continuousOn_univ.1 ((DeterminantFactorization.substitutionJointContinuity_holds p (padicIntMvPowerSeries p h) Set.univ h h).1 (fun _ => M) (fun f => f)
    (fun _ _ => continuousOn_const) (fun J => (WithPiTopology.continuous_coeff ℤ_[p] J).continuousOn) I)

theorem ac_inv_eq {h : ℕ} (f : padicIntMvPowerSeries p h) :
    UniformWeightSurfaceGroups.inv p h f = DeterminantFactorization.push p (-1 : Matrix (Fin h) (Fin h) ℤ_[p]) f := by
  unfold UniformWeightSurfaceGroups.inv
  congr 1
  funext i j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem ac_iota (h : ℕ) : ∃ ι : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h, (∀ a, ι a = UniformWeightSurfaceGroups.inv p h a) ∧
    (∀ a : Fin h → ℤ_[p], ι (th p a) = th p (-a)) ∧ Continuous ι ∧ ∀ a, ι (ι a) = a := by
  obtain ⟨⟨R, hR⟩, h2, h3, -⟩ := (DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (-1 : Matrix (Fin h) (Fin h) ℤ_[p])
  have hi : ∀ a, R (R a) = a := fun a => by
    rw [hR, hR, h3, neg_mul_neg, one_mul, (DeterminantFactorization.groupRingSubstitutionRules_holds p).1]
  refine ⟨⟨⟨R, R, hi, hi⟩, map_mul R, map_add R⟩, fun a => (hR a).trans (ac_inv_eq a).symm, fun a => ?_, ?_, hi⟩
  · refine (hR _).trans ((h2 a).trans ?_)
    rw [Matrix.vecMul_neg, Matrix.vecMul_one]; rfl
  · exact (ac_push_cont _).congr fun a => (hR a).symm

theorem mem_of_isClosed_of_single_mem {h : ℕ} (H : AddSubgroup (Fin h → ℤ_[p])) (hH : IsClosed (H : Set (Fin h → ℤ_[p])))
    (he : ∀ i, Pi.single i 1 ∈ H) (b : Fin h → ℤ_[p]) : b ∈ H := by
  rw [pi_eq_sum_univ' b]
  refine H.sum_mem fun i _ => ?_
  refine PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => a • (Pi.single i 1 : Fin h → ℤ_[p]) ∈ H)
    (b i) (hH.preimage (continuous_id.smul continuous_const)) fun n => ?_
  rw [Nat.cast_smul_eq_nsmul]
  exact H.nsmul_mem (he i) n

def conjAutOfNormalising {V : Subgroup F} (hn : ∀ v ∈ V, ∀ y ∈ W, v * y * v⁻¹ ∈ W) (v : V) : MulAut W where
  toFun y := ⟨v * y * (v : F)⁻¹, hn v v.2 y y.2⟩
  invFun y := ⟨(v : F)⁻¹ * y * (v : F)⁻¹⁻¹, hn _ (V.inv_mem v.2) y y.2⟩
  left_inv y := Subtype.ext (by simp [mul_assoc])
  right_inv y := Subtype.ext (by simp [mul_assoc])
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

theorem coe_conjAutOfNormalising {V : Subgroup F} (hn : ∀ v ∈ V, ∀ y ∈ W, v * y * v⁻¹ ∈ W) (v : V) (y : W) :
    (conjAutOfNormalising hn v y : F) = v * y * (v : F)⁻¹ := rfl

theorem continuous_conjAutOfNormalising {V : Subgroup F} (hn : ∀ v ∈ V, ∀ y ∈ W, v * y * v⁻¹ ∈ W) (v : V) :
    Continuous (conjAutOfNormalising hn v) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem ac_mat (hy : FloorHypotheses L) (e : MulAut W) (he : Continuous e) (hk : ∀ y : W, L.ab y = 0 → L.ab (e y) = 0) :
    ∃ M : Matrix (Fin L.h) (Fin L.h) ℤ_[p], ∀ y : W, L.ab (e y) = L.ab y ᵥ* M := by
  have := ac_cpt hy.op
  choose x hx ex using fun i : Fin L.h => L.onto (Pi.single i 1)
  let M : Matrix (Fin L.h) (Fin L.h) ℤ_[p] := Matrix.of fun i => L.ab (e ⟨x i, hx i⟩)
  let H : AddSubgroup (Fin L.h → ℤ_[p]) :=
    { carrier := (fun y : W => L.ab y) '' {y : W | L.ab (e y) = L.ab y ᵥ* M}
      zero_mem' := ⟨1, by simp [ac_ab_one], ac_ab_one L⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        refine ⟨a * b, ?_, ac_ab_mul L a b⟩
        show L.ab (e (a * b) : W) = L.ab ((a : F) * b) ᵥ* M
        rw [map_mul, Subgroup.coe_mul, ac_ab_mul, ac_ab_mul, Matrix.add_vecMul, ha, hb]
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨a⁻¹, ?_, ac_ab_inv L a⟩
        show L.ab (e a⁻¹ : W) = L.ab ((a : F)⁻¹) ᵥ* M
        rw [map_inv, Subgroup.coe_inv, ac_ab_inv, ac_ab_inv, Matrix.neg_vecMul, ha] }
  have hH : IsClosed (H : Set (Fin L.h → ℤ_[p])) :=
    ((isClosed_eq ((ac_abc L).comp he) ((ac_abc L).matrix_vecMul continuous_const)).isCompact.image
      (ac_abc L)).isClosed
  refine ⟨M, fun y => ?_⟩
  obtain ⟨a, ha, ea⟩ := mem_of_isClosed_of_single_mem H hH (fun i => ⟨⟨x i, hx i⟩, by
    show L.ab _ = L.ab (x i) ᵥ* M
    rw [ex, Matrix.single_one_vecMul]; rfl, ex i⟩) (L.ab y)
  have h0 := hk (a⁻¹ * y) (by
    rw [Subgroup.coe_mul, ac_ab_mul, Subgroup.coe_inv, ac_ab_inv, show L.ab a = L.ab y from ea, neg_add_cancel])
  rw [map_mul, map_inv, Subgroup.coe_mul, ac_ab_mul, Subgroup.coe_inv, ac_ab_inv, ha,
    show L.ab a = L.ab y from ea] at h0
  exact (neg_add_eq_zero.1 h0).symm

theorem floor_map_conj (L : SurfaceTowerFloor p ρ W) (w y : W) : L.ab ((w : F) * y * (w : F)⁻¹) = L.ab y := by
  have := ac_ab_mul L (w * y) w⁻¹
  rw [Subgroup.coe_mul, Subgroup.coe_inv, ac_ab_mul, ac_ab_inv] at this
  rw [this]; abel

theorem ac_theta (hy : FloorHypotheses L) {V : Subgroup F} (hn : ∀ v ∈ V, ∀ y ∈ W, v * y * v⁻¹ ∈ W)
    (hk : ∀ v ∈ V, ∀ y ∈ W, L.ab y = 0 → L.ab (v * y * v⁻¹) = 0) :
    ∃ θ : V →* (padicIntMvPowerSeries p L.h ≃+* padicIntMvPowerSeries p L.h), (∀ v : V, Continuous (θ v)) ∧
      (∀ (v : V) (y : W), θ v (th p (L.ab y)) = th p (L.ab (v * y * (v : F)⁻¹))) ∧
      (∀ v : V, (v : F) ∈ W → θ v = 1) ∧
      (∀ (v : V) (a : padicIntMvPowerSeries p L.h), constantCoeff (θ v a) = constantCoeff a) ∧
      ∀ (v : V) (a : padicIntMvPowerSeries p L.h), θ v (UniformWeightSurfaceGroups.inv p L.h a) = UniformWeightSurfaceGroups.inv p L.h (θ v a) := by
  choose M hM using fun v : V => ac_mat hy (conjAutOfNormalising hn v) (continuous_conjAutOfNormalising hn v) fun y h => hk v v.2 y y.2 h
  have hu : ∀ A B : Matrix (Fin L.h) (Fin L.h) ℤ_[p], (∀ y : W, L.ab y ᵥ* A = L.ab y ᵥ* B) → A = B := by
    intro A B h
    funext i
    obtain ⟨x, hx, ex⟩ := L.onto (Pi.single i 1)
    have := h ⟨x, hx⟩
    rw [show L.ab ((⟨x, hx⟩ : W) : F) = _ from ex, Matrix.single_one_vecMul, Matrix.single_one_vecMul] at this
    exact this
  have hm : ∀ v v' : V, M (v * v') = M v' * M v := fun v v' => hu _ _ fun y => by
    rw [← Matrix.vecMul_vecMul, ← hM, ← hM, ← hM]
    congr 1
    simp [coe_conjAutOfNormalising, mul_assoc]
  have h1 : ∀ v : V, (v : F) ∈ W → M v = 1 := fun v hv => hu _ _ fun y => by
    rw [← hM, Matrix.vecMul_one]
    exact floor_map_conj L ⟨v, hv⟩ y
  choose R hR using fun v : V => ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 L.h L.h (M v)).1
  have hRR : ∀ (v v' : V) a, R v (R v' a) = R (v * v') a := fun v v' a => by
    rw [hR, hR, hR, ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 L.h L.h (M v)).2.2.1, hm]
  have hR1 : ∀ v : V, (v : F) ∈ W → ∀ a, R v a = a := fun v hv a => by rw [hR, h1 v hv, (DeterminantFactorization.groupRingSubstitutionRules_holds p).1]
  let t : V → (padicIntMvPowerSeries p L.h ≃+* padicIntMvPowerSeries p L.h) := fun v =>
    ⟨⟨R v, R v⁻¹, fun a => by rw [hRR, inv_mul_cancel, hR1 1 W.one_mem],
      fun a => by rw [hRR, mul_inv_cancel, hR1 1 W.one_mem]⟩, map_mul (R v), map_add (R v)⟩
  refine ⟨⟨⟨t, RingEquiv.ext (hR1 1 W.one_mem)⟩, fun v v' => RingEquiv.ext fun a => (hRR v v' a).symm⟩,
    fun v => (ac_push_cont (M v)).congr fun a => (hR v a).symm, fun v y => ?_,
    fun v hv => RingEquiv.ext (hR1 v hv), fun v a => ?_, fun v a => ?_⟩
  · refine (hR v _).trans ((((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 L.h L.h (M v)).2.1 _).trans ?_)
    rw [← hM]; rfl
  · show constantCoeff (R v a) = _
    rw [hR]; exact (((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 L.h L.h (M v)).2.2.2 a).1
  · show R v _ = UniformWeightSurfaceGroups.inv p L.h (R v a)
    rw [hR, hR, ac_inv_eq, ac_inv_eq, ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 L.h L.h (M v)).2.2.1,
      ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 L.h L.h (-1)).2.2.1, neg_mul, mul_neg, one_mul, mul_one]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
