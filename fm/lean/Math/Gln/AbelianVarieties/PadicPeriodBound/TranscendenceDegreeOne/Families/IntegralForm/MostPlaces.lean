import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.IntegralForm.Existence

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E.Je
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LU
open MvPowerSeries (coeff constantCoeff)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime]
  {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {i : ℕ} {D₀ : NodeJetData Φ K s.z}
  (𝒥 : BranchDataOverField r i D₀) (j : ℕ) {v : Plc K} (L : Lcl v)
theorem clr {V R F : Type} [Fintype V] [CommRing R] [CommRing F] (ι : R →+* F) (N d : ℕ) (x : V → R) (y : V → F) (e : ∀ u, ι (x u) = N * y u) (P : MvPolynomial V R)
    (h : ∀ u, P.degreeOf u ≤ d) : ∃ a : R, ι a = N ^ (d * card V) * P.eval₂ ι y ∧ ∀ (σ : R →+* ℂ) (B M : ℝ), (∀ m, ‖σ (P.coeff m)‖ ≤ B) → (∀ u, ‖σ (x u)‖ ≤ M) → N ≤ M →
      ‖σ a‖ ≤ (d + 1) ^ card V * (B * M ^ (d * card V)) := by
  have l : ∀ m ∈ P.support, ∀ u, m u ≤ d := fun m a u => (MvPolynomial.monomial_le_degreeOf u a).trans (h u)
  refine ⟨∑ m ∈ P.support, P.coeff m * ∏ u, x u ^ m u * N ^ (d - m u), ?_, fun σ B M b p q => ?_⟩
  · rw [MvPolynomial.eval₂_eq', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m a => ?_
    rw [map_mul, map_prod, mul_left_comm, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun u _ => ?_)
    rw [map_mul, map_pow, map_pow, map_natCast, e, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (l m a u)]
  · have B0 := (norm_nonneg _).trans (b 0)
    have M0 := N.cast_nonneg.trans q
    have cd : P.support.card ≤ (d + 1) ^ card V := (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : V => Finset.range (d + 1)) (fun m v => m v)
      (fun m a => by simpa [Nat.lt_succ_iff] using l m a) fun _ _ _ _ e => Finsupp.ext fun v => congrFun e v).trans_eq (by simp)
    rw [map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B * M ^ (d * card V)) fun m a => ?_).trans ?_)
    · rw [map_mul, norm_mul, map_prod, norm_prod, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
      refine mul_le_mul (b m) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun u _ => ?_) (Finset.prod_nonneg fun _ _ => norm_nonneg _) B0
      rw [map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (p u) _) (pow_le_pow_left₀ N.cast_nonneg q _) (by positivity) (by positivity)).trans_eq
        (by rw [← pow_add, Nat.add_sub_cancel' (l m a u)])
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast cd) (by positivity)
theorem cc_ev {V F : Type} [CommRing F] (e : MvPolynomial V F →ₐ[F] PS n F) (y : V → F) (h : ∀ u, constantCoeff (e (.X u)) = y u) (p) :
    constantCoeff (e p) = MvPolynomial.eval y p := by
  induction p using MvPolynomial.induction_on with
  | C x => simp [MvPowerSeries.algebraMap_apply]
  | add _ _ a b => simp [a, b]
  | mul_X _ u a => simp [a, h]
section
variable {z : Φ.T} (J : JetsOnAllBranches c z 0)
theorem M_h (y x) : J.M j (c.cov.h j) y x = J.ev j (c.cov.a j none y x) := by
  have := congrArg (fun f => (J.M j f *ᵥ J.u j) y) (c.cov.a_eq j none x)
  simpa [map_sum, sum_mulVec, ← mulVec_mulVec, J.M_u, J.M_y, smul_mulVec, Pi.single_apply] using this
theorem ev_c (p : MvPolynomial c.V K) : constantCoeff (J.ev j p) = MvPolynomial.eval (σ := c.V) (Sum.elim J.y₀ 0) p := cc_ev _ _ (fun u => by
  rcases u with u | u
  · rw [J.y_eq, map_add, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, add_zero]; rfl
  · rw [(J.ev_eq j).1]; exact map_zero _) p
theorem ev_rn (q : MvPolynomial (Fin n) K) : constantCoeff (toC (J.ev j (c.rn q))) = MvPolynomial.aeval (Φ.y z) q := by
  have y : ∀ u, algebraMap K ℂ (J.y₀ u) = Φ.y z u := fun u => by
    have := congrArg constantCoeff ((J.ev_eq j).2 u)
    rwa [MvPowerSeries.constantCoeff_map, ev_c, MvPolynomial.eval_X, RingHom.map_add, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, add_zero] at this
  rw [MvPowerSeries.constantCoeff_map, ev_c, MvPolynomial.aeval_eq_eval₂Hom]
  induction q using MvPolynomial.induction_on with
  | C x => rw [rn_C, MvPolynomial.eval_C, MvPolynomial.eval₂Hom_C]
  | add _ _ a b => simp only [RingHom.map_add, a, b]
  | mul_X _ u a => simp only [RingHom.map_mul, a, rn_X, MvPolynomial.eval_X, MvPolynomial.eval₂Hom_X', Sum.elim_inl, y]
theorem M_unit (hz : z ∈ c.Z) : IsUnit (J.M j (c.cov.h j)) := by
  obtain ⟨f, hf, t, e⟩ := h_em (c := c) j
  have ub : IsUnit (⟨_, (c.X j).le (pol_le (bd_mem c.st))⟩ : (c.X j).S) := .of_mul_eq_one ⟨(bd Φ)⁻¹, (c.X j).le (Subring.subset_closure (.inr (.inr (.inl rfl))))⟩
    (Subtype.ext (funext fun τ => mul_inv_cancel₀ (bd_ne c.std.2.1 τ)))
  obtain ⟨q, q0, f', e'⟩ := exists_mul_eq_nonvanishing_polynomial c.st (c.X j) z (c.Z_finite_nonempty_le.2.2 z hz) f fun φ o => by
    rw [show f = ub.unit.1 ^ t * (c.fr j).h from Subtype.ext e, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (ub.map φ).ne_zero) (by simpa using ((tame_at hz j o).1 1).2)
  have a : c.cov.h j * c.embedIntoCoverHom j f' = c.cov.y j (c.rn q) := by rw [hf, c.em_eq, ← map_mul]; exact c.iso_pol j e'
  have u : IsUnit (J.ev j (c.rn q)) := unit_of fun z0 => q0 ((ev_rn j J q).symm.trans z0)
  refine .of_mul_eq_one (u.unit⁻¹.1 • J.M j (c.embedIntoCoverHom j f')) ?_
  rw [mul_smul_comm, ← map_mul, a, J.M_y, smul_smul, u.val_inv_mul, one_smul]
theorem ex_θ (hz : z ∈ c.Z) : ∃ (θ : Mat (fun _ => 𝓞 K) c.β c.β) (N : ℕ → ℕ), (∀ᶠ j in c.UU, up (θ j) = N j • (J.M j (c.cov.h j)).map constantCoeff) ∧
    ∀ᶠ v in c.most, IsQuasiIsomorphism₂ (k := fun j => (v j).k) (ι := c.β) (κ := c.β) fun j => (θ j).map (v j).ρ := by
  let y : c.V → K := Sum.elim J.y₀ 0
  obtain ⟨N, N0, hN⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image y)
  let x : c.V → 𝓞 K := fun u => N * ⟨_, hN (y u) (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  obtain ⟨M, hM⟩ := (Set.finite_range fun p : Option (c.V × (K →+* ℂ)) => p.elim ((N.natAbs ^ 2 : ℕ) : ℝ) fun p => ‖p.2 (x p.1)‖).bddAbove
  have M0 : (0 : ℝ) ≤ M := (Nat.cast_nonneg _).trans (hM ⟨none, rfl⟩)
  have := fun j a b => clr (algebraMap _ K) (N.natAbs ^ 2) (c.τ j ^ 3) x y (fun u => by
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, map_mul, map_intCast]; exact (congrArg _ (zsmul_eq_mul _ _)).trans (by push_cast; ring)) (Lf.ai c j none a b)
  choose! θ e b using this
  have q : ∀ᶠ j in c.UU, up (of (θ j)) = ((N.natAbs ^ 2) ^ (c.τ j ^ 3 * card c.V)) • (J.M j (c.cov.h j)).map constantCoeff := (Lf.deg3.and (Lf.integralCoordinate_map_eq_and_height c)).mono fun j ⟨d, a⟩ => by
    ext1 p p'
    rw [Matrix.smul_apply, map_apply, M_h, ev_c, ← (a none).1, nsmul_eq_mul, Nat.cast_pow]
    exact (e j p p' (d _ _ _)).trans (congrArg _ (MvPolynomial.eval₂_eq_eval_map _ _ _))
  refine ⟨fun j => of (θ j), _, q, Filter.Eventually.filter_mono (most_le (H := (c.τ · ^ 3)) 1 ((c.τ_D 3 1).mono fun _ a => by simp only at a; omega))
    (quasiIso_for_most_places (F := cF K) (ι := c.β) (κ := c.β) (C := card c.V + 1 + card c.V * M) (c.heightBound_admissible _) (.unit (q.mono fun j e => ?_)) ?_)⟩
  · rw [e, nsmul_eq_mul, ← map_natCast (algebraMap K _)]
    exact ((Nat.cast_ne_zero.2 (by positivity)).isUnit.map _).mul ((M_unit j J hz).map constantCoeff.mapMatrix)
  · filter_upwards [Lf.deg3, Lf.integralCoordinate_map_eq_and_height c] with j d a p p' σ
    refine (b j p p' (d _ _ _) (σ.comp (algebraMap _ _)) _ M (fun m => (a none).2 m p p' σ) (fun u => hM ⟨some (u, σ), rfl⟩) (hM ⟨none, rfl⟩)).trans (le_trans ?_
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))))
    calc _ ≤ Real.exp (c.τ j ^ 3 : ℕ) ^ card c.V * (Real.exp (c.τ j ^ 3) * Real.exp M ^ (c.τ j ^ 3 * card c.V)) := by
          gcongr
          · exact Real.add_one_le_exp _
          · linarith [Real.add_one_le_exp M]
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
end
variable {𝒥 j L}
theorem map_mul_eq_multiplicationMatrix {E : JetsIntegralAt L D₀} (o : IntegralFormWithFrobenius 𝒥 j E) : (o.D.V * o.D.U).map L.up = 𝒥.J.M j (c.cov.h j) := by
  obtain ⟨f, hf, -⟩ := h_em (c := c) j
  obtain ⟨-, -, -, u, -, e, -, p⟩ := o.up
  have := p 0 ⟨_, Lf.h_mem j⟩
  rw [o.is.1.fr.1, coefficientMap_map_C, show 𝒥.Ψ j 0 _ = _ from hf ▸ Ψ_eq 𝒥 j 0 f, ← Matrix.map_mul, ← Matrix.map_mul] at this
  refine (u.mul (𝒥.is j).1).mul_left_cancel ?_
  rw [Matrix.map_mul, ← mul_assoc, ← e, ← Matrix.map_mul, e, ← mul_assoc, C_inj this, Ψ₀, ← adaptedBasis_matrix_val_eq, ← mul_assoc, Units.inv_mul_cancel_right, hf, mul_assoc]
theorem d_most {H} (z : SizeConditions (c := c) m m' h H) : ∀ᶠ v in c.most, ∀ᶠ j in c.UU, Ax → r.d j ∉ (v j).I := by
  obtain _ | ⟨⟨u⟩⟩ := isEmpty_or_nonempty Ax
  · exact .of_forall fun _ => .of_forall fun _ => isEmptyElim
  refine (Filter.Eventually.filter_mono (placeFilter_le_most_bound (H := h) 1 (.of_forall fun _ => le_rfl) ?_) (quasiIso_for_most_places (F := cF K) (ι := one c.b) (κ := one c.b) (θ := fun j _ _ => r.d j) (C := 1)
    (c.heightBound_admissible _) (.unit (r.ok.mono fun j a => ?_)) ?_)).mono fun v q => (Tendsto.eventually_lt_const one_pos q).mono fun j a _ e => ?_
  · filter_upwards [z, c.τ_pos, (c.sc_top (i := 1) (by omega)).eventually_gt_atTop 0] with j z t p
    rw [one_mul]
    exact (Nat.mul_le_mul_right _ ((((Nat.le_mul_of_pos_right _ p).trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_right _ (pow_pos t _))).trans z.2.2.1)).trans z.2.2.2
  · exact (isUnit_iff_isUnit_det _).2 (by rw [det_unique]; exact (RingOfIntegers.coe_ne_zero_iff.2 a.1).isUnit)
  · exact r.ok.mono fun j a _ _ σ => ((a.2.1 u).2.2 _ (.inl rfl) σ).trans (Real.exp_le_exp.2 ((le_max_right _ _).trans_eq (one_mul _).symm))
  · beta_reduce at a
    erw [show Matrix.map (fun _ _ => r.d j) (v j).ρ = (0 : Matrix Unit Unit _) from Matrix.ext fun _ _ => Ideal.Quotient.eq_zero_iff_mem.2 e] at a
    norm_num at a
theorem _root_.TranscendenceDegreeOne.E.integral_form_at_most_places_of (hO : JetsAtNodesStatement) (hB : NodeBranchesStatement) : BranchTransferSecondStatement := fun k A dg 𝒮 𝒮₁ => ((hO k A dg 𝒮 𝒮₁).and (hB k A dg 𝒮 𝒮₁)).mono
  fun _ ⟨hO, hB⟩ K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ _ _ _ _ _ _ _ _ s W m m' h r i D₀ 𝒥 H z => by
  obtain ⟨N, N0, a⟩ := appK 𝒥 (hB K₀ n g Φ K l δ Ax c e₁ e₂ e₃ e₄ e₅ _ s.mem _ _)
  obtain ⟨θ, N', e, q⟩ := ex_θ 𝒥.J s.mem
  filter_upwards [most_in, d_most (r := r) z, q] with v I d q
  refine ⟨?_, fun Dk hD => ?_⟩
  · filter_upwards [I.top.eventually (hO K₀ n g Φ K l δ Ax c e₁ e₂ e₃ e₄ e₅ _ s.mem), I.top.eventually_gt_atTop N, d, r.ok] with j o p d k L E
    obtain ⟨o⟩ := o _ rfl L _ 𝒥.J j
    exact nonempty_integralForm E o (map_natCast (κL L) N ▸ κ_unit L (natCast_notMem_prime_of_lt N0 p)) (a j) d fun u => (k.2.1 u).1
  · have := (q.of_rank (k' := fun j => (v j).k) (φ := fun j => (Dk j).V.map constantCoeff * (Dk j).U.map constantCoeff) ((hD.and e).mono fun j ⟨⟨L, E, o, p⟩, e⟩ => by
      have : (θ j).map (κL L) = N' j • (o.D.V * o.D.U).map constantCoeff := Matrix.ext fun x y => Subtype.ext ((congrFun₂ e x y).trans (by rw [← map_mul_eq_multiplicationMatrix o]; rfl))
      have : (θ j).map (v j).ρ = (N' j : Matrix _ _ _) * ((Dk j).V.map constantCoeff * (Dk j).U.map constantCoeff) := by
        rw [p, ← nsmul_eq_mul, ← Matrix.map_mul, NodeFrameData.map, ← Matrix.map_mul]
        exact Matrix.ext fun x y => (L.ρ_eq _ _).symm.trans ((congrArg L.ρ (congrFun₂ this x y)).trans (map_nsmul _ _ _))
      exact this ▸ rank_mul_le_right _ _)).of_mul (.refl _)
    exact (this.2.mul this.1).of_rank (.of_forall fun j => by rw [Matrix.map_mul])

end TranscendenceDegreeOne.E.Je
