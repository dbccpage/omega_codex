import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.ShintaniFormula
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.PrincipalSeries
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G2
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle} {𝔣 : Fam n v}
  {χ z : 𝔣.Z}
theorem blk_strictMono (h : Function.Injective 𝔣.β.blk) : StrictMono 𝔣.β.blk := 𝔣.β.mono.strictMono_of_injective h
@[reducible] def uq (h : Function.Injective 𝔣.β.blk) (a : Fin n) : Unique (𝔣.β.B (𝔣.β.blk a)) :=
  ⟨⟨⟨a, rfl⟩⟩, fun b => Subtype.ext (h b.2)⟩
def sc1 {ι : Type} [Fintype ι] [DecidableEq ι] (x : (Fv F v)ˣ) : GL ι (Fv F v) := GeneralLinearGroup.scalar ι x
theorem sc1_det {ι : Type} [Fintype ι] [DecidableEq ι] [Unique ι] (x : (Fv F v)ˣ) : (sc1 (ι := ι) x).val.det = x := by
  simp [sc1]
theorem sat_ne (h : Function.Injective 𝔣.β.blk) (hχ : 𝔣.IsSat χ) (i) : χ i ≠ 0 := fun e => by
  obtain ⟨a, rfl⟩ := 𝔣.β.surj i
  have := uq h a
  have := (𝔣.δ (𝔣.β.blk a)).irr.1
  have k := congrArg (· * (𝔣.δ _).π (sc1 (unif v))⁻¹) (hχ (𝔣.β.blk a) _ (sc1_det (unif v)))
  simp only [← map_mul, mul_inv_cancel, map_one, e, zero_smul, zero_mul] at k
  exact one_ne_zero k
theorem y_ne (h : Function.Injective 𝔣.β.blk) (hχ : 𝔣.IsSat χ) (z i) : 𝔣.y χ z i ≠ 0 :=
  mul_ne_zero (sat_ne h hχ _) (by simp [residueCard_ne_zero₄])
theorem exists_sat (h : Function.Injective 𝔣.β.blk) : ∃ χ, 𝔣.IsSat χ := by
  have : ∀ i, ∃ c : ℂ, ∀ g : GL (𝔣.β.B i) (Fv F v), g.val.det = (unif v).val → (𝔣.δ i).π g = c • 1 := fun i => by
    obtain ⟨a, rfl⟩ := 𝔣.β.surj i
    have := uq h a
    obtain ⟨c, hc⟩ := inSchur F v _ (𝔣.δ (𝔣.β.blk a)) (sc1 (unif v)) fun g => Units.ext (Matrix.ext fun a b => by
      simp [mul_apply, Subsingleton.elim a default, Subsingleton.elim b default, mul_comm])
    exact ⟨c, fun g hg => by
      rwa [show g = sc1 (unif v) from Units.ext (Matrix.ext fun a b => by
        simpa [sc1, Subsingleton.elim a default, Subsingleton.elim b default] using hg)]⟩
  choose χ hχ using this
  exact ⟨χ, hχ⟩
theorem exists_equiv (h : Function.Injective 𝔣.β.blk) : Nonempty (𝔣.Y ≃ₗ[ℂ] ℂ) := by
  have : ∀ i, Nonempty ((𝔣.δ i).V ≃ₗ[ℂ] ℂ) := fun i => by
    obtain ⟨a, rfl⟩ := 𝔣.β.surj i
    have := uq h a
    have := (𝔣.δ (𝔣.β.blk a)).irr.1
    obtain ⟨x, hx⟩ := exists_ne (0 : (𝔣.δ (𝔣.β.blk a)).V)
    have sp : Submodule.span ℂ {x} = ⊤ := ((𝔣.δ _).irr.2 _ fun g y hy => by
      obtain ⟨c, hc⟩ := inSchur F v _ (𝔣.δ (𝔣.β.blk a)) g fun g' => Units.ext (Matrix.ext fun a b => by
        simp [mul_apply, Subsingleton.elim a default, Subsingleton.elim b default, mul_comm])
      rw [hc]; exact Submodule.smul_mem _ c hy).resolve_left (by simpa using hx)
    exact ⟨((LinearEquiv.toSpanNonzeroSingleton ℂ _ x hx).trans (LinearEquiv.ofTop _ sp)).symm⟩
  exact ⟨(PiTensorProduct.congr fun i => (this i).some).trans (PiTensorProduct.constantBaseRingEquiv _ ℂ).toLinearEquiv⟩
theorem rho_eq (h : Function.Injective 𝔣.β.blk) (a) : 𝔣.β.rho (𝔣.β.blk a) = ((n : ℂ) - 1) / 2 - a := by
  have := a.2
  simp only [Blocks.rho, (blk_strictMono h).lt_iff_lt, filter_lt_eq_Ioi, filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
theorem fam_char (hU : 𝔣.Unr) (hχ : 𝔣.IsSat χ) {l p} (h : 𝔣.β.HasLeviComponent l p) (x : 𝔣.Y) :
    (∏ i, (‖(l i).val.det‖ : ℂ) ^ (z i + 𝔣.β.rho i)) • PiTensorProduct.map (fun i => (𝔣.δ i).π (l i)) x =
      iwasawaSphericalFunction (𝔣.y χ z) p • x := by
  obtain ⟨u, μ, s, a, b, e, d⟩ := Up.dec (p := p) fun a b c => h.1 a b (blk_strictMono hU.1 c)
  let E := Equiv.ofBijective 𝔣.β.blk ⟨hU.1, 𝔣.β.surj⟩
  have k : ∀ a, ‖(l (𝔣.β.blk a)).val.det‖ = qv v ^ (-μ a) ∧
      (𝔣.δ _).π (l (𝔣.β.blk a)) = χ (𝔣.β.blk a) ^ μ a • 1 := fun a => by
    have := uq hU.1 a
    have e1 : l (𝔣.β.blk a) = sc1 (unif v) ^ μ a * sc1 (s a) := Units.ext (Matrix.ext fun i j => by
      rw [sc1, sc1, ← map_zpow, ← map_mul, ← h.2, Subsingleton.elim i ⟨a, rfl⟩, Subsingleton.elim j ⟨a, rfl⟩, d,
        ← Units.val_mul]
      generalize unif v ^ μ a * s a = t
      simp)
    have e2 : sc1 (s a) ∈ IntegralGLSubgroup v (𝔣.β.B (𝔣.β.blk a)) := mem_integralGL_iff_norm_det.2 ⟨fun i j => by
      simp [sc1, Subsingleton.elim i j, diagonal_mem_integralGL_iff.1 b a], by rw [sc1_det, diagonal_mem_integralGL_iff.1 b a]⟩
    refine ⟨by rw [e1, Units.val_mul, det_mul, norm_mul, norm_det_K e2, mul_one, sc1, ← map_zpow, ← sc1, sc1_det,
      norm_unif_zpow], ?_⟩
    rw [e1, map_mul, hU.2 _ _ e2, mul_one]
    have g := hχ _ _ (sc1_det (ι := 𝔣.β.B (𝔣.β.blk a)) (unif v))
    have c := sat_ne hU.1 hχ (𝔣.β.blk a)
    induction μ a using Int.induction_on with
    | zero => simp
    | succ k ih => rw [_root_.zpow_add_one, map_mul, ih, g, zpow_add_one₀ c]; simp [smul_smul, mul_comm]
    | pred k ih =>
      have : (𝔣.δ (𝔣.β.blk a)).π (sc1 (unif v))⁻¹ = (χ (𝔣.β.blk a))⁻¹ • 1 := by
        have := congrArg (· * (𝔣.δ _).π (sc1 (unif v))⁻¹) g
        simp only [← map_mul, mul_inv_cancel, map_one, smul_mul_assoc, one_mul] at this
        rw [this, smul_smul, inv_mul_cancel₀ c, one_smul]
      rw [_root_.zpow_sub_one, map_mul, ih, this, zpow_sub_one₀ c]; simp [smul_smul, mul_comm]
  have m : PiTensorProduct.map (fun i => (𝔣.δ i).π (l i)) x = (∏ a, χ (𝔣.β.blk a) ^ μ a) • x := by
    rw [show (fun i => (𝔣.δ i).π (l i)) = fun i => χ i ^ μ (E.symm i) • 1 from funext fun i => by
      obtain ⟨a, rfl⟩ := E.surjective i; rw [E.symm_apply_apply]; exact (k a).2, show ∏ a, χ (𝔣.β.blk a) ^ μ a =
        ∏ i, χ i ^ μ (E.symm i) from Fintype.prod_equiv E _ _ fun a => by rw [E.symm_apply_apply]; rfl]
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r x => simp [MultilinearMap.map_smul_univ, smul_comm r]
    | add x y p q => simp [p, q]
  rw [m, smul_smul, e, isPhi_iwasawaSphericalFunction _ _ _ _ b a, ← E.prod_comp, δnh, Complex.ofReal_prod, ← prod_mul_distrib,
    ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun a _ => ?_
  have q0 : (qv v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v
  change ((‖(l (𝔣.β.blk a)).val.det‖ : ℝ) : ℂ) ^ (z (𝔣.β.blk a) + 𝔣.β.rho (𝔣.β.blk a)) * _ = _
  rw [(k a).1, LA.zpow_cpow, rho_eq hU.1, Fam.y, mul_zpow, Complex.ofReal_cpow (residueCard_pos₃ v).le, ← Complex.cpow_int_mul,
    ← Complex.cpow_int_mul, mul_left_comm, ← Complex.cpow_add _ _ q0, mul_comm]
  congr 2; push_cast; ring
theorem mem_Pi' (hU : 𝔣.Unr) (hχ : 𝔣.IsSat χ) {ξ} : ξ ∈ 𝔣.InducedFamilySpace z ↔
    FSmooth ξ ∧ ∀ p, Up p → ∀ g, ξ (p * g) = iwasawaSphericalFunction (𝔣.y χ z) p • ξ g := by
  rw [Fam.mem_Pi]
  refine and_congr_right fun _ => ⟨fun H p hp g => ?_, fun H l p g h => ?_⟩
  · obtain ⟨l, hl⟩ := 𝔣.β.exists_hasLeviComponent (p := p) fun a b c => hp a b ((blk_strictMono hU.1).lt_iff_lt.1 c)
    rw [H l p g hl, fam_char hU hχ hl]
  · rw [H p (fun a b c => h.1 a b (blk_strictMono hU.1 c)), fam_char hU hχ h]
def ofL (e : 𝔣.Y ≃ₗ[ℂ] ℂ) (Φ : GL (Fin n) (Fv F v) → ℂ) : LowerBorelInducedSpace Φ →ₗ[ℂ] 𝔣.Fn where
  toFun x g := e.symm (x.1 (w0 n v * g))
  map_add' x y := by funext g; simp
  map_smul' c x := by funext g; simp [← map_smul]
variable (e : 𝔣.Y ≃ₗ[ℂ] ℂ)
theorem ofL_apply₂ {Φ} (x : LowerBorelInducedSpace Φ) (g) : ofL e Φ x g = e.symm (x.1 (w0 n v * g)) := rfl
theorem rt_ofL {Φ} (x : LowerBorelInducedSpace Φ) (a) : rt a (ofL e Φ x) = ofL e Φ (ρL Φ a x) := funext fun g => by
  simp [ofL_apply₂, mul_assoc]
theorem longestElement_mul_longestElement_mul (g : GL (Fin n) (Fv F v)) : w0 n v * (w0 n v * g) = g := by rw [← mul_assoc, w0_sq, one_mul]
theorem ofL_mem_Pi (hU : 𝔣.Unr) (hχ : 𝔣.IsSat χ) (x : LowerBorelInducedSpace (Φy v (𝔣.y χ z))) : ofL e _ x ∈ 𝔣.InducedFamilySpace z :=
  (mem_Pi' hU hχ).2 ⟨(x.2.1.lt _).comp e.symm, fun p hp g => by
    have := x.2.2 (w0 n v * p * w0 n v) (mem_BL_iff_up.2 (by simpa [mul_assoc, longestElement_mul_longestElement_mul, w0_sq] using hp)) (w0 n v * g)
    simp only [mul_assoc, longestElement_mul_longestElement_mul, Φy, (isPhi_iwasawaSphericalFunction _).right _ w0_K] at this
    rw [ofL_apply₂, ofL_apply₂, this, ← map_smul, smul_eq_mul]⟩
theorem exists_ofL_eq_of_mem_Pi (hU : 𝔣.Unr) (hχ : 𝔣.IsSat χ) {ξ} (h : ξ ∈ 𝔣.InducedFamilySpace z) : ∃ x : LowerBorelInducedSpace (Φy v (𝔣.y χ z)), ofL e _ x = ξ := by
  obtain ⟨a, b⟩ := (mem_Pi' hU hχ).1 h
  refine ⟨⟨fun g => e (ξ (w0 n v * g)), (a.lt _).comp e, fun p hp g => ?_⟩, funext fun g => by simp [ofL_apply₂, longestElement_mul_longestElement_mul]⟩
  have := b _ (mem_BL_iff_up.1 hp) (w0 n v * g)
  simp only [mul_assoc, longestElement_mul_longestElement_mul] at this
  beta_reduce
  rw [this, ← mul_assoc, (isPhi_iwasawaSphericalFunction _).right _ w0_K]; simp [Φy]
theorem wQ_eq_w0 (h : Function.Injective 𝔣.β.blk) : blockPermutationMatrix₃ 𝔣.β v = w0 n v := by
  have : (fun a => (pi0 𝔣.β a).rev) = id := ((show StrictMono _ from fun a b l => Fin.rev_lt_rev.2
    ((pi0_lt _ _ _).2 (.inl (blk_strictMono h l)))).range_inj strictMono_id).1 (by
      rw [Set.range_id]; exact (Fin.rev_surjective.comp (pi0 𝔣.β).surjective).range_eq)
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [(MW_wQ_pi0 _).2, show pi0 𝔣.β a = a.rev from Fin.rev_eq_iff.1 (congrFun this a)]
  simp only [w0, permGL, submatrix_apply, one_apply, id, Fin.revPerm_apply, eq_comm (a := a), Fin.rev_eq_iff]
theorem open_ne (hc : Continuous ψ) (hψ : Unram v ψ) (hU : 𝔣.Unr) (hχ : 𝔣.IsSat χ) {Λ} (hΛ : 𝔣.Jac ψ Λ) (z) :
    Λ z (ofL e _ (fE (Φy_L (y_ne hU.1 hχ z)) n)) ≠ 0 := by
  have h1 : ψ ≠ 1 := by rintro rfl; obtain ⟨x, -, h⟩ := hψ.2; exact h rfl
  obtain ⟨ν, ν₁, κ, N, w, j0, S, e0, eκ, hb⟩ := exists_setup hc h1 (inBru v n) 𝔣
  rw [wQ_eq_w0 hU.1] at e0
  have tr : ∀ r ∈ UpperUnipotentGroup n v, r ∈ LowerBorel n v → r = 1 := fun r a b => Units.ext (Matrix.ext fun i j => by
    rcases le_or_gt j i with l | l
    exacts [a i j l, by rw [mem_lowerBorel_iff.1 b i j l, Units.val_one, one_apply_ne l.ne]])
  have tr' : ∀ r ∈ UpperUnipotentGroup n v, w j0 * r * (w j0)⁻¹ ∈ BlockParabolic₂ 𝔣 → r = 1 := fun r a b => tr r a (mem_BL_iff_up.2 fun i j l => by
    rw [e0, w0_inv] at b; exact mem_blockParabolic_iff.1 b i j (blk_strictMono hU.1 l))
  obtain ⟨Λ0, h0⟩ := exists_Lam (P := BlockParabolic₂ 𝔣) (ν₁ := ν₁) S.big S.hν S.ch (w j0) e.toLinearMap
  obtain ⟨a, -, -⟩ := S.main (E := InducingRepresentation₂ 𝔣 (z + 𝔣.β.rho)) (fun j hj => let ⟨r, hr, a, b⟩ := hb j hj
      ⟨r, hr, siegelLevi_mem_parabolicSp_of_blockParabolic a, (EG_eq_dl_of_UT a (fun _ _ _ _ => rfl) _ _).trans (map_one _), b⟩) (smooth_EG _) small_GL
    (lam := e.toLinearMap) (fun r hr h y => by
      obtain rfl := tr' r hr h
      rw [S.ch.one, show (⟨_, h⟩ : BlockParabolic₂ 𝔣) = 1 from Subtype.ext (by simp)]; simp)
    (fun h => by simpa using LinearMap.congr_fun h (e.symm 1))
    (fun l _ => ⟨l (e.symm 1), LinearMap.ext fun y => by
      obtain ⟨c, rfl⟩ := e.symm.surjective y
      rw [← mul_one c, ← smul_eq_mul, map_smul]; simp [mul_comm]⟩) h0
  obtain ⟨c, hc'⟩ := (hΛ.1 z).2.2 Λ0 fun u hu f hf => by
    rw [← a u hu f (mem_compactInduction_iff_mem_Pi.2 hf), eκ u hu, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
  have m := ofL_mem_Pi e hU hχ (fE (Φy_L (y_ne hU.1 hχ z)) n)
  have co : IsCompactOpenIn (UpperUnipotentGroup n v) (SphericalWhittakerSubgroup n v) := ⟨inf_le_left, integralGLSubgroup_compact.inter_left isClosed_unitriangularGroup, _,
    integralGLSubgroup_open.mem_nhds (one_mem _), fun x a b => ⟨b, a⟩⟩
  have bot : ∀ J : Subgroup _, J ⊓ (UpperUnipotentGroup n v ⊓ Pw (BlockParabolic₂ 𝔣) (w j0)) = ⊥ := fun J =>
    eq_bot_iff.2 fun r hr => tr' r hr.2.1 hr.2.2
  have := h0 _ (Fam.smooth_of_mem_inducedFamilySpace m).isLocallyConstant ((ν.real (SphericalWhittakerSubgroup n v) : ℝ) / (ν₁.real (⊥ : Subgroup (GL (Fin n) (Fv F v))) : ℝ))
    ((ev_sub S.big co.2.1 co.1).mono fun J hJ l => by
      rw [AA, bot, WhittakerFunctionals.TwistedAverage, setIntegral_congr_fun hJ.meas (g := (SphericalWhittakerSubgroup n v : Set _).indicator fun _ => 1) fun x hx => ?_,
        setIntegral_indicator co.meas, Set.inter_eq_right.2 l]
      · simp
      simp only [e0, ofL_apply₂, longestElement_mul_longestElement_mul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, fE]
      by_cases y : x ∈ SphericalWhittakerSubgroup n v
      · rw [Set.indicator_of_mem y, Set.indicator_of_mem (show x ∈ LowerBorelPartialIwahoriCell n from ⟨1, one_mem _, x, sphericalWhittaker_le_partialIwahori _ y, by simp⟩),
          (Φy_L (y_ne hU.1 hχ z)).K y.2, eκ x y.1, addChar_supA_eq_one_of_unram hψ y]; simp
      · rw [Set.indicator_of_notMem y, Set.indicator_of_notMem fun k => y ?_, mul_zero]
        obtain ⟨b, p, u, q, rfl⟩ := exists_lower_upper_decomposition k
        rwa [tr b (by simpa using mul_mem (hJ.1 hx) (inv_mem q.1)) p, one_mul])
  intro k
  rw [hc' _ m, k, mul_zero, eq_comm, div_eq_zero_iff] at this
  have p1 := S.hν.real_pos co
  have p2 := S.hν₁.real_pos (co.inf S.cW inf_le_left)
  rw [bot] at p2
  exact this.elim (by exact_mod_cast p1.ne') (by exact_mod_cast p2.ne')
end LocalHarmonicAnalysis.Sph
