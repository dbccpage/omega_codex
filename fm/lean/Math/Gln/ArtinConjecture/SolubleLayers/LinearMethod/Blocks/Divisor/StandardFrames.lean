import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor.InfiniteProduct
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk
open Div Tilt
open LocalCoefficients.Gal (al)
open O (iT)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]

namespace Div
variable (K) in
def point : Div.Point K := Classical.arbitrary _

theorem exists_const {w : Weil p} (hw : 0 < deg w) {x : Per p R} (h : w • x = x) : ∃ a, x = algebraMap R _ a := by
  suffices H : ∀ x : Per p R, w • x = x → Ann.coef 1 (Per.res (.pure 0) x) = 0 → x = 0 from
    ⟨Ann.coef 1 (Per.res (.pure 0) x), sub_eq_zero.1 (H _ (by rw [smul_sub, h, smul_algebraMap]) (by simp))⟩
  refine fun x h h1 => (map_eq_zero_iff _ (Per.res_injective (.pure 0))).1 (norm_le_zero_iff.1 (Ann.norm_le_iff.2 fun a => not_lt.1 fun a0 => ?_))
  let f (b : basis p) := ‖Ann.coef b (Per.res (.pure 0) x)‖ * gw (.pure 0) b.1
  obtain ⟨b, ab, mx⟩ := Set.exists_max_image {b | ¬ f b < f a} f ((Ann.tendsto_coef _).eventually_lt_const a0) ⟨a, lt_irrefl _⟩
  have b0 := pos_of_mul_pos_left (a0.trans_le (not_lt.1 ab)) (gaussWeight_nonneg₂ _)
  have le : ‖Per.res (.pure 0) x‖ ≤ f b := Ann.norm_le_iff.2 fun c => by_cases (fun h : f c < f a => h.le.trans (not_lt.1 ab)) (mx c)
  have key (v : Weil p) (h : v • x = x) : ‖b.1‖ ^ (p : ℝ) ^ (-deg v : ℝ) ≤ ‖b.1‖ ^ (p : ℝ) ^ (0 : ℝ) := by
    have := (Ann.coef_le b _).trans ((Ann.norm_mor_le (J' := .pure (-deg v)) v (by simp [-NonemptyInterval.pure_zero]) _).trans le)
    rw [Ann.mor_res, h, ← Ann.res_res (le_sup_left (b := .pure 0)), Ann.coef_res, ← Ann.coef_res le_sup_right, Ann.res_res] at this
    simpa only [gw_pure_eq_rpow] using le_of_mul_le_mul_left this b0
  obtain l | e | l := lt_trichotomy ‖b.1‖ 1
  · exact (key w⁻¹⁻¹ (by simpa)).not_gt (Real.rpow_lt_rpow_of_exponent_gt (basis_pos b) l (Real.rpow_lt_rpow_of_exponent_lt one_lt_p (by simpa)))
  · rw [basis_inj (y := b) (z := 1) (by simpa), h1] at b0; simp at b0
  · exact (key w⁻¹ (inv_smul_eq_iff.2 h.symm)).not_gt (Real.rpow_lt_rpow_of_exponent_lt l (Real.rpow_lt_rpow_of_exponent_lt one_lt_p (by simpa)))

theorem Splits.ne_zero {T z} {l : Per p R} (h : Splits T z l) : l ≠ 0 := by
  rintro rfl
  simpa only [Ann.norm_algebraMap, norm_one, norm_zero, one_ne_zero] using
    congrArg norm (h.cancel (J := .pure 0) (x := algebraMap R _ 1) (y := 0) (by simp))

theorem theta_sub {a : OE K} {y : Fl p} (h : (y.untilt : ℂ_[p]) = a.1) : O.thS K.val (al a - iT K (tm y)) = 0 := by
  rw [map_sub, LocalCoefficients.Gal.thS_al, O.thetaEmbedding_ainfInclusion, theta_teichmuller_eq_untilt₂, h, sub_self]

theorem coe_ofIntegers (a : OE K) : (ofO a).1 = a.1 := rfl
theorem untilt_gal (g : PadicAbsoluteGaloisGroup₂ p) (y : Fl p) : ((σF g y).untilt : ℂ_[p]) = σC g y.untilt := congrArg Subtype.val (untilt_σF g y)

theorem Point.norm_recip (X : Div.Point K) {Φ : weil K} (h : IsFrob Φ) : ‖(recip Φ : K)‖ = ‖X.ϖ.1‖ := by
  rw [(norm_recip_le.2 (Int.le_of_dvd h.1 (X.isFrob.2 Φ))).antisymm (norm_recip_le.2 (Int.le_of_dvd X.isFrob.1 (h.2 X.Φ))), X.recip_eq]; rfl

theorem cst_eq (a : Qp p) : cst a = algebraMap ℂ_[p] _ (a : ℂ_[p]) := by rw [cst, RingHom.comp_apply, PadicComplex.coe_eq]
theorem cst_mul (a : Qp p) (x) : cst a * x = (a : ℂ_[p]) • x := by rw [cst_eq, Algebra.smul_def]

theorem smul_gen (σ : Emb p K) (g : Weil p) (a : OE K) (y : Fl p) :
    g • Ψ σ (deg g) (al a - iT K (tm y)) = cst (σ (ofO a)) - Per.inf _ (tm (σF (gal g) y)) := by
  rw [smul_Ψ, RingHom.map_sub, RingHom.map_sub, galois_scalar, galois_ofAinf, psi_scalar₂, psi_ofAinf, sub_self, neg_zero,
    show σA (gal g) (tm y) = tm (σF (gal g) y) from WittVector.map_teichmuller .., fA_teichmuller, show ∀ x : Fl p, fz 0 x = x from fun _ => rfl]

theorem Point.assoc_gen (X : Div.Point K) {σ : Emb p K} {n} (hn : n ∈ RadiiOfType σ) (J) {a : OE K} {y : Fl p} (nm : ‖a.1‖ = ‖X.ϖ.1‖) (h : (y.untilt : ℂ_[p]) = a.1) :
    Associated (Per.res J ((X.factor σ n).d ℂ_[p])) (Per.res J (Ψ σ n (al a - iT K (tm y)))) := by
  refine X.assoc_Ψ hn (theta_sub h) ?_
  rw [RingHom.map_sub, rd_al_eq_jS, reduction_teichmuller₂, O.J_small _ (nm.trans_lt X.unif.2.2.1), zero_sub, fl1.neg, nF, h, ← nm, UniformSpace.Completion.norm_coe]
end Div

class Frame.IsStd (F : Frame K) : Prop where
  out : p ≠ 2 → ∀ σ, Splits (RadiiOfType σ) ((point K).factor σ) (F.l σ)

variable (hp : p ≠ 2)
include hp

variable (K) in
theorem exists_isStd : ∃ F : Frame K, F.IsStd := by
  choose g hg using exists_weil_emb (K := K)
  choose l t h using fun σ => (point K).exists_lim hp ⟨g σ, rfl, hg σ⟩
  exact ⟨⟨g, hg, l, fun σ => (h σ).ne_zero, fun σ w => ((point K).smul_lim hp ⟨g σ, rfl, hg σ⟩ (t σ) w).trans (cst_mul _ _)⟩, ⟨fun _ => h⟩⟩

variable (K) in
theorem nonempty_frame : Nonempty (Frame K) := (exists_isStd K hp).nonempty

namespace Frame
variable (F : Frame K) [hF : F.IsStd] (σ : Emb p K) {J : Ivl}

variable (R) in
theorem splits : Splits (RadiiOfType σ) ((point K).factor σ) (F.ell R σ) := fun J => (hF.out hp σ J).imp fun S h => ⟨h.1, by
  have le (x : ℂ_[p]) : ‖cp p R x‖ ≤ ‖x‖ := UniformSpace.Completion.induction_on x (isClosed_le (isHom_scalarMap p R).cont.norm continuous_norm) (by simp)
  obtain ⟨G, -, e⟩ := Ann.exists_map (J := J) (J' := J) (isHom_scalarMap p R) (M := 1) (e := 0) (by simpa) (by simp)
  have k a : cp p R (algebraMap (Qp p) _ a) = _ := cp_coe_eq_algebraMap a
  simpa only [ell, map_prod, e, Factor.d, Factor.u, map_sub, map_one, Per.map_smul, Per.map_teichmuller_of_isHom, k] using h.2.map G⟩

theorem exists_retraction (J : Ivl) : ∃ q : Ann p R J →L[R] Ann p R J, ∀ x, q (Per.res J (F.ell R σ) * x) = x := (F.splits R hp σ).retraction J
theorem isClosedEmbedding_mul : IsClosedEmbedding fun x : Per p R => F.ell R σ * x := (F.splits R hp σ).isClosedEmbedding

theorem isUnit_ell (h : ∀ w : weil K, (deg (F.pt σ * w.1) : ℝ) ∉ J) : IsUnit (Per.res J (F.ell R σ)) :=
  (F.splits R hp σ).isUnit fun _ hn => ((mem_radiiOfType (F.gal_pt σ)).1 hn).elim fun w e => e ▸ h w

theorem associated_ell (h : ∀ w : weil K, (deg w.1 : ℝ) ∈ J → deg w.1 = 0) {Φ : weil K} (hΦ : IsFrob Φ) {y : Fl p}
    (hy : (y.untilt : ℂ_[p]) = (σ (recip Φ) : PadicAlgCl p)) :
    Associated (Per.res J (F.pt σ • F.ell R σ)) (Per.res J (algebraMap R _ (algebraMap _ R (σ (recip Φ))) - Per.inf R (tm y))) := by
  have sp := hF.out hp σ
  generalize point K = X at sp
  have ty : _ ∈ RadiiOfType σ := ⟨_, rfl, F.gal_pt σ⟩
  have nm := X.norm_recip hΦ
  generalize (recip Φ).1 = u at nm hy
  obtain ⟨a, ha⟩ : ∃ a, ofO a = u := ⟨⟨u, u.2, nm.trans_le X.ϖ.2.2⟩, rfl⟩
  rw [← ha] at nm hy ⊢
  obtain ⟨J', hJ⟩ : ∃ J' : Ivl, ∀ s : ℝ, s + deg (F.pt σ) ∈ J' ↔ s ∈ J := ⟨J + .pure (deg (F.pt σ) : ℝ), by simp [NonemptyInterval.mem_def]⟩
  have a1 := sp.assoc_one (J := J') ty fun m hm k => by
    obtain ⟨w, rfl⟩ := (mem_radiiOfType (F.gal_pt σ)).1 hm
    rw [deg_mul, Int.cast_add, add_comm, hJ] at k
    simp [h w k]
  have a2 := X.assoc_gen ty J' (a := a) (y := σF (gal (F.pt σ))⁻¹ y) nm (by
    rw [untilt_gal, hy, σC_coe, ← F.gal_pt, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, coe_ofIntegers])
  have le (x : ℂ_[p]) : ‖cp p R x‖ ≤ ‖x‖ := UniformSpace.Completion.induction_on x (isClosed_le (isHom_scalarMap p R).cont.norm continuous_norm) (by simp)
  obtain ⟨G, -, e⟩ := Ann.exists_map (J := J) (J' := J) (isHom_scalarMap p R) (M := 1) (e := 0) (by simpa) (by simp)
  have := ((a1.symm.trans a2).map (Ann.mor (F.pt σ) fun s => (hJ s).2)).map G
  simp only [Ann.mor_res, e] at this
  rw [smul_gen, ← σF_mul, mul_inv_cancel, σF_one, cst_eq] at this
  simpa only [Per.map_act, RingHom.map_sub, Per.map_inf, Per.map_algebraMap, cp_coe_eq_algebraMap, ell] using this

omit hF in
theorem fontaineMap_smul_ell (τ : Emb p K) : fontaineMap (F.pt σ • F.ell R τ) = cp p R (F.per σ τ) := by
  rw [ell, ← Per.map_act, fontaineMap_map (isHom_scalarMap p R) (fun a => cp_coe_eq_algebraMap a), per]

theorem ell_dvd {x : Per p R} (h : ∀ d : ℤ, Per.res (.pure d) (F.ell R σ) ∣ Per.res (.pure d) x) : F.ell R σ ∣ x :=
  (F.splits R hp σ).dvd fun d _ => h d

theorem exists_interpolate : ∃ s : (∀ d : ℤ, Ann p R (.pure d)) → Per p R, Continuous s ∧
    ∀ y (d : ℤ), Per.res (.pure d) (F.ell R σ) ∣ Per.res (.pure d) (s y) - y d := (F.splits R hp σ).interpolate

theorem isCoprime_l {τ : Emb p K} (h : σ ≠ τ) : IsCoprime (F.l σ) (F.l τ) := by
  have sp := hF.out hp
  obtain ⟨a, ha⟩ : ∃ a, σ (ofO a) ≠ τ (ofO a) := by
    contrapose! h
    refine AlgHom.ext fun x => (le_total ‖x‖ 1).elim (fun k => h ⟨x, x.2, k⟩) fun k => inv_injective ?_
    rw [← map_inv₀, ← map_inv₀]; exact h ⟨_, x⁻¹.2, (norm_inv x).trans_le (inv_le_one_of_one_le₀ k)⟩
  have key (n : ℤ) : ∃ y, Per.res (.pure n) (F.l σ) ∣ Per.res _ (F.l τ) * y - 1 := by
    have H σ : IsUnit (Per.res (.pure n) (F.l σ)) ∨ Per.res (.pure n) (F.l σ) ∣ Per.res _ (Ψ σ n (al a - iT K (tm (O.xS a K.val)))) :=
      (em' (n ∈ RadiiOfType σ)).imp (fun h => (sp σ).isUnit fun m k => by simpa using ne_of_mem_of_not_mem k h)
        fun h => ((sp σ).circle h).symm.dvd.trans (map_dvd _ ((point K).dvd_Ψ h (theta_sub (O.untilt_xS_eq_sO _))))
    obtain u | ⟨b, hb⟩ := H σ
    · exact ⟨0, u.dvd⟩
    obtain u | ⟨c, hc⟩ := H τ
    · exact u.exists_right_inv.imp fun _ e => by simp [e]
    obtain ⟨v, hv⟩ := (((sub_ne_zero.2 ha).isUnit.map cst).map (Per.res (.pure n))).exists_right_inv
    simp only [map_sub, psi_scalar₂, psi_ofAinf] at hb hc hv
    exact ⟨-c * v, -b * v, by linear_combination hv - v * hb + v * hc⟩
  choose y hy using key
  obtain ⟨s, -, hs⟩ := (sp σ).interpolate
  obtain ⟨c, hc⟩ := (sp σ).dvd (x := F.l τ * s y - 1) fun n _ =>
    (((hs y n).mul_left (Per.res _ (F.l τ))).add (hy n)).trans (dvd_of_eq (by simp [mul_sub]))
  exact ⟨-c, s y, by linear_combination hc⟩

theorem isCoprime_ell {τ : Emb p K} (h : σ ≠ τ) : IsCoprime (F.ell R σ) (F.ell R τ) := (F.isCoprime_l hp σ h).map _

theorem per_eq_zero (τ : Emb p K) : F.per σ τ = 0 ↔ τ = σ := by
  have z : F.per σ σ = 0 := by
    have ty : _ ∈ RadiiOfType σ := ⟨_, rfl, F.gal_pt σ⟩
    obtain ⟨c, e⟩ := (Splits.single ℂ_[p] (deg (F.pt σ)) ((point K).factor σ)).dvd (x := F.l σ) (by simpa using ((hF.out hp σ).circle ty).dvd)
    have k (g : Weil p) (x : Fl p) : fontaineMap (g • Per.tch ℂ_[p] (algebraMap _ (Cfl p) (fz (-deg g) x))) = cp p ℂ_[p] (σC (gal g) x.untilt) := by
      rw [Per.weil_smul_teichmuller, weil_smul_algebraMap_tilt, ← inf_tm', fontaineMap_inf_eq_theta, theta_teichmuller_eq_untilt₂, untilt_σF]
      change cp p _ (σC _ (fz _ (fz _ x)).untilt) = _
      rw [← fz_add, add_neg_cancel]; rfl
    rw [per, e, smul_mul', fontaineMap_mul, Factor.d, smul_sub, smul_one, map_sub, fontaineMap_one, Factor.u, smul_comm, map_smul, zpow_one, zpow_one, Point.factor, k,
      show ((O.xS (point K).ϖ K.val).untilt : ℂ_[p]) = ((ofO (point K).ϖ : K) : Qp p) from O.untilt_xS_eq_sO K.val, σC_coe, F.gal_pt, cp_coe_eq_algebraMap, smul_eq_mul, ← map_mul,
      inv_mul_cancel₀ (point K).ϖ_ne, map_one, sub_self, zero_mul]
  refine ⟨fun h => by_contra fun ne => ?_, fun h => h ▸ z⟩
  obtain ⟨a, b, e⟩ := F.isCoprime_l hp τ ne
  rw [per] at h z
  simpa [fontaineMap_mul, fontaineMap_one, h, z] using congrArg (fun x => fontaineMap (F.pt σ • x)) e

theorem l_of_dvd (F' : Frame K) (h : F.l σ ∣ F'.l σ) : ∃ c : ℂ_[p], c ≠ 0 ∧ F'.l σ = c • F.l σ := by
  obtain ⟨x, e⟩ := h
  obtain ⟨Φ, hΦ⟩ := exists_isFrob K
  have k := F'.smul_l σ Φ
  rw [e, smul_mul', F.smul_l, smul_mul_assoc] at k
  replace k := smul_right_injective _ ((map_ne_zero (algebraMap (Qp p) ℂ_[p])).2 ((map_ne_zero σ).2 (recip Φ).ne_zero)) k
  obtain ⟨c, rfl⟩ := exists_const hΦ.1 ((hF.out hp σ).isClosedEmbedding.injective k)
  exact ⟨c, fun h => F'.l_ne σ (by simp [e, h]), by rw [e, mul_comm, Algebra.smul_def]⟩

theorem isStd_of_dvd (F' : Frame K) (h : ∀ σ, F.l σ ∣ F'.l σ) : F'.IsStd := ⟨fun _ σ J => (hF.out hp σ J).imp fun S k => ⟨k.1, k.2.trans (by
  obtain ⟨c, c0, e⟩ := F.l_of_dvd hp σ F' (h σ)
  rw [e, Algebra.smul_def]
  exact (associated_unit_mul_right _ _ (c0.isUnit.map _)).map _)⟩⟩

end Frame
end ArtinSoluble.L.Blk
