import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part54
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part38

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
section
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
def ForAllGeneralDiscData (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → Subgroup Y.Q → IntermediateField (Qb p) T.KK → CurveTowers.T.L.ResidueDisc₂ T.KK → T.KK → Prop) : Prop :=
  K.AV fun p _ Y T v D ζ U s => ∀ W, CurveTowers.T.L.IsDiscParameter₂ v D (fx _ T.af U) W s → R p Y T v D ζ U (fx _ T.af U) W s
def GeneralDiscFirstLemma : Prop := ForAllGeneralDiscData fun p _ _ T _ D _ _ L W s => ∀ ϖ : Qb p, ϖ ≠ 0 → ‖ϖ‖ < 1 → (∃ w, LiesOverCircle T W s ‖ϖ‖ w) ∧ ∀ w X D', LiesOverCircle T W s ‖ϖ‖ w → ϖ • X = s → D' = (D X)⁻¹ • D → IsSmoothWithCoordinate w D' L X ∧ (∀ w', LiesOverCircle T W s ‖ϖ‖ w' → ∀ a ∈ L, w' a = w a) ∧
  ∃ W', CurveTowers.T.L.IsDiscParameter₂ w D' L W' (X - 1) ∧ ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W' V ↔ CurveTowers.T.L.PlaceLiesInLocalDisc p W V ∧ ∃ c : Qb p, ‖c - 1‖ < 1 ∧ V.valuation (X - algebraMap _ _ c) < 1
def GeneralDiscSecondLemma : Prop := ForAllGeneralDiscData fun p _ _ T v D ζ U L W s => ∀ (τ : U →* Multiplicative ℤ_[p]) m, v (D s) = 1 → B.IsUnbranchedOverDisc T (τ.ker.map U.subtype) U W → IsLeadApproximation T v D ζ τ m 1 → v m = 1 → HasPowerOrderAt T v D L W s m 0 0 →
  Function.Surjective τ ∧ ∃ κ : Qb p, ‖κ‖ = 1 ∧ ∀ k, ∃ y, Km T ζ τ k y ∧ ∀ ρ w, 0 < ρ → ρ < 1 → LiesOverCircle T W s ρ w → w (y ^ p ^ k - 1 - κ • s) < ρ
end
section
open IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open AbsoluteGrothendieck.L0 (Qb)
theorem x_c1 (h0 : B.H0') : GeneralDiscFirstLemma := by
  intro p hp Y T v D ζ U s na vc _ sm W dk ϖ ϖ0 ϖ1
  have d0 := sm.2.2.2.1
  have DL : ∀ a ∈ fx (Qb p) T.af U.toSubgroup, D a ∈ fx (Qb p) T.af U.toSubgroup := fun a h => (sm.2.2.2.2 a h).1
  have tr : ∀ y, D y ≠ 0 → Transcendental (Qb p) y := fun y h => A.P.k0_tr T h
  have al : ∀ y, D y ≠ 0 → Algebra.IsAlgebraic (Qb p)⟮y⟯ T.KK := fun y h => B.isAlgebraic_adjoin_branchedGaloisCover T (tr y h)
  have em := (h0 p T.KK v D _ Y.odd na vc s (al s d0) d0).1 W dk
  have hc := em.2.1
  have aL := em.1
  have fr := em.2.2.1
  obtain ⟨hs, φ, hX, hC, bd, fd, der, dv⟩ := exists_disc_powerSeries_expansion hc dk
  have tr1 := c1_tr hs hX hC dv
  have Dx : ∀ x : T.KK, ϖ • x = s → D x ≠ 0 := fun x e o => d0 (by rw [← e, D.map_smul, o, smul_zero])
  have G : ∀ w : AbsoluteValue T.KK ℝ, LiesOverCircle T W s ‖ϖ‖ w → ∀ x, ϖ • x = s → (∀ a : Qb p, ‖a‖ ≤ 1 → w (x - algebraMap _ _ a) = 1) ∧ ∀ a : W.A, IsGreatest (Set.range fun n => ‖coeff n (φ a)‖ * ‖ϖ‖ ^ n) (w a) :=
    fun w ck x e => by
      have hx := abv_circleCoordinate_sub_const_eq_one (fun c => (ck.2.1 c).1) ϖ0 e fun c => (ck.2.1 c).2
      exact ⟨hx, isGreatest_norm_coeff_mul_pow ck.1 (fun c => (ck.2.1 c).1) hx (tr x (Dx x e)) ϖ1 e ck.2.2 tr1⟩
  refine ⟨?_, fun w x D' ck e hD => ?_⟩
  · have e : ϖ • (ϖ⁻¹ • s) = s := by rw [smul_smul, mul_inv_cancel₀ ϖ0, one_smul]
    obtain ⟨R, g, RA⟩ := c1_ring W.A φ hc hC hs hX bd ϖ0 ϖ1.le e
    obtain ⟨w, naw, vcw, wR⟩ := c1_abs (tr _ (Dx _ e)) (al _ (Dx _ e)) g
    have hx : ∀ a : Qb p, ‖a‖ ≤ 1 → w (ϖ⁻¹ • s - algebraMap _ _ a) = 1 := fun a h => by
      have k := g.2 a h
      refine le_antisymm ((wR _).2 ((R.valuation_le_one_iff _).1 k.le)) ?_
      have := (wR (ϖ⁻¹ • s - algebraMap _ _ a)⁻¹).2 ((R.valuation_le_one_iff _).1 (by rw [map_inv₀, k, inv_one]))
      rwa [map_inv₀, inv_le_one₀ (w.pos (ne_zero_of_valuation_eq_one₂ k))] at this
    exact ⟨w, naw, fun c => ⟨vcw c, c1_lin naw vcw ϖ0 e hx c⟩, fun a h => (wR a).2 (RA a h)⟩
  obtain ⟨hx, gn⟩ := G w ck x e
  obtain ⟨naw, cw, le1⟩ := id ck
  have vcw := fun c => (cw c).1
  have xL : x ∈ fx (Qb p) T.af U.toSubgroup := by
    rw [show x = ϖ⁻¹ • s by rw [← e, smul_smul, inv_mul_cancel₀ ϖ0, one_smul]]
    exact IntermediateField.smul_mem _ (aL s hs)
  have dr := normalized_derivation_abv_le naw vcw e d0 DL xL fr der gn hD
  have wx : w x = 1 := by simpa using hx 0 (by simp)
  obtain ⟨pt, un, -⟩ := id dk
  have vs : v s = 1 := by
    obtain ⟨m, φe, f1, f2⟩ := em.2.2.2
    exact le_antisymm (pt.1 _ (W.W.mem_of_valuation_le_one _ un.2.1.le)) (by simpa [f1] using (f2 ⟨s, m⟩).2.1.2 ⟨1, rfl⟩)
  have ev : W.W.valuation (s - algebraMap _ _ ϖ) = W.W.valuation s := Valuation.map_sub_eq_of_lt_left _ (valuation_lt_valuation_of_abv_lt_one pt (by rw [vc]; exact ϖ1) vs)
  have dkσ := B.disc_reparametrization_holds p T.KK v D _ Y.odd na vc s (al s d0) d0 W (s - algebraMap _ _ ϖ) (sub_mem hs (hc ϖ ϖ1.le)) dk
    ⟨sub_mem un.1 (IntermediateField.algebraMap_mem _ ϖ), ev ▸ un.2.1, fun a h l => ev ▸ un.2.2 a h l⟩
  obtain ⟨hs2, φ2, hX2, hC2, -, fd2, -, dv2⟩ := exists_disc_powerSeries_expansion hc dkσ
  have e2 : ϖ • (x - 1) = s - algebraMap _ _ ϖ := by rw [smul_sub, e, Algebra.algebraMap_eq_smul_one]
  have hx2 := abv_circleCoordinate_sub_const_eq_one vcw ϖ0 e2 fun c => by
    rw [show s - algebraMap _ T.KK ϖ - algebraMap _ _ c = s - algebraMap _ _ (ϖ + c) by rw [map_add]; ring, (cw _).2, max_norm_norm_add_eq_max]
  have DX2 : D (x - 1) ≠ 0 := by rw [map_sub, D.map_one_eq_zero, sub_zero]; exact Dx x e
  have gn2 := isGreatest_norm_coeff_mul_pow naw vcw hx2 (tr _ DX2) ϖ1 e2 le1 (c1_tr hs2 hX2 hC2 dv2)
  obtain ⟨A', le, em'⟩ := c1_em vcw ϖ0 ϖ1.le e2 aL hc hC2 hs2 hX2 fr fd2 gn2
  obtain ⟨W', dkw, inc⟩ := (h0 p T.KK w D' _ Y.odd naw vcw (x - 1) (al _ DX2) (by rw [map_sub, D'.map_one_eq_zero, sub_zero, dr.1]; exact one_ne_zero)).2 A' em'
  have i : ∀ a ∈ W.A, a ∈ W'.A := fun a h => inc a (le h) (le1 a h)
  refine ⟨⟨residueNotPthPower_of_derivation naw vcw xL wx dr, exists_discrete_subfield_with_pBasis naw vcw ϖ0 ϖ1 e aL hc hC hs hX fr bd fd gn tr1, exists_abv_sub_const_lt_one_of_near_pows naw vcw (fun c h => i _ (hc c h)) dkw, by rw [dr.1]; exact one_ne_zero,
    fun a h => ⟨(dr.2 a h).1, by rw [dr.1, map_one, mul_one]; exact (dr.2 a h).2⟩⟩, fun w' ck' a h => ?_, W', dkw, c1_sz ϖ0 ϖ1 e hc vcw le1 hx dk dkw i⟩
  have eq : ∀ a : W.A, w' a.1 = w a.1 := fun a => ((G w' ck' x e).2 a).unique (gn a)
  obtain ⟨b, bA, b0, eA⟩ := fr a h
  have := eq ⟨_, eA⟩
  rw [show ((⟨a * b, eA⟩ : W.A) : T.KK) = a * b from rfl, map_mul, map_mul, eq ⟨b, bA⟩] at this
  exact mul_right_cancel₀ (w.pos b0).ne' this
end
section
open Filter IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.B Multiplicative
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
theorem generalDiscSecondLemma_of_lu (lu : K.SmoothLayersFormModPower) : GeneralDiscSecondLemma := by
  intro p _ Y T v D ζ U s na vc hz sm W dk τ m ds ur ld vm mo
  obtain ⟨-, -, -, l4⟩ := lu p Y T v D ζ U s na vc hz sm
  obtain ⟨sA, φ, H⟩ := exists_dmH_of_Dk dk
  have pt := dk.1
  have Ds0 : D s ≠ 0 := sm.2.2.2.1
  have s0 : s ≠ 0 := fun o => Ds0 (by rw [o, map_zero])
  obtain ⟨κ, h, hL, hW, hv⟩ := mo
  simp only [pow_zero, pow_one, zpow_zero, mul_one] at hv
  obtain ⟨vh, hWW⟩ := val_eq_one_and_mem_of_valuation_sub_one_lt pt hW
  have vk : v (κ • (h * D s)) = ‖κ‖ := by rw [Algebra.smul_def, map_mul, map_mul, vc, vh, ds, mul_one, mul_one]
  have κ1 : ‖κ‖ = 1 := by
    refine le_antisymm (not_lt.1 fun o => ?_) ?_
    · have := na m (-(m - κ • (h * D s)))
      rw [← sub_eq_add_neg, sub_sub_cancel, vk, v.map_neg, vm] at this
      exact absurd this (not_le.2 (max_lt o hv))
    · have := na (κ • (h * D s)) (m - κ • (h * D s))
      rw [add_sub_cancel, vk, vm] at this
      exact this.trans (max_le le_rfl hv.le)
  rw [κ1] at hv
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 ld.2
  have nq : ∀ x y : Qb p, ‖x‖ < 1 → ‖y‖ < 1 → ‖x + y‖ < 1 := fun x y a b => by
    rw [← vc] at a b ⊢
    rw [map_add]; exact et_alt na a b
  have un : ∃ d, IsUnit (τ d).toAdd := by
    by_contra o
    have dv : ∀ d, (p : ℤ_[p]) ^ 1 ∣ (τ d).toAdd := fun d => by
      rw [pow_one]
      exact PadicInt.norm_lt_one_iff_dvd _ |>.1 (PadicInt.mem_nonunits.1 fun u => o ⟨d, u⟩)
    obtain ⟨y, hy⟩ := (l4 τ (1 + K0) ld.1).1
    have hx := Km_pow_of_Km_add hz hy
    have xL : y ^ p ^ K0 ∈ fx (Qb p) T.af U := (tower_mem_fixedField_iff T _ _).2 fun d hd => (g2_kf hz hx ⟨d, hd⟩).2 (dv _)
    have b := (sm.2.2.2.2 _ xL).2
    have e : (p : T.KK) ^ (1 + K0) * D y / y = p * (D (y ^ p ^ K0) / y ^ p ^ K0) := by
      rw [g2_dp D hy.1, Nat.cast_pow, pow_add, pow_one]; ring
    have c := hK0 (1 + K0) (by omega) y hy
    rw [e] at c
    have vp : v (p : T.KK) < 1 := by
      have := g2_nz (p := p) (ζ := ζ 1) (by simpa using (hz 1).1)
      rw [show (p : T.KK) = algebraMap (Qb p) T.KK p by simp, vc]
      by_contra q
      have q2 : (1 : ℝ) ≤ ‖(p : Qb p)‖ ^ 2 := one_le_pow₀ (not_lt.1 q)
      exact absurd (q2.trans this.2) (not_le.2 (pow_lt_one₀ (norm_nonneg _) this.1 (Fact.out : p.Prime).ne_zero))
    have s1 : v (p * (D (y ^ p ^ K0) / y ^ p ^ K0)) < 1 := by
      rw [map_mul, map_div₀]
      refine (mul_le_of_le_one_right (v.nonneg _) ?_).trans_lt vp
      rw [ds, mul_one] at b
      exact div_le_one_of_le₀ b (v.nonneg _)
    have := K.absoluteValue_sub_lt_of_lt₂ na s1 c
    rw [sub_sub_cancel, vm] at this
    exact lt_irrefl _ this
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have key : ∀ K, K0 ≤ K → ∃ y, Km T ζ τ K y ∧ ∃ e2 ∈ W.A, ∃ a1 : Qb p, ‖a1 - κ‖ < 1 ∧ y ^ p ^ K = 1 + s * (algebraMap _ _ a1 + s * e2) := by
    intro K hK
    obtain ⟨y0, hy0⟩ := (l4 τ K ld.1).1
    have fL : y0 ^ p ^ K ∈ fx (Qb p) T.af U := (tower_mem_fixedField_iff T _ _).2 fun d hd => (g2_kf hz (isKummerRoot_pow hz hy0 _) ⟨d, hd⟩).2 (by simp)
    obtain ⟨⟨b, bA, b0, abA⟩, -⟩ := dk.2.2.2.2.1 _ fL
    obtain ⟨γa, la, εa, γa0, hla, ia, ea⟩ := exists_eq_smul_h0P_mul_unit H vc ⟨_, abA⟩ (fun o => mul_ne_zero (pow_ne_zero _ hy0.1) b0 (congrArg Subtype.val o))
    obtain ⟨γb, lb, εb, γb0, hlb, ib, eb⟩ := exists_eq_smul_h0P_mul_unit H vc ⟨b, bA⟩ (fun o => b0 (congrArg Subtype.val o))
    replace ea : y0 ^ p ^ K * b = γa • (h0P s la * εa.1) := ea
    replace eb : b = γb • (h0P s lb * εb.1) := eb
    have εa0 : εa.1 ≠ 0 := fun o => mul_ne_zero (pow_ne_zero _ hy0.1) b0 (by rw [ea, o, mul_zero, smul_zero])
    have εb0 : εb.1 ≠ 0 := fun o => b0 (by rw [eb, o, mul_zero, smul_zero])
    have A0 : algebraMap (Qb p) T.KK γa ≠ 0 := (map_ne_zero _).2 γa0
    have B0 : algebraMap (Qb p) T.KK γb ≠ 0 := (map_ne_zero _).2 γb0
    have ε0 : εa.1 * εb.1⁻¹ ≠ 0 := mul_ne_zero εa0 (inv_ne_zero εb0)
    have εm : εa.1 * εb.1⁻¹ ∈ W.A := mul_mem εa.2 ib
    have εi : (εa.1 * εb.1⁻¹)⁻¹ ∈ W.A := by rw [mul_inv, inv_inv]; exact mul_mem ia εb.2
    obtain ⟨y1, hy1, e1⟩ := exists_Km_pow_eq_smul_of_h0P hz H vc ur (div_ne_zero γa0 γb0) ε0 εm εi _ la lb y0 rfl hla hlb hy0 (by
      rw [eb, Algebra.smul_def, Algebra.smul_def] at ea
      rw [Algebra.smul_def, map_div₀]
      field_simp
      linear_combination ea)
    have ue : φ ⟨_, εm⟩ * φ ⟨_, εi⟩ = 1 := by rw [← map_mul, show (⟨_, εm⟩ * ⟨_, εi⟩ : W.A) = 1 from Subtype.ext (mul_inv_cancel₀ ε0), map_one]
    obtain ⟨-, vε, n0⟩ := inv_mem_of_expansion_mul_eq_one H ⟨_, εm⟩ (expansion_mem_h0R H ⟨_, εi⟩) ue
    have e00 : coeff 0 (φ ⟨_, εm⟩) ≠ 0 := norm_ne_zero_iff.1 (by rw [n0]; exact one_ne_zero)
    obtain ⟨e0, he0⟩ : ∃ e0, e0 = coeff 0 (φ ⟨_, εm⟩) := ⟨_, rfl⟩
    rw [← he0] at n0 e00
    have pK : 0 < p ^ K := pow_pos (Fact.out : p.Prime).pos K
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((γa / γb * e0)⁻¹) pK
    have r0 : r ≠ 0 := fun o => by
      rw [o, zero_pow pK.ne'] at hr
      exact inv_ne_zero (mul_ne_zero (div_ne_zero γa0 γb0) e00) hr.symm
    have hy := Km_mul_of_mem_fixedField hy1 (IntermediateField.algebraMap_mem _ r) ((map_ne_zero (algebraMap (Qb p) T.KK)).2 r0)
    have iA : algebraMap _ T.KK e0⁻¹ ∈ W.A := algebraMap_mem_discRing_of_norm_le_one H vc (by rw [norm_inv, n0, inv_one])
    have E0 : algebraMap (Qb p) T.KK e0 ≠ 0 := (map_ne_zero _).2 e00
    obtain ⟨f, hf⟩ : ∃ f : W.A, f = ⟨_, iA⟩ * ⟨_, εm⟩ := ⟨_, rfl⟩
    have f1 : f.1 = algebraMap _ T.KK e0⁻¹ * (εa.1 * εb.1⁻¹) := by rw [hf]; rfl
    have ef : (y1 * algebraMap _ _ r) ^ p ^ K = f.1 := by
      rw [f1, mul_pow, e1, ← map_pow, hr, Algebra.smul_def, mul_inv, map_mul, map_inv₀, map_inv₀, map_div₀]
      field_simp
    have φf : φ f = C e0⁻¹ * φ ⟨_, εm⟩ := by rw [hf, map_mul, H.c ⟨_, iA⟩ _ rfl]
    have f0c : coeff 0 (φ f) = 1 := by rw [φf, coeff_C_mul, ← he0, inv_mul_cancel₀ e00]
    have vf : v f.1 = 1 := by rw [f1, map_mul, vc, norm_inv, n0, inv_one, one_mul]; exact vε
    have ff0 : f.1 ≠ 0 := fun o => by rw [o, map_zero] at vf; exact zero_ne_one vf
    obtain ⟨g1, q1, p1⟩ := exists_eq_coeff_zero_add_parameter_mul dk H s0 f
    obtain ⟨e2, q2, -⟩ := exists_eq_coeff_zero_add_parameter_mul dk H s0 g1
    rw [f0c] at q1 p1
    obtain ⟨f', df, φf'⟩ := H.der f
    have c0' : coeff 0 (φ f') = coeff 0 (φ g1) := by rw [φf', coeff_derivative, p1]; simp
    have c := hK0 K hK _ hy
    have dfe : (p : T.KK) ^ K * D (y1 * algebraMap _ _ r) / (y1 * algebraMap _ _ r) = f'.1 * D s / f.1 := by
      rw [df, ← ef, g2_dp D hy.1, Nat.cast_pow]; ring
    rw [dfe] at c
    obtain ⟨bh, bhA, vb⟩ := (dk.2.2.2.2.1 h hL).2 hWW
    have κA : algebraMap _ T.KK κ ∈ W.A := algebraMap_mem_discRing_of_norm_le_one H vc κ1.le
    obtain ⟨E, hE⟩ : ∃ E : W.A, E = f' - ⟨_, κA⟩ * ⟨bh, bhA⟩ * f := ⟨_, rfl⟩
    have vE : v E.1 < 1 := by
      have id : E.1 = ((f'.1 * D s / f.1 - m) + (m - κ • (h * D s))) * (f.1 / D s) + algebraMap _ _ κ * (h - bh) * f.1 := by
        rw [hE]
        show f'.1 - algebraMap _ _ κ * bh * f.1 = _
        rw [Algebra.smul_def]
        field_simp
        ring
      rw [id]
      refine et_alt na ?_ ?_
      · rw [map_mul, map_div₀, vf, ds, div_one, mul_one]; exact et_alt na c hv
      · rw [map_mul, map_mul, vc, κ1, vf, one_mul, mul_one]; exact vb
    have cE : ‖coeff 0 (φ E)‖ < 1 := ((H.g E).2 ⟨0, rfl⟩).trans_lt vE
    obtain ⟨bh', qb, -⟩ := exists_eq_coeff_zero_add_parameter_mul dk H s0 ⟨bh, bhA⟩
    replace qb : bh = algebraMap _ _ (coeff 0 (φ ⟨bh, bhA⟩)) + s * bh'.1 := qb
    have β1 : ‖coeff 0 (φ ⟨bh, bhA⟩) - 1‖ < 1 := norm_lt_one_of_valuation_const_lt_one pt (by
      have : algebraMap _ T.KK (coeff 0 (φ ⟨bh, bhA⟩) - 1) = -(h - bh) + (h - 1) - s * bh'.1 := by
        rw [map_sub, map_one]; linear_combination -qb
      rw [this]
      refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ (by rw [Valuation.map_neg]; exact valuation_lt_one_of_val_lt_one pt vb) hW) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right' ((W.W.valuation_le_one_iff _).2 (dk.2.2.2.1 _ bh'.2))).trans_lt H.ws)
    have cE' : coeff 0 (φ E) = coeff 0 (φ g1) - κ * coeff 0 (φ ⟨bh, bhA⟩) := by
      rw [hE, map_sub, map_mul, map_mul, H.c ⟨_, κA⟩ κ rfl, map_sub, coeff_zero_mul_powerSeries, coeff_zero_mul_powerSeries, coeff_zero_C, c0', f0c, mul_one]
    refine ⟨_, hy, e2.1, e2.2, coeff 0 (φ g1), ?_, by rw [ef, q1, q2, map_one]⟩
    have := nq _ _ (cE' ▸ cE) (show ‖κ * (coeff 0 (φ ⟨bh, bhA⟩) - 1)‖ < 1 by rw [norm_mul, κ1, one_mul]; exact β1)
    rwa [show coeff 0 (φ g1) - κ * coeff 0 (φ ⟨bh, bhA⟩) + κ * (coeff 0 (φ ⟨bh, bhA⟩) - 1) = coeff 0 (φ g1) - κ by ring] at this
  refine ⟨padicHom_surjective_of_isUnit τ ld.1 un.choose_spec, κ, κ1, fun k => ?_⟩
  obtain ⟨y, hy, e2, m2, a1, ha, e⟩ := key (k + K0) (by omega)
  refine ⟨y ^ p ^ K0, Km_pow_of_Km_add hz hy, fun ρ w r0 r1 ck => ?_⟩
  have ws : w s = ρ := by
    have := (ck.2.1 0).2
    rwa [map_zero, sub_zero, norm_zero, max_eq_left r0.le] at this
  have id : (y ^ p ^ K0) ^ p ^ k - 1 - κ • s = s * (algebraMap _ _ (a1 - κ) + s * e2) := by
    rw [← pow_mul, ← pow_add, add_comm K0 k, e, Algebra.smul_def, map_sub]; ring
  rw [id, map_mul, ws]
  have : w (algebraMap _ _ (a1 - κ) + s * e2) < 1 := et_alt ck.1 (by rw [(ck.2.1 _).1]; exact ha) (by
    rw [map_mul, ws]; exact (mul_le_of_le_one_right r0.le (ck.2.2 e2 m2)).trans_lt r1)
  exact mul_lt_of_lt_one_right r0 this
end
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
theorem passageToBoundary_of_generalDiscFirstLemma (lu : K.SmoothLayersFormModPower) (c1 : GeneralDiscFirstLemma) : CurveTowers.X.CompleteCurveBoundary := by
  rintro p hp Y T v D s - hv hc - - ζ - - W hζ - - sm dk
  let U : OpenSubgroup Y.Q := ⊤
  classical
  have ⟨pt, un, mA, AW, fr, sA, φ, φs, hφ, ex, st⟩ := dk
  let 𝓕 : Filter (AbsoluteValue T.KK ℝ) := (𝓝[<] (1 : ℝ)).bind fun ρ => 𝓟 {w | ∃ ϖ : Qb p, ‖ϖ‖ = ρ ∧ LiesOverCircle T W s ρ w}
  have ri : ∀ {R}, (∀ᶠ w in 𝓕, R w) → HoldsNearBoundary T W s R := fun h => (eventually_bind.1 h).mono fun ρ o ϖ w a b => o ⟨ϖ, a, b⟩
  have ws : ∀ {ϖ : Qb p} {w}, LiesOverCircle T W s ‖ϖ‖ w → w s = ‖ϖ‖ := fun c => by simpa using (c.2.1 0).2
  have e1 : ∀ᶠ w in 𝓕, ∃ ϖ : Qb p, ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧ LiesOverCircle T W s ‖ϖ‖ w := eventually_bind.2 (mem_of_superset (Ioo_mem_nhdsLT one_pos) fun ρ o w ⟨ϖ, a, b⟩ => ⟨ϖ, norm_pos_iff.1 (a ▸ o.1), a ▸ o.2, a ▸ b⟩)
  have ts : Tendsto (· s) 𝓕 (𝓝 1) := fun S o => show ∀ᶠ w in 𝓕, w s ∈ S from eventually_bind.2 (mem_of_superset (mem_nhdsWithin_of_mem_nhds o) fun ρ m w ⟨ϖ, a, b⟩ => by subst a; exact (congrArg (· ∈ S) (ws b)).mpr m)
  clear_value 𝓕
  have ev : ∀ᶠ w : AbsoluteValue T.KK ℝ in 𝓕, IsNonarchimedean w ∧ ∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖ := e1.mono fun w ⟨_, _, _, c⟩ => ⟨c.1, fun x => (c.2.1 x).1⟩
  have e2 : ∀ a : W.A, ∀ᶠ w in 𝓕, w (s * a) < 1 := fun a => e1.mono fun w ⟨_, _, l, c⟩ => (w.map_mul _ _).trans_lt ((mul_le_of_le_one_right (w.nonneg s) (c.2.2 a a.2)).trans_lt (ws c ▸ l))
  have s0 : s ≠ 0 := fun o => sm.2.2.2.1 (by rw [o, map_zero])
  have sp : ∀ a : W.A, ∃ (b : Qb p) (a' : W.A), a.1 = algebraMap _ _ b + s * a' ∧ ‖b‖ ≤ 1 ∧ φ a = PowerSeries.C b + PowerSeries.X * φ a' := fun a => by
    obtain ⟨V, z, l⟩ := ex 0 (by simp)
    obtain ⟨b, -, -, m⟩ := (st V 0 z l).2 a
    rw [map_zero, sub_zero] at m
    have e : (a - ⟨s, sA⟩ * ⟨_, m⟩ : W.A).1 = algebraMap _ _ b := by simp [mul_div_cancel₀ _ s0]
    exact ⟨b, ⟨_, m⟩, by simp [mul_div_cancel₀ _ s0], by rw [← hc, ← e]; exact ((mA _).1 (Subtype.property _)).2.1, by rw [← (hφ _).1 b e, map_sub, map_mul, φs, sub_add_cancel]⟩
  have t1 : ∀ (n : ℕ) (a : W.A), ‖PowerSeries.coeff n (φ a)‖ = 1 → Tendsto (· a.1) 𝓕 (𝓝 1) := fun n => n.strong_induction_on fun n ih a o => by
    obtain ⟨b, a', x, y, z⟩ := sp a
    rcases y.eq_or_lt with y | y
    · exact tendsto_const_nhds.congr' ((ev.and (e2 a')).mono fun w k => ((abv_eq_of_abv_sub_lt₂ k.1.1 (by rw [x, add_sub_cancel_left, k.1.2, y]; exact k.2)).trans ((k.1.2 b).trans y)).symm)
    rcases n with _ | n
    · exact (y.ne (by simpa [z] using o)).elim
    have t := ts.mul (ih n n.lt_succ_self a' (by simpa [z, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C] using o))
    rw [mul_one] at t
    exact t.congr' ((ev.and (t.eventually_const_lt y)).mono fun w k => ((abv_eq_of_abv_sub_lt₂ k.1.1 (by rw [x, add_sub_cancel_right, k.1.2, w.map_mul]; exact k.2)).trans (w.map_mul _ _)).symm)
  have t2 : ∀ a ∈ W.A, Tendsto (· a) 𝓕 (𝓝 (v a)) := fun a m => (eq_or_ne a 0).elim (fun o => by simpa [o] using tendsto_const_nhds) fun a0 => by
    obtain ⟨n, e⟩ := (hφ ⟨a, m⟩).2.1.1
    replace e : ‖PowerSeries.coeff n (φ ⟨a, m⟩)‖ = v a := e
    generalize PowerSeries.coeff n (φ ⟨a, m⟩) = c at e
    have c0 := e ▸ v.pos a0
    have y : v (c⁻¹ • a) = 1 := by rw [abv_smul_eq_norm_mul hc, norm_inv, ← e, inv_mul_cancel₀ c0.ne']
    have x := (mA _).2 ⟨SMulMemClass.smul_mem _ ((mA a).1 m).1, y.le, fun V z => Algebra.smul_def c⁻¹ a ▸ mul_mem (z.1.2 _ (isAlgebraic_algebraMap _)) (((mA a).1 m).2.2 V z)⟩
    obtain ⟨k, z⟩ := (hφ ⟨_, x⟩).2.1.1
    rw [← e, ← mul_one ‖c‖]
    exact ((t1 k _ (z.trans y)).const_mul ‖c‖).congr' (ev.mono fun w k => by simp only [← abv_smul_eq_norm_mul k.2, smul_inv_smul₀ (norm_pos_iff.1 c0)])
  have t3 : ∀ a : fx (Qb p) T.af U, Tendsto (· a.1) 𝓕 (𝓝 (v a)) := fun a => by
    obtain ⟨b, x, b0, y⟩ := (fr a a.2).1
    simpa only [← map_div₀, mul_div_cancel_right₀ _ b0, Pi.div_def] using (t2 _ y).div (t2 b x) (v.pos b0).ne'
  have t4 : ∀ a ∈ fx (Qb p) T.af U, ∀ ρ > v a, ∀ᶠ w in 𝓕, w a < ρ := fun a m ρ l => (t3 ⟨a, m⟩).eventually_lt_const l
  have bs : ∀ ρ > v (D s), ∀ᶠ w in 𝓕, ∃ t, IsSmoothWithCoordinate w D (fx (Qb p) T.af U) t ∧ w (D t) < ρ := fun ρ l => by
    filter_upwards [e1, ((t3 ⟨D s, (sm.2.2.2.2 s sm.1.1).1⟩).div ts one_ne_zero).eventually_lt_const (u := ρ) (by rwa [div_one])] with w ⟨ϖ, a, b, c⟩ x
    obtain ⟨⟨m1, m2, m3, -, m4⟩, -⟩ := (c1 p Y T v D ζ U s hv hc hζ sm W dk ϖ a b).2 w (ϖ⁻¹ • s) _ c (smul_inv_smul₀ a s) rfl
    have d0 : D (ϖ⁻¹ • s) ≠ 0 := by rw [D.map_smul]; exact smul_ne_zero (inv_ne_zero a) sm.2.2.2.1
    refine ⟨_, ⟨m1, m2, m3, d0, fun y o => ⟨(sm.2.2.2.2 y o).1, ?_⟩⟩, by rwa [D.map_smul, abv_smul_eq_norm_mul fun x => (c.2.1 x).1, norm_inv, ← ws c, inv_mul_eq_div]⟩
    have := (m4 y o).2
    rwa [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ d0, w.map_one, mul_one, w.map_mul, map_inv₀, inv_mul_le_iff₀' (w.pos d0)] at this
  refine fun a m => ⟨fun l => ri ?_, fun e ⟨ce, ld⟩ => ?_⟩
  · obtain ⟨b, x, y⟩ := (fr a m).2 ((W.W.valuation_le_one_iff a).1 l.le)
    obtain ⟨c, b', z, u, -⟩ := sp ⟨b, x⟩
    have k := W.valuation.map_sub_lt (W.valuation.map_sub_lt l (W.W.mem_nonunits_iff.1 (W.W.mem_nonunits_iff_or.2 ((eq_or_ne (a - b) 0).imp_right fun o i => ((inv_le_one₀ (v.pos o)).1 (map_inv₀ v _ ▸ pt.1 _ i)).not_gt y))))
      ((map_mul _ s b'.1).trans_lt (mul_lt_one_of_lt_of_le un.2.1 ((W.W.valuation_le_one_iff _).2 (AW _ b'.2))))
    rw [sub_sub_cancel, show b = _ from z, add_sub_cancel_right, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at k
    replace u : ‖c‖ < 1 := u.lt_of_ne fun o => k.elim (fun i => by simp [(map_eq_zero _).1 i] at o) fun i => i (map_inv₀ (algebraMap (Qb p) T.KK) c ▸ pt.2.2.1 _ (by simp [o]))
    filter_upwards [ev, e2 b', t4 _ (sub_mem m ((mA b).1 x).1) 1 y] with w w1 w2 w3
    exact sub_add_cancel a b ▸ st_lt w1.1 w3 ((congrArg w z).trans_lt (st_lt w1.1 (w1.2 c ▸ u) w2))
  obtain ⟨K, k0, k⟩ := exists_uniform_different_bound T D le_rfl U.isOpen
  obtain ⟨s', m', -⟩ := k v s hv hc sm
  choose y hy using fun n => ((lu p Y T v D ζ U s' hv hc hζ m').2.2.2 e n ce).1
  have p1 : ‖(p : Qb p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨n, n1, n2⟩ := (ld.and (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) p1).mul_const (K * (v (D s) + 1))).eventually_lt_const (ld.exists.elim fun n o => (zero_mul _).trans_lt ((v.nonneg _).trans_lt (o _ (hy n)))))).exists
  obtain ⟨r, r1, r2⟩ := exists_between (max_lt (n1 _ (hy n)) n2)
  refine ⟨r, r2, ri ?_⟩
  filter_upwards [ev, bs _ (lt_add_one _), t4 _ (sub_mem (logDeriv_kummerRoot_mem_and_abv_le hζ m' (hy n)).1 m) r (max_lt_iff.1 r1).1] with w ⟨w1, w2⟩ ⟨t, a₁, b⟩ c
  obtain ⟨t', a', b'⟩ := k w t w1 w2 a₁
  refine ⟨ce, (((lu p Y T w D ζ U t' w1 w2 hζ a').2.2.2 e n ce).2 r _ (hy n) (lt_of_le_of_lt ?_ (max_lt_iff.1 r1).2)).2.mono fun j o x i => sub_add_sub_cancel (_ : T.KK) _ a ▸ st_lt w1 (o x i) c⟩
  rw [w.map_mul, w.map_pow, ← map_natCast (algebraMap (Qb p) _), w2]
  exact mul_le_mul_of_nonneg_left (b'.trans (mul_le_mul_of_nonneg_left b.le k0)) (by positivity)
end ProPGrothendieck.CurveTowers.W
