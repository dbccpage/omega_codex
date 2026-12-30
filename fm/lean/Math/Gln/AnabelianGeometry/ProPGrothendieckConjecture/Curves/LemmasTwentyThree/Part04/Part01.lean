import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.B Multiplicative
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {R : ValuationSubring F} (pt : IsSpecialFibrePoint₂ p v R)
include pt
theorem valuation_lt_one_of_val_lt_one {x : F} (h : v x < 1) : R.valuation x < 1 := (valuation_lt_one_iff_eq_zero_or_inv_notMem₂₄ R x).2 (by
  by_cases o : x = 0
  · exact .inl o
  · exact .inr fun m => absurd (pt.1 _ m) (not_le.2 (by rw [map_inv₀]; exact (one_lt_inv₀ (v.pos o)).2 h)))
theorem norm_lt_one_of_valuation_const_lt_one {c : Qb p} (h : R.valuation (algebraMap _ F c) < 1) : ‖c‖ < 1 := by
  by_contra o
  have c0 : c ≠ 0 := fun z => o (by rw [z, norm_zero]; exact one_pos)
  rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem₂₄ R _).1 h with z | z
  · exact c0 ((_root_.map_eq_zero _).1 z)
  · exact z (by rw [← map_inv₀]; exact pt.2.2.1 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 o)))
theorem val_eq_one_and_mem_of_valuation_sub_one_lt {h : F} (hW : R.valuation (h - 1) < 1) : v h = 1 ∧ h ∈ R := by
  have q : R.valuation h = 1 := by
    have := Valuation.map_add_eq_of_lt_right (v := R.valuation) (x := h - 1) (y := 1) (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  have h0 : h ≠ 0 := fun z => by rw [z, map_zero] at q; exact zero_ne_one q
  have a := pt.1 h ((R.valuation_le_one_iff _).1 q.le)
  have b := pt.1 h⁻¹ ((R.valuation_le_one_iff _).1 (by rw [map_inv₀, q, inv_one]))
  rw [map_inv₀] at b
  exact ⟨le_antisymm a ((inv_le_one₀ (v.pos h0)).1 b), (R.valuation_le_one_iff _).1 q.le⟩
end
theorem padicHom_surjective_of_isUnit {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (τ : G →* Multiplicative ℤ_[p]) (c : Continuous τ) {d : G} (u : IsUnit (τ d).toAdd) : Function.Surjective τ := by
  have cl : IsClosed (Set.range τ) := (isCompact_range c).isClosed
  have all : ∀ x : ℤ_[p], ofAdd (x * (τ d).toAdd) ∈ Set.range τ := fun x =>
    PadicInt.denseRange_natCast.induction_on x (cl.preimage (continuous_ofAdd.comp (continuous_id.mul continuous_const))) fun n => ⟨d ^ n, by
      rw [map_pow]; exact toAdd.injective (by simp)⟩
  obtain ⟨w, hw⟩ := u
  intro t
  have := all (toAdd t * (w⁻¹ : ℤ_[p]ˣ))
  rwa [← hw, mul_assoc, Units.inv_mul, mul_one] at this
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s : F}
  {sA : s ∈ W.A} {φ : W.A →+* (Qb p)⟦X⟧}
theorem exists_eq_coeff_zero_add_parameter_mul (dk : IsDiscParameter₂ v D L W s) (H : dmH v D L W s sA φ) (s0 : s ≠ 0) (a : W.A) : ∃ a' : W.A, a.1 = algebraMap _ _ (coeff 0 (φ a)) + s * a'.1 ∧ φ a = C (coeff 0 (φ a)) + X * φ a' := by
  obtain ⟨b, a', m', q⟩ := layerCount_sp dk s0 a.2
  have bA : algebraMap _ F b ∈ W.A := by
    have := sub_mem a.2 (mul_mem sA m')
    rwa [q, add_sub_cancel_right] at this
  have e : a = ⟨_, bA⟩ + ⟨s, sA⟩ * ⟨a', m'⟩ := Subtype.ext q
  have pe : φ a = C b + X * φ ⟨a', m'⟩ := (congrArg φ e).trans (by rw [map_add, map_mul, H.x, H.c ⟨_, bA⟩ b rfl])
  have cb : coeff 0 (φ a) = b := by rw [pe]; simp
  exact ⟨⟨a', m'⟩, by rw [cb]; exact q, by rw [cb]; exact pe⟩
end
theorem rootsOnDisc_of (lu : K.SmoothLayersFormModPower) (_ : B.H0') : RootsOnDisc := by
  intro p _ Y T v D ζ U s na vc hz sm W dk _ τ m ds ur ld vm mo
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
end ProPGrothendieck.CurveTowers.W
