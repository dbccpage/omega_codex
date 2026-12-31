import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.Part01
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {x : P ka K} {γ : GL (Fin k) K}
  {E : Type} [Field E] [Algebra K E] {s s' : ℕ}
  {ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K} {e : Eˣ} {R : Subring E} {g₀ : GL (Fin k) K} {v₀ : Fin k → K} {Y : Ce ka K} {t : K}

theorem tg_iterate_eq_aeval_X_sub_C_pow (hX : Y.IsValidConstantExtension) (B : Matrix (Fin k) (Fin k) K) (β : Y.kb) (m : ℕ) (δ : G Y k)
    (h : δ.val = aeval (MatrixBaseChangeHom Y B) ((X - C β) ^ m)) (n : ℕ) :
    (nm (tg Y) n δ).val = aeval (MatrixBaseChangeHom Y B) ((∏ i ∈ Finset.range n, (X - C (β ^ Nat.card ka ^ i))) ^ m) ∧
    ((tg Y)^[n] δ).val = aeval (MatrixBaseChangeHom Y B) ((X - C (β ^ Nat.card ka ^ n)) ^ m) := by
  induction n with
  | zero => simpa [nm] using h
  | succ n ih =>
    refine ⟨by rw [twistedNorm_succ, Units.val_mul, ih.1, ih.2, Finset.prod_range_succ, mul_pow, map_mul], ?_⟩
    rw [iterate_succ_apply']
    show MatrixTwistHom Y _ = _
    rw [ih.2, pow_succ, pow_mul]
    generalize β ^ Nat.card ka ^ n = c
    rw [map_pow, map_pow, map_pow, map_sub, map_sub, map_sub, aeval_X, aeval_C, aeval_C, matrixTwistHom_matrixBaseChangeHom, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, matrixTwistHom_smul hX, map_one]

theorem ln_of_vd_of_dvd_mul_deg {w : Eˣ → (Fin 1 → ℤ) × (Fin s' → ℤ)} (D : EllipticElementLatticeData x γ ρ e R g₀ v₀) (W : SemilocalExponentVectors R w e) (H : LocalExtensionProperties Y x t)
    (hn : 1 ≤ Y.n) {j₀ : ℤ} (h0 : 0 < j₀) (hd : HasIntegralCharpolyDetValuation x γ j₀) (hj : (Y.n : ℤ) ∣ j₀ * x.deg) : IsLocalNormUpToUnit Y x γ := by
  have := H.ok.1
  have : Finite ka := Finite.of_injective _ (algebraMap ka Y.kb).injective
  have := W.pid
  obtain ⟨f, hf⟩ := D.f W H.ok.2.1
  obtain ⟨p, hp⟩ := W.sur (1, 0)
  obtain ⟨h, hh⟩ := W.sur (0, 1)
  have hp' : p.1 ∈ R := (W.mem p).2 (hp ▸ ⟨zero_le_one, le_rfl⟩)
  have hh' : h.1 ∈ R := (W.mem h).2 (hh ▸ ⟨le_rfl, zero_le_one⟩)
  have hdv : ∀ (a : R) (ha : a.1 ≠ 0) (n : ℕ), (⟨p, hp'⟩ : R) ^ n ∣ a ↔ n ≤ (w (.mk0 _ ha)).1 0 := fun a ha n => by
    refine (W.dvd' (a := p ^ n) (b := .mk0 _ ha) (pow_mem hp' n) a.2).trans ?_
    rw [W.pow, hp]
    exact ⟨fun h => by simpa using h.1 0, fun h => ⟨fun i => by simpa [Subsingleton.elim i 0] using h,
      by simpa using ((W.mem (.mk0 _ ha)).1 a.2).2⟩⟩
  have hpr : Prime (⟨p, hp'⟩ : R) := by
    refine ⟨fun e => p.ne_zero (congrArg Subtype.val e), fun u => ?_, fun a b hab => ?_⟩
    · have := ((W.dvd' (b := 1) hp' (one_mem _)).1 u.dvd).1 0
      rw [hp, W.one] at this
      simp at this
    · by_cases ha : a.1 = 0
      · exact .inl ((show 0 = a from Subtype.ext ha.symm) ▸ dvd_zero _)
      by_cases hb : b.1 = 0
      · exact .inr ((show 0 = b from Subtype.ext hb.symm) ▸ dvd_zero _)
      rw [← pow_one (⟨p, hp'⟩ : R)] at hab ⊢
      have h1 := (hdv (a * b) (mul_ne_zero ha hb) 1).1 hab
      rw [show Units.mk0 (a * b).1 (mul_ne_zero ha hb) = .mk0 _ ha * .mk0 _ hb from Units.ext rfl, W.mul] at h1
      rw [hdv a ha, hdv b hb]
      simp only [Prod.fst_add, Pi.add_apply] at h1
      omega
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans (W.e1 0))
  have h1 : j₀ = f 0 * m := by
    have := hf e W.e2 t H.un
    rw [D.ue, hd.2 t H.un] at this
    simpa [hm] using zpow_right_injective₀ (valuation_unif_pos₃ H.un) H.un.1.ne this
  have hc := D.card H.ok.2.1 H.un hp' (f := f 0) (by rintro e; simp [h1, e] at h0) (by simpa [hp] using hf p (by rw [hp]) t H.un)
  rw [FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg (CharP.char_is_prime ka (ringChar ka)) H.ok.2.1 x, ← pow_mul] at hc
  let _ : Algebra ka R := (((algebraMap K E).comp (algebraMap ka K)).codRestrict R fun c => D.alg (x.2.1 c)).toAlgebra
  have := PrincipalIdealRing.isMaximal_of_irreducible hpr.irreducible
  let _ := Ideal.Quotient.field (Ideal.span {(⟨p, hp'⟩ : R)})
  have : Finite (R ⧸ Ideal.span {(⟨p, hp'⟩ : R)}) := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ Nat.card_pos.ne')
  rw [Module.natCard_eq_pow_finrank (K := ka)] at hc
  have hc := Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card ka) hc
  have hg := Nat.gcd_pos_of_pos_left (x.deg * f 0) hn
  obtain ⟨β, μ, hs, ⟨b₀, hb₀⟩, ⟨a, ha⟩, hμ⟩ := exists_prod_frobenius_conjugates_eq_map_pow ka Y.kb (R ⧸ Ideal.span {(⟨p, hp'⟩ : R)}) _ hg.ne'
    (by rw [H.ok.2.2.2.1]; exact Nat.gcd_dvd_left _ _) (by rw [hc]; exact Nat.gcd_dvd_right _ _)
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mkₐ_surjective ka _ b₀
  rw [aeval_algHom_apply] at hb₀
  obtain ⟨b, b1, b2, b3⟩ := exists_dvd_aeval_not_sq_dvd_isCoprime hpr (W.cop' hh' hp' (by rw [hh]) (by rw [hp])).symm μ hs b₀
    (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hb₀)) a ha
  have y0 : (aeval b μ).1 ≠ 0 := fun e => b2 ((show 0 = aeval b μ from Subtype.ext e.symm) ▸ dvd_zero _)
  have hy : w (.mk0 _ y0) = (1, 0) := by
    rw [← pow_one (⟨p, hp'⟩ : R), hdv _ y0] at b1
    rw [hdv _ y0] at b2
    refine Prod.ext (funext fun i => ?_) (eq_zero_of_inf_eq_zero_of_one_le (congrArg Prod.snd ((W.cop (a := .mk0 _ y0) (aeval b μ).2 hh').1 b3)) (by rw [hh]))
    rw [Subsingleton.elim i 0]
    show _ = (1 : ℤ)
    omega
  obtain ⟨r, hr⟩ := Nat.gcd_dvd_left Y.n (x.deg * f 0)
  obtain ⟨m', rfl⟩ : r ∣ m := by
    refine Nat.dvd_of_mul_dvd_mul_left hg ?_
    rw [← hr, ← Nat.gcd_mul_right]
    refine Nat.dvd_gcd (dvd_mul_right _ _) (Int.natCast_dvd_natCast.1 ?_)
    convert hj using 1
    rw [h1]; push_cast; ring
  have ev : aeval (MatrixBaseChangeHom Y (ρ b)) (μ.map (algebraMap ka Y.kb)) = (io Y (UnitsToGeneralLinear ρ (.mk0 _ y0))).val := by
    have : (aeval (MatrixBaseChangeHom Y (ρ b))).toRingHom.comp (mapRingHom (algebraMap ka Y.kb)) =
        (MatrixBaseChangeHom Y).comp (ρ.toRingHom.comp (R.subtype.comp (aeval b).toRingHom)) := by
      refine ringHom_ext (fun c => ?_) (by simp)
      show aeval _ (Polynomial.map _ (C c)) = MatrixBaseChangeHom Y (ρ (aeval b (C c) : R))
      rw [map_C, aeval_C, aeval_C]
      show _ = MatrixBaseChangeHom Y (ρ (algebraMap K E (algebraMap ka K c)))
      rw [ρ.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (algebraMap ka K c), algebraMap_smul K,
        matrixBaseChangeHom_smul H.ok, map_one]
    exact DFunLike.congr_fun this μ
  have hμ := hμ r
  rw [← hr] at hμ
  obtain ⟨δ, hδ⟩ : IsUnit (aeval (MatrixBaseChangeHom Y (ρ b)) ((X - C β) ^ m')) := by
    obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun i => X - C (β ^ Nat.card ka ^ i)) (Finset.mem_range.2 hn)
    have := congrArg (fun z => (aeval (MatrixBaseChangeHom Y (ρ b)) z).det) (hμ.symm.trans hQ)
    simp only [pow_zero, pow_one] at this
    rw [map_pow, ev, map_mul, det_mul, ← Units.val_pow_eq_pow_val] at this
    rw [map_pow]
    exact ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left (this ▸ Matrix.isUnits_det_units _))).pow _
  have hN : TwistedNorm₃ Y δ = io Y (UnitsToGeneralLinear ρ (.mk0 _ y0 ^ (r * m'))) := Units.ext (by
    rw [TwistedNorm₃, (tg_iterate_eq_aeval_X_sub_C_pow H.ok _ β m' δ hδ _).1, hμ, ← pow_mul, map_pow, ev, map_pow, map_pow, Units.val_pow_eq_pow_val])
  refine ⟨δ, io Y g₀, Commute.units_of_val ?_, ?_⟩
  · rw [hδ, map_pow, map_sub, aeval_X, aeval_C]
    refine (Commute.sub_right ?_ (Algebra.commute_algebraMap_right _ _)).pow_right _
    show Commute (MatrixBaseChangeHom Y γ.val) _
    exact D.eq ▸ ((Commute.all e.1 b.1).map ρ).map (MatrixBaseChangeHom Y)
  · rw [hN, ← D.ue, ← map_inv, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    refine io_mem_kb_zero H (D.unit' W ?_)
    rw [W.mul, W.inv, W.pow, hy, add_neg_eq_zero]
    exact Prod.ext (funext fun i => by simp [Subsingleton.elim i 0, hm]) (by simp [W.e2])
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
