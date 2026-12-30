import Gln.Functoriality.SmallRank.LFunctions.LocalSections.HolomorphicSections
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LF
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {c : WMs S0 n → Pf F S0 → ℂ} {v : Pf F S0} {𝔣 : Fam n v.1} {Λ : 𝔣.Lam}

variable (m σ0 ℒ c b0) in
def ZId (z : 𝔣.Z) (ℓA ℓB : ℂ → ℂ) (fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ) (good : Prop) : Prop :=
  ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ W ∈ 𝒲 v, ∀ Φ : SchwartzBruhatSpace n v.1,
    ∃ R : ℂ → ℂ, LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) R ∧ (good → IsNormalizedSphericalSp W → Φ.1 = integralVectorIndicator n v.1 → R = 1) ∧
      (∀ s : ℂ, b0 + 1 < s.re → ℓA s * Zeta (M v) W Φ (fA s) *
        iL ℒ (𝒲 v) 𝔣 (fun i => s + 1 / 2 + z i) = R s) ∧
      ∀ s : ℂ, b0 + 1 < -s.re → ℓB s * Zeta (M v) W Φ (fB s) *
        iLd ℒ (𝒲 v) 𝔣 (fun i => 1 / 2 - s - z i) =
        c 𝒲 v * eps ℒ (𝒲 v) 𝔣 (fun i => s + 1 / 2 + z i) * R s
variable (m σ0 ℒ c b0) in
def IsLocalSectionData (z : 𝔣.Z) (ℓA ℓB p : ℂ → ℂ) (ξ : GL (Fin n) (Fv F v.1) → ℂ)
    (fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ) (A : ℝ) (good : Prop) : Prop :=
  0 < A ∧ HolSec (M v) (𝔣.FamilyWhittakerModel (ψ.loc v) z) b0 1 fA ∧ HolSec (M v) (dualP (𝔣.FamilyWhittakerModel (ψ.loc v) z)) b0 (-1) fB ∧
  (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (p s * (A : ℂ) ^ s) • ξ) ∧ ZId b0 m σ0 ℒ c z ℓA ℓB fA fB good
theorem exponentBound_mono {v : Pl F} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {θ θ' : ℝ} (h : JacquetExponentBoundSp 𝒲 θ) (e : θ ≤ θ') :
    JacquetExponentBoundSp 𝒲 θ' := fun i lam a b j => (h i lam a b j).trans (by
  have : 0 ≤ δBh n v (om n i) := Real.rpow_nonneg (LC.δinv_pos _).le _
  have := (one_lt_residueCard₇ v).le
  gcongr)
theorem conv (I : InputsLoc ψ m σ0 ℒ M) (L : LocAll ψ M) (hΛ : 𝔣.Jac (ψ.loc v) Λ) {σ 𝒲}
    (h1 : InT ψ m σ0 σ) (h2 : IsComp ψ m σ 𝒲) {W} (hW : W ∈ 𝒲 v) (Φ) {du f} (hf : FlatSec (M v) 𝔣 du f)
    {z : 𝔣.Z} (hz : ∀ i, 0 ≤ (sgn 𝔣 du z i).re) :
    iwasawaLOneNorm n v.1 (fun g => W g * wPhi (M v) Φ (wh (M v) 𝔣 Λ du z (f z)) g) < ⊤ := by
  obtain ⟨θ, hθ, he⟩ := I.2.2.2.1 σ 𝒲 h1 h2 v
  have J := (I.2.2.2.2.2 v).2 𝔣
  refine ((((L v).2.2.1 𝔣).2.2 (𝒲 v)).1 (max θ 0) (le_max_right _ _) (h2.1 v)
    (exponentBound_mono he (le_max_left _ _)) J.2.1 J.2.2.1 Λ hΛ du W hW Φ f hf).1 z fun i => ?_
  have : max θ 0 < 1 / 2 := max_lt hθ (by norm_num)
  linarith [hz i]
theorem one_lt_re_add_of_abs_re_le {z : 𝔣.Z} (hz : ∀ i, |(z i).re| ≤ b0) {s : ℂ} (hs : b0 + 1 < s.re) (i) : 1 < (z i + s).re := by
  have := (abs_le.1 (hz i)).1
  simp only [Complex.add_re]; linarith
theorem posB {z : 𝔣.Z} (hz : ∀ i, |(z i).re| ≤ b0) {s : ℂ} (hs : b0 + 1 < -s.re) (i) : (z i + s).re < -1 := by
  have := (abs_le.1 (hz i)).2
  simp only [Complex.add_re]; linarith
theorem add_half_add_funext (z : 𝔣.Z) (s : ℂ) : (fun i => s + 1 / 2 + z i) = fun i => z i + s + 1 / 2 := by
  funext i; ring
theorem half_sub_sub_funext (z : 𝔣.Z) (s : ℂ) : (fun i => 1 / 2 - s - z i) = fun i => 1 / 2 - (z i + s) := by
  funext i; ring
theorem open_val (L : LocAll ψ M) (hΛ : 𝔣.Jac (ψ.loc v) Λ) {ξ f' D k} {ρ : Fin k → 𝔣.Z → ℂ} {f}
    (hξ : 𝔣.Flat ξ) (h : IsIntertwiningExpansion (M v) 𝔣 Λ true f' D ρ f)
    (hf : ∀ z b, (IsIntegralMatrix₃ v.1 b.1 → f' z ((w0 (M v))⁻¹ * (M v).nt b) = ξ z) ∧
      (¬ IsIntegralMatrix₃ v.1 b.1 → f' z ((w0 (M v))⁻¹ * (M v).nt b) = 0)) (z : 𝔣.Z) (hz : ∀ i, |(z i).re| ≤ b0)
    (s : ℂ) (a) : ∑ l, ρ l (fun i => z i + s) * Λ (fun i => z i + s) (rt a (f l (fun i => z i + s) 1)) =
      D (fun i => z i + s) * Λ (fun i => z i + s) (rt a (ξ fun i => z i + s)) := by
  have hF := ((L v).1.2.2 𝔣).1
  have q := one_lt_residueCard₇ v.1
  obtain ⟨hD, -, hρ, X, hX⟩ := h
  refine congrFun (eq_of_half (f := fun s => ∑ l, ρ l (fun i => z i + s) *
      Λ (fun i => z i + s) (rt a (f l (fun i => z i + s) 1)))
    (g := fun s => D (fun i => z i + s) * Λ (fun i => z i + s) (rt a (ξ fun i => z i + s)))
    (Differentiable.fun_sum fun l _ => (line_ent q (hρ l).1 z).1.mul
      (line_ent q ((hF.2.2.2.2.2.2 Λ hΛ).2 _ _ (hρ l).2 1 a) z).1)
    ((line_ent q hD z).1.mul (line_ent q (hΛ.2.1 ξ hξ a) z).1) (-1) (X + b0) (by norm_num)
    fun s hs => ?_) s
  rw [← (hX _ (fun i => by
    have := (abs_le.1 (hz i)).2
    simp only [if_true, Complex.add_re]; linarith) 1 a).2]
  congr 1
  have : BorelSpace (Sym n (Fv F v.1)) := ⟨rfl⟩
  have e : (fun b : Sym n (Fv F v.1) => Λ (fun i => z i + s) (rt a (f' (fun i => z i + s)
      ((w0 (M v))⁻¹ * (M v).nt b * 1)))) = Set.indicator {b | IsIntegralMatrix₃ v.1 b.1}
      fun _ => Λ (fun i => z i + s) (rt a (ξ fun i => z i + s)) := by
    funext b
    by_cases hb : IsIntegralMatrix₃ v.1 b.1
    · rw [mul_one, (hf _ b).1 hb, Set.indicator_of_mem (by exact hb)]
    · rw [mul_one, (hf _ b).2 hb, Set.indicator_of_notMem (by exact hb), translate_eq_zero_iff.2 rfl, map_zero]
  rw [e, integral_indicator symInt_open.measurableSet]
  simp [Measure.real, symmetricVolume_integral_eq_one]
theorem bad_pack (I : InputsLoc ψ m σ0 ℒ M) (L : LocAll ψ M) (h33 : RamifiedSectionDualSide ψ m σ0 ℒ M)
    (hΛ : 𝔣.Jac (ψ.loc v) Λ) {cn cd} (h31 : HasLocalFunctionalEquation ψ m σ0 ℒ M c v 𝔣 Λ cn cd) {z : 𝔣.Z}
    (hz : ∀ i, |(z i).re| ≤ b0) : ∃ p, LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) p ∧ p ≠ 0 ∧ ∀ ξ ∈ 𝔣.FamilyWhittakerModel (ψ.loc v) z,
      ∃ fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ, IsLocalSectionData b0 m σ0 ℒ c z 1 1 p ξ fA fB 1 False ∧
        ∀ s x, fB s x ≠ 0 → ∃ a b β, (M v).pr x = mS a * nS b * wSp n _ * nS β := by
  have J := (I.2.2.2.2.2 v).2 𝔣
  have hF := ((L v).1.2.2 𝔣).1
  have h22 := ((L v).2.1.2 𝔣).2
  have q := one_lt_residueCard₇ v.1
  obtain ⟨D, hD⟩ := J.2.2.2.2.2.1 Λ hΛ true
  obtain ⟨e, p', he, hp', ne, H⟩ := h33 c v 𝔣 Λ cn cd hΛ h31 D
  have hD' : LocalFactorsTheory.Laurent (qv v.1) D ∧ NonzeroOnDiagonalLines D := by
    obtain ⟨ξ, hξ, -⟩ := hF.1 z 0 (zero_mem _)
    obtain ⟨f', h', -⟩ := ((L v).1.2.2 𝔣).2.1 ξ hξ
    obtain ⟨k, ρ, f, hM⟩ := hD f' h'
    exact ⟨hM.1, hM.2.1⟩
  refine ⟨fun s => e (fun i => z i + s) * D fun i => z i + s, line q (he.mul hD'.1) z,
    mul_ne (line_ent q he z).1 (line_ent q hD'.1 z).1 (ne z) (hD'.2 z), fun W0 hW0 => ?_⟩
  obtain ⟨η, hη, rfl⟩ := (mem_whittakerModel_iff hΛ).1 hW0
  obtain ⟨ξ, hξ, rfl⟩ := hF.1 z η hη
  obtain ⟨f', h', hv, hsup⟩ := ((L v).1.2.2 𝔣).2.1 ξ hξ
  obtain ⟨k, ρ, f, hM⟩ := hD f' h'
  have hfl : ∀ l, FlatSec (M v) 𝔣 false (f l) := fun l => (hM.2.2.1 l).2
  have hA := holomorphicSection_whittakerCombinationOnLine hF h22 J.2.1 J.2.2.1 hΛ false hz
    (r := fun l s => e (fun i => z i + s) * ρ l fun i => z i + s)
    (fun l => line_ent q (he.mul (hM.2.2.1 l).1) z) fun l => (hM.2.2.1 l).2
  have hB := holomorphicSection_whittakerCombinationOnLine hF h22 J.2.1 J.2.2.1 hΛ true hz (m := 1)
    (r := fun _ s => p' fun i => z i + s) (f := fun _ => f') (fun l => line_ent q hp' z) fun l => h'
  refine ⟨_, _, ⟨one_pos, hA, hB, fun s _ => ?_, fun σ 𝒲 h1 h2 W hW Φ => ?_⟩, fun s x hx => ?_⟩
  · funext a
    have := untwist_flat_whittakerFunctional hF hΛ hξ false z s a
    simp only [signedDualTwist, Bool.false_eq_true, if_false] at this
    simp only [untwistByDetPower, whittakerCombinationOnLine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wh, signedDualTwist, Bool.false_eq_true,
      if_false, mul_assoc, ← Finset.mul_sum, open_val L hΛ hξ hM hv z hz, ← this]
    simp; ring
  · obtain ⟨R, hR, H⟩ := H f' k ρ f h' hM σ 𝒲 h1 h2 W hW Φ
    refine ⟨_, line q hR z, False.elim, fun s hs => ?_, fun s hs => ?_⟩
    · rw [← (H _).1 fun i => by linarith [one_lt_re_add_of_abs_re_le hz hs i], add_half_add_funext, zeta_untwist, whittakerCombinationOnLine, zeta_sum (L v).1.1 _
        ((h2.1 v).1.2.2.1 W hW) _ _ (fun l => ((hF.2.2.2.2.2.2 Λ hΛ).1 _ _ _ ((hfl l).1 _)).1)
        fun l => conv I L hΛ h1 h2 hW Φ (hfl l) fun i => by
          have := one_lt_re_add_of_abs_re_le hz hs i; simp only [sgn, Bool.false_eq_true, if_false]; linarith]
      simp only [VectorSectionZeta, Finset.mul_sum, mul_assoc, Pi.one_apply, one_mul]
    · rw [add_half_add_funext, ← (H _).2 fun i => by linarith [posB hz hs i], half_sub_sub_funext, zeta_untwist, whittakerCombinationOnLine]
      simp only [Finset.univ_unique, Finset.sum_singleton, zeta_smul, VectorSectionZeta, gD, Pi.one_apply, one_mul]
  · refine hsup (fun i => z i + s) x fun h0 => hx ?_
    funext a
    simp [untwistByDetPower, whittakerCombinationOnLine, wh, h0, translate_eq_zero_iff.2 rfl]
end SymplecticTransfer.LF
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LF
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {c : WMs S0 n → Pf F S0 → ℂ} {v : Pf F S0} {𝔣 : Fam n v.1} {Λ : 𝔣.Lam}

theorem R_one (I : InputsLoc ψ m σ0 ℒ M) (L : LocAll ψ M) (hG : 𝔣.Good (ψ.loc v)) {χ} (hχ : 𝔣.IsSat χ)
    (hχ1 : ∀ i, ‖χ i‖ = 1) {W' : 𝔣.Z → _} {g : 𝔣.Z → _}
    (hW' : ∀ z, IsCasselmanShalika (ψ.loc v) (𝔣.y χ z) (W' z) ∧ IsSph (M v) (W' z) (g z)) {σ 𝒲}
    (h1 : InT ψ m σ0 σ) (h2 : IsComp ψ m σ 𝒲) {W} (hW : W ∈ 𝒲 v) (hs : IsNormalizedSphericalSp W) {Φ : SchwartzBruhatSpace n v.1}
    (hΦ : Φ.1 = integralVectorIndicator n v.1) {z : 𝔣.Z} (hz : ∀ i, |(z i).re| ≤ b0) {R : ℂ → ℂ} (hR : Differentiable ℂ R)
    (h : ∀ s : ℂ, b0 + 1 < s.re → (iSym (𝔣.y χ fun i => z i + s) (qv v.1 : ℂ)⁻¹)⁻¹ *
      Zeta (M v) W Φ (g fun i => z i + s) * iL ℒ (𝒲 v) 𝔣 (fun i => z i + s + 1 / 2) = R s) : R = 1 := by
  obtain ⟨t, ht, hP⟩ := I.2.2.2.2.1 σ 𝒲 h1 h2 v hG.1 W hW hs
  have q := one_lt_residueCard₇ v.1
  have q0 := residueCard_pos₃ v.1
  have qc : (qv v.1 : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ a, ‖soEig t a‖) q
  refine eq_of_half hR (differentiable_const 1) 1 (b0 + 1 + N) one_ne_zero fun s hs' => ?_
  rw [one_mul] at hs'
  have hs1 : b0 + 1 < s.re := by linarith [N.cast_nonneg (α := ℝ)]
  have hy : ∀ (k : ℝ), k ≤ N + 1 → ∀ i, ‖𝔣.y χ (fun i => z i + s) i‖ ≤ qv v.1 ^ (-k) := fun k hk i => by
    rw [norm_y hχ1]
    refine Real.rpow_le_rpow_of_exponent_le q.le ?_
    have := (abs_le.1 (hz (𝔣.β.blk i))).1
    simp only [Complex.add_re]; linarith
  have e := (((L v).2.2.1 𝔣).2.2 (𝒲 v)).2.2 hG.1 I.1 I.2.1 (h2.1 v) W hW hs t _ _ _ Φ ht (hW' _).1
    (y_ne hχ1 fun i => z i + s) (hW' _).2 hΦ fun a i => by
      have h3 := hy N (by linarith) i
      rw [Real.rpow_neg q0.le, Real.rpow_natCast] at h3
      have h4 : ‖soEig t a‖ < qv v.1 ^ N := (Finset.single_le_sum (f := fun a => ‖soEig t a‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans_lt hN
      have h5 : 0 < qv v.1 ^ N := pow_pos q0 N
      calc _ ≤ ‖soEig t a‖ * (qv v.1 ^ N)⁻¹ := by rw [norm_mul]; gcongr
        _ < 1 := by rwa [mul_inv_lt_iff₀ h5, one_mul]
        _ ≤ _ := Real.one_le_rpow q.le (by norm_num)
  have e2 : iL ℒ (𝒲 v) 𝔣 (fun i => z i + s + 1 / 2) = ∏ a, ∏ i, (1 - soEig t a *
      𝔣.y χ (fun i => z i + s) i * (qv v.1 : ℂ) ^ (-1 / 2 : ℂ)) := by
    rw [Finset.prod_comm, iL, ← (Equiv.ofBijective _ ⟨hG.2.1, 𝔣.β.surj⟩).prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(hP 𝔣 χ hG.2 hχ _ _).1]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Fam.y, mul_assoc, ← Complex.cpow_add _ _ qc]
    congr 4
    show -(z (𝔣.β.blk i) + s + 1 / 2) = _
    ring
  have n0 := (iSym_near (v := v.1) (y := 𝔣.y χ fun i => z i + s) fun i => by
    simpa [Real.rpow_neg_one] using hy 1 (by linarith [N.cast_nonneg (α := ℝ)]) i).1
  rw [← h s hs1, mul_assoc, e2, e, inv_mul_cancel₀ (fun h => n0 (inv_eq_zero.2 h))]; rfl
def IsNormalisingFactor (q b0 : ℝ) (n : ℕ) (sg : ℤ) (ℓ : ℂ → ℂ) : Prop := DifferentiableOn ℂ ℓ {s | b0 + 1 < sg * s.re} ∧
  ∀ s : ℂ, b0 + 1 < sg * s.re → ℓ s ≠ 0 ∧ ‖ℓ s - 1‖ ≤ (1 + (1 + 1) ^ n) ^ n * q ^ (-2 : ℝ)
theorem isNormalisingFactor_inv_iSym {v : Pl F} {y : ℂ → Fin n → ℂ} (sg : ℤ) (h : ∀ i, Differentiable ℂ fun s => y s i)
    (hy : ∀ s : ℂ, b0 + 1 < sg * s.re → ∀ i, ‖y s i‖ ≤ (qv v)⁻¹) :
    IsNormalisingFactor (qv v) b0 n sg fun s => (iSym (y s) (qv v : ℂ)⁻¹)⁻¹ :=
  ⟨(iSym_diff h _).differentiableOn.inv fun s hs h => (iSym_near (hy s hs)).1 (inv_eq_zero.2 h),
    fun s hs => iSym_near (hy s hs)⟩
theorem transl (I : InputsLoc ψ m σ0 ℒ M) (L : LocAll ψ M) (hΛ : 𝔣.Jac (ψ.loc v) Λ) {z : 𝔣.Z}
    (hz : ∀ i, |(z i).re| ≤ b0) (du) {f} (hf : FlatSec (M v) 𝔣 du f) {g : ℂ → _} {κ0 : ℂ} (hκ : κ0 ≠ 0)
    (hg : ∀ s, wh (M v) 𝔣 Λ du (fun i => z i + s) (f fun i => z i + s) = κ0 • g s) (x : (M v).G) (d : ℂ) :
    HolSec (M v) (PP du (𝔣.FamilyWhittakerModel (ψ.loc v) z)) b0 (sg du) (fun s => untwistByDetPower (sg du * s) (d • rt x (g s))) ∧
    ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ W ∈ 𝒲 v, ∀ Φ (s : ℂ), b0 + 1 < sg du * s.re →
      Zeta (M v) W Φ (untwistByDetPower (sg du * s) (d • rt x (g s))) =
        d * Zeta (M v) (rt ((M v).pr x)⁻¹ W) ((M v).ω x⁻¹ Φ) (g s) := by
  have J := (I.2.2.2.2.2 v).2 𝔣
  have hF := ((L v).1.2.2 𝔣).1
  have hg' : ∀ s, g s = κ0⁻¹ • wh (M v) 𝔣 Λ du (fun i => z i + s) (f fun i => z i + s) := fun s => by
    rw [hg, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  refine ⟨?_, fun σ 𝒲 h1 h2 W hW Φ s hs => ?_⟩
  · obtain ⟨k, ρ, f', hρ, e⟩ := (hF.2.2.2.2.2.1 du f hf).2 x
    convert holomorphicSection_whittakerCombinationOnLine hF ((L v).2.1.2 𝔣).2 J.2.1 J.2.2.1 hΛ du hz
      (r := fun l s => d * κ0⁻¹ * ρ l fun i => z i + s)
      (fun l => line_ent (one_lt_residueCard₇ v.1) ((LocalFactorsTheory.Laurent.const _).mul (hρ l).1) z) fun l => (hρ l).2 using 3
    funext y a
    have := congrFun (e fun i => z i + ‹ℂ›) y
    simp only [rt] at this
    simp only [hg', whittakerCombinationOnLine, Pi.smul_apply, wh, Finset.sum_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    simp only [show ∀ (G : (M v).G → GL (Fin n) (Fv F v.1) → ℂ), rt x G y = G (y * x) from fun _ => rfl,
      Pi.smul_apply, wh, this, Finset.sum_apply, rightTranslate_sum, rightTranslate_smul, map_sum, map_smul, smul_eq_mul]
  · have w := (hF.2.2.2.2.2.2 Λ hΛ).1 _ _ _ (hf.1 fun i => z i + s)
    rw [zeta_untwist, zeta_smul, hg', rightTranslate_smul, zeta_smul, zeta_smul, zeta_rightTranslate (I.2.2.2.2.2 v).1 (L v).1.1 (h2.1 v)
      hW Φ w.1 w.2 x (conv I L hΛ h1 h2 ((h2.1 v).1.1 _ W hW) _ hf fun i => ?_)]
    cases du
    · simpa [sgn] using (zero_le_one.trans (one_lt_re_add_of_abs_re_le hz (by simpa [sg] using hs) i).le)
    · have := posB hz (by simpa [sg] using hs) i
      simp only [sgn, if_true, Pi.neg_apply, Complex.neg_re]; linarith
end SymplecticTransfer.LF
end
end
