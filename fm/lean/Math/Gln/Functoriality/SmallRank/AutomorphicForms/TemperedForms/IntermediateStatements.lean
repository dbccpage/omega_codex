import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.Statement
import Gln.Functoriality.SmallRank.Assembly.SymplecticTransfer.GeneratingFamily
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.HeightsAndSections
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {φ : Datum F S0 n b0}
def Div {pk : LocalPack ψ m σ0 ℒ φ M} {ξ} (d : SD pk ξ) (s0 : ℝ) : Prop :=
  ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v ∈ pk.T, ∀ W ∈ 𝒲 v, ∀ (Φ : SchwartzBruhatSpace n v.1) (R : ℂ → ℂ),
    Differentiable ℂ R → (∀ s : ℂ, b0 + 1 < s.re → pk.ℓA v s * Zeta (M v) W Φ (d.fA v s) *
      iL ℒ (𝒲 v) (φ.fam v) (fun i => s + 1 / 2 + φ.z v i) = R s) →
    analyticOrderAt (pk.p v) s0 ≤ analyticOrderAt R s0
def Pack58 (pk : LocalPack ψ m σ0 ℒ φ M) (s0 : ℝ) : Prop :=
  (∃ χ : ∀ v, (φ.fam v).Z, ∀ v ∉ pk.T, (φ.fam v).Good (ψ.loc v) ∧ (φ.fam v).IsSat (χ v) ∧
    (∀ i, ‖χ v i‖ = 1) ∧
    pk.ℓA v = fun s => (iSym ((φ.fam v).y (χ v) fun i => φ.z v i + s) (qv v.1 : ℂ)⁻¹)⁻¹) ∧
  ∀ ξ ∈ pk.𝔛, ∃ d : SD pk ξ, Div d s0
def StA : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
  (b0 κ : ℝ) (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n)
  (φ : Datum F S0 n b0) (s0 : ℝ), 1 ≤ n → InputsLoc ψ m σ0 ℒ M → LBasic ψ m σ0 ℒ → GammaRatioProportional ψ m σ0 ℒ M →
  TransferTemperedAtFinitePlaces ψ m σ0 → IsTemperedDatum φ → 0 ≤ s0 → s0 < 1 / 2 → (s0 = 0 → InfGood ψ φ) →
  ∃ pk : LocalPack ψ m σ0 ℒ φ M, Pack58 pk s0
def uT (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ)
    (W : GL (Fin n) F → ℂ) (s : ℂ) (a : GL (Fin n) F) (g : SAdicSymplecticGroup F S0 n) : ℂ :=
  wR wre wS (siegelLeviBlockMatrix a) g * (finiteAbsAway S0 a.val.det : ℂ) ^ (s + 1 + n / 2) * W a
def StC : Prop := ∀ (n d : ℕ) (b1 : ℝ), 1 ≤ n → 0 ≤ b1 → ∃ C b : ℝ, ∀ ς : ℝ, C + 1 < ς → 0 ≤ ς →
  ∀ κ > ς + b, ∀ b0 : ℝ, 0 ≤ b0 → b0 ≤ 1 + n / 2 →
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
  Module.finrank ℚ F = d → ∀ (𝓕 : Frames F S0 n), LeviPartRealBound 𝓕 → ∀ 𝒟 : Data'' 𝓕 b0 b1 ς κ,
  (∀ g, ∃ K : ℝ, (∀ u > 0, ‖𝒟.toBase.c (lastBasisVector n F) g u‖ ≤ K * u ^ ς) ∧
    ∀ u ≥ 1, ‖𝒟.toBase.c (lastBasisVector n F) g u‖ ≤ K * u ^ (C - ς)) ∧
  ∀ (τ : ℝ) (x : ℝ), 0 ≤ x → x ≤ ς → LocallyUniformTails fun (a : 𝒟.Rep (lastBasisVector n F)) g =>
    ‖uT 𝒟.wre 𝒟.wS (𝒟.sA.W (𝒟.lift 𝓕.X) τ) x a.1 g‖
def StF : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
  (b0 : ℝ) (ψ : GlobalAddCharacter F S0) (φ : Datum F S0 n b0) (s0 : ℝ) (Rep : (Fin n → F) → Set (GL (Fin n) F))
  (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ) (X : Set (FiniteAdelicGL₅ F S0 n → ℂ)),
  1 ≤ n → InputsExt F S0 n → IsReps Rep → Continuous (semilocalProductFunction wre wS) →
  (∀ x ∈ adelicUnipotentRadicalSp S0 (wtB n), ∀ g, semilocalProductFunction wre wS (x.1 * g) = ψ.N (x.1, 1) * semilocalProductFunction wre wS g) →
  Submodule.span ℂ X = φ.Pif ψ →
  (∀ ξ ∈ X, (LocallyUniformTails fun (a : Rep (lastBasisVector n F)) g =>
      ‖uT wre wS (fun a => ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a)) s0 a.1 g‖) ∧
    ∀ g, ∑' a : Rep (lastBasisVector n F), uT wre wS (fun a => ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a)) s0 a.1 g = 0) →
  semilocalProductFunction wre wS = 0
def StE : Prop := ∀ (P Lf U : ℂ → ℂ) (c : ℝ → ℂ) (C ς s0 : ℝ), C + 1 < ς → 1 < ς → 0 ≤ s0 → s0 < 1 / 2 →
  Differentiable ℂ P → P s0 ≠ 0 → CellEstimates.ExpPolynomialsAndLatticeHeights.Rapid P 0 ς →
  DifferentiableOn ℂ Lf {s | 0 < s.re} → (∀ s : ℂ, 0 < s.re → Lf s ≠ 0) →
  (∀ a > 0, ∃ K : ℝ, ∀ s : ℂ, a ≤ s.re → ‖Lf s‖ ≤ K) →
  (s0 = 0 → ∃ G, MeromorphicAt G 0 ∧ meromorphicOrderAt G 0 ≤ 0 ∧ ∀ s : ℂ, 0 < s.re → G s = Lf s) →
  ContinuousOn U {s | 0 ≤ s.re ∧ s.re ≤ ς} → DifferentiableOn ℂ U {s | 0 < s.re ∧ s.re < ς} →
  (∃ K : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ ς → ‖U s‖ ≤ K) →
  (∀ u > 0, c u = CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς (fun s => (s - s0)⁻¹ * P s * Lf s * U s) u) →
  (∃ K : ℝ, (∀ u > 0, ‖c u‖ ≤ K * u ^ ς) ∧ ∀ u ≥ 1, ‖c u‖ ≤ K * u ^ (C - ς)) → U s0 = 0
end TemperedForms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {ℒ : LT S0 n}
  {φ : Datum F S0 n b0} {M : Mps ψ n}
def wK (s0 : ℝ) (K : ℕ) (s : ℂ) : ℂ := ((s - s0) ^ K)⁻¹
theorem fac {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} {k : ℕ} (h : (k : ℕ∞) ≤ analyticOrderAt f z) :
    ∃ g, Differentiable ℂ g ∧ ∀ s, f s = (s - z) ^ k * g s := by
  classical
  obtain ⟨g, hg, e⟩ := (natCast_le_analyticOrderAt (hf.analyticAt z)).1 h
  have key : ∀ s, f s = (s - z) ^ k * (if s = z then g z else f s / (s - z) ^ k) := fun s => by
    split_ifs with hs
    · subst hs; exact e.self_of_nhds
    · rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 hs))]
  refine ⟨_, fun s => ?_, key⟩
  by_cases hs : s = z
  · subst hs
    refine hg.differentiableAt.congr_of_eventuallyEq (e.mono fun t ht => ?_)
    beta_reduce
    split_ifs with h'
    · rw [h']
    · rw [ht, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 h'))]
  · refine ((hf s).div (by fun_prop : DifferentiableAt ℂ (fun t => (t - z) ^ k) s)
      (pow_ne_zero _ (sub_ne_zero.2 hs))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hs] with t ht using if_neg ht
theorem quot {V : Type} {s0 : ℝ} {E : ℂ → ℂ} (dE : Differentiable ℂ E) (h0 : E s0 = 0) {R : V → ℂ → ℂ}
    (dR : ∀ v, Differentiable ℂ (R v)) {T S : Finset V} (hS : T ⊆ S) {k : V → ℕ}
    (hk : ∀ v ∈ T, (k v : ℕ∞) ≤ analyticOrderAt (R v) s0) : ∃ G, Differentiable ℂ G ∧
      ∀ s : ℂ, s ≠ s0 → G s = wK s0 (∑ v ∈ T, k v + 1) s * E s * ∏ v ∈ S, R v s := by
  classical
  obtain ⟨e, de, he⟩ := fac dE (z := s0) (k := 1) (by
    rw [Nat.cast_one, Order.one_le_iff_ne_zero]
    exact (dE.analyticAt _).analyticOrderAt_ne_zero.2 h0)
  choose! r dr hr using fun v hv => fac (dR v) (hk v hv)
  refine ⟨fun s => e s * (∏ v ∈ T, r v s) * ∏ v ∈ S \ T, R v s, (de.mul
    (Differentiable.fun_finsetProd dr)).mul (Differentiable.fun_finsetProd fun v _ => dR v),
    fun s hs => ?_⟩
  have := sub_ne_zero.2 hs
  rw [← Finset.prod_sdiff hS, Finset.prod_congr rfl fun v hv => hr v hv s, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, he, wK]
  field_simp
  ring
theorem norm_wK_le_one {s0 : ℝ} (K : ℕ) {s : ℂ} (h : 1 ≤ ‖s - s0‖) : ‖wK s0 K s‖ ≤ 1 := by
  rw [wK, norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ h)
theorem norm_exp_sq_mul_cpow_mul_weight_le (ς u s0 : ℝ) (K : ℕ) (hu : 0 < u) : ∃ C T : ℝ, ∀ s : ℂ, |s.re| ≤ ς → T ≤ |s.im| →
    ‖Complex.exp (s ^ 2) * (u : ℂ) ^ s * wK s0 K s‖ ≤ C * Real.exp (-s.im ^ 2 / 2) := by
  obtain ⟨C, T, h⟩ := LocalFactorsTheory.h_main ς u hu
  refine ⟨C, max T 1, fun s h1 h2 => ?_⟩
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_wK_le_one K ?_)).trans (h s h1 ((le_max_left _ _).trans h2))
  exact ((le_max_right _ _).trans h2).trans (by simpa using Complex.abs_im_le_norm (s - s0))
open SymplecticTransfer.AbstractUnfolding
theorem pure36g (pk : LocalPack ψ m σ0 ℒ φ M) (hn : 1 ≤ n) (hb : 0 ≤ b0) (hL : LBasic ψ m σ0 ℒ)
    (hN : Nice ψ m σ0 ℒ φ) {σ 𝒲} (hT : InT ψ m σ0 σ) (hC : IsComp ψ m σ 𝒲)
    (ho : ∀ᶠ v in cofinite, OddUnram v.1 (ψ.loc v)) {ς u s0 : ℝ} (hς : b0 + n + 1 < ς) (hu : 0 < u)
    (hV : ∀ E, IsPartialRankinSelbergLFunction ℒ 𝒲 φ E → E (1 / 2 + s0) = 0) {k : Pf F S0 → ℕ}
    {ZA ZB R : Pf F S0 → ℂ → ℂ} (hR : ∀ v, LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) (R v)) (hR1 : ∀ᶠ v in cofinite, R v = 1)
    (hk : ∀ v ∈ pk.T, (k v : ℕ∞) ≤ analyticOrderAt (R v) s0)
    (hA : ∀ v (s : ℂ), b0 + 1 < s.re → pk.ℓA v s * ZA v s *
      iL ℒ (𝒲 v) (φ.fam v) (fun i => s + 1 / 2 + φ.z v i) = R v s)
    (hB : ∀ v (s : ℂ), b0 + 1 < -s.re → pk.ℓB v s * ZB v s *
      iLd ℒ (𝒲 v) (φ.fam v) (fun i => 1 / 2 - s - φ.z v i) =
      pk.c 𝒲 v * eps ℒ (𝒲 v) (φ.fam v) (fun i => s + 1 / 2 + φ.z v i) * R v s) :
    ∫ τ : ℝ, Complex.exp ((ς + τ * Complex.I) ^ 2) * (u : ℂ) ^ (ς + τ * Complex.I : ℂ) *
      (wK s0 (∑ v ∈ pk.T, k v + 1) (ς + τ * Complex.I) * ∏' v, pk.ℓA v (ς + τ * Complex.I)) * ∏' v, ZA v (ς + τ * Complex.I) =
    ∫ τ : ℝ, Complex.exp ((-ς + τ * Complex.I) ^ 2) * (u : ℂ) ^ (-ς + τ * Complex.I : ℂ) *
      LocalFactorsTheory.localGammaFactorProduct φ.LR φ.LRd φ.eR (-ς + τ * Complex.I + 1 / 2) *
      (wK s0 (∑ v ∈ pk.T, k v + 1) (-ς + τ * Complex.I) * ∏' v, pk.ℓB v (-ς + τ * Complex.I)) *
      ∏' v, ZB v (-ς + τ * Complex.I) := by
  classical
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨Λ, Λd, h1, h2, h3⟩ := hN σ 𝒲 hT hC
  obtain ⟨c1, c2⟩ := pk.hc σ 𝒲 hT hC
  have hfin := ((eps_one (φ := φ) hL hT hC ho).and c1).and hR1
  obtain ⟨S', off'⟩ := exists_fin hfin
  let S := pk.T ∪ S'
  have off := fun v (hv : v ∉ S) => off' v fun h => hv (Finset.mem_union_right _ h)
  let P0 : Pf F S0 → ℂ → ℂ := fun v s => iL ℒ (𝒲 v) (φ.fam v) fun i => s + φ.z v i
  let P : Pf F S0 → ℂ → ℂ := fun v s => if P0 v s = 0 then 1 else P0 v s
  let Pd : Pf F S0 → ℂ → ℂ := fun v s => iLd ℒ (𝒲 v) (φ.fam v) fun i => s - φ.z v i
  let ε : Pf F S0 → ℂ → ℂ := fun v s => eps ℒ (𝒲 v) (φ.fam v) fun i => s + φ.z v i
  have Pne : ∀ v s, P v s ≠ 0 := fun v s => by
    by_cases h : P0 v s = 0 <;> simp [P, h]
  have eu := fun (s : ℂ) (hs : s.re = ς + 1 / 2) => iL_euler_product (φ := φ) hL hT hC (s := s) (by linarith)
  have Peq : ∀ s : ℂ, s.re = ς + 1 / 2 → ∀ v, P v s = P0 v s := fun s hs v => if_neg ((eu s hs).1.1 v)
  have hq : ∀ j, 1 < φ.LR.q j := fun j => (φ.reg.1.2 j).1
  have lR := fun v : Pf F S0 => LocalFactorsTheory.laurentEntire (qv v.1) (R v) (one_lt_residueCard₇ v.1) (hR v)
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
  have dE : Differentiable ℂ fun s => Λ s * φ.LR.inv s := h1.mul (φ.LR.inv_diff hq)
  have vE := hV _ ⟨dE, fun s hs => by
    have := φ.LR.inv_ne (reg_mono φ.reg.1 (show b0 + 1 ≤ s.re by linarith)) rfl
    rw [((h3 s).1 hs).1, mul_right_comm, inv_mul_cancel₀ this, one_mul]⟩
  obtain ⟨G, dG, hG⟩ := quot (s0 := s0) (E := fun s => Λ (s + 1 / 2) * φ.LR.inv (s + 1 / 2))
    (dE.comp (by fun_prop)) (by rw [add_comm]; exact vE) (fun v => (lR v).1)
    (Finset.subset_union_left : pk.T ⊆ S) hk
  obtain ⟨A, B, -, -, E⟩ := LocalFactorsTheory.contourShiftIdentity_holds (Pf F S0) ς S P Pd ε R (fun v s => R v s * (P v (s + 1 / 2))⁻¹)
    (fun v s => pk.c 𝒲 v * ε v (s + 1 / 2) * (Pd v (1 - (s + 1 / 2)))⁻¹ * R v s) (pk.c 𝒲) φ.LR φ.LRd φ.eR Λ
    (fun s => ∏' v, (P0 v s)⁻¹) (fun s => ∏' v, (Pd v s)⁻¹) 
    (fun s => Complex.exp (s ^ 2) * (u : ℂ) ^ s * wK s0 (∑ v ∈ pk.T, k v + 1) s)
    (fun s => Complex.exp (s ^ 2) * (u : ℂ) ^ s * G s)
    { pos := by linarith
      reg := reg_mono φ.reg.1 (by linarith)
      euler := fun s hs => ⟨fun v => Pne v s, by simpa only [Peq s hs] using (eu s hs).1.2.hasProd⟩
      euler_product_dual := fun s hs => (eu s hs).2.2.hasProd
      entire := h1
      bdd := h2
      defΛ := fun s hs => (((h3 s).1 (by linarith)).1).trans (mul_comm _ _)
      fe := fun s hs => by
        rw [(h3 s).2, ((h3 (1 - s)).1 (by rw [Complex.sub_re, hs, Complex.one_re]; linarith)).2,
          finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by
            by_contra hc; exact hv ((off v hc).1.1 _), mul_comm (φ.LRd.inv _)⁻¹]
      off := fun v hv => ⟨funext fun s => (off v hv).1.1 _, (off v hv).1.2, (off v hv).2⟩
      cprod := by
        rw [← c2, finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by
          by_contra hc; exact hv (off v hc).1.2]
      RemainderEntire := fun v => (lR v).1
      R_periodic := fun v => ⟨_, div_pos (by positivity) (Real.log_pos (one_lt_residueCard₇ v.1)), (lR v).2.1⟩
      defR := fun v => Set.countable_empty.mono fun s hs => hs
        (mul_div_cancel_right₀ _ (inv_ne_zero (Pne v _))).symm
      zetaIdentity := fun v => Set.countable_empty.mono fun s hs => hs (by
        rw [div_inv_eq_mul, mul_comm (R v s), mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
          mul_inv_cancel_left₀ (Pne v _)])
      H_entire := (Differentiable.mul (by fun_prop) (Differentiable.const_cpow differentiable_id
        (Or.inl hu'))).mul dG
      defH := ⟨{(s0 : ℂ)}, fun s hs => by rw [hG s (by simpa using hs)]; ring⟩
      hbd := norm_exp_sq_mul_cpow_mul_weight_le ς u s0 _ hu }
  refine (integral_congr_ae (A.mono fun τ h => ?_)).trans (E.trans (integral_congr_ae (B.mono fun τ h => ?_)))
  · set s : ℂ := ς + τ * Complex.I with hs
    have hre : s.re = ς := by simp [hs]
    have hre' : (s + 1 / 2).re = ς + 1 / 2 := by simp [hs]
    obtain ⟨l1, l2, l3⟩ := ell_inv pk.hA (s := s) (by rw [hre]; push_cast; linarith)
    have e : (fun v => ZA v s) = fun v => (pk.ℓA v s)⁻¹ * (R v s * (P v (s + 1 / 2))⁻¹) := funext fun v => by
      rw [Peq _ hre', ← hA v s (by linarith), mul_inv_cancel_right₀ ((eu _ hre').1.1 v),
        inv_mul_cancel_left₀ (l1 v)]
    show _ * _ * _ * ∏' v, ZA v s = _ * _ * _ * _
    rw [e, (l3.mul h.1.hasProd).tprod_eq]
    field_simp
  · set s : ℂ := -ς + τ * Complex.I with hs
    have hre : s.re = -ς := by simp [hs]
    have e0 : 1 - (s + 1 / 2) = 1 / 2 - s := by ring
    have hre' : (1 / 2 - s).re = ς + 1 / 2 := by simp [hs]; ring
    obtain ⟨l1, l2, l3⟩ := ell_inv pk.hB (s := s) (by rw [hre]; push_cast; linarith)
    have e : (fun v => ZB v s) = fun v => (pk.ℓB v s)⁻¹ *
        (pk.c 𝒲 v * ε v (s + 1 / 2) * (Pd v (1 - (s + 1 / 2)))⁻¹ * R v s) := funext fun v => by
      rw [e0, mul_right_comm (_ * ε v _), ← hB v s (by linarith), mul_inv_cancel_right₀ ((eu _ hre').2.1 v),
        inv_mul_cancel_left₀ (l1 v)]
    show _ * _ * _ * _ * _ = _ * _ * _ * _ * ∏' v, ZB v s
    rw [e, (l3.mul h.1.hasProd).tprod_eq]
    exact (fun a b c d l x (_ : l ≠ 0) => by field_simp : ∀ a b c d l x : ℂ, l ≠ 0 →
      a * b * c * d * x = a * b * d * (c * l) * (l⁻¹ * x)) _ _ _ _ _ _ l2
end TemperedForms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {ℒ : LT S0 n}
  {φ : Datum F S0 n b0} {M : Mps ψ n}
theorem wK_continuous_and_norm_le_one_on_line (K : ℕ) {s0 x : ℝ} (h : 1 ≤ |x - s0|) :
    Continuous (fun τ : ℝ => wK s0 K (x + τ * Complex.I)) ∧ ∀ τ : ℝ, ‖wK s0 K (x + τ * Complex.I)‖ ≤ 1 := by
  have e : ∀ τ : ℝ, 1 ≤ ‖(x + τ * Complex.I : ℂ) - s0‖ := fun τ =>
    h.trans (by simpa using Complex.abs_re_le_norm ((x + τ * Complex.I : ℂ) - s0))
  exact ⟨Continuous.inv₀ (by fun_prop) fun τ => pow_ne_zero _ (norm_pos_iff.1 (by linarith [e τ])),
    fun τ => norm_wK_le_one K (e τ)⟩
def ℓK (s0 : ℝ) (K : ℕ) (ℓ : Pf F S0 → ℂ → ℂ) (sg : ℤ) (ς τ : ℝ) : ℂ :=
  wK s0 K (sg * ς + τ * Complex.I) * ∏' v, ℓ v (sg * ς + τ * Complex.I)
theorem continuous_and_bounded_on_vertical_line {T : Finset (Pf F S0)} {sg : ℤ} {ℓ : Pf F S0 → ℂ → ℂ} (h : SymFac T b0 sg ℓ)
    (hs : sg = 1 ∨ sg = -1) {ς s0 : ℝ} (hς : b0 + 1 < ς) (h0 : |s0| + 1 ≤ ς) (K : ℕ) :
    Continuous (ℓK s0 K ℓ sg ς) ∧ ∃ C, ∀ τ : ℝ, ‖ℓK s0 K ℓ sg ς τ‖ ≤ C := by
  obtain ⟨c, C, b⟩ := HeightsAndSections.continuous_and_bounded_tprod_on_line h hs hς
  obtain ⟨c', b'⟩ := wK_continuous_and_norm_le_one_on_line K (s0 := s0) (x := sg * ς) (by
    rcases hs with rfl | rfl <;> simp only [Int.cast_one, Int.cast_neg] <;>
      rw [le_abs] <;> [left; right] <;> linarith [le_abs_self s0, neg_abs_le s0])
  push_cast at c' b'
  exact ⟨c'.mul c, C, fun τ => by
    rw [ℓK, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (b' τ)).trans (b τ)⟩
def Van (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n)
    (φ : Datum F S0 n b0) (s0 : ℝ) : Prop :=
  ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ E, IsPartialRankinSelbergLFunction ℒ 𝒲 φ E → E (1 / 2 + s0) = 0
open SymplecticTransfer.AbstractUnfolding in
theorem global_functional_equation_on_line (hn : 1 ≤ n) (I : InputsAB ψ m) (hb : 0 ≤ b0) {pk : LocalPack ψ m σ0 ℒ φ M} {ξ}
    (d : HeightsAndSections.SD pk ξ) {s0 : ℝ} (hd : Div d s0) (hV : Van ψ m σ0 ℒ φ s0) {k : Pf F S0 → ℕ}
    (hk : ∀ v, (k v : ℕ∞) = analyticOrderAt (pk.p v) s0) (hκ : (n : ℝ) < κ) (hL : LBasic ψ m σ0 ℒ)
    (hN : Nice ψ m σ0 ℒ φ) (t : TestVec σ0) {Φ} {ς u : ℝ} {Rp} (hς : b0 + n + 1 < ς) (h0 : |s0| + 1 ≤ ς)
    (hu : 0 < u) (hΦ : IsPureSchwartzTensor Φ) (hR : IsRepsN Rp) :
    poincareSeries Rp (wInt t M Φ d.fA 1 ς fun τ => Complex.exp ((ς + τ * Complex.I) ^ 2) *
      (u : ℂ) ^ (ς + τ * Complex.I : ℂ) * ℓK s0 (∑ v ∈ pk.T, k v + 1) pk.ℓA 1 ς τ) =
    poincareSeries Rp (wInt t M Φ d.fB (-1) ς fun τ => Complex.exp ((-ς + τ * Complex.I) ^ 2) *
      (u : ℂ) ^ (-ς + τ * Complex.I : ℂ) * LocalFactorsTheory.localGammaFactorProduct φ.LR φ.LRd φ.eR (-ς + τ * Complex.I + 1 / 2) *
      ℓK s0 (∑ v ∈ pk.T, k v + 1) pk.ℓB (-1) ς τ) := by
  have sm := tSm F n
  have cnt := tCount F S0 n
  have a34 := testWhittakerDecay_holds F S0 n κ ψ m σ0 hn I sm
  have de := tDense F S0 n κ ψ m σ0 hn I cnt
  have h34 := testOperatorCusp_holds F S0 n κ ψ m σ0 hn I sm a34
  have l35 := localL1Norm_holds F S0 n κ ψ m σ0 hn I M b0
  have h35 := t35 F S0 n κ ψ m σ0 hn I M b0 sm cnt a34 l35
  have wb := whittakerBounded_holds F S0 n κ ψ m σ0 hn I de
  have un := SymplecticTransfer.tUnfold F S0 n κ ψ m σ0 hn I M b0 a34 l35 h35
  have gam := tGam
  have hA := d.gA
  have hB := d.gB
  have hZ := d.zeta
  obtain ⟨c, -, un⟩ := un hκ
  have hς' : b0 + 1 < ς := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨a1, KA, a2⟩ := continuous_and_bounded_on_vertical_line pk.hA (Or.inl rfl) hς' h0 (∑ v ∈ pk.T, k v + 1)
  obtain ⟨b1, KB, b2⟩ := continuous_and_bounded_on_vertical_line pk.hB (Or.inr rfl) hς' h0 (∑ v ∈ pk.T, k v + 1)
  replace a1 := a1.measurable
  replace b1 := b1.measurable
  obtain ⟨c0, A0, -, hA0, eR⟩ := φ.realEpsilonEqExponential
  obtain ⟨g1, Cγ, k, g2⟩ := gam φ.LR φ.LRd c0 A0 ς (b0 + 1) hA0 hς'.le φ.reg.2.1 φ.reg.2.2
    fun j => (φ.reg.1.2 j).1
  rw [← funext eR] at g1 g2
  have iA := gauss_int ς hu a1 (C := KA) (k := 0) (by simpa using a2)
  have iB := gauss_int (-ς) hu (g1.measurable.mul b1) (C := Cγ * KB) (k := k) fun τ => by
    rw [Pi.mul_apply, norm_mul, mul_right_comm]
    exact mul_le_mul (g2 τ) (b2 τ) (norm_nonneg _) ((norm_nonneg _).trans (g2 τ))
  simp only [Pi.mul_apply, Complex.ofReal_neg, ← mul_assoc] at iB
  have CA := ((h35 hκ t _ 1 d.fA Φ ς Rp (Or.inl rfl) hς hA hΦ hR).2 _ iA).2
  have CB := ((h35 hκ t _ (-1) d.fB Φ ς Rp (Or.inr rfl) hς hB hΦ hR).2 _ iB).2
  have uA := fun φ => un t _ 1 d.fA Φ ς Rp _ φ (Or.inl rfl) hς hA hΦ hR iA
  have uB := fun φ => un t _ (-1) d.fB Φ ς Rp _ φ (Or.inr rfl) hς hB hΦ hR iB
  generalize poincareSeries Rp (wInt t M Φ d.fA 1 ς _) = A at CA uA
  generalize poincareSeries Rp (wInt t M Φ d.fB (-1) ς _) = B at CB uB
  have CC := C2_sub CA CB
  have key : ∀ σ, IsCusp m σ → ∀ f ∈ σ, ∫ g in m.D, (A - B) g * f g ∂m.μ = 0 := fun σ hσ f hf => by
    refine pair_dense CC.2.2.1 (hσ.1.1 hf).2.2.1 fun ε hε => ?_
    obtain ⟨f, hf, hbd, hsm, h1, -⟩ := de σ hσ f hf ∅ isCompact_empty ε hε
    have Cf := hσ.1.1 hf
    refine ⟨f, Cf.2.2.1, h1, ?_⟩
    simp only [Pi.sub_apply, sub_mul]
    refine (integral_sub (CA.2.2.1.integrable_mul Cf.2.2.1) (CB.2.2.1.integrable_mul Cf.2.2.1)).trans
      (sub_eq_zero.2 ?_)
    show ∫ g in m.D, A g * f g ∂m.μ = ∫ g in m.D, B g * f g ∂m.μ
    by_cases h0 : ∀ x, Wφ ψ m (t.app f) (1, x) = 0
    · rw [uA f Cf.1 hbd Cf.2.1 Empty (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (by simpa using h0),
        uB f Cf.1 hbd Cf.2.1 Empty (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (by simpa using h0)]
      simp
    obtain ⟨x, hx⟩ := not_forall.1 h0
    obtain ⟨s1, s2⟩ := h34 hκ t σ hσ f hf hbd
    have hG : Generic ψ m σ := ⟨_, hσ.1.2.1 (1, x) _ s1, by simpa [Wφ, rt] using hx⟩
    have hT : InT ψ m σ0 σ := ⟨hσ, hG, s2 fun e => hx (by simp [e, Wφ])⟩
    obtain ⟨𝒲, hC⟩ := I.flath σ hσ hG
    obtain ⟨N, a, w, e⟩ := Submodule.mem_span_set'.1 (hC.2.2 _ s1 (app_smooth t hsm) 1)
    choose W hW eW using fun i => (w i).2
    have p1 := fun i => (⟨fun v => And.intro ((hC.1 v).1.2.2.1 _ ((hW i).1 v)) ((wb σ 𝒲 hT hC _ (hW i)).1 v),
      (hW i).2,
      (wb σ 𝒲 hT hC _ (hW i)).2, fun v => (hC.1 v).2 _ ((hW i).1 v)⟩ : _ ∧ _ ∧ _ ∧ _)
    have p2 : ∀ x, Wφ ψ m (t.app f) (1, x) = ∑ i, a i * ∏ᶠ v, W i v (spMap (finiteAdeleEval v) x) := fun x => by
      have := congrFun e x
      simpa [eW] using this.symm
    rw [uA f Cf.1 hbd Cf.2.1 _ a W p1 p2, uB f Cf.1 hbd Cf.2.1 _ a W p1 p2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    choose R r1 r2 r3 r4 using fun v => hZ σ 𝒲 hT hC v _ ((hW i).1 v) (Φ v)
    simp only [ℓK, Int.cast_one, one_mul, Int.cast_neg, neg_mul]
    refine pure36g pk hn hb hL hN hT hC (hA.2.mono fun v h => h.1) hς hu (hV σ 𝒲 hT hC)
      (ZA := fun v s => Zeta (M v) (W i v) (Φ v) (d.fA v s)) (ZB := fun v s => Zeta (M v) (W i v) (Φ v) (d.fB v s))
      r1 ?_ (fun v hv => (hk v).trans_le (hd σ 𝒲 hT hC v hv _ ((hW i).1 v) (Φ v) _
        (LocalFactorsTheory.laurentEntire _ _ (one_lt_residueCard₇ v.1) (r1 v)).1 (r3 v))) r3 r4
    filter_upwards [d.T'.eventually_cofinite_notMem, (hW i).2, hΦ] with v h1 h2 h3 using r2 v h1 h2 h3
  exact sub_eq_zero.1 (I.spec _ CC fun σ hσ f hf =>
    key _ (cuspRep_cj hσ) (star f) (by simpa [mem_conjSubmodule₃] using hf))
end TemperedForms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {ℒ : LT S0 n}
  {φ : Datum F S0 n b0} {M : Mps ψ n}
open SymplecticTransfer.HeightsAndSections in
theorem dataK (hn : 1 ≤ n) (I : InputsAB ψ m) (hb : 0 ≤ b0) {pk : LocalPack ψ m σ0 ℒ φ M} {ξ}
    (d : HeightsAndSections.SD pk ξ) {s0 : ℝ} (hd : Div d s0) (hV : Van ψ m σ0 ℒ φ s0) {k : Pf F S0 → ℕ}
    (hk : ∀ v, (k v : ℕ∞) = analyticOrderAt (pk.p v) s0) (hκ : (n : ℝ) < κ) (hL : LBasic ψ m σ0 ℒ)
    (hN : Nice ψ m σ0 ℒ φ) (t : TestVec σ0) {ς : ℝ} (hς : b0 + n + 1 < ς) (h0 : |s0| + 1 ≤ ς)
    {Rep : (Fin n → F) → Set (GL (Fin n) F)} (hRep : IsReps Rep) (𝓕 : Frames F S0 n) :
    ∃ 𝒟 : Data'' 𝓕 b0 (b0 + n ^ 2) ς κ, 𝒟.Rep = Rep ∧ 𝒟.wre = t.wre ψ ∧ 𝒟.wS = t.wS ψ ∧
      ∀ (τ : ℝ) a, 𝒟.sA.W (𝒟.lift 𝓕.X) τ a = ℓK s0 (∑ v ∈ pk.T, k v + 1) pk.ℓA 1 ς τ *
        ((∏ v ∈ pk.T, pk.p v (ς + τ * Complex.I)) * (d.At : ℂ) ^ (ς + τ * Complex.I : ℂ) *
          whittakerEulerProduct ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a)) := by
  classical
  have sm := tSm F n
  have h34 := testWhittakerDecay_holds F S0 n κ ψ m σ0 hn I sm
  have h35 := t35 F S0 n κ ψ m σ0 hn I M b0 sm (tCount F S0 n) h34 (localL1Norm_holds F S0 n κ ψ m σ0 hn I M b0)
  have hG := tGam
  obtain ⟨⟨gc⟩, hc⟩ := tWeil F S0 n κ ψ m σ0 hn I M
  have hς' : b0 + 1 < ς := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  obtain ⟨w1, w2, -, -, w3⟩ := h34 hκ t
  obtain ⟨cA, BA, bA⟩ := continuous_and_bounded_on_vertical_line pk.hA (.inl rfl) hς' h0 (∑ v ∈ pk.T, k v + 1)
  obtain ⟨cB, BB, bB⟩ := continuous_and_bounded_on_vertical_line pk.hB (.inr rfl) hς' h0 (∑ v ∈ pk.T, k v + 1)
  choose ω hω using cen_glob I.schur ψ φ (d.sph.mono fun v h => ⟨_, h⟩)
  let Z : GL (Fin n) F → ℂ → Prop := fun t c => ∃ T, IsPrimeToPlaces S0 T ∧ t.val = (T : F) • 1 ∧ c = ∏ᶠ v, ω T v
  have hZ : ∀ t c, Z t c → ∀ s : ℂ, b0 + 1 < (1 : ℤ) * s.re → ∀ x a,
      glW gc d.fA s x (t * a) = c * glW gc d.fA s x a := by
    rintro t c ⟨T, hT, ht, rfl⟩ s hs x a
    refine globalWhittaker_central gc d.gA hs (hω T hT).1 (fun v W hW => (hω T hT).2.2 v W hW _ ?_) x a
    change t.val.map _ = _
    rw [ht]; ext i j; simp [one_apply, apply_ite (toV v.1)]
  choose σ hσ using fun L => gc.surj _ (𝓕.mem L)
  let lift : 𝓕.Lag → gc.C.G := fun L => if L = 𝓕.X then 1 else σ L
  have hl : ∀ L, gc.C.pr (lift L) = 𝓕.g L := fun L => by
    by_cases h : L = 𝓕.X
    · simp only [lift, h, if_true, gc.projMapOne, 𝓕.gX]
    · simp only [lift, h, if_false, hσ]
  obtain ⟨c0, A0, -, hA0, eR⟩ := φ.realEpsilonEqExponential
  have hγ := hG φ.LR φ.LRd c0 A0 ς (b0 + 1) hA0 hς'.le φ.reg.2.1 φ.reg.2.2 fun j => (φ.reg.1.2 j).1
  rw [← funext eR] at hγ
  obtain ⟨Rp, hRp⟩ := exists_isRepsN (F := F) (n := n)
  obtain ⟨RG, e, he, hRG⟩ := exists_unipotent_coset_representatives_cover gc hRp
  let sA := mkSec gc d.gA (.inl rfl) hς' _ cA Z hZ
  let sB := mkSec gc d.gB (.inr rfl) hς' _ cB (fun _ _ => False) fun _ _ h => h.elim
  have WA : ∀ x, sA.W x = _ := fun x => funext₂ (mkSec_W gc d.gA _ _ _ _ _ _ x)
  have WB : ∀ x, sB.W x = _ := fun x => funext₂ (mkSec_W gc d.gB _ _ _ _ _ _ x)
  refine ⟨{ ψ := ψ.toPsi, ψ_cond := hc, Rep := Rep, hRep := hRep, wre := t.wre ψ, wS := t.wS ψ
            wN := wequiv w3, C := gc.C, sA := sA, sB := sB, lift := lift, projLiftEqFrame := hl
            γ := fun τ => LocalFactorsTheory.localGammaFactorProduct φ.LR φ.LRd φ.eR (-ς + τ * Complex.I + 1 / 2)
            w1A := ?_, w1B := ?_, cellRealTorusDecay := w1, w2fin := w2, γ_cont := hγ.1, γ_growth := hγ.2
            ωf := fun T => ∏ᶠ v, ω T v, ωf_bd := fun T hT => (hω T hT).2.1
            cen := fun T hT t ht => mkSec_cen gc d.gA _ _ _ _ _ _ ⟨T, hT, ht, rfl⟩ (cen_comm ht)
            γ0 := gc.γ0, ω := gc.ω, liftX := if_pos rfl, l43 := gc.l43 𝓕 lift hl, RG := RG, hRG := hRG
            absA := mkSec_abs gc d.gA _ _ _ _ _ _ h35 hκ hς t bA hRp e he
            absB := mkSec_abs gc d.gB _ _ _ _ _ _ h35 hκ hς t bB hRp e he
            v2 := pk.v2.1, supp := fun τ x h => ?_, AB := fun Φ T g u hT hu => ?_ },
    rfl, rfl, rfl, fun τ a => ?_⟩
  · simp only [WA]; exact glW_W1 hn gc d.gA (.inl rfl) hς' bA 𝓕 lift hl
  · simp only [WB]; exact glW_W1 hn gc d.gB (.inr rfl) hς' bB 𝓕 lift hl
  · obtain ⟨a, b, β, e⟩ := d.supp _ _ (by simpa using hς') (mkSec_ne gc d.gB _ _ _ _ _ _ h pk.v2)
    exact ⟨a, b.1, β.1, b.2, β.2, (gc.projLocalComponent pk.v2 x).symm.trans (congrArg Subtype.val e)⟩
  · obtain ⟨g', h1, h2⟩ := exists_scaled_semilocal_element hT g
    have hu' : 0 < u * (absR S0 (T : F) ^ n)⁻¹ := by have := absR_pos (S0 := S0) (goodT_ne hT); positivity
    have := congrFun (global_functional_equation_on_line hn I hb d hd hV hk hκ hL hN t hς h0 hu' (gc.pure Φ) hRp)
      (g', 1)
    rw [mkSec_poincareSeries gc d.gA _ _ _ _ _ _ t e he _ Φ h1 h2, mkSec_poincareSeries gc d.gB _ _ _ _ _ _ t e he _ Φ h1 h2]
    simpa only [Int.cast_one, one_mul, Pi.one_apply, mul_one, Int.cast_neg, neg_mul] using this
  · rw [← d.fp1 (by simpa using hς')]
    simp only [WA, lift, if_true, Int.cast_one, one_mul, glW, map_one]
end TemperedForms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {ℒ : LT S0 n}
  {φ : Datum F S0 n b0} {M : Mps ψ n}
theorem iSym_near' {v : Pl F} {y : Fin n → ℂ} {a : ℝ} (ha : 0 ≤ a) (hy : ∀ i, ‖y i‖ ≤ qv v ^ (-a)) :
    iSym y (qv v : ℂ)⁻¹ ≠ 0 ∧
    ‖(iSym y (qv v : ℂ)⁻¹)⁻¹ - 1‖ ≤ (1 + (1 + 2) ^ n) ^ n * qv v ^ (-(1 + 2 * a)) := by
  have q := two_le_residueCard₃ v
  have q0 := residueCard_pos₃ v
  have e : qv v ^ (-(1 + 2 * a)) = qv v ^ (-a) * qv v ^ (-a) * (qv v)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add q0, ← Real.rpow_add q0]; congr 1; ring
  have h2 : (qv v)⁻¹ ≤ 1 / 2 := by rw [← one_div]; exact one_div_le_one_div_of_le two_pos q
  have h3 : qv v ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have h4 : 0 < qv v ^ (-a) := Real.rpow_pos_of_pos q0 _
  have h5 : qv v ^ (-(1 + 2 * a)) ≤ 1 / 2 := by
    rw [e]; calc _ ≤ 1 * 1 * (1 / 2 : ℝ) := by gcongr
      _ = _ := by ring
  have h6 : 0 < qv v ^ (-(1 + 2 * a)) := Real.rpow_pos_of_pos q0 _
  have b : ∀ i j, ‖y i * y j * (qv v : ℂ)⁻¹‖ ≤ qv v ^ (-(1 + 2 * a)) := fun i j => by
    rw [e, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg q0.le]
    gcongr <;> exact hy _
  have l : ∀ i j, 1 / 2 ≤ ‖1 - y i * y j * (qv v : ℂ)⁻¹‖ := fun i j => by
    have := norm_sub_norm_le 1 (y i * y j * (qv v : ℂ)⁻¹)
    rw [norm_one] at this
    linarith [b i j]
  have ne : ∀ i j, 1 - y i * y j * (qv v : ℂ)⁻¹ ≠ 0 := fun i j => norm_pos_iff.1 (by linarith [l i j])
  refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ne i j, ?_⟩
  simp only [iSym, ← Finset.prod_inv_distrib]
  refine LF.near_prod' _ _ (by positivity) h6.le (by linarith) fun i _ =>
    LF.near_prod' _ _ zero_le_two h6.le (by linarith) fun j _ => ?_
  have : (1 - y i * y j * (qv v : ℂ)⁻¹)⁻¹ - 1 = y i * y j * (qv v : ℂ)⁻¹ / (1 - y i * y j * (qv v : ℂ)⁻¹) := by
    rw [eq_div_iff (ne i j), sub_mul, inv_mul_cancel₀ (ne i j)]; ring
  rw [this, norm_div, div_le_iff₀ (by linarith [l i j])]
  nlinarith [b i j, l i j]
theorem symSquare_eulerProduct_bounded_and_meromorphic {T : Finset (Pf F S0)} {ℓ : Pf F S0 → ℂ → ℂ} (h1 : ∀ v ∈ T, ℓ v = 1) (hT : IsTemperedDatum φ)
    {χ : ∀ v, (φ.fam v).Z} (h2 : ∀ v ∉ T, (φ.fam v).Good (ψ.loc v) ∧ (φ.fam v).IsSat (χ v) ∧
      (∀ i, ‖χ v i‖ = 1) ∧
      ℓ v = fun s => (iSym ((φ.fam v).y (χ v) fun i => φ.z v i + s) (qv v.1 : ℂ)⁻¹)⁻¹) :
    DifferentiableOn ℂ (fun s => ∏' v, ℓ v s) {s | 0 < s.re} ∧ (∀ s : ℂ, 0 < s.re → ∏' v, ℓ v s ≠ 0) ∧
    (∀ a > 0, ∃ K : ℝ, ∀ s : ℂ, a ≤ s.re → ‖∏' v, ℓ v s‖ ≤ K) ∧ (SymSquareNonvanishingAtOne ψ φ → ∃ G, MeromorphicAt G 0 ∧
      meromorphicOrderAt G 0 ≤ 0 ∧ ∀ s : ℂ, 0 < s.re → G s = ∏' v, ℓ v s) := by
  have nr : ∀ a : ℝ, 0 ≤ a → ∀ v ∉ T, ∀ s : ℂ, a ≤ s.re → _ := fun a ha v hv s hs =>
    iSym_near' (v := v.1) (y := (φ.fam v).y (χ v) fun i => φ.z v i + s) ha fun i => by
      rw [LF.norm_y (h2 v hv).2.2.1, Complex.add_re, hT, zero_add]
      exact Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ _).le (by linarith)
  have bd : ∀ a : ℝ, 0 ≤ a → ∀ v (s : ℂ), a ≤ s.re → ℓ v s ≠ 0 ∧
      ‖ℓ v s - 1‖ ≤ (1 + (1 + 2) ^ n) ^ n * qv v.1 ^ (-(1 + 2 * a)) := fun a ha v s hs => by
    by_cases hv : v ∈ T
    · have := residueCard_pos₃ v.1
      rw [h1 v hv]; exact ⟨one_ne_zero, by simp only [Pi.one_apply, sub_self, norm_zero]; positivity⟩
    · rw [(h2 v hv).2.2.2]; exact ⟨inv_ne_zero (nr a ha v hv s hs).1, (nr a ha v hv s hs).2⟩
  have df : ∀ v, DifferentiableOn ℂ (ℓ v) {s | 0 < s.re} := fun v => by
    by_cases hv : v ∈ T
    · rw [h1 v hv]; exact differentiableOn_const 1
    · rw [(h2 v hv).2.2.2]
      exact (LF.iSym_diff (LF.y_diff _ _) _).differentiableOn.inv fun s hs => (nr 0 le_rfl v hv s hs.le).1
  have sm : ∀ a : ℝ, 0 < a → Summable fun v : Pf F S0 =>
      (1 + (1 + 2) ^ n) ^ n * qv v.1 ^ (-(1 + 2 * a)) := fun a ha =>
    (summable_residueCard_rpow_neg_subtype (fun v => v ∉ S0) (by linarith)).mul_left _
  refine ⟨fun s hs => ?_, fun s hs => (AbstractUnfolding.hasProd_inv (sm _ hs) (fun v => (bd _ hs.le v s le_rfl).2)
    fun v => (bd _ hs.le v s le_rfl).1).2.1, fun a ha => ?_, fun hS => ?_⟩
  · have hs : 0 < s.re := hs
    have o : IsOpen {t : ℂ | s.re / 2 < t.re} := isOpen_lt continuous_const Complex.continuous_re
    have d' : ∀ v, DifferentiableOn ℂ (ℓ v) {t : ℂ | s.re / 2 < t.re} := fun v =>
      (df v).mono fun t ht => (half_pos hs).trans ht
    have := Summable.hasProdLocallyUniformlyOn_one_add (f := fun v t => ℓ v t - 1) o (sm _ (half_pos hs))
      (.of_forall fun v t ht => (bd _ (half_pos hs).le v t ht.le).2)
      fun v => (d' v).continuousOn.sub continuousOn_const
    simp only [add_sub_cancel] at this
    exact ((TendstoLocallyUniformlyOn.differentiableOn this (.of_forall fun S =>
      DifferentiableOn.fun_finsetProd fun v _ => d' v) o).differentiableAt
      (o.mem_nhds (half_lt_self hs))).differentiableWithinAt
  · refine ⟨Real.exp (∑' v : Pf F S0, (1 + (1 + 2) ^ n) ^ n * qv v.1 ^ (-(1 + 2 * a))), fun s hs => ?_⟩
    have b := fun v => bd a ha.le v s hs
    refine le_of_tendsto' (Tendsto.norm (AbstractUnfolding.hasProd_inv (sm a ha) (fun v => (b v).2)
      fun v => (b v).1).1.hasProd) fun S => ?_
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun v => Real.exp ((1 + (1 + 2) ^ n) ^ n * qv v.1 ^ (-(1 + 2 * a))))
      (fun _ _ => norm_nonneg _) fun v _ => ?_).trans ?_
    · have := norm_add_le (ℓ v s - 1) 1
      simp only [sub_add_cancel, norm_one] at this
      linarith [(b v).2, Real.add_one_le_exp ((1 + (1 + 2) ^ n) ^ n * qv v.1 ^ (-(1 + 2 * a)))]
    · rw [← Real.exp_sum]
      exact Real.exp_le_exp.2 ((sm a ha).sum_le_tsum _ fun v _ => (norm_nonneg _).trans (b v).2)
  · obtain ⟨G, g1, g2, g3⟩ := hS T χ fun v hv => ⟨(h2 v hv).1, (h2 v hv).2.1⟩
    have an : AnalyticAt ℂ (fun s : ℂ => 2 * s + 1) 0 := by fun_prop
    have e1 : (2 * 0 + 1 : ℂ) = 1 := by simp
    refine ⟨G ∘ fun s => 2 * s + 1, MeromorphicAt.comp_analyticAt (by rwa [e1]) an, ?_, fun s hs => ?_⟩
    · rwa [meromorphicOrderAt_comp_of_deriv_ne_zero an (by simp), e1]
    rw [Function.comp, g3 _ (by simpa using hs), ← tprod_subtype_eq_of_mulSupport_subset
      (s := {v | v ∉ T}) (f := fun v => ℓ v s) fun v hv h => hv (congrFun (h1 v h) s)]
    refine tprod_congr fun v => ?_
    have qc : (qv v.1.1 : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v.1.1
    rw [(h2 v.1 v.2).2.2.2]
    simp only [iSym, Fam.y, neg_add, Complex.cpow_add _ _ qc, two_mul, Complex.cpow_neg_one]
    congr 1
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    ring
theorem rapid_g {p : ℂ → ℂ} (hp : LocalFactorsTheory.BddStrips p) {A : ℝ} (hA : 0 < A) (ς : ℝ) (N : ℕ) :
    ∃ K : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ ς → 1 ≤ |s.im| →
      ‖Complex.exp (s ^ 2) * (A : ℂ) ^ s * p s‖ * (1 + |s.im|) ^ N ≤ K := by
  obtain ⟨C, hC⟩ := LocalFactorsTheory.cpow_bdd hA 0 ς
  obtain ⟨B, hB⟩ := hp 0 ς
  refine ⟨Real.exp (ς ^ 2 + N ^ 2) * C * B, fun s h1 h2 _ => ?_⟩
  have c := hC s h1 h2
  have b := hB s h1 h2
  have h3 : (1 + |s.im|) ^ N ≤ Real.exp (N * |s.im|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |s.im|]) _
  have h4 : Real.exp (s ^ 2).re * Real.exp (N * |s.im|) ≤ Real.exp (ς ^ 2 + N ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (s ^ 2).re = s.re ^ 2 - |s.im| ^ 2 := by rw [sq_abs]; simp [sq]
    rw [this]
    nlinarith [sq_nonneg (|s.im| - N / 2), sq_nonneg (N : ℝ)]
  have c0 := (norm_nonneg _).trans c
  rw [norm_mul, norm_mul, Complex.norm_exp]
  calc _ ≤ Real.exp (s ^ 2).re * C * B * Real.exp (N * |s.im|) := by
        have := (norm_nonneg _).trans b
        gcongr
    _ = Real.exp (s ^ 2).re * Real.exp (N * |s.im|) * C * B := by ring
    _ ≤ _ := by
        have := (norm_nonneg _).trans b
        gcongr
theorem rapid_P {p r : ℂ → ℂ} (hp : LocalFactorsTheory.BddStrips p) (hr : Continuous r) {s0 : ℝ} {k : ℕ}
    (e : ∀ s, p s = (s - s0) ^ k * r s) {A : ℝ} (hA : 0 < A) (ς : ℝ) :
    CellEstimates.ExpPolynomialsAndLatticeHeights.Rapid (fun s => Complex.exp (s ^ 2) * (A : ℂ) ^ s * r s) 0 ς := fun N => by
  obtain ⟨K, hK⟩ := rapid_g hp hA ς N
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  obtain ⟨M, -, hM⟩ := LocalFactorsTheory.box_bd (f := fun s => Complex.exp (s ^ 2) * (A : ℂ) ^ s * r s *
    ((1 + |s.im| : ℝ) : ℂ) ^ N) ((((by fun_prop : Continuous _).mul (Continuous.const_cpow continuous_id
      (.inl hA'))).mul hr).mul (by fun_prop)) 0 ς 1
  refine ⟨max K M, fun s h1 h2 => ?_⟩
  rcases le_total 1 |s.im| with h | h
  · refine le_trans ?_ ((hK s h1 h2 h).trans (le_max_left _ _))
    have : 1 ≤ ‖(s - s0) ^ k‖ := by
      rw [norm_pow]; exact one_le_pow₀ (h.trans (by simpa using Complex.abs_im_le_norm (s - s0)))
    simp only [e, norm_mul]
    gcongr
    exact le_mul_of_one_le_left (norm_nonneg _) this
  · refine le_trans (le_of_eq ?_) ((hM s h1 h2 h).trans (le_max_right _ _))
    rw [norm_mul _ (_ ^ N), norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
theorem dirichlet {ι : Type} {c d : ι → ℂ} {x : ι → ℝ} (hx : ∀ a, 0 < x a) (e : ℂ) {ς : ℝ}
    (h0 : Summable fun a => ‖c a * (x a : ℂ) ^ (((0 : ℝ) : ℂ) + 1 + e) * d a‖)
    (h1 : Summable fun a => ‖c a * (x a : ℂ) ^ ((ς : ℂ) + 1 + e) * d a‖) :
    let U : ℂ → ℂ := fun s => ∑' a, c a * (x a : ℂ) ^ (s + 1 + e) * d a
    ContinuousOn U {s | 0 ≤ s.re ∧ s.re ≤ ς} ∧ DifferentiableOn ℂ U {s | 0 < s.re ∧ s.re < ς} ∧
      ∃ K : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ ς → ‖U s‖ ≤ K := by
  have b : ∀ a (s : ℂ), 0 ≤ s.re → s.re ≤ ς → ‖c a * (x a : ℂ) ^ (s + 1 + e) * d a‖ ≤
      ‖c a * (x a : ℂ) ^ (((0 : ℝ) : ℂ) + 1 + e) * d a‖ + ‖c a * (x a : ℂ) ^ ((ς : ℂ) + 1 + e) * d a‖ :=
    fun a s s1 s2 => by
      simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hx a), Complex.add_re, Complex.ofReal_re]
      rw [← add_mul, ← mul_add]
      gcongr
      rcases le_total 1 (x a) with h | h
      · exact le_add_of_nonneg_of_le (Real.rpow_pos_of_pos (hx a) _).le
          (Real.rpow_le_rpow_of_exponent_le h (by linarith))
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge (hx a) h (by linarith))
          (Real.rpow_pos_of_pos (hx a) _).le
  have df : ∀ a, Differentiable ℂ fun s => c a * (x a : ℂ) ^ (s + 1 + e) * d a := fun a =>
    ((Differentiable.const_cpow (by fun_prop) (.inl (by exact_mod_cast (hx a).ne'))).const_mul _).mul_const _
  refine ⟨continuousOn_tsum (fun a => (df a).continuous.continuousOn) (h0.add h1) fun a s hs => b a s hs.1 hs.2,
    Complex.differentiableOn_tsum_of_summable_norm (h0.add h1) (fun a => (df a).differentiableOn)
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re
        continuous_const)) fun a s hs => b a s hs.1.le hs.2.le,
    _, fun s s1 s2 => tsum_of_norm_bounded (h0.add h1).hasSum fun a => b a s s1 s2⟩
end TemperedForms
end
end
section
open Complex MeasureTheory Set Filter Topology CellEstimates.ExpPolynomialsAndLatticeHeights
namespace TemperedForms
theorem stE : StE := by
  intro P Lf U c C ς s0 hC hς h0 h1 hP hP0 hR hL hL0 hLb hM hUc hUd ⟨K₃, hK₃⟩ hc ⟨K, hK1, hK2⟩
  have S : ∀ a, s0 < a → ∃ K, Strip (fun s => (s - s0)⁻¹ * P s * Lf s * U s) a ς K := fun a ha => by
    have a0 : 0 < a := h0.trans_lt ha
    obtain ⟨K₁, hK₁⟩ := hR 2
    obtain ⟨K₂, hK₂⟩ := hLb a a0
    have ne : ∀ s : ℂ, a ≤ s.re → a - s0 ≤ ‖s - s0‖ := fun s hs =>
      le_trans (by simpa using hs) (re_le_norm (s - s0))
    have ne' : ∀ s : ℂ, a ≤ s.re → s - s0 ≠ 0 := fun s hs => norm_pos_iff.1 (by linarith [ne s hs])
    have dI : DifferentiableOn ℂ (fun s : ℂ => (s - s0)⁻¹) {s | a ≤ s.re} :=
      DifferentiableOn.inv (by fun_prop) ne'
    refine ⟨(a - s0)⁻¹ * K₁ * K₂ * K₃, ?_, ?_, fun s h1 h2 => ?_⟩
    · exact (((dI.continuousOn.mono fun s hs => hs.1).mul hP.continuous.continuousOn).mul
        (hL.continuousOn.mono fun s hs => a0.trans_le hs.1)).mul
        (hUc.mono fun s hs => ⟨a0.le.trans hs.1, hs.2⟩)
    · exact (((dI.mono fun s hs => hs.1.le).mul hP.differentiableOn).mul
        (hL.mono fun s hs => a0.trans hs.1)).mul (hUd.mono fun s hs => ⟨a0.trans hs.1, hs.2⟩)
    · have b1 := hK₁ s (a0.le.trans h1) h2
      have b2 := hK₂ s h1
      have b3 := hK₃ s (a0.le.trans h1) h2
      have k1 : 0 ≤ K₁ := le_trans (by positivity) b1
      have k2 : 0 ≤ K₂ := le_trans (by positivity) b2
      have d0 : 0 < a - s0 := by linarith
      have b0 : ‖(s - s0)⁻¹‖ ≤ (a - s0)⁻¹ := by rw [norm_inv]; exact inv_anti₀ d0 (ne s h1)
      calc _ = ‖(s - s0)⁻¹‖ * (‖P s‖ * (1 + |s.im|) ^ 2) * ‖Lf s‖ * ‖U s‖ := by
            simp only [norm_mul]; ring
        _ ≤ _ := by gcongr
  have F : ∀ s : ℂ, s0 < s.re → s.re < ς → mellinTransform c s = (s - s0)⁻¹ * P s * Lf s * U s := by
    intro s h1 h2
    obtain ⟨K, S⟩ := S ((s0 + s.re) / 2) (by linarith)
    rw [mellinTransform_congr hc, S.mellinTransform_inverse_of_strip (by linarith) h2]
  have cc : ContinuousOn c (Ioi 0) := by
    obtain ⟨K, S⟩ := S ς (by linarith)
    exact (S.invM_cont le_rfl).congr hc
  have cF : ContinuousAt (mellinTransform c) (s0 : ℂ) := (mellin_integrableOn_and_differentiableAt cc (fun u hu _ => hK1 u hu) hK2
    (by rw [ofReal_re]; linarith) (by rw [ofReal_re]; linarith)).2.continuousAt
  have t0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] s0) (𝓝 (s0 : ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ev := Ioo_mem_nhdsGT (show s0 < ς by linarith)
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun x : ℝ => (Lf x)⁻¹) (𝓝[>] s0) (𝓝 l) := by
    rcases h0.lt_or_eq with h0 | h0
    · have p : 0 < (s0 : ℂ).re := h0
      exact ⟨_, (((hL.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
        p)).continuousAt.tendsto).comp t0).inv₀ (hL0 _ p)⟩
    · subst h0
      obtain ⟨G, hm, ho, hG⟩ := hM rfl
      obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun s => (G s)⁻¹) (𝓝[≠] 0) (𝓝 l) := by
        rcases ho.lt_or_eq with h1 | h1
        · exact ⟨0, tendsto_inv₀_cobounded.comp (tendsto_cobounded_of_meromorphicOrderAt_neg h1)⟩
        · obtain ⟨x, hx, ht⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hm h1
          exact ⟨x⁻¹, ht.inv₀ hx⟩
      have t1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using t0, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using ne_of_gt hx
      refine ⟨l, (hl.comp t1).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Function.comp]
      rw [hG x hx]
  have cU : Tendsto (fun x : ℝ => U x) (𝓝[>] s0) (𝓝 (U s0)) :=
    (hUc s0 ⟨h0, by rw [ofReal_re]; linarith⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t0, by
      filter_upwards [ev] with x hx
      exact ⟨h0.trans hx.1.le, hx.2.le⟩⟩)
  have l1 := ((t0.sub_const (s0 : ℂ)).mul (cF.tendsto.comp t0)).mul hl
  have l2 := (hP.continuous.continuousAt.tendsto.comp t0).mul cU
  have e := tendsto_nhds_unique_of_eventuallyEq l1 l2 (by
    filter_upwards [ev] with x hx
    simp only [Function.comp]
    rw [F x hx.1 hx.2]
    have := hL0 x (h0.trans_lt hx.1)
    have : (x : ℂ) - s0 ≠ 0 := by exact_mod_cast (sub_pos.2 hx.1).ne'
    field_simp)
  rw [sub_self, zero_mul, zero_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hP0
end TemperedForms
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics
theorem decay_of {ι : Type} {τ : ι → ℝ} {A B : ι → ℝ → ℂ} {ϱ : ι → ℂ} {c : ℝ → ℂ} {C C' ς : ℝ}
    (h : CellEstimates.ExpPolynomialsAndLatticeHeights.ThreeGrowthBounds τ A B ϱ c C ς) (h1 : C ≤ C') (h0 : 0 ≤ C') (h2 : C' ≤ ς) :
    ∃ K : ℝ, (∀ u > 0, ‖c u‖ ≤ K * u ^ ς) ∧ ∀ u ≥ 1, ‖c u‖ ≤ K * u ^ (C' - ς) := by
  obtain ⟨⟨Λ, hΛ⟩, hϱ, hAB, K, hK⟩ := h
  have hΛ1 : 1 ≤ Λ := by
    obtain ⟨T, a, b⟩ := hΛ 1 le_rfl
    linarith
  have hp : 0 ≤ Λ ^ C' := by positivity
  have hk := abs_nonneg K
  refine ⟨|K| * (1 + Λ ^ C'), fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨T, -⟩ := hΛ 1 le_rfl
    refine (hK T u hu).2.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith [le_abs_self K, mul_nonneg hk hp]
  · obtain ⟨T, a, b⟩ := hΛ u hu
    have hu0 : 0 < u := by linarith
    obtain ⟨e1, e2, -⟩ := hK T u hu0
    have t1 : τ T ^ (C - 2 * ς) ≤ u ^ (C' - 2 * ς) :=
      (Real.rpow_le_rpow_of_nonpos hu0 a (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hu (by linarith))
    have t2 : τ T ^ C ≤ Λ ^ C' * u ^ C' := by
      rw [← Real.mul_rpow (by linarith) hu0.le]
      exact (Real.rpow_le_rpow_of_exponent_le (hu.trans a) h1).trans
        (Real.rpow_le_rpow (by linarith) b h0)
    have τ0 : 0 < τ T := by linarith
    have f1 : ‖A T u - ϱ T * c u‖ ≤ |K| * u ^ (C' - ς) := by
      refine e1.trans (mul_le_mul (le_abs_self K) ?_ (by positivity) hk)
      rw [show C' - ς = ς + (C' - 2 * ς) by ring, Real.rpow_add hu0]
      gcongr
    have f2 : ‖B T u‖ ≤ |K| * (Λ ^ C' * u ^ (C' - ς)) := by
      refine e2.trans (mul_le_mul (le_abs_self K) ?_ (by positivity) hk)
      rw [show C' - ς = -ς + C' by ring, Real.rpow_add hu0, mul_left_comm]
      gcongr
    have f3 : ‖c u‖ ≤ ‖ϱ T * c u‖ := by
      rw [norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) (hϱ T)
    have f4 : ‖ϱ T * c u‖ ≤ ‖A T u - ϱ T * c u‖ + ‖B T u‖ := by
      rw [← hAB T u hu0]
      have := norm_sub_le (A T u) (A T u - ϱ T * c u)
      rw [sub_sub_cancel] at this
      linarith
    linarith
theorem eV_ne {F : Type} [Field F] {n : ℕ} (hn : 1 ≤ n) : lastBasisVector n F ≠ 0 := fun h => by
  have := congrFun h ⟨n - 1, by omega⟩
  rw [lastBasisVector, if_pos (by simp only; omega)] at this
  exact one_ne_zero this
theorem c56 (n d : ℕ) (b1 : ℝ) (hn : 1 ≤ n) (hb1 : 0 ≤ b1) : ∃ C b : ℝ, CellEstimates.db n d b1 ≤ b ∧
    ∀ ς : ℝ, C + 1 < ς → ∀ κ > ς + b, ∀ b0 : ℝ, 0 ≤ b0 → b0 ≤ 1 + n / 2 →
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
    Module.finrank ℚ F = d → ∀ (𝓕 : Frames F S0 n), LeviPartRealBound 𝓕 → ∀ 𝒟 : Data 𝓕 b0 b1 ς κ,
    ∀ g, ∃ K : ℝ, (∀ u > 0, ‖𝒟.c (lastBasisVector n F) g u‖ ≤ K * u ^ ς) ∧
      ∀ u ≥ 1, ‖𝒟.c (lastBasisVector n F) g u‖ ≤ K * u ^ (C - ς) := by
  have h41 := CellEstimates.lemma41
  have hc := CellEstimates.stCount CellEstimates.lemma41
  obtain ⟨C, b', h⟩ := CellEstimates.lemma56Bounds n d b1 hn hb1
  obtain ⟨b, hb, h42⟩ := CellEstimates.lemma42 CellEstimates.lemma41 CellEstimates.szCont n d b1 hn hb1
  obtain ⟨ς₂, hs⟩ := CellEstimates.stSums h41 hc (CellEstimates.maj hc) n d b hn hb
  obtain ⟨C', c1, c2, c3⟩ : ∃ C', C ≤ C' ∧ 0 ≤ C' ∧ ς₂ ≤ C' := ⟨max C (max 0 ς₂), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨bb, k1, k2, k3⟩ : ∃ bb, b' ≤ bb ∧ b ≤ bb ∧ CellEstimates.db n d b1 ≤ bb := ⟨max b' (max b _), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨C', bb, k3, fun ς hς κ hκ' b0 hb0 hb0' F _ _ _ S0 hd 𝓕 h𝓕 𝒟 g => ?_⟩
  have hς0 : 0 ≤ ς := by linarith
  replace hs := hs ς (by linarith)
  have k2 : ς + b ≤ ς + bb := by linarith
  have k3 : ς + CellEstimates.db n d b1 ≤ ς + bb := by linarith
  let B := szS g.2
  obtain ⟨fr, hfr⟩ := stFrames F S0 n 𝓕 hn h𝓕
  obtain ⟨ψ', hψ⟩ := exists_psi 𝒟.ψ
  have hg := psi_good 𝒟.ψ hψ 𝒟.ψ_cond
  have bA := ser_bounds stReal stFinS stW1 hn hfr 𝒟.hRep (γ := 1) hb1 hκ' 𝒟.w1A 𝒟.contA 𝒟.realTorusDecay
    𝒟.w2fin continuous_const ⟨1, 0, fun τ => by simp⟩ B
  have bB := ser_bounds stReal stFinS stW1 hn hfr 𝒟.hRep hb1 hκ' 𝒟.w1B 𝒟.contB 𝒟.realTorusDecay
    𝒟.w2fin 𝒟.γ_cont 𝒟.γ_growth B
  have lA := h42 ς _ 1 hς0 k2 (Or.inl rfl) F S0 hd _ _ fr _ _ bA
  have lB := h42 ς _ (-1) hς0 k2 (Or.inr rfl) F S0 hd _ _ fr _ _ bB
  have eA := fun L T y p hT => ser_coef (CellEstimates.stFubini h41) hn 𝒟.hRep hb1 hς0 (sg := 1) (Or.inl rfl)
    (hd ▸ k3) bA L (T := T) hT y p
  have eB := fun L T y p hT => ser_coef (CellEstimates.stFubini h41) hn 𝒟.hRep hb1 hς0 (sg := -1)
    (Or.inr rfl) (hd ▸ k3) bB L (T := T) hT y p
  simp only [Int.cast_one, Int.cast_neg] at eA eB
  obtain ⟨CA, zA⟩ := lA.2.1
  obtain ⟨CB, zB⟩ := lB.2.1
  have zA' := fun L T p hT => not_not.1 fun h0 => (zA L T 0 p hT h0).1 rfl
  have zB' := fun L T p hT => not_not.1 fun h0 => (zB L T 0 p hT h0).1 rfl
  have l43 := lemma43_of 𝒟 hfr
  obtain ⟨sA, sB⟩ := hs F S0 hd _ _ fr (par F S0 n B)
  obtain ⟨γ₀, μ, hμ, hAB⟩ := (identity_of 𝒟 hfr hψ hg eA eB zA' zB' (sA _ _ l43 lA)
    (sB ψ' _ _ _ hg 𝒟.phaseNormEqOne lB)).tsum_termA_eq_tsum_termB
  let q : ℝ → PB F S0 n B := fun u => ⟨(g, if 0 < u then u else 1), norm_entry_le_sAdicSize g.2, by
    dsimp only; split_ifs with h; exacts [h, one_pos]⟩
  have key := h ς (by linarith) (ς + bb) (by linarith) b0 hb0 hb0' F S0 hd _ _ fr _ ψ' 𝒟.Ω _ _ 𝒟.ωf γ₀ μ
    (archimedeanComponent₂ g) q hg l43 bA bB (fun T hT => by
      have hT' : IsPrimeToPlaces S0 T := hT
      obtain ⟨a1, a2, a3⟩ := 𝒟.ωf_bd T hT'
      rw [absR_nat hT'] at a2 a3
      refine ⟨a1, a2, a3, fun r p => ?_⟩
      by_cases hr : r = 0
      · subst hr
        have : (fun i => (0 : Fin n → F) i / T) = 0 := by funext i; simp
        rw [this, zA' _ _ _ hT', zA' _ _ _ CellEstimates.isPrimeToExceptionalSet_one, mul_zero]
      · rw [eA _ _ _ _ hT', eA _ _ _ _ CellEstimates.isPrimeToExceptionalSet_one, hfr.2.2, 𝒟.primeToPlacesIdentity T r _ _ hT' hr p.2.2, CellEstimates.rho,
          absR_nat hT']) hμ (fun u hu => ⟨rfl, if_pos hu⟩) hAB
  obtain ⟨K, K1, K2⟩ := decay_of key c1 c2 (by linarith)
  have e : ∀ u > 0, (ser 𝓕 𝒟.Rep 𝒟.wre 𝒟.wS 𝒟.WA 1 B).coef S0 (par F S0 n B) 1 ς fr.X 1 (CellEstimates.lastUnitVector F n) (q u) =
      𝒟.c (lastBasisVector n F) g u := fun u hu => by
    rw [eA _ _ _ _ CellEstimates.isPrimeToExceptionalSet_one, hfr.2.2, Data.c, if_neg (eV_ne hn)]
    simp only [q, if_pos hu]; rfl
  exact ⟨K, fun u hu => e u hu ▸ K1 u hu, fun u hu => e u (by linarith) ▸ K2 u hu⟩
end TemperedForms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer.HeightsAndSections
theorem locallyUniformTails_of_summable_majorant {ι X : Type} [TopologicalSpace X] {F : ι → X → ℝ}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∃ m : ι → ℝ, Summable m ∧ ∀ y ∈ U, ∀ i, F i y ≤ m i) : LocallyUniformTails F := by
  intro ε hε x
  obtain ⟨U, hU, m, hm, h⟩ := h x
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hm ε hε
  exact ⟨U, hU, s, fun t ht y hy => (Finset.sum_le_sum fun i _ => h y hy i).trans
    ((le_abs_self _).trans (hs t ht).le)⟩
theorem exists_integral_norm_dJ_eq (n : ℕ) (x : ℝ) : ∃ I : ℝ, 0 < I ∧ ∀ (W : ℂ) (d : ℝ), 0 < d →
    ∫ t : ℝ, ‖CellEstimates.dJ n 1 x 1 (fun _ => W) d 1 t‖ = I * (‖(d : ℂ) ^ ((x : ℂ) + 1 + n / 2)‖ * ‖W‖) := by
  refine ⟨Real.exp (x ^ 2) * ∫ t : ℝ, Real.exp (-1 * t ^ 2), mul_pos (Real.exp_pos _) ?_, fun W d hd => ?_⟩
  · rw [integral_gaussian]; exact Real.sqrt_pos.2 (by positivity)
  rw [← integral_const_mul, ← integral_mul_const]
  congr 1
  funext t
  simp only [CellEstimates.dJ, norm_mul, Complex.norm_exp, Complex.ofReal_one, Complex.one_cpow, Pi.one_apply,
    mul_one, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hd, ← Real.exp_add, mul_assoc]
  congr 2
  · simp [sq]; ring
  · simp
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem locally_uniform_convergence_uT (hn : 1 ≤ n) {𝓕 : Frames F S0 n} (h𝓕 : LeviPartRealBound 𝓕) {b0 b1 ς κ κ' : ℝ} (hb1 : 0 ≤ b1)
    (𝒟 : Data 𝓕 b0 b1 ς κ) (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) (hκ' : κ' < κ)
    (hκ : x + CellEstimates.db n (Module.finrank ℚ F) b1 ≤ κ') :
    LocallyUniformTails fun (a : 𝒟.Rep (lastBasisVector n F)) g => ‖uT 𝒟.wre 𝒟.wS (𝒟.WA 𝓕.X τ) x a.1 g‖ := by
  refine locallyUniformTails_of_summable_majorant fun g₀ => ?_
  obtain ⟨fr, hfr⟩ := stFrames F S0 n 𝓕 hn h𝓕
  have w1 : W1 𝓕 (fun L _ => 𝒟.WA L τ) b1 := by
    obtain ⟨Cv, C, h1, h2⟩ := 𝒟.w1A
    exact ⟨Cv, C, h1, fun L _ => h2 L τ⟩
  obtain ⟨B, hB0⟩ : ∃ B, B = szS g₀.2 + 1 := ⟨_, rfl⟩
  have hB := ser_bounds stReal stFinS stW1 hn hfr 𝒟.hRep (γ := 1) hb1 hκ' w1
    (fun _ _ => continuous_const) 𝒟.realTorusDecay 𝒟.w2fin continuous_const ⟨1, 0, fun τ => by simp⟩ B
  obtain ⟨c₀, C₁, h1⟩ := CellEstimates.lemma41 F S0 n _ fr hn
  have hc₀ := h1.c₀_pos
  have hC₁ := h1.one_le_C
  have hG := fun L T (p : PB F S0 n B) σ (hT : 1 ≤ T) =>
    h1.gram_pos L T _ σ hT ((par F S0 n B).g_unit p)
  obtain ⟨Cs, -, hsum⟩ := CellEstimates.d_sum (F := F) (CellEstimates.dIdx n) (t := CellEstimates.dm n (Module.finrank ℚ F))
    (by unfold CellEstimates.dm; linarith)
  obtain ⟨C, E, hC, hE, h⟩ := CellEstimates.a_term hn hb1 hx (Or.inl rfl) hκ hB hG le_rfl
  obtain ⟨q, hq, hy⟩ := CellEstimates.d_common_den (S := S0) (lastBasisVector n F)
  obtain ⟨hs1, -⟩ := hsum ((E * q) ^ n) (Nat.one_le_pow _ _ (Nat.mul_pos hE hq)) _ _
    (CellEstimates.d_inj hB (lastBasisVector n F))
  let f : 𝒟.Rep (lastBasisVector n F) → {a // a ∈ (ser 𝓕 𝒟.Rep 𝒟.wre 𝒟.wS (fun L _ => 𝒟.WA L τ) 1 B).reps ∧
      ∀ i : Fin n, i.1 + 1 = n → a i = lastBasisVector n F} :=
    fun a => ⟨a.1.val, ⟨_, a.1, a.2, rfl⟩, (last_iff hn _ _).2 ((𝒟.hRep _).1 _ a.2)⟩
  have hf : Function.Injective f := fun a a' h => Subtype.ext (Units.ext (congrArg Subtype.val h))
  obtain ⟨I, hI, eI⟩ := exists_integral_norm_dJ_eq n x
  have cg : Continuous fun g : SAdicSymplecticGroup F S0 n => CellEstimates.gnorm (archimedeanComponent₂ g) := by
    let pa : CellEstimates.Params F n (SAdicSymplecticGroup F S0 n) :=
      { g := archimedeanComponent₂, u := fun _ => 1, g_cont := continuous_pi fun _ => cont_re _
        g_unit := fun p _ => (SymplecticGroup.symplectic_det (p.1 _).2).ne_zero
        u_cont := continuous_const, u_pos := fun _ => one_pos }
    have := ((CellEstimates.szCont F n _ pa).1.sub (continuous_const (y := (2 : ℝ))))
    convert this using 2
    simp only [Pi.sub_apply, CellEstimates.Params.parameterSizeBound, pa]; ring
  obtain ⟨Λ, hΛ0⟩ : ∃ Λ, Λ = CellEstimates.gnorm (archimedeanComponent₂ g₀) + 3 := ⟨_, rfl⟩
  have n1 : ∀ᶠ g in 𝓝 g₀, CellEstimates.gnorm (archimedeanComponent₂ g) < Λ - 2 :=
    cg.continuousAt.eventually (gt_mem_nhds (by rw [hΛ0]; linarith))
  have n2 : ∀ᶠ g : SAdicSymplecticGroup F S0 n in 𝓝 g₀, szS g.2 < B :=
    (continuous_sAdicSize.comp continuous_snd).continuousAt.eventually (gt_mem_nhds (by rw [hB0]; simp))
  have hH := h1.H_ge fr.X
  have hH0 := hc₀.trans_le hH
  refine ⟨_, n1.and n2, _, ((hs1.comp_injective hf).mul_left (C * (Λ * ((1 : ℕ) : ℝ) ^ (n * Module.finrank ℚ F) *
    (C₁ * Λ ^ (n * Module.finrank ℚ F) * ((1 : ℕ) : ℝ) ^ (n * Module.finrank ℚ F) / c₀)) ^ x *
    ((E * q : ℕ) + C₁ * CellEstimates.htH (fr.c fr.X) (fr.c' fr.X) * (1 : ℕ) * Λ) ^
      CellEstimates.db n (Module.finrank ℚ F) b1)).mul_left I⁻¹, fun g ⟨g1, g2⟩ a => ?_⟩
  let p : PB F S0 n B := ⟨(g, 1), fun v i j => (norm_entry_le_sAdicSize _ v i j).trans g2.le, one_pos⟩
  have hp' : CellEstimates.gnorm ((par F S0 n B).g p) + (par F S0 n B).u p + ((par F S0 n B).u p)⁻¹ ≤ Λ := by
    simp only [par, p]; linarith
  have hg0 := hc₀.trans_le (h1.gnorm_ge _ ((par F S0 n B).g_unit p))
  have hg1 : CellEstimates.gnorm ((par F S0 n B).g p) ≤ Λ := by simp only [par, p]; linarith
  have hΛ : 0 < Λ := by linarith
  have k := h fr.X 1 q _ p ((E * q : ℕ) + C₁ * CellEstimates.htH (fr.c fr.X) (fr.c' fr.X) * (1 : ℕ) * Λ)
    CellEstimates.isPrimeToExceptionalSet_one hq hy (le_add_of_nonneg_right (by positivity)) (fun σ => (h1.gram_le fr.X 1 _ σ le_rfl
      ((par F S0 n B).g_unit p)).1.trans (by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        refine le_add_of_nonneg_of_le (by positivity) ?_
        gcongr)) _ (f a).2.1 (f a).2.2
  have e : CellEstimates.aTerm (ser 𝓕 𝒟.Rep 𝒟.wre 𝒟.wS (fun L _ => 𝒟.WA L τ) 1 B) S0 (par F S0 n B) 1 x fr.X 1
      (f a).1 p = I * ‖uT 𝒟.wre 𝒟.wS (𝒟.WA 𝓕.X τ) x a.1 g‖ := by
    have g1 : IsPrimeToPlaces S0 1 := CellEstimates.isPrimeToExceptionalSet_one
    have d0 := AdelicSymplecticBasics.finiteAbsAway_det_pos (S0 := S0) a.1
    simp only [CellEstimates.aTerm, ser, par, p, f, toGL_val, if_pos g1, Nat.cast_one, one_pow, div_one, ← finiteAbsAway_eq_finiteAbsOutside,
      eI _ _ d0, hfr.2.2, uT, totalWhittakerProduct, wR, 𝓕.gX, auxMatrixMap_one, Matrix.mul_one, norm_mul]
    ring
  rw [e] at k
  rw [le_inv_mul_iff₀ hI]
  refine k.trans ?_
  rw [neg_zero, Real.rpow_zero, mul_one]
  have := CellEstimates.dPsi_nonneg ((E * q) ^ n) (CellEstimates.dm n (Module.finrank ℚ F)) (CellEstimates.dMin (f a).1)
  have hH' := CellEstimates.d_htT_pos fun σ => hG fr.X 1 p σ le_rfl
  have hu := (par F S0 n B).u_pos p
  simp only [Function.comp]
  gcongr
  exact CellEstimates.d_loc (Or.inl rfl) hu (by simp) hc₀ (by linarith) hg0.le hH' (hH.trans
    ((h1.H_le_A _ 1 le_rfl).trans (h1.A_le_T _ 1 _ le_rfl ((par F S0 n B).g_unit p)))) hp'
theorem stC : StC := by
  intro n d b1 hn hb1
  obtain ⟨C, b, hb, h⟩ := c56 n d b1 hn hb1
  refine ⟨C, b, fun ς hς _ κ hκ b0 h0 h1 F _ _ _ S0 hd 𝓕 h𝓕 𝒟 => ⟨fun g => ?_, fun τ x hx hx' => ?_⟩⟩
  · have := h ς hς κ hκ b0 h0 h1 F S0 hd 𝓕 h𝓕 (𝒟.toData' hn).toData g
    rwa [Data'.toData_c] at this
  · exact locally_uniform_convergence_uT hn h𝓕 hb1 (𝒟.toData' hn).toData τ hx hκ (by rw [hd]; linarith)
end TemperedForms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.HeightsAndSections CellEstimates.MirabolicSeriesAndConstantTerms
attribute [local instance] algebraPlaceProduct
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {b0 : ℝ}
theorem hyp5_ne {m : ℕ} {ψ : GlobalAddCharacter F S0} {φ : Datum F S0 (m + 1) b0} (e1 : E1Quot F S0 (m + 1))
    (hP : FiniteWhittakerSpaceProperties F S0 (m + 1)) (h : BasicIdentityHypotheses ψ φ)
    (h0 : ∀ ξ ∈ φ.Pif ψ, ∀ r g u, 0 < u → cr h.Rep h.wre h.wS h.k ξ r g u = 0) : False := by
  obtain ⟨ν, D, hQ⟩ := exists_isQuot e1
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 h.w_ne
  obtain ⟨u₀, hu₀, hk⟩ := h.k_ne
  obtain ⟨-, -, -, -, -, h4⟩ := whittaker_aux_of_rational_points_dense F (RR F S0) (Af F S0) (SAdicSymplecticGroup F S0 (m + 1)) (φ.Pif ψ) m h.obj
    Set.univ trivial (fun _ _ _ => trivial) (x1dense_ne h.dense) (isPsi_standard_character ψ) siegelLeviHom_cont h.w_cont
    (semilocalAbs_cont.comp Units.continuous_val) h.generatingFamily_aR_pos h.generatingFamily_af_pos
    (fun x => eq_inv_of_mul_eq_one_right (prod_formula x.ne_zero))
    (fun ξ => by
      rw [show {g | h.obj.Pi g ξ = ξ} = {g | rt g ξ.1 = ξ.1} from Set.ext fun _ => Subtype.ext_iff]
      exact Datum.fsmooth_Pif ξ.2)
    h.hL h.hw h.cC h.hC h.hS ν D hQ g₀ u₀ hu₀ (mul_ne_zero hg₀ hk)
  have z : ∀ (ξ : φ.Pif ψ) x g u, 0 < u → h.ChosenExtensionFunction ξ x g u = 0 := fun ξ x g u hu => by
    obtain ⟨c1, c2, -⟩ := (h.ext ξ.1 ξ.2).choose_spec.choose_spec
    have ct : Continuous fun x => h.ChosenExtensionFunction ξ x g u :=
      c1.comp_continuous (f := fun x => (x, g, u)) (by fun_prop) fun _ => hu
    exact congrFun (h.dense.equalizer ct continuous_const (h := fun _ => 0)
      (funext fun r => (c2 r g u hu).trans (h0 _ ξ.2 r g u hu))) x
  obtain ⟨ξ, hξ, h1⟩ := (hP b0 ψ φ).2.2
  refine h4 ⟨ξ, hξ⟩ h1 (funext fun a => ?_)
  exact mul_eq_zero_of_right _ (z _ _ _ _ (mul_pos hu₀ (inv_pos.2 (h.generatingFamily_aR_pos _))))
variable {n : ℕ} {wre : InfinitePlace F → Mat n ℝ → ℂ} {wS : (v : S0) → Mat n (Fv F v) → ℂ}
theorem term_eq_cpow_mul (W : GL (Fin n) F → ℂ) (s0 : ℝ) {u : ℝ} (hu : 0 < u) (a : GL (Fin n) F) (g) :
    wR wre wS (siegelLeviBlockMatrix a) g * (finiteAbsAway S0 a.val.det ^ (1 + n / 2 : ℝ) : ℝ) *
      ((u * finiteAbsAway S0 a.val.det : ℝ) : ℂ) ^ (s0 : ℂ) * W a = (u : ℂ) ^ (s0 : ℂ) * uT wre wS W s0 a g := by
  have hd := AdelicSymplecticBasics.finiteAbsAway_det_pos (S0 := S0) a
  rw [uT, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu.le hd.le, Complex.ofReal_cpow hd.le,
    add_assoc, Complex.cpow_add _ (1 + n / 2) (by exact_mod_cast hd.ne')]
  push_cast; ring
theorem stF : StF := by
  intro F _ _ _ S0 n b0 ψ φ s0 Rep wre wS X hn I hRep c1 c2 hX H
  by_contra hne
  have hP := finiteWhittakerSpaceObligation_holds F S0 n hn I.2.2.2.2.2
  let U : (FiniteAdelicGL₅ F S0 n → ℂ) → Rep (lastBasisVector n F) → SAdicSymplecticGroup F S0 n → ℂ := fun ξ a g =>
    uT wre wS (fun a => ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a)) s0 a.1 g
  have lin : ∀ (c : ℂ) x y a g, U (c • x + y) a g = c * U x a g + U y a g := fun c x y a g => by
    simp only [U, uT, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have lin' : ∀ (c : ℂ) x y, ((LocallyUniformTails fun a g => ‖U x a g‖) ∧ ∀ g, ∑' a, U x a g = 0) →
      ((LocallyUniformTails fun a g => ‖U y a g‖) ∧ ∀ g, ∑' a, U y a g = 0) →
      (LocallyUniformTails fun a g => ‖U (c • x + y) a g‖) ∧ ∀ g, ∑' a, U (c • x + y) a g = 0 := fun c x y hx hy => by
    refine ⟨((hx.1.smul (norm_nonneg c)).add hy.1).comp id Function.injective_id id continuous_id
      fun a g => ?_, fun g => ?_⟩
    · simp only [id, lin, ← norm_mul]; exact norm_add_le _ _
    · have s1 := (hx.1.summable (fun _ _ => norm_nonneg _) g).of_norm
      have s2 := (hy.1.summable (fun _ _ => norm_nonneg _) g).of_norm
      simp only [lin]
      rw [(s1.mul_left c).tsum_add s2, tsum_mul_left, hx.2, hy.2]; simp
  have z : (LocallyUniformTails fun a g => ‖U 0 a g‖) ∧ ∀ g, ∑' a, U 0 a g = 0 :=
    ⟨by simpa [U, uT] using LocallyUniformTails.zero (ι := Rep (lastBasisVector n F)) (X := SAdicSymplecticGroup F S0 n), by simp [U, uT]⟩
  have key : ∀ ξ ∈ φ.Pif ψ, (LocallyUniformTails fun a g => ‖U ξ a g‖) ∧ ∀ g, ∑' a, U ξ a g = 0 := fun ξ hξ => by
    rw [← hX] at hξ
    induction hξ using Submodule.span_induction with
    | mem x hx => exact H x hx
    | zero => exact z
    | add x y _ _ hx hy => simpa using lin' 1 x y hx hy
    | smul a x _ hx => simpa only [add_zero] using lin' a x 0 hx z
  have h0 : ∀ ξ ∈ φ.Pif ψ, ∀ r g u, 0 < u →
      cr Rep wre wS (fun x => (x : ℂ) ^ (s0 : ℂ)) ξ r g u = 0 := fun ξ hξ r g u hu => by
    rw [cr]
    split_ifs
    · rfl
    rcases isEmpty_or_nonempty (Rep r) with hr | ⟨⟨γ, hγ⟩⟩
    · simp [leviWhittakerSum]
    have e : r ᵥ* (γ⁻¹).val = lastBasisVector n F := by
      rw [← (hRep r).1 γ hγ, vecMul_vecMul]; simp
    rw [AdelicSymplecticBasics.whittakerCoeffTranslation_holds₂ F S0 n ψ.toPsi Rep wre wS _ _ hRep (wequiv c2) (fun ν a hν => ?_) r γ g u, e]
    · have := (key _ (Datum.rightInvariant_finitePartSpace (GeneralLinearGroup.map (toFiniteAdelesAway F S0) γ) ξ hξ)).2
        (rationalSymplecticAction (siegelLeviBlockMatrix γ) (mM_mem_symplectic γ) g)
      have hu' := mul_pos hu (AdelicSymplecticBasics.finiteAbsAway_det_pos (S0 := S0) γ)
      simp only [leviWhittakerSum, wR_mul_eq_wR_actR _ _ (mM_mem_symplectic γ), tsum_mul_left,
        term_eq_cpow_mul (fun a => ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) (a * γ))) s0 hu']
      simp only [U, rt, ← map_mul] at this
      rw [this]; simp
    · rw [map_mul, ((hP b0 ψ φ).2.1 ξ hξ).2 _ _ ((upperUni_iff.1 hν).map _), ψ.prod, superdiagSum_eq]
      congr 1
      refine finprod_congr fun v => ?_
      rw [← superdiagonalSum_map₂, ← superdiagonalSum_map₂]; rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine hyp5_ne I.1 hP
    { Rep := Rep, hRep := hRep, wre := wre, wS := wS, w_cont := c1, w_N := c2, w_ne := hne
      k := fun x => (x : ℂ) ^ (s0 : ℂ), k_ne := ⟨1, one_pos, by simp⟩
      conv := fun ξ hξ u hu => ?_
      dense := dense_emb (CellEstimates.denseRange_emb S0 _)
      ext := fun ξ hξ => ⟨0, coefficientEstimate_congr (coefficientEstimate_zero 0) fun r g u hu => (h0 ξ hξ r g u hu).symm⟩ } h0
  refine LocallyUniformTails.lu (((key ξ hξ).1.smul (norm_nonneg ((u : ℂ) ^ (s0 : ℂ)))).comp id Function.injective_id id
    continuous_id fun a g => ?_) fun _ _ => norm_nonneg _
  rw [term_eq_cpow_mul (fun a => ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a)) s0 hu, norm_mul]; rfl
end TemperedForms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F]
def trivSq (v : Pl F) (ι : Type) [Fintype ι] [DecidableEq ι] [Unique ι] : SqInt v ι where
  V := ℂ
  π := 1
  smooth := fun ξ => by simp
  irr := ⟨inferInstance, fun W _ => eq_bot_or_eq_top W⟩
  ip := innerₛₗ ℂ
  ip_pos := fun x hx => by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) x
    have h2 : 0 < ‖x‖ ^ 2 := by positivity
    simpa [← this] using h2
  ip_symm := fun x y => (inner_conj_symm (𝕜 := ℂ) y x).symm
  ip_inv := fun _ _ _ => rfl
  sq := fun x y => by
    have hs : {g : GL ι (Fv F v) | ‖g.val.det‖ = 1} ⊆ IntegralGLSubgroup v ι := fun g hg => by
      have h1 : ‖g.val default default‖ = 1 := by simpa [det_unique] using hg
      have h2 : g.val default default * (g⁻¹).val default default = 1 := by
        have : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have := congrFun (congrFun this default) default
        rwa [mul_apply, Fintype.sum_unique, one_apply_eq] at this
      have h3 := congrArg norm h2
      rw [norm_mul, h1, one_mul, norm_one] at h3
      refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩ <;>
        rw [Subsingleton.elim i default, Subsingleton.elim j default]
      exacts [h1.le, h3.le]
    simp only [MonoidHom.one_apply, Module.End.one_apply, lintegral_const, MeasurableSet.univ,
      Measure.restrict_apply, Set.univ_inter]
    refine ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) ((measure_mono hs).trans_lt ?_)
    rw [haarGL_K]; exact ENNReal.one_lt_top
def trivialBlocks (n : ℕ) : Blocks n := ⟨n, id, monotone_id, Function.surjective_id⟩
instance trivU (n : ℕ) (i : Fin (trivialBlocks n).r) : Unique ((trivialBlocks n).B i) :=
  ⟨⟨⟨i, rfl⟩⟩, fun a => Subtype.ext a.2⟩
def trivFam (n : ℕ) (v : Pl F) : Fam n v := ⟨trivialBlocks n, fun _ => trivSq v _⟩
def trivialRealFactor : LocalFactorsTheory.LocalLFactorData := ⟨0, Fin.elim0, 0, Fin.elim0, Fin.elim0⟩
theorem trivDatum : TrivDatum := fun F _ _ _ S0 n =>
  ⟨{ fam := fun v => trivFam n v.1
     z := fun _ _ => 0
     lang := fun _ _ _ _ => le_rfl
     bd := fun _ _ => by simp
     unr := .of_forall fun _ => ⟨Function.injective_id, fun _ _ _ => MonoidHom.one_apply _⟩
     LR := trivialRealFactor
     LRd := trivialRealFactor
     reg := ⟨⟨fun j => j.elim0, fun j => j.elim0⟩, ⟨fun j => j.elim0, fun j => j.elim0⟩, rfl⟩
     eR := fun _ => 1
     realEpsilonEqExponential := ⟨1, 1, one_ne_zero, one_pos, fun s => by simp⟩ }, fun _ _ => rfl⟩
end TemperedForms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {ℒ : LT S0 n}
  {φ : Datum F S0 n b0} {M : Mps ψ n}
theorem fac' {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f ≠ 0) (z : ℂ) : ∃ (k : ℕ) (g : ℂ → ℂ),
    (k : ℕ∞) = analyticOrderAt f z ∧ Differentiable ℂ g ∧ g z ≠ 0 ∧ ∀ s, f s = (s - z) ^ k * g s := by
  have ne : analyticOrderAt f z ≠ ⊤ := fun h => h0 (funext fun s =>
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Set.univ)
      (fun x _ => hf.analyticAt x) isPreconnected_univ (Set.mem_univ z) (analyticOrderAt_eq_top.1 h)
      (Set.mem_univ s))
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 ne
  obtain ⟨g, dg, e⟩ := fac hf hk.le
  refine ⟨k, g, hk, dg, fun h => ?_, e⟩
  obtain ⟨g', dg', e'⟩ := fac dg (z := z) (k := 1) (by
    rw [Nat.cast_one, Order.one_le_iff_ne_zero]
    exact (dg.analyticAt _).analyticOrderAt_ne_zero.2 h)
  have : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f z := (natCast_le_analyticOrderAt (hf.analyticAt z)).2
    ⟨g', dg'.analyticAt z, .of_forall fun s => by rw [e, e', smul_eq_mul]; ring⟩
  rw [← hk, Nat.cast_le] at this
  omega
set_option maxHeartbeats 800000 in
open SymplecticTransfer.HeightsAndSections in
theorem core (hA : StA) (n d : ℕ) (hn : 1 ≤ n) : ∃ κ1 : ℝ, ∀ κ ≥ κ1,
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
    Module.finrank ℚ F = d → ∀ (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
    (ℒ : LT S0 n) (M : Mps ψ n) (φ : Datum F S0 n (1 / 2)) (s0 : ℝ),
    TransferHypotheses₂ ψ m σ0 ℒ M → GammaRatioProportional ψ m σ0 ℒ M → IsGenericAtExceptionalPlaces ψ m σ0 → TransferTemperedAtFinitePlaces ψ m σ0 → IsTemperedDatum φ → Nice ψ m σ0 ℒ φ →
    0 ≤ s0 → s0 < 1 / 2 → (s0 = 0 → InfGood ψ φ ∧ SymSquareNonvanishingAtOne ψ φ) → ¬ Van ψ m σ0 ℒ φ s0 := by
  obtain ⟨C, b, hC⟩ := stC n d (1 / 2 + n ^ 2) hn (by positivity)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ς, c1, c2⟩ : ∃ ς : ℝ, C + 1 < ς ∧ n + 2 < ς :=
    ⟨max (C + 2) (n + 3), lt_max_of_lt_left (by linarith), lt_max_of_lt_right (by linarith)⟩
  refine ⟨max (ς + b + 1) (n + 1), fun κ hκ F _ _ _ S0 hd ψ m σ0 ℒ M φ s0 ⟨I, IE, IL, hL⟩ h31 hG hT hD hN
    s1 s2 s3 hV => ?_⟩
  have hκ' : (n : ℝ) < κ := by linarith [le_max_right (ς + b + 1) (n + 1)]
  obtain ⟨pk, ⟨χ, hχ⟩, hpk⟩ := hA F S0 n _ κ ψ m σ0 ℒ M φ s0 hn IL hL h31 hT hD s1 s2 fun h => (s3 h).1
  have sm := tSm F n
  have cnt := tCount F S0 n
  have a34 := testWhittakerDecay_holds F S0 n κ ψ m σ0 hn I sm
  obtain ⟨t, ht⟩ := testNonvanishing_holds F S0 n κ ψ m σ0 hn I sm cnt (tDense F S0 n κ ψ m σ0 hn I cnt) a34
    (testOperatorCusp_holds F S0 n κ ψ m σ0 hn I sm a34) hκ' hG
  obtain ⟨-, -, w1, -, w2⟩ := a34 hκ' t
  obtain ⟨𝓕, h𝓕⟩ := FunFinal.framesExist F S0 n hn
  obtain ⟨Rep, hRep⟩ := exists_isReps (F := F) (n := n)
  have lp := fun v : Pf F S0 => LocalFactorsTheory.laurentEntire _ _ (one_lt_residueCard₇ v.1) (pk.hp v).1
  choose k r hk dr r0 er using fun v => fac' (lp v).1 (pk.hp v).2.1 s0
  obtain ⟨L1, L2, L3, L4⟩ := symSquare_eulerProduct_bounded_and_meromorphic pk.hA.1 hD hχ
  obtain ⟨τ0, hτ0⟩ : ∃ τ : ℝ, ∏ v ∈ pk.T, pk.p v (ς + τ * Complex.I) ≠ 0 := by
    obtain ⟨u, -, hu⟩ := tK F S0 n κ ψ m σ0 hn I _ ℒ φ M pk (by norm_num) ς (by linarith)
    by_contra! h
    exact hu (by simp [LocalPack.k, h])
  have ne : ∀ τ : ℝ, (ς + τ * Complex.I : ℂ) - s0 ≠ 0 := fun τ h => by
    have := congrArg Complex.re h
    simp at this; linarith
  refine ht (stF F S0 n _ ψ φ s0 Rep _ _ _ hn IE hRep w1 w2 pk.span ?_)
  rintro _ ⟨ξ, hξ, rfl⟩
  obtain ⟨dd, hdd⟩ := hpk ξ hξ
  obtain ⟨𝒟, e1, e2, e3, e4⟩ := dataK hn I (by norm_num) dd hdd hV hk hκ' hL hN t (ς := ς) (by linarith)
    (by rw [abs_of_nonneg s1]; linarith) hRep 𝓕
  obtain ⟨b1, b2⟩ := hC ς c1 (by linarith) κ (by linarith [le_max_left (ς + b + 1) (n + 1)]) _
    (by norm_num) (by linarith) F S0 hd 𝓕 h𝓕 𝒟
  subst e1
  rw [← e2, ← e3]
  have At0 : (dd.At : ℂ) ≠ 0 := by exact_mod_cast dd.At_pos.ne'
  have cv : ∀ x : ℝ, 0 ≤ x → x ≤ ς → LocallyUniformTails fun (a : 𝒟.Rep (lastBasisVector n F)) g => ‖uT 𝒟.wre 𝒟.wS
      (fun a => whittakerEulerProduct ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a)) x a.1 g‖ := fun x x0 x1 => by
    obtain ⟨c, hc, e⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ a, 𝒟.sA.W (𝒟.lift 𝓕.X) τ0 a =
        c * whittakerEulerProduct ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a) :=
      ⟨_, mul_ne_zero (a := ℓK s0 (∑ v ∈ pk.T, k v + 1) pk.ℓA 1 ς τ0)
        (mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by simpa using ne τ0))) (L2 _ (by simp; linarith)))
        (mul_ne_zero (b := (dd.At : ℂ) ^ (ς + τ0 * Complex.I : ℂ)) hτ0 (by simp [At0])),
        fun a => by rw [e4]; ring⟩
    refine ((b2 τ0 x x0 x1).smul (norm_nonneg c⁻¹)).comp id Function.injective_id id continuous_id
      fun a g => le_of_eq ?_
    simp only [id, uT, e, ← norm_mul]
    congr 1; field_simp
  refine ⟨cv s0 s1 (by linarith), fun g => ?_⟩
  obtain ⟨u1, u2, u3⟩ := dirichlet (fun a : 𝒟.Rep (lastBasisVector n F) => AdelicSymplecticBasics.finiteAbsAway_det_pos (S0 := S0) a.1) (n / 2)
    ((cv 0 le_rfl (by linarith)).summable (fun _ _ => norm_nonneg _) g)
    ((cv ς (by linarith) le_rfl).summable (fun _ _ => norm_nonneg _) g)
  have ep : ∀ s, ∏ v ∈ pk.T, pk.p v s = (s - s0) ^ (∑ v ∈ pk.T, k v) * ∏ v ∈ pk.T, r v s := fun s => by
    simp only [er, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have dR : Differentiable ℂ fun s => ∏ v ∈ pk.T, r v s := Differentiable.fun_finsetProd fun v _ => dr v
  have bp : LocalFactorsTheory.BddStrips fun s => ∏ v ∈ pk.T, pk.p v s := fun x y => by
    choose B hB using fun v => (lp v).2.2 x y
    exact ⟨∏ v ∈ pk.T, B v, fun s h1 h2 => by
      rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hB v s h1 h2⟩
  refine stE (fun s => Complex.exp (s ^ 2) * (dd.At : ℂ) ^ s * ∏ v ∈ pk.T, r v s) _ _ _ C ς s0 c1 (by linarith) s1 s2 (((by fun_prop : Differentiable ℂ _).mul
    (Differentiable.const_cpow differentiable_id (.inl At0))).mul dR) (mul_ne_zero (mul_ne_zero
      (Complex.exp_ne_zero _) (by simp [At0])) (Finset.prod_ne_zero_iff.2 fun v _ => r0 v))
    (rapid_P bp dR.continuous ep dd.At_pos ς) L1 L2 L3 (fun h => L4 (s3 h).2) u1 u2 u3
    (fun u hu => ?_) (b1 g)
  rw [Base.c, if_neg (eV_ne hn), representativeCoefficient, CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral, one_div (2 * Real.pi : ℂ)]
  congr 2
  funext τ
  have a1 : absR S0 ((1 : ℕ) : F) = 1 := by simp [absR, finitePlaceNormalisedAbs]
  simp only [term, e4, ℓK, wK, ep, Int.cast_one, one_mul, a1, one_pow, inv_one, mul_one, Pi.one_apply,
    auxMatrixMap_one, ← tsum_mul_left, wR]
  refine tsum_congr fun a => ?_
  have := ne τ
  generalize (ς + τ * Complex.I : ℂ) = s at this ⊢
  rw [pow_succ (s - s0)]
  field_simp
theorem lemma58_of (hA : StA) : TemperedFamilyLargeKappa := fun n d _ hn => by
  obtain ⟨κ1, h⟩ := core hA n d hn
  refine ⟨κ1, fun κ hκ F _ _ _ S0 hd _ ψ m σ0 ℒ M φ s0 a b c e f g s1 s2 s3 => ?_⟩
  by_contra hh
  exact h κ hκ F S0 hd ψ m σ0 ℒ M φ s0 a b c e f g s1 s2 s3 fun σ 𝒲 h1 h2 E hE =>
    by_contra fun h0 => hh ⟨σ, 𝒲, E, h1, h2, hE, h0⟩
theorem lemma57_of (h : TemperedFamilyLargeKappa) : TwistFamilyNonempty := fun n d n0 hn => by
  obtain ⟨κ1, h⟩ := h n d n0 hn
  refine ⟨κ1, fun κ hκ F _ _ _ S0 hd h0 ψ m σ0 ℒ M a b => by_contra fun hh => ?_⟩
  obtain ⟨φ, hφ⟩ := trivDatum F S0 n
  obtain ⟨σ, -, -, hσ, -⟩ := h κ hκ F S0 hd h0 ψ m σ0 ℒ M φ (1 / 4) a
    (fun σ _ _ _ h => (hh ⟨σ, h⟩).elim) b (fun σ _ h => (hh ⟨σ, h⟩).elim) hφ
    (fun σ _ h => (hh ⟨σ, h⟩).elim) (by norm_num) (by norm_num) (by norm_num)
  exact hh ⟨σ, hσ⟩
end TemperedForms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms.A
open AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.LF
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {c : WMs S0 n → Pf F S0 → ℂ} {v : Pf F S0} {𝔣 : Fam n v.1} {Λ : 𝔣.Lam}
theorem ord_le {p R A B : ℂ → ℂ} (hp : Differentiable ℂ p) (hR : Differentiable ℂ R)
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) {s0 : ℂ} (h0 : B s0 ≠ 0) (c X : ℝ) (hc : c ≠ 0)
    (h : ∀ s : ℂ, X < c * s.re → R s * B s = p s * A s) :
    analyticOrderAt p s0 ≤ analyticOrderAt R s0 := by
  have e : R * B = p * A := eq_of_half (hR.mul hB) (hp.mul hA) c X hc h
  have e2 := congrArg (analyticOrderAt · s0) e
  simp only [analyticOrderAt_mul (hR.analyticAt s0) (hB.analyticAt s0),
    analyticOrderAt_mul (hp.analyticAt s0) (hA.analyticAt s0),
    (hB.analyticAt s0).analyticOrderAt_eq_zero.2 h0, add_zero] at e2
  rw [e2]; exact le_self_add
variable (m σ0 ℒ b0) in
def LDiv (z : 𝔣.Z) (p : ℂ → ℂ) (fA : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ) (s0 : ℝ) : Prop :=
  ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ W ∈ 𝒲 v, ∀ (Φ : SchwartzBruhatSpace n v.1) (R : ℂ → ℂ),
    Differentiable ℂ R → (∀ s : ℂ, b0 + 1 < s.re → Zeta (M v) W Φ (fA s) *
      iL ℒ (𝒲 v) 𝔣 (fun i => s + 1 / 2 + z i) = R s) →
    analyticOrderAt p s0 ≤ analyticOrderAt R s0
theorem pq0 (I : InputsLoc ψ m σ0 ℒ M) (L : LocAll ψ M) (hT : TransferTemperedAtFinitePlaces ψ m σ0) (hΛ : 𝔣.Jac (ψ.loc v) Λ) {σ 𝒲}
    (h1 : InT ψ m σ0 σ) (h2 : IsComp ψ m σ 𝒲) {W} (hW : W ∈ 𝒲 v) (Φ) {du f} (hf : FlatSec (M v) 𝔣 du f) :
    ∃ P Q : 𝔣.Z → ℂ, Laurent (qv v.1) P ∧ Laurent (qv v.1) Q ∧ ∀ z, (∀ i, -1 / 2 < (sgn 𝔣 du z i).re) →
      Q z ≠ 0 ∧ VectorSectionZeta (M v) 𝔣 Λ du W Φ f z * Q z = P z := by
  have J := (I.2.2.2.2.2 v).2 𝔣
  obtain ⟨-, -, P, Q, hP, hQ, e⟩ := (((L v).2.2.1 𝔣).2.2 (𝒲 v)).1 0 le_rfl (h2.1 v) (hT σ 𝒲 h1 h2 v)
    J.2.1 J.2.2.1 Λ hΛ du W hW Φ f hf
  refine ⟨_, _, LC.laurent_comp_sign du hP, LC.laurent_comp_sign du hQ, fun z hz => ?_⟩
  simpa only [LC.sgn_sgn] using e (sgn 𝔣 du z) fun i => by simpa using hz i
theorem exists_flat (I : InputsLoc ψ m σ0 ℒ M) (L : LocAll ψ M) {z : 𝔣.Z} {η} (hη : η ∈ 𝔣.InducedFamilySpace z) :
    ∃ f, FlatSec (M v) 𝔣 false f ∧ f z 1 = η := by
  obtain ⟨l, -, hfix⟩ := LA.exists_principalCongruence_level_fixing (Fam.smooth_of_mem_inducedFamilySpace hη) 0
  obtain ⟨f₀, h1, h2, -, h4, h5, -, h7⟩ := LA.exists_section_supported_on_congruence_cell (M v) false 0 η l hfix
  have hv : IsInducedSection (M v) 𝔣 false z f₀ := ⟨h7 _ (𝔣.isRightInvariantSpace_inducedFamilySpace _) hη, h1, by simpa using h2, h4⟩
  obtain ⟨f, hf, e⟩ := (((L v).1.2.2 𝔣).1.2.2.2.1 false z f₀ hv).2
  exact ⟨f, hf, by rw [e, h5]⟩
theorem flat_pack (I : InputsLoc ψ m σ0 ℒ M) (hb : LBasic ψ m σ0 ℒ) (L : LocAll ψ M) (hT : TransferTemperedAtFinitePlaces ψ m σ0)
    (hΛ : 𝔣.Jac (ψ.loc v) Λ) {cn cd} (h31 : HasLocalFunctionalEquation ψ m σ0 ℒ M c v 𝔣 Λ cn cd) {z : 𝔣.Z}
    (hz : ∀ i, |(z i).re| ≤ b0) (hz0 : ∀ i, (z i).re = 0) {s0 : ℝ} (hs0 : 0 ≤ s0) :
    ∃ p, IsLaurentPolynomialInPower (qv v.1) p ∧ p ≠ 0 ∧ ∀ ξ ∈ 𝔣.FamilyWhittakerModel (ψ.loc v) z,
      ∃ fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ, IsLocalSectionData b0 m σ0 ℒ c z 1 1 p ξ fA fB 1 False ∧
        LDiv b0 m σ0 ℒ z p fA s0 := by
  have J := (I.2.2.2.2.2 v).2 𝔣
  have hF := ((L v).1.2.2 𝔣).1
  have h22 := ((L v).2.1.2 𝔣).2
  have q := one_lt_residueCard₇ v.1
  obtain ⟨ln, ld, -, nd, h31⟩ := h31
  obtain ⟨D, hD⟩ := J.2.2.2.2.2.1 Λ hΛ false
  obtain ⟨_, _, _, lD, nD, -⟩ := hD _ (LocalZetaIntegrals.flat_zero _)
  have lp := ld.mul lD
  refine ⟨fun s => cd (fun i => z i + s) * D fun i => z i + s, line q lp z,
    mul_ne (line_ent q ld z).1 (line_ent q lD z).1 (nd z) (nD z), fun W0 hW0 => ?_⟩
  obtain ⟨η, hη, rfl⟩ := (mem_whittakerModel_iff hΛ).1 hW0
  obtain ⟨f, hf, rfl⟩ := exists_flat I L hη
  obtain ⟨k, ρ, f', hM⟩ := hD f hf
  have hfl : ∀ l, FlatSec (M v) 𝔣 true (f' l) := fun l => (hM.2.2.1 l).2
  have hA := holomorphicSection_whittakerCombinationOnLine hF h22 J.2.1 J.2.2.1 hΛ false hz (m := 1)
    (r := fun _ s => cd (fun i => z i + s) * D fun i => z i + s) (f := fun _ => f)
    (fun l => line_ent q lp z) fun l => hf
  have hB := holomorphicSection_whittakerCombinationOnLine hF h22 J.2.1 J.2.2.1 hΛ true hz
    (r := fun l s => cn (fun i => z i + s) * ρ l fun i => z i + s)
    (fun l => line_ent q (ln.mul (hM.2.2.1 l).1) z) hfl
  have zA : ∀ W Φ (s : ℂ), Zeta (M v) W Φ (untwistByDetPower (sg false * s) (whittakerCombinationOnLine Λ false z (m := 1)
      (fun _ s => cd (fun i => z i + s) * D fun i => z i + s) (fun _ => f) s)) =
      cd (fun i => z i + s) * D (fun i => z i + s) * VectorSectionZeta (M v) 𝔣 Λ false W Φ f fun i => z i + s :=
    fun W Φ s => by
      rw [zeta_untwist, whittakerCombinationOnLine]
      simp only [Finset.univ_unique, Finset.sum_singleton, zeta_smul, VectorSectionZeta]
  refine ⟨_, _, ⟨one_pos, hA, hB, fun s _ => ?_, fun σ 𝒲 h1 h2 W hW Φ => ?_⟩,
    fun σ 𝒲 h1 h2 W hW Φ R hR e => ?_⟩
  · funext a
    have := untwist_flat_whittakerFunctional hF hΛ (hf.2 1 (by simp)) false z s a
    simp only [signedDualTwist, Bool.false_eq_true, if_false] at this
    simp only [untwistByDetPower, whittakerCombinationOnLine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wh, signedDualTwist, Bool.false_eq_true,
      if_false, Finset.univ_unique, Finset.sum_singleton, ← this]
    simp; ring
  · obtain ⟨θ, h0, hE, C⟩ := SphericalLaurentFactors.ctx I L h1 h2 hΛ
    obtain ⟨hc, a, b, ⟨la, lb, -, nb, η, hη, fe⟩, e⟩ := h31 σ 𝒲 h1 h2
    have rp := ((C.rcP hf hW Φ).mulL q lp).mul (LocalZetaIntegrals.RC.of q (SphericalLaurentFactors.liL ℒ (𝒲 v) 𝔣))
    have rm := ((LocalZetaIntegrals.RC.sum q Finset.univ fun l => (C.rcM (hfl l) hW Φ).mulL q (hM.2.2.1 l).1).mulL q
      ln).mul (LocalZetaIntegrals.RC.of q (SphericalLaurentFactors.lgD ℒ (𝒲 v) 𝔣))
    have lE := (Laurent.const (c 𝒲 v)).mul (SphericalLaurentFactors.laurent_epsilon_shift_half ℒ (𝒲 v) 𝔣)
    have sub' := LocalZetaIntegrals.strip_eq (σ := Fin 𝔣.β.r) θ ▸ LocalZetaIntegrals.strip_mono (σ := Fin 𝔣.β.r) (min_le_right η (1 / 2 - θ))
    obtain ⟨R, hR, H⟩ := SphericalLaurentFactors.glue q C.lt hη rp rm lE (fun z => mul_ne_zero hc ((SphericalLaurentFactors.basic hb h1 h2 𝔣).1 _))
      (LocalZetaIntegrals.cancel q lb (LocalZetaIntegrals.ne_zero_of_nonzeroOnDiagonalLines nb) (LocalZetaIntegrals.strip_open _) (rm.1.mono fun _ h => (sub' h).2)
        ((rp.mulL q lE).1.mono fun _ h => (sub' h).1) fun z hz => by
          have e1 := fe W hW Φ f D k ρ f' hf hM z (LocalZetaIntegrals.strip_mono (min_le_left _ _) hz)
          have e2 := e z
          rw [gN] at e2
          linear_combination cn z * gD ℒ (𝒲 v) 𝔣 z * e1 + D z * VectorSectionZeta (M v) 𝔣 Λ false W Φ f z * e2)
    refine ⟨_, line q hR z, False.elim, fun s hs => ?_, fun s hs => ?_⟩
    · rw [← (H _).1 fun i => by linarith [one_lt_re_add_of_abs_re_le hz hs i], add_half_add_funext, zA, Pi.one_apply, one_mul]
    · rw [add_half_add_funext, ← (H _).2 fun i => by linarith [posB hz hs i], half_sub_sub_funext, zeta_untwist, whittakerCombinationOnLine, zeta_sum (L v).1.1 _
        ((h2.1 v).1.2.2.1 W hW) _ _ (fun l => ((hF.2.2.2.2.2.2 Λ hΛ).1 _ _ _ ((hfl l).1 _)).1)
        fun l => conv I L hΛ h1 h2 hW Φ (hfl l) fun i => by
          have := posB hz hs i; simp only [sgn, if_true, Pi.neg_apply, Complex.neg_re]; linarith]
      simp only [VectorSectionZeta, gD, Finset.mul_sum, mul_assoc, Pi.one_apply, one_mul]
  · obtain ⟨P, Q, hP, hQ, h⟩ := pq0 I L hT hΛ h1 h2 hW Φ hf
    refine ord_le (line_ent q lp z).1 hR (line_ent q (hP.mul (SphericalLaurentFactors.liL ℒ (𝒲 v) 𝔣)) z).1 (line_ent q hQ z).1
      (h _ fun i => ?_).1 1 (b0 + 1) one_ne_zero fun s hs => ?_
    · simp [sgn, hz0]; linarith
    · rw [one_mul] at hs
      rw [← e s hs, zA, add_half_add_funext, ← (h _ fun i => by
        have := one_lt_re_add_of_abs_re_le hz hs i; simp only [sgn, Bool.false_eq_true, if_false]; linarith).2]
      ring
end TemperedForms.A
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms.A
open AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals SymplecticTransfer.SphericalLaurentFactors
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {Λ : 𝔣.Lam} {θ : ℝ} {χ : 𝔣.Z}
theorem twd_twd_eq_mul_dSign_star (a : GL (Fin n) (Fv F v)) :
    signedDualTwist true (signedDualTwist true a) = a * (dSign n _ * starGL (dSign n _)) := by
  have e : dSign n (Fv F v) * starGL (dSign n _) = dg fun _ => (-1) ^ (n + 1) := by
    rw [dSign, starGL_diagonalGL, ← diagonalGL_mul₂]
    congr 1; funext i
    have : n + 1 = (i + 1) + (i.rev + 1) := by have := i.2; rw [Fin.val_rev]; omega
    rw [this, pow_add]
    simp only [Pi.mul_apply, ← inv_pow, inv_neg_one]
  simp only [signedDualTwist, if_true, starGL_mul, starGL_starGL, ← mul_assoc]
  rw [mul_assoc a, e]
  refine Units.ext ?_
  simp only [Units.val_mul, dg]
  exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq
theorem cen_comm (a : GL (Fin n) (Fv F v)) : a * (dSign n _ * starGL (dSign n _)) =
    (dSign n _ * starGL (dSign n _)) * a := by
  rw [← twd_twd_eq_mul_dSign_star]; simp only [signedDualTwist, if_true, starGL_mul, starGL_starGL, mul_assoc]
theorem sph_cen (hS : StSph M) (ho : OddUnram v ψ) {W f} (hW : IsNormalizedSphericalGL W) (hf : IsSph M W f) (x a) :
    f x (signedDualTwist true (signedDualTwist true a)) = f x a := by
  have hK : dSign n (Fv F v) * starGL (dSign n _) ∈ IntegralGLSubgroup v (Fin n) :=
    mul_mem dSign_mem_integralGLSubgroup (starGL_mem_integralGLSubgroup.2 dSign_mem_integralGLSubgroup)
  have := ((hS ho).1 0 W hW.2).unique (y₁ := fun x => rt (dSign n _ * starGL (dSign n _)) (f x)) (y₂ := f)
    ⟨⟨fun _ => trivial, fun x => by simp only [hf.1.2.1]; rfl, fun a b x => by
      simp only [hf.1.2.2.1, rightTranslate_smul, rightTranslate_rightTranslate, cen_comm], by simp only [hf.2.2]; simp⟩,
      by simp only [hf.2.1, hW.2 _ hK], fun x k => by simp only [hf.2.2]⟩ hf
  rw [twd_twd_eq_mul_dSign_star]
  exact congrFun (congrFun this x) a
theorem isG_congr_of_forall_eq {du f f' D G} (h : IsNormalizedIntertwinedWhittaker M Λ du f D G)
    (e : ∀ z x a, Λ z (rt a (f z x)) = Λ z (rt a (f' z x))) : IsNormalizedIntertwinedWhittaker M Λ du f' D G := by
  simpa only [IsNormalizedIntertwinedWhittaker, e] using h
theorem inv_good (C : Ctx M 𝒲 Λ θ) (hg : 𝔣.Good ψ) (hχ : 𝔣.IsSat χ) (hS : StSph M) (hA : InAdm 𝔣)
    (hC : CasselmanShalikaGL 𝔣 ψ) (h23 : UnramifiedIntertwiningFormula M 𝔣) (hd : DualCasselmanShalikaLaurent 𝔣 ψ) (hd' : InSchurDual n) {a₀ b₀ : 𝔣.Z → ℂ}
    (la : Laurent (qv v) a₀) (lb : Laurent (qv v) b₀) (hI : LocalZetaIntegrals.Inv M Λ a₀ b₀) (z) :
    iSym (𝔣.y χ z) 1 * iSym (fun i => (𝔣.y χ z i)⁻¹) 1 * a₀ z =
      b₀ z * iSym (𝔣.y χ z) (qv v : ℂ)⁻¹ * iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v : ℂ)⁻¹ := by
  have hq := one_lt_residueCard₇ v
  obtain ⟨⟨χ', hχ', h1⟩, ξ, hξ, hK, hξ0, -, hF⟩ := (hS hg.1).2 𝔣 hg.2 hA
  obtain rfl := LC.sat_unique hχ hχ'
  obtain ⟨c, e, hc0, hκ⟩ := (hC hg χ hχ Λ C.jac ξ hξ hK hξ0).1
  choose W' hW' hκ using hκ
  obtain ⟨κ, lκ, nκ, hκ⟩ : ∃ κ : 𝔣.Z → ℂ, Laurent (qv v) κ ∧ κ ≠ 0 ∧
      ∀ z a, Λ z (rt a (ξ z)) = κ z * W' z a := by
    refine ⟨_, ((Laurent.const c).mul (LC.laurent_finset_prod₂ Finset.univ fun i _ => lq hq i (e i) 0 fun z => (add_zero _).symm)).mul
      (LC.laurent_finset_prod₂ Finset.univ fun i _ => LC.laurent_finset_prod₂ (Finset.Ioi i) fun j _ => lsub (Laurent.const 1)
        (((ly1 χ i).mul (ly2 χ j)).mul (Laurent.const (qv v : ℂ)⁻¹))), fun h => ?_, fun z a => ?_⟩
    · refine mul_ne_zero (mul_ne_zero hc0 (Finset.prod_ne_zero_iff.2 fun i _ => q_ne hq _))
        (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => one_sub_ne ?_) (congrFun h 0)
      simpa [norm_y h1, abs_of_pos (residueCard_pos₃ v)] using inv_lt_one_of_one_lt₀ hq
    · rw [hκ z a]; simp only [div_eq_mul_inv]
  have s1 := fun z => (hd hg.1 hd').1 _ _ (y_ne h1 z) (hW' z)
  have s2 := fun z => (hd hg.1 hd').1 _ _ (fun i => inv_ne_zero (y_ne h1 z i)) (s1 z).2
  choose f hf using fun z => ((hS hg.1).1 0 _ (s1 z).1.2).exists
  choose f' hf' using fun z => ((hS hg.1).1 0 _ (s2 z).1.2).exists
  have un : ∀ du G z V g, FlatSec M 𝔣 du G → (G z 1 = ξ z ∧ ∀ x k, G z (x * M.s k) = G z x) → IsNormalizedSphericalGL V →
      IsSph M V g → (∀ a, V a = W' z (signedDualTwist du a)) → wh M 𝔣 Λ du z (G z) = κ z • g := fun du G z V g hG h hV hg' e =>
    ((hS hg.1).1 0 (κ z • V) fun k hk => by rw [rightTranslate_smul, hV.2 k hk]).unique
      ⟨((C.fl.2.2.2.2.2.2 Λ C.jac).1 du z _ (hG.1 z)).1, by funext a; simp [wh, h.1, hκ, e],
        fun x k => by funext a; simp only [wh, h.2]⟩
      ⟨hg'.1.smul _, by simp [hg'.2.1], fun x k => by simp [hg'.2.2]⟩
  obtain ⟨G, hG, eG⟩ := hF false
  obtain ⟨G', hG', eG'⟩ := hF true
  have w1 := fun z => un false G z _ _ hG (eG z) (s1 z).1 (hf z) fun _ => rfl
  have w2 := fun z => un true G' z _ _ hG' (eG' z) (s2 z).1 (hf' z) fun _ => rfl
  have e3 : ∀ z y A, Λ z (rt A (G z y)) = κ z * f z y A := fun z y A => congrFun (congrFun (w1 z) y) A
  have e4 : ∀ z y A, Λ z (rt (signedDualTwist true A) (G' z y)) = κ z * f' z y A := fun z y A =>
    congrFun (congrFun (w2 z) y) A
  obtain ⟨D', hD'⟩ := C.rat Λ C.jac false
  obtain ⟨D, hD⟩ := C.rat Λ C.jac true
  obtain ⟨m, ρ, g, hM⟩ := hD' G hG
  obtain ⟨m', ρ', g', hM'⟩ := hD G' hG'
  have key : ∀ z x, iSym (𝔣.y χ z) 1 * WhittakerLinearCombination Λ ρ g z x (signedDualTwist true 1) =
      (D' z * iSym (𝔣.y χ z) (qv v : ℂ)⁻¹) * Λ z (rt (signedDualTwist true 1) (G' z x)) := fun z x => by
    obtain ⟨l, X, hX⟩ := C.isG hM
    obtain ⟨X', hX'⟩ := h23 hg χ hχ false
    refine laurent_eq_of_eqOn_open hq ((lS χ 1).mul (l x _)) ((hM.1.mul (lS χ _)).mul (C.laurent_whittaker_of_flatSection hG' x _)) (half_open false (max X X'))
      (half_ne _ _) (fun z hz => ?_) z
    have e1 := (hX z (half_max hz).1 x (signedDualTwist true 1)).2
    have e2 := hX' z (half_max hz).2 _ _ _ (hW' z) (hf z) (hf' z) x 1
    simp only [e3, integral_const_mul] at e1
    rw [e4, ← e1]
    change iSym (𝔣.y χ z) 1 * ∫ b, f z _ (signedDualTwist true 1) ∂_ = iSym (𝔣.y χ z) _ * _ at e2
    linear_combination D' z * κ z * e2
  have key' : ∀ z x a, iSym (fun i => (𝔣.y χ z i)⁻¹) 1 * WhittakerLinearCombination Λ ρ' g' z x a =
      (D z * iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v : ℂ)⁻¹) * Λ z (rt a (G z x)) := fun z x a => by
    obtain ⟨l, X, hX⟩ := C.isG hM'
    obtain ⟨X', hX'⟩ := h23 hg χ hχ true
    obtain ⟨a, rfl⟩ : ∃ a', a = signedDualTwist true (signedDualTwist true a') :=
      ⟨a * (dSign n _ * starGL (dSign n _))⁻¹, by rw [twd_twd_eq_mul_dSign_star, inv_mul_cancel_right]⟩
    refine laurent_eq_of_eqOn_open hq ((lSd χ 1).mul (l x _)) ((hM'.1.mul (lSd χ _)).mul (C.laurent_whittaker_of_flatSection hG x _))
      (half_open true (max X X')) (half_ne _ _) (fun z hz => ?_) z
    have e1 := (hX z (half_max hz).1 x (signedDualTwist true (signedDualTwist true a))).2
    have e2 := hX' z (half_max hz).2 _ _ _ (hW' z) (hf' z) (hf z) x a
    simp only [e4, integral_const_mul] at e1
    rw [e3, sph_cen hS hg.1 (s1 z).1 (hf z), ← e1]
    change iSym (fun i => (𝔣.y χ z i)⁻¹) 1 * ∫ b, f' z _ (signedDualTwist true a) ∂_ =
      iSym (fun i => (𝔣.y χ z i)⁻¹) _ * _ at e2
    linear_combination D z * κ z * e2
  choose k ρ₁ g₁ h₁ using fun l => hD' _ (hM'.2.2.1 l).2
  choose ρ₂ g₂ h₂ using fun l => pad (Finset.le_sup (f := k) (Finset.mem_univ l)) (h₁ l)
  have i1 := (IsNormalizedIntertwinedWhittaker.sum Finset.univ fun l => (C.isG (h₂ l)).smul (hM'.2.2.1 l).1).smul (lSd χ 1)
  have i2 := (C.isG hM).smul (hM'.1.mul (lSd χ (qv v : ℂ)⁻¹))
  have u := (isG_congr_of_forall_eq i1 fun z x a => by
    have := key' z x a
    simp only [WhittakerLinearCombination] at this
    simp only [Pi.smul_apply, Finset.sum_apply, rightTranslate_smul, rightTranslate_sum, map_smul, map_sum, smul_eq_mul, this]).uniq i2
  have lX := (hM'.1.mul hM.1).mul lκ
  refine laurent_mul_left_cancel₂ hq lX (lne hq (hM'.1.mul hM.1) lκ (lne hq hM'.1 hM.1 (ne_zero_of_nonzeroOnDiagonalLines hM'.2.1) (ne_zero_of_nonzeroOnDiagonalLines hM.2.1)) nκ)
    (((lS χ 1).mul (lSd χ 1)).mul la) ((lb.mul (lS χ _)).mul (lSd χ _)) (fun z => ?_) z
  have u1 := congrFun (congrFun (congrFun u z) 1) (signedDualTwist true 1)
  have u2 := hI G' D m' ρ' g' D' _ ρ₂ g₂ hG' hM' h₂ z 1 (signedDualTwist true 1)
  have u3 := key z 1
  have u4 : Λ z (rt (signedDualTwist true 1) (G' z 1)) = κ z := by rw [e4, (hf' z).2.1, (s2 z).1.1, mul_one]
  rw [u4] at u2 u3
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at u1
  simp only [WhittakerLinearCombination] at u1 u3
  simp only [mul_assoc (ρ' _ z), ← Finset.mul_sum] at u2
  linear_combination -(iSym (𝔣.y χ z) 1 * iSym (fun i => (𝔣.y χ z i)⁻¹) 1) * u2 +
    b₀ z * iSym (𝔣.y χ z) 1 * u1 + b₀ z * D z * iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v : ℂ)⁻¹ * u3
end TemperedForms.A
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms.A
open AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.LF
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {c : WMs S0 n → Pf F S0 → ℂ} {v : Pf F S0} {𝔣 : Fam n v.1} {Λ : 𝔣.Lam}
theorem v2_pack (I : InputsLoc ψ m σ0 ℒ M) (hb : LBasic ψ m σ0 ℒ) (L : LocAll ψ M) (hT : TransferTemperedAtFinitePlaces ψ m σ0)
    (hΛ : 𝔣.Jac (ψ.loc v) Λ) {cn cd} (h31 : HasLocalFunctionalEquation ψ m σ0 ℒ M c v 𝔣 Λ cn cd) {z : 𝔣.Z}
    (hz : ∀ i, |(z i).re| ≤ b0) (hz0 : ∀ i, (z i).re = 0) {s0 : ℝ} (hs0 : s0 < 1 / 2)
    (hg : 𝔣.Good (ψ.loc v)) {χ} (hχ : 𝔣.IsSat χ) (hc : ∀ z, cn z = iSym (𝔣.y χ z) 1 ∧
      cd z = iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹)
    (hne : iSym (fun i => (𝔣.y χ (fun i => z i + s0) i)⁻¹) 1 ≠ 0) :
    ∃ p, IsLaurentPolynomialInPower (qv v.1) p ∧ p ≠ 0 ∧ ∀ ξ ∈ 𝔣.FamilyWhittakerModel (ψ.loc v) z,
      ∃ fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ, IsLocalSectionData b0 m σ0 ℒ c z 1 1 p ξ fA fB 1 False ∧
        LDiv b0 m σ0 ℒ z p fA s0 ∧
        ∀ s x, fB s x ≠ 0 → ∃ a b β, (M v).pr x = mS a * nS b * wSp n _ * nS β := by
  have J := (I.2.2.2.2.2 v).2 𝔣
  have hF := ((L v).1.2.2 𝔣).1
  have h22 := ((L v).2.1.2 𝔣).2
  have q := one_lt_residueCard₇ v.1
  obtain ⟨ln, ld, -, nd, h31⟩ := h31
  obtain ⟨D, hD⟩ := J.2.2.2.2.2.1 Λ hΛ true
  obtain ⟨_, _, _, lD, nD, -⟩ := hD _ (LocalZetaIntegrals.flat_zero _)
  obtain ⟨a₀, b₀, la₀, lb₀, -, nb₀, hI⟩ := J.2.2.2.2.2.2.1 Λ hΛ true
  obtain ⟨e, ee⟩ : ∃ e : 𝔣.Z → ℂ, e = fun z => cd z * b₀ z := ⟨_, rfl⟩
  obtain ⟨p', ep⟩ : ∃ e : 𝔣.Z → ℂ, e = fun z => cn z * a₀ z * D z := ⟨_, rfl⟩
  have he : Laurent (qv v.1) e := ee ▸ ld.mul lb₀
  have hp' : Laurent (qv v.1) p' := ep ▸ (ln.mul la₀).mul lD
  have ne : NonzeroOnDiagonalLines e := ee ▸ LocalZetaIntegrals.nonzeroOnDiagonalLines_mul q ld lb₀ nd nb₀
  refine ⟨fun s => e (fun i => z i + s) * D fun i => z i + s, line q (he.mul lD) z,
    mul_ne (line_ent q he z).1 (line_ent q lD z).1 (ne z) (nD z), fun W0 hW0 => ?_⟩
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
  have H : ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ W ∈ 𝒲 v, ∀ Φ, ∃ R, Laurent (qv v.1) R ∧
      (∀ s : ℂ, b0 + 1 < s.re → Zeta (M v) W Φ (untwistByDetPower (sg false * s) (whittakerCombinationOnLine Λ false z
        (fun l s => e (fun i => z i + s) * ρ l fun i => z i + s) f s)) *
        iL ℒ (𝒲 v) 𝔣 (fun i => s + 1 / 2 + z i) = R fun i => z i + s) ∧
      ∀ z : 𝔣.Z, (∀ i, (z i).re ≤ 0) → p' z * VectorSectionZeta (M v) 𝔣 Λ true W Φ f' z * gD ℒ (𝒲 v) 𝔣 z =
        c 𝒲 v * eps ℒ (𝒲 v) 𝔣 (fun i => z i + 1 / 2) * R z := fun σ 𝒲 h1 h2 W hW Φ => by
    obtain ⟨θ, h0, hE, C⟩ := SphericalLaurentFactors.ctx I L h1 h2 hΛ
    obtain ⟨hc, a, b, ⟨la, lb, -, nb, η, hη, fe⟩, e0⟩ := h31 σ 𝒲 h1 h2
    have rp := ((LocalZetaIntegrals.RC.sum q Finset.univ fun l => (C.rcP (hfl l) hW Φ).mulL q (hM.2.2.1 l).1).mulL q
      he).mul (LocalZetaIntegrals.RC.of q (SphericalLaurentFactors.liL ℒ (𝒲 v) 𝔣))
    have rm := ((C.rcM h' hW Φ).mulL q hp').mul (LocalZetaIntegrals.RC.of q (SphericalLaurentFactors.lgD ℒ (𝒲 v) 𝔣))
    have lE := (Laurent.const (c 𝒲 v)).mul (SphericalLaurentFactors.laurent_epsilon_shift_half ℒ (𝒲 v) 𝔣)
    have sub' := LocalZetaIntegrals.strip_eq (σ := Fin 𝔣.β.r) θ ▸ LocalZetaIntegrals.strip_mono (σ := Fin 𝔣.β.r) (min_le_right η (1 / 2 - θ))
    obtain ⟨R, hR, H⟩ := SphericalLaurentFactors.glue q C.lt hη rp rm lE (fun z => mul_ne_zero hc ((SphericalLaurentFactors.basic hb h1 h2 𝔣).1 _))
      (LocalZetaIntegrals.cancel q lb (LocalZetaIntegrals.ne_zero_of_nonzeroOnDiagonalLines nb) (LocalZetaIntegrals.strip_open _) (rm.1.mono fun _ h => (sub' h).2)
        ((rp.mulL q lE).1.mono fun _ h => (sub' h).1) fun z hz => by
          have e1 := LocalZetaIntegrals.dualFE C la lb la₀ lb₀ fe hI hW Φ h' hM z hz
          have e2 := e0 z
          rw [gN] at e2
          simp only [ee, ep]
          linear_combination (b₀ z * ∑ l, ρ l z * VectorSectionZeta (M v) 𝔣 Λ false W Φ (f l) z) * e2 -
            cn z * gD ℒ (𝒲 v) 𝔣 z * e1)
    refine ⟨R, hR, fun s hs => ?_, fun z => (H z).2⟩
    rw [← (H _).1 fun i => by linarith [one_lt_re_add_of_abs_re_le hz hs i], add_half_add_funext, zeta_untwist, whittakerCombinationOnLine, zeta_sum (L v).1.1 _
      ((h2.1 v).1.2.2.1 W hW) _ _ (fun l => ((hF.2.2.2.2.2.2 Λ hΛ).1 _ _ _ ((hfl l).1 _)).1)
      fun l => conv I L hΛ h1 h2 hW Φ (hfl l) fun i => by
        have := one_lt_re_add_of_abs_re_le hz hs i; simp only [sgn, Bool.false_eq_true, if_false]; linarith]
    simp only [VectorSectionZeta, Finset.mul_sum, mul_assoc]
  refine ⟨_, _, ⟨one_pos, hA, hB, fun s _ => ?_, fun σ 𝒲 h1 h2 W hW Φ => ?_⟩,
    fun σ 𝒲 h1 h2 W hW Φ R' hR' e' => ?_, fun s x hx => ?_⟩
  · funext a
    have := untwist_flat_whittakerFunctional hF hΛ hξ false z s a
    simp only [signedDualTwist, Bool.false_eq_true, if_false] at this
    simp only [untwistByDetPower, whittakerCombinationOnLine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wh, signedDualTwist, Bool.false_eq_true,
      if_false, mul_assoc, ← Finset.mul_sum, open_val L hΛ hξ hM hv z hz, ← this]
    simp; ring
  · obtain ⟨R, hR, H1, H2⟩ := H σ 𝒲 h1 h2 W hW Φ
    refine ⟨_, line q hR z, False.elim, fun s hs => ?_, fun s hs => ?_⟩
    · rw [← H1 s hs, Pi.one_apply, one_mul]
    · rw [add_half_add_funext, ← H2 _ fun i => by linarith [posB hz hs i], half_sub_sub_funext, zeta_untwist, whittakerCombinationOnLine]
      simp only [Finset.univ_unique, Finset.sum_singleton, zeta_smul, VectorSectionZeta, gD, Pi.one_apply, one_mul]
  · obtain ⟨R, hR, H1, H2⟩ := H σ 𝒲 h1 h2 W hW Φ
    obtain rfl : R' = fun s => R fun i => z i + s := eq_of_half hR' (line_ent q hR z).1 1 (b0 + 1)
      one_ne_zero fun s hs => by rw [one_mul] at hs; rw [← e' s hs, H1 s hs]
    obtain ⟨P, Q, hP, hQ, h⟩ := pq0 I L hT hΛ h1 h2 hW Φ h'
    obtain ⟨θ, -, -, C⟩ := SphericalLaurentFactors.ctx I L h1 h2 hΛ
    have Z := (L v).2.2.1 𝔣
    have iv := inv_good C hg hχ (L v).1.2.1 J.2.1 J.2.2.2.2.1 (Z.2.1 J.2.1 J.2.2.2.2.2.2.2.2.2) Z.1 I.2.2.1
      la₀ lb₀ hI
    have lE := (Laurent.const (c 𝒲 v)).mul (SphericalLaurentFactors.laurent_epsilon_shift_half ℒ (𝒲 v) 𝔣)
    refine ord_le (line_ent q (he.mul lD) z).1 hR'
      (line_ent q (((SphericalLaurentFactors.lS χ (qv v.1 : ℂ)⁻¹).mul hP).mul (SphericalLaurentFactors.lgD ℒ (𝒲 v) 𝔣)) z).1
      (line_ent q ((lE.mul hQ).mul (SphericalLaurentFactors.lSd χ 1)) z).1
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (h31 σ 𝒲 h1 h2).1 ((SphericalLaurentFactors.basic hb h1 h2 𝔣).1 _))
        (h _ fun i => ?_).1) hne) (-1) (b0 + 1) (by norm_num) fun s hs => ?_
    · simp [sgn, hz0]; linarith
    · rw [neg_one_mul] at hs
      have a1 := H2 _ fun i => (posB hz hs i).le.trans (by norm_num)
      have a2 := (h (fun i => z i + s) fun i => by
        have := posB hz hs i; simp only [sgn, if_true, Pi.neg_apply, Complex.neg_re]; linarith).2
      have a3 := iv fun i => z i + s
      simp only [ep, ee, hc] at a1 ⊢
      rw [← a2]
      generalize (fun i => z i + s) = w at *
      linear_combination -(Q w * iSym (fun i => (𝔣.y χ w i)⁻¹) 1) * a1 +
        D w * VectorSectionZeta (M v) 𝔣 Λ true W Φ f' w * Q w * gD ℒ (𝒲 v) 𝔣 w * a3
  · refine hsup (fun i => z i + s) x fun h0 => hx ?_
    funext a
    simp [untwistByDetPower, whittakerCombinationOnLine, wh, h0, translate_eq_zero_iff.2 rfl]
end TemperedForms.A
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms.A
open AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.LF
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {c : WMs S0 n → Pf F S0 → ℂ} {v : Pf F S0} {𝔣 : Fam n v.1} {Λ : 𝔣.Lam}
theorem good_pack' (I : InputsLoc ψ m σ0 ℒ M) (L : LocAll ψ M) (h33 : UnramifiedSectionNormalisation ψ m σ0 ℒ M)
    (hΛ : 𝔣.Jac (ψ.loc v) Λ) (hG : 𝔣.Good (ψ.loc v)) {cn cd} (h31 : HasLocalFunctionalEquation ψ m σ0 ℒ M c v 𝔣 Λ cn cd)
    (hc : ∀ χ, 𝔣.IsSat χ → ∀ z, cn z = iSym (𝔣.y χ z) 1 ∧
      cd z = iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹) {z : 𝔣.Z} (hz : ∀ i, |(z i).re| ≤ b0)
    (ha : Antitone fun i => (z i).re) : ∃ (W0 : GL (Fin n) (Fv F v.1) → ℂ) (ℓA ℓB : ℂ → ℂ),
      (∃ χ, 𝔣.IsSat χ ∧ (∀ i, ‖χ i‖ = 1) ∧
        ℓA = fun s => (iSym (𝔣.y χ fun i => z i + s) (qv v.1 : ℂ)⁻¹)⁻¹) ∧ IsNormalizedSphericalGL W0 ∧
      W0 ∈ 𝔣.FamilyWhittakerModel (ψ.loc v) z ∧ 𝔣.FamilyWhittakerModel (ψ.loc v) z ≤ Submodule.span ℂ (Set.range fun a => rt a W0) ∧
      (∀ W ∈ 𝔣.FamilyWhittakerModel (ψ.loc v) z, IsNormalizedSphericalGL W → W = W0) ∧ IsNormalisingFactor (qv v.1) b0 n 1 ℓA ∧ IsNormalisingFactor (qv v.1) b0 n (-1) ℓB ∧
      ∀ a, ∃ fA fB : ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ,
        IsLocalSectionData b0 m σ0 ℒ c z ℓA ℓB 1 (rt a W0) fA fB ‖a.val.det‖ (a = 1) ∧
        (a = 1 → SphSec (M v) b0 1 fA ∧ SphSec (M v) b0 (-1) fB) := by
  have J := (I.2.2.2.2.2 v).2 𝔣
  have hF := ((L v).1.2.2 𝔣).1
  have q := one_lt_residueCard₇ v.1
  have qc : (qv v.1 : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v.1
  obtain ⟨sph, hS⟩ := (L v).1.2.1 hG.1
  obtain ⟨⟨χ, hχ, hχ1⟩, ξ, hξ, hK, h0, hl, hf⟩ := hS 𝔣 hG.2 J.2.1
  choose f hf hf1 using hf
  obtain ⟨⟨c0, e, hc0, hW⟩, hsp⟩ := J.2.2.2.2.1 hG χ hχ Λ hΛ ξ hξ hK h0
  choose W' hW' hΛW using hW
  obtain ⟨cs1, cs2⟩ := ((L v).2.2.1 𝔣).1 hG.1 I.2.2.1
  have sW := fun z => cs1 _ _ (y_ne hχ1 z) (hW' z)
  have sD : ∀ z, IsNormalizedSphericalGL (dualWhittaker₂ (W' z)) := fun z => (cs1 _ _ (fun i => inv_ne_zero (y_ne hχ1 z i)) (sW z).2).1
  have tw := (cs2 χ W' (fun i => norm_pos_iff.1 (by rw [hχ1]; exact one_pos)) hW').2
  obtain ⟨κ0, hκ, hk⟩ : ∃ κ0 : ℂ, κ0 ≠ 0 ∧ ∀ a, Λ z (rt a (ξ z)) = κ0 * W' z a :=
    ⟨_, mul_ne_zero (mul_ne_zero hc0 (Finset.prod_ne_zero_iff.2 fun i _ => by
      simp [Complex.cpow_eq_zero_iff, qc])) (cs_ne hχ1 ha), hΛW z⟩
  have hks : ∀ (s : ℂ) a, Λ (fun i => z i + s) (rt a (ξ fun i => z i + s)) =
      κ0 * W' (fun i => z i + s) a := fun s a => by rw [flat_line hF hΛ hξ, hk, tw]; ring
  have sT : ∀ du z, ∀ k ∈ IntegralGLSubgroup v.1 (Fin n), rt k (fun a => W' z (signedDualTwist du a)) = fun a => W' z (signedDualTwist du a) :=
    fun du z => by cases du; exacts [(sW z).1.2, (sD z).2]
  choose g hg hgu using fun du z => sph 0 _ (sT du z)
  have hwh : ∀ du (s : ℂ), wh (M v) 𝔣 Λ du (fun i => z i + s) (f du fun i => z i + s) =
      κ0 • g du fun i => z i + s := fun du s => by
    rw [← hgu du _ (κ0⁻¹ • wh (M v) 𝔣 Λ du (fun i => z i + s) (f du fun i => z i + s))
      ⟨((hF.2.2.2.2.2.2 Λ hΛ).1 _ _ _ ((hf du).1 _)).1.smul _, ?_, fun x k => ?_⟩,
      smul_smul, mul_inv_cancel₀ hκ, one_smul]
    · funext a
      simp only [Pi.smul_apply, wh, (hf1 du _).1, hks, smul_eq_mul, inv_mul_cancel_left₀ hκ]
    · funext a
      simp only [Pi.smul_apply, wh, (hf1 du _).2]
  have m0 : W' z ∈ 𝔣.FamilyWhittakerModel (ψ.loc v) z := (mem_whittakerModel_iff hΛ).2 ⟨κ0⁻¹ • ξ z, Submodule.smul_mem _ _ (hξ.1 z),
    funext fun a => by rw [rightTranslate_smul, map_smul, hk, smul_eq_mul, inv_mul_cancel_left₀ hκ]⟩
  obtain rfl : cn = fun z => iSym (𝔣.y χ z) 1 := funext fun z => (hc χ hχ z).1
  obtain rfl : cd = fun z => iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹ := funext fun z => (hc χ hχ z).2
  have H := h33 c v 𝔣 Λ χ hΛ hG hχ h31 W' (g false) (g true) fun z => ⟨hW' z, hg false z, hg true z⟩
  refine ⟨W' z, fun s => (iSym (𝔣.y χ fun i => z i + s) (qv v.1 : ℂ)⁻¹)⁻¹,
    fun s => (iSym (fun j => (𝔣.y χ (fun i => z i + s) j)⁻¹) (qv v.1 : ℂ)⁻¹)⁻¹, ⟨χ, hχ, hχ1, rfl⟩, (sW z).1, m0,
    fun W hW => ?_, fun W hW hs => ?_, isNormalisingFactor_inv_iSym 1 (y_diff χ z) fun s hs i => ?_,
    isNormalisingFactor_inv_iSym (-1) (fun i => (y_diff χ z i).inv fun s => y_ne hχ1 _ i) fun s hs i => ?_, fun a => ?_⟩
  · obtain ⟨η, hη, rfl⟩ := (mem_whittakerModel_iff hΛ).1 hW
    rw [← hsp z ha] at hη
    clear hW
    induction hη using Submodule.span_induction with
    | mem x h =>
      obtain ⟨b, rfl⟩ := h
      have : (fun a => Λ z (rt a (rt b (ξ z)))) = κ0 • rt b (W' z) := funext fun a => by
        rw [rightTranslate_rightTranslate, hk]; rfl
      exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    | zero => simp only [translate_eq_zero_iff.2 rfl, map_zero]; exact zero_mem _
    | add x y _ _ hx hy => simp only [rightTranslate_add, map_add]; exact add_mem hx hy
    | smul c x _ hx => simp only [rightTranslate_smul, map_smul]; exact Submodule.smul_mem _ c hx
  · obtain ⟨d, hd⟩ := sph_line hΛ (hl z) hW hs
    have := hd 1
    rw [hs.1, hk, (sW z).1.1, mul_one] at this
    funext a
    rw [hd, hk, ← mul_assoc, ← this, one_mul]
  · rw [norm_y hχ1, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le q.le (neg_le_neg (one_lt_re_add_of_abs_re_le hz (by simpa using hs) _).le)
  · rw [norm_inv, norm_y hχ1, ← Real.rpow_neg_one (qv v.1), ← Real.rpow_neg (residueCard_pos₃ _).le, neg_neg]
    exact Real.rpow_le_rpow_of_exponent_le q.le (posB hz (by simpa using hs) _).le
  obtain ⟨x, d, hx, h1⟩ : ∃ (x : (M v).G) (d : ℂ), (∀ z, d • g false z x = rt a (W' z)) ∧
      (a = 1 → x = 1 ∧ d = 1) := by
    by_cases h : a = 1
    · exact ⟨1, 1, fun z => by rw [one_smul, (hg false z).2.1, h]; funext b; simp [rt, signedDualTwist], fun _ => ⟨rfl, rfl⟩⟩
    · refine ⟨(M v).mt a * (M v).nt 0 * 1, ((M v).γψ a.val.det * (‖a.val.det‖ : ℂ) ^ ((0 : ℂ) + (n + 1) / 2))⁻¹,
        fun z => ?_, fun h' => (h h').elim⟩
      rw [(hg false z).1.2.2.1, smul_smul, inv_mul_cancel₀, one_smul, (hg false z).2.1]; rfl
      exact mul_ne_zero (LA.γ_ne _ a) (by simp [Complex.cpow_eq_zero_iff, LA.det_ne])
  obtain ⟨hA, zA⟩ := transl I L hΛ hz false (hf false) hκ (hwh false) x d
  obtain ⟨hB, zB⟩ := transl I L hΛ hz true (hf true) hκ (hwh true) x d
  refine ⟨_, _, ⟨LA.norm_det_pos₂ a, hA, hB, fun s _ => ?_, fun σ 𝒲 t1 t2 W hW Φ => ?_⟩, fun h => ?_⟩
  · funext b
    have := congrFun (hx fun i => z i + s) b
    have n0 : ((‖b.val.det‖ : ℝ) : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, LA.det_ne]
    simp only [Pi.smul_apply, rt, tw, LA.cpow_det_mul] at this
    simp only [untwistByDetPower, Pi.smul_apply, rt, one_mul, this, sg, Bool.false_eq_true, if_false, Int.cast_one,
      Complex.cpow_neg, Pi.one_apply, smul_eq_mul]
    field_simp
  · obtain ⟨R, hR, HR⟩ := H σ 𝒲 t1 t2 _ ((t2.1 v).1.1 ((M v).pr x)⁻¹ W hW) ((M v).ω x⁻¹ Φ)
    refine ⟨fun s => d * R fun i => z i + s, line q ((LocalFactorsTheory.Laurent.const d).mul hR) z,
      fun h hs hΦ => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨rfl, rfl⟩ := h1 h
      simp only [map_one, inv_one, rightTranslate_one₃, Module.End.one_apply] at HR
      simp only [one_mul]
      exact R_one I L hG hχ hχ1 (fun z => ⟨hW' z, hg false z⟩) t1 t2 hW hs hΦ hz (line_ent q hR z).1
        fun s hs => (HR _).1 fun i => by linarith [one_lt_re_add_of_abs_re_le hz hs i]
    · rw [zA σ 𝒲 t1 t2 W hW Φ s (by simpa [sg] using hs), add_half_add_funext]
      linear_combination d * (HR fun i => z i + s).1 fun i => by linarith [one_lt_re_add_of_abs_re_le hz hs i]
    · rw [zB σ 𝒲 t1 t2 W hW Φ s (by simpa [sg] using hs), add_half_add_funext, half_sub_sub_funext]
      have := (HR fun i => z i + s).2 fun i => by linarith [posB hz hs i]
      rw [gD] at this
      linear_combination d * this
  · obtain ⟨rfl, rfl⟩ := h1 h
    have val : ∀ du (s : ℂ) k, untwistByDetPower (sg du * s) ((1 : ℂ) • rt 1 (g du fun i => z i + s)) ((M v).s k) =
        fun a => W' z (signedDualTwist du a) := fun du s k => by
      funext b
      have := (hg du fun i => z i + s).2.2 1 k
      rw [one_mul, (hg du _).2.1] at this
      simp only [untwistByDetPower, one_smul, rightTranslate_one₃, this, tw, ← mul_assoc, norm_det_cpow_mul_norm_det_twd_cpow, one_mul]
    refine ⟨⟨_, (sW z).1, WBd_of_isCasselmanShalika I.2.1 (hW' z) _ (norm_y hχ1 z) fun i => hz _, fun s _ k => val false s k⟩,
      _, sD z, WBd_of_isCasselmanShalika I.2.1 (sW z).2 (fun i => -(z (𝔣.β.blk i)).re) (fun i => ?_) fun i => ?_,
      fun s _ k => val true s k⟩
    · rw [norm_inv, norm_y hχ1, ← Real.rpow_neg (residueCard_pos₃ _).le]
    · rw [abs_neg]; exact hz _
end TemperedForms.A
end
end
