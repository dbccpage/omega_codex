import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.IndependentRows

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction (restrictToDetValuation TA)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od)
namespace TamagawaFormula
open GeneralLinearForms.Proofs₂ Rows
open GeneralLinearForms.Proofs₂.HeckeWhittakerAction (chi localChar_eq_one_of_integer exists_localChar_div_uniformizer_ne_one superdiagSum_finEmbed)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral qe eulerPolynomial₃)

theorem expand {n : ℕ} {X : ℂ} {f : ℕ → (Fin n → ℤ) → ℂ}
    (h : ∀ (i : Fin n) x, 0 ≤ x → (∀ b : Fin n, i < b → x b ≤ x i) → f i x = f (i + 1) x - X * f (i + 1) (x + ind {i}))
    {x : Fin n → ℤ} (hx : Antitone x) (h0 : 0 ≤ x) : f 0 x = ∑ H : Finset (Fin n), (-X) ^ H.card * f n (x + ind H) := by
  have : ∀ j ≤ n, f 0 x = ∑ H ∈ (Finset.univ.filter fun a : Fin n => a.val < j).powerset, (-X) ^ H.card * f j (x + ind H) := by
    intro j hj
    induction j with
    | zero => simp [show ind (∅ : Finset (Fin n)) = 0 from rfl]
    | succ j ih =>
      rw [ih (by omega), show (Finset.univ.filter fun a : Fin n => a.val < j + 1) = insert ⟨j, hj⟩ (Finset.univ.filter fun a => a.val < j) by
        ext; simp [Fin.ext_iff]; omega, Finset.sum_powerset_insert (by simp), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun H hH => ?_
      have nm : ∀ b : Fin n, j ≤ b.val → b ∉ H := fun b l c => by simpa [l.not_gt] using Finset.mem_powerset.1 hH c
      have e : x + ind (insert ⟨j, hj⟩ H) = x + ind H + ind {⟨j, hj⟩} := by
        funext a; by_cases c : a = ⟨j, hj⟩ <;> simp [ind, c, nm ⟨j, hj⟩ le_rfl]
      rw [h ⟨j, hj⟩ (x + ind H) (add_nonneg h0 fun a => ite_nonneg zero_le_one le_rfl) fun b l => by
        simpa [ind, nm b l.le, nm ⟨j, hj⟩ le_rfl] using hx l.le, Finset.card_insert_of_notMem (nm _ le_rfl), e]
      ring
  simpa using this n le_rfl

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k} {L : Loc F v} {φ : G k (m + 1) → ℂ} {y : G k (m + 1)}

theorem exists_addChar_whittaker_equivariant (B : L.Base) (hφ : F.V φ) (hy : gv v y = 1) : ∃ ψ : AddChar (kv v) ℂ, (∀ x ∈ v.adicCompletionIntegers k, ψ x = 1) ∧
    (∃ x ∈ v.adicCompletionIntegers k, ψ (x / L.ϖ) ≠ 1) ∧
    ∀ u g, Uni u → co L.c 0 φ (y * finitePlaceEmbedding v (u * g)) = ψ (sup 0 u) * co L.c 0 φ (y * finitePlaceEmbedding v g) := by
  have K := s_EigenvectorFromZeros_adelicBasicFactsHold
  obtain ⟨D, hD⟩ := K.dif k
  have hc := L.un.2 D hD v (by simp)
  obtain ⟨ω, -, hω⟩ := B.au
  obtain ⟨g0, -, e, cm, -, -⟩ := RankinSelbergEulerProduct₃.split K v y
  rw [hy, map_one, mul_one] at e
  subst e
  refine ⟨chi v (K.bas k) K.psi L.c, localChar_eq_one_of_integer _ _ hD hc, exists_localChar_div_uniformizer_ne_one _ _ ((K.q1 k).1 v) hD hc L.unif, fun u g hu => ?_⟩
  rw [map_mul, ← mul_assoc, ← cm, mul_assoc, (s_EisensteinSums_St_coC k _ L.c φ _ (hω φ hφ).1.1 (hω φ hφ).2.1 0 (Nat.zero_le _)).2.2.1 _ _
    (((K.mat (Ad k) (m + 1)).z0 _).2.2.1.1 (RankinSelbergEulerProduct₃.unipotent_localEmbed v u hu)), superdiagSum_finEmbed v (K.bas k)]
  rfl

theorem co_row (B : L.Base) (hφ : F.V φ) (hy : gv v y = 1) {i : Fin (m + 1)} {b : Fin (m + 1) → kv v} (b1 : ‖b‖ ≤ 1) (b0 : ∀ h ≤ i, b h = 0)
    {x : Fin (m + 1) → ℤ} (hx : ∀ a, i < a → x a ≤ x i) : co L.c 0 (R v (gM L.ϖ i b (b0 i le_rfl)) φ) (y * finitePlaceEmbedding v (dg fun a => L.ϖ ^ x a)) =
      co L.c 0 φ (y * finitePlaceEmbedding v (dg fun a => L.ϖ ^ (x + ind {i}) a)) := by
  obtain ⟨ψ, h1, -, hW⟩ := exists_addChar_whittaker_equivariant B hφ hy
  have uv : ∀ a c, (gM 1 i b (b0 i le_rfl)).val a c = if a = c then 1 else if a = i then b c else 0 := fun a c => by
    simp only [gM, rowReplacementMatrix, updateRow_apply, one_apply]; split_ifs <;> simp_all
  have e : gM L.ϖ i b (b0 i le_rfl) = gM 1 i b (b0 i le_rfl) * dg fun a => L.ϖ ^ ind {i} a := Units.ext <| Matrix.ext fun a c => by
    show rowReplacementMatrix _ i b a c = (_ * diagonal _ : Matrix _ _ _) a c
    simp only [mul_diagonal, uv, rowReplacementMatrix, updateRow_apply, one_apply, ind, Finset.mem_singleton]
    split_ifs <;> simp_all
  rw [B.whittaker_translate, R, mul_assoc, ← map_mul, e, ← mul_assoc, ShintaniRecursionProof.whittaker_diagonal_mul_unipotent ψ (fun g => co L.c 0 φ (y * finitePlaceEmbedding v g)) hW _ fun a c l => by
    rw [uv, ite_eq_right_iff.2 fun h : a = i => b0 c (h ▸ l)], h1, one_mul, ← ShintaniRecursionProof.diagonalUnits_mul₆]
  · congr 4; funext a; exact (_root_.zpow_add ..).symm
  refine ShintaniRecursionProof.sup_int _ fun a c h => ?_
  rw [ShintaniRecursionProof.diagonal_conj_apply₅, uv, ite_eq_right (by omega), ← _root_.zpow_sub]
  split_ifs with e
  · subst e
    exact mul_mem (ShintaniRecursionProof.v_zpow_le L.unif (sub_nonneg.2 (hx c (by omega)))) (((adelic_analysis_basis_statement k).nrm v _).1.1 ((norm_le_pi_norm b c).trans b1))
  · simp

theorem Y_sum (O : L.Ops) (hφ : F.V φ) (X : ℂ) {ι : Type} (s : Finset ι) {Ψ : ι → Mx (m + 1) (kv v) → ℂ} {Ψ₀} (h : ∀ i, Ψ i ∈ TsF (kv v) (m + 1))
    (h₀ : Ψ₀ ∈ TsF (kv v) (m + 1)) : ∑ i ∈ s, Ψ i + Ψ₀ ∈ TsF (kv v) (m + 1) ∧ L.Y (∑ i ∈ s, Ψ i + Ψ₀) X φ = ∑ i ∈ s, L.Y (Ψ i) X φ + L.Y Ψ₀ X φ := by
  induction s using Finset.induction with
  | empty => simpa using h₀
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_assoc, add_assoc, ← ih.2]
    exact ⟨⟨(h i).1.add ih.1.1, (h i).2.add ih.1.2⟩, by simpa using (O.linY _ (h i) _ ih.1 φ φ X 1 hφ hφ).2.1⟩

theorem Y_cut (B : L.Base) (Ψ : Mx (m + 1) (kv v) → ℂ) (X : ℂ) : L.Y (restrictToDetValuation 0 Ψ) X φ = eulerFactorPolynomial L.β X • L.T Ψ 0 φ := by
  have e : ∀ r i : ℤ, LocalMatrixIntegral L.μ (finitePlaceEmbedding v) (restrictToDetValuation (r - i) (restrictToDetValuation 0 Ψ)) φ = if r = i then L.T Ψ 0 φ else 0 := fun r i => by
    split_ifs with h
    · rw [h, sub_self, Loc.T]; congr 1; funext x; simp only [restrictToDetValuation]; split_ifs <;> rfl
    · funext g
      refine integral_eq_zero_of_ae (.of_forall fun x => mul_eq_zero_of_right _ (ite_eq_right_iff.2 fun c => ite_eq_right fun c' => h ?_))
      have := WithZero.exp_injective (c.symm.trans c'); omega
  have p : eulerFactorPolynomial L.β X = (eulerPolynomial₃ L.β).eval X := by simp [eulerFactorPolynomial, eulerPolynomial₃, Polynomial.eval_multiset_prod]
  simp only [Loc.Y, TA, e, Finset.smul_sum]
  rw [finsum_sum_comm _ _ fun (i : ℕ) _ => (Set.finite_singleton (i : ℤ)).subset fun r h => of_not_not fun c => h (by simp_all), p,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (PoleOrderIdentity.natDegree_eulerPolynomial_le _)), Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_eq_single _ (i : ℤ) fun r h => by simp [h], ite_eq_left rfl, smul_smul, zpow_natCast, mul_pow, ← pow_mul]
  congr 1
  have : (√(q v) : ℂ) ^ ((m + 2) * i) * qe v (m + 1) 0 (-i) = 1 := by
    rw [← Real.exp_log (Real.sqrt_pos.2 (one_pos.trans B.q1)), Real.log_sqrt (one_pos.trans B.q1).le, ofReal_exp, ← Complex.exp_nat_mul, qe,
      ← Complex.exp_add]
    exact (congrArg _ (by push_cast; ring)).trans Complex.exp_zero
  linear_combination (eulerPolynomial₃ L.β).coeff i * X ^ i * this
end TamagawaFormula
open TamagawaFormula Rows

theorem s_tamagawaFormula (hb : St_base) (ho : St_ops) (hr : St_rows) : TamagawaFormulaForAll := fun k _ _ _ m F v L l φ X hφ fx => by
  have B : L.Base := hb k m F v L
  have O : L.Ops := ho k m F v L
  obtain ⟨ts, top, bot, row⟩ := hr k m F v L l
  obtain ⟨W, hW⟩ := B.existsWhittakerLinearMap L.c
  have v0 : L.vol l ≠ 0 := by obtain ⟨r, r0, e⟩ := (O.ft l).2.2.2; rw [e]; exact ofReal_ne_zero.2 r0.ne'
  have Q0 : (√(q v) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_pos.trans B.q1)).ne'
  have pr := (O.proj l φ).2 fx
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → G k (m + 1) → ℂ, ∀ i, Z i = (L.vol l)⁻¹ • L.Y (J v (L.ϖ.val ^ l) i) X φ := ⟨_, fun _ => rfl⟩
  have ZV := fun i => (B.local_span_stable φ hφ).2 (Z i) (hZ i ▸ Submodule.smul_mem _ _ (O.linY _ (ts i) _ (ts i) φ φ X 1 hφ hφ).1)
  have Z0 : Z 0 = eulerFactorPolynomial L.β X • φ := by rw [hZ, bot, Y_cut B, smul_comm]; exact congrArg _ pr
  have Zt : L.NormalizedLevelZetaSeries l X φ = Z (m + 1) := by rw [hZ, top, Loc.NormalizedLevelZetaSeries]
  choose s card hs rw' using row
  have step : ∀ i : Fin (m + 1), X ≠ 0 → Z i = Z (i + 1) - ∑ b ∈ (s i).attach, (X / (√(q v) : ℂ) ^ m) • R v (gM L.ϖ i b ((hs i b b.2).2 i le_rfl)) (Z (i + 1)) := by
    intro i X0
    have mv := fun b : s i => O.moveY _ (ts (i + 1)) φ hφ X X0 (gM L.ϖ i b ((hs i b b.2).2 i le_rfl))
    have := (Y_sum O hφ X (s i).attach (fun b => (mv b).1.1) (ts i)).2
    rw [show _ + _ = J v (L.ϖ.val ^ l) (i + 1) from funext fun x => by
      rw [Pi.add_apply, Finset.sum_apply, ← eq_sub_iff_add_eq, rw', ← Finset.sum_attach (s i)]
      simp only [Matrix.coe_units_inv]; rfl] at this
    rw [hZ i, eq_sub_of_add_eq' this.symm, smul_sub, ← hZ, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
    have d : (gM L.ϖ i b ((hs i b b.2).2 i le_rfl)).val.det = L.ϖ.val := by
      show (updateRow 1 i _).det = _
      rw [← cramer_transpose_apply, transpose_one, cramer_one]; simp
    rw [(mv b).2.1, d, show od L.ϖ.val = 1 by rw [od, L.unif]; rfl, zpow_one, smul_comm, hZ]; rfl
  have Y0 : L.NormalizedLevelZetaSeries l 0 φ = φ := by
    rw [Loc.NormalizedLevelZetaSeries, Loc.Y, finsum_eq_single _ 0 fun r h => by simp [_root_.zero_zpow r h], (O.poly l φ hφ).2.1, pr, zpow_zero, one_smul, inv_smul_smul₀ v0]
  refine ⟨fun h => ?_, fun y x hy => ⟨fun h => ?_, fun hx h0 => ?_⟩⟩
  · rcases eq_or_ne X 0 with rfl | X0
    · rw [Y0.symm.trans h, smul_zero]
    · rw [← Z0]
      refine Nat.decreasingInduction (motive := fun i _ => Z i = 0) (fun i li e => ?_) (Zt ▸ h) (m + 1).zero_le
      rw [step ⟨i, li⟩ X0, e]; funext g; simp [R]
  · obtain ⟨ψ, -, h2, hw⟩ := exists_addChar_whittaker_equivariant B hφ hy
    rw [Loc.S, Proofs₂.WhittakerGrowthAction.whittaker_eq_zero_of_not_antitone ψ (fun g => co L.c 0 φ (y * finitePlaceEmbedding v g)) L.unif h2 hw (fun κ hκ u g => ?_) x h, mul_zero, ite_self]
    have : R v κ φ = φ := funext ((B.fix l φ).1 fx κ hκ fun b => by simp [u _ b b.le_last, eq_comm])
    rw [map_mul, ← mul_assoc]
    exact (congrFun (B.whittaker_translate L.c κ φ) _).symm.trans (by rw [this])
  rcases eq_or_ne X 0 with rfl | X0
  · rw [Y0, Finset.sum_eq_single ∅ (fun H _ h => by simp [h]) (by simp)]
    simp [eulerFactorPolynomial, show ind (∅ : Finset (Fin (m + 1))) = 0 from rfl]
  rw [Zt, ← expand (f := fun i => L.S l (Z i) y) (fun i x h0 hx => ?_) hx h0]
  · simp only [Loc.S, ← hW _ (ZV 0).1, ← hW φ hφ]
    rw [Z0, map_smul]; split_ifs <;> simp [mul_left_comm]
  have e : co L.c 0 (Z i) (y * finitePlaceEmbedding v (dg fun a => L.ϖ ^ x a)) = co L.c 0 (Z (i + 1)) (y * finitePlaceEmbedding v (dg fun a => L.ϖ ^ x a)) -
      ((s i).card : ℝ) * (X / (√(q v) : ℂ) ^ m * co L.c 0 (Z (i + 1)) (y * finitePlaceEmbedding v (dg fun a => L.ϖ ^ (x + ind {i}) a))) := by
    rw [← hW _ (ZV i).1, step i X0, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, hW _ (ZV _).1, Finset.sum_congr rfl fun b _ => by
      rw [map_smul, Pi.smul_apply, hW _ ((B.local_span_stable φ hφ).2 _ ((ZV _).2 _)).1, co_row B (ZV _).1 hy (hs i b b.2).1 (hs i b b.2).2 hx]]
    simp
  simp only [Loc.S]
  rw [e, card]
  by_cases c : 0 < l ∧ i = Fin.last m
  · have := h0 (Fin.last m)
    rw [ite_eq_left c, ite_eq_right (c := l = 0 ∨ (x + ind {i}) (Fin.last m) = 0) (by simp [ind, c.2] at this ⊢; omega)]; simp
  have c' : (l = 0 ∨ (x + ind {i}) (Fin.last m) = 0) ↔ (l = 0 ∨ x (Fin.last m) = 0) :=
    or_congr_right' fun l0 => by simp [ind, show Fin.last m ≠ i from fun e => c ⟨by omega, e.symm⟩]
  have r : (√(q v) : ℂ) ^ twoRhoPairing (ind {i}) * (√(q v) : ℂ) ^ m = (q v ^ (m - i.val) : ℝ) := by
    rw [← Real.sq_sqrt (one_pos.trans B.q1).le, Real.sqrt_sq (Real.sqrt_nonneg _), ← pow_mul, ofReal_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ Q0]
    congr 1
    have := i.2
    simp [twoRhoPairing, ind]; omega
  simp only [c', ite_eq_right c, ← r, Proofs₂.ShintaniRecursionProof.twoRho_add₅, zpow_add₀ Q0]
  split_ifs
  · field_simp
  · simp

end GeneralLinearForms.Newforms
