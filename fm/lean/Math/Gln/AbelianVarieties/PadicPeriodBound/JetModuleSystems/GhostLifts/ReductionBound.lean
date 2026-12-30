import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.GhostLifts.BandLifts


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Gh
open Finset
variable {A : Arith} {dg : Degree A} {C : ℕ} (k : HeightReductionLaws dg C) {𝒮₁ : PrimeJetSystems A 1} {𝓛 : Finset Nat.Primes} {β β' : ℕ} {f : CompanionConfiguration β β'} {j J : ℕ} {a b : ℕ → ℝ}
  {H R e : ℝ} {u : ℕ → ℕ → A.M.F} (D : BandLiftData dg C 𝒮₁ 𝓛 f j J a b H R e u) (hZ : JetSumStatement) {w : ℕ} {o t B X : ℝ}
structure ReductionNumericBounds (j J w : ℕ) (a b : ℕ → ℝ) (e o t B X : ℝ) : Prop where
  om : ∀ r < j + 1, |om (a r) (b r) - o| ≤ 2
  ot : o ≤ t
  jw : j + 1 ≤ w
  t2 : 2 ≤ t
  eB : 4 * (j + 1) * e ≤ B
  B2 : 2 * (J + 1) * w * t ≤ B ^ 2
  Bt : B ≤ t
  eX : 40 * (J + 1) * (j + 1) * (B * e) ≤ X
  Xt : X ≤ t
variable (n : ReductionNumericBounds j J w a b e o t B X) (m : ∀ i, ∀ r < j, (u (i + 1) r).mean = 0)
include k D
theorem BandLiftData.wo (i) : DegreeNameCondition dg (f.I i) (BandLiftCombination j u i) := wordOn_boxSum k fun r l => Gh.wo k (D.lo i r l).1 le_rfl
include hZ n
theorem nY (i) : |nrm (BandLiftCombination j u i) ^ 2 - nn j i * o| ≤ 14 * (j + 1) * (B * e) ∧ nrm (BandLiftCombination j u i) ^ 2 ≤ 2 * w * t := by
  have a₁ := D.nrm k hZ i
  have l : (nn j i : ℝ) ≤ j + 1 := by exact_mod_cast nn_le j i
  have jw : (j + 1 : ℝ) ≤ w := by exact_mod_cast n.jw
  have a₂ : |∑ r ∈ range (nn j i), (om (a r) (b r) - o)| ≤ ∑ r ∈ range (nn j i), 2 :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r c => n.om r ((mem_range.1 c).trans_le (nn_le j i)))
  simp only [sum_sub_distrib, sum_const, Finset.card_range, nsmul_eq_mul] at a₂
  have s := Real.sq_sqrt (sum_nonneg fun r (_ : r ∈ range (nn j i)) => windowMass_nonneg (a r) (b r))
  rw [← s] at a₂
  have s0 := Real.sqrt_nonneg (∑ r ∈ range (nn j i), om (a r) (b r))
  generalize √_ = y at *
  generalize nrm (BandLiftCombination j u i) = x at *
  obtain ⟨-, ot, -, t2, eB, B2, -, eX, Xt⟩ := n
  have e1 := D.e1
  have j0 := j.cast_nonneg (α := ℝ)
  have J0 := J.cast_nonneg (α := ℝ)
  have n0 := (nn j i).cast_nonneg (α := ℝ)
  have je : 1 ≤ (j + 1) * e := by nlinarith
  have c₁ : (nn j i : ℝ) * o ≤ w * t := (mul_le_mul_of_nonneg_left ot n0).trans (mul_le_mul_of_nonneg_right (l.trans jw) (by linarith))
  have wt : 2 * (w : ℝ) ≤ w * t := by nlinarith
  rw [abs_le] at a₁ a₂
  have yB : y ≤ B := (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2
  have Be : 1 ≤ B * e := by nlinarith
  have c₂ : |x - y| * |x + y| ≤ 4 * ((j + 1) * e) * (3 * B) := mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)
  rw [← abs_mul, abs_le] at c₂
  have c₃ : (j + 1 : ℝ) ≤ (j + 1) * (B * e) := by nlinarith
  have c₄ : 0 ≤ J * ((j + 1) * (B * e)) := by positivity
  exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
include m
theorem nS : nrm (JetTheory.boxSum (BandLiftCombination j u) (J + 1)) ^ 2 ≤ 2 * (J + 1) * w * t := by
  rw [nrm_S k f.disj (D.wo k) fun i => mean_boxSum_eq_zero (m i)]
  exact (sum_le_sum fun i _ => (nY k D hZ n i).2).trans_eq (by simp; ring)
variable {𝒮 : PrimeJetSystems A w} {𝒬 : Finset Nat.Primes} {a₀ T : ℝ} (hq : ∀ q ∈ 𝒬, 7 ≤ q.1 ∧ q.1 * q.1 ^ w ≤ β' ∧ 2 * T ≤ q.1)
include hq
theorem two {x : ℕ → A.M.F} {F} (x0 : dist (x 0) (FZ A.toLeveledPartitionPartyModel (coord β f.l)) ≤ t⁻¹) (lF : Lo dg (f.I 0) H R F)
    (dF : dist F (FZ A.toLeveledPartitionPartyModel (coord β f.l)) ≤ t⁻¹) (nF : nrm F ≤ B)
    (hm : ∀ r < j + 1, ∀ q ∈ 𝓛, ∀ h E, JetTheory.Unif E → JetTheory.pr (fun ω => E ω ≠ JetTheory.rs _ (Vz f 0) ω) ≤ (q.1 : ℝ)⁻¹ →
      om (a r) (b r) - 1 ≤ ip (FZ (A.res q) (coord β f.l)) (z1 (𝒮₁ q h).1 (a r) (b r) 1 E))
    (hx : ∀ i, ReadsInMean 𝒮 𝒬 a₀ T j (Vz f (i + 1)) (e ^ 2) (x (i + 1))) (hY : ∀ i, ReadsInMean 𝒮 𝒬 a₀ T j (Vz f (i + 1)) (e ^ 2) (BandLiftCombination j u (i + 1))) :
    PrimeAverageBound 𝒬 X fun q => nrm (A.reduceFiltration q (JetTheory.boxSum (BandLiftCombination j u) (J + 1))) ^ 2 -
      2 * ∑ i ∈ range (J + 1), ip (A.reduceFiltration q (x i)) (A.reduceFiltration q (JetTheory.boxSum (BandLiftCombination j u) (J + 1))) + (j + 1 + J * j) * o := by
  have e1 := D.e1
  have j0 := j.cast_nonneg (α := ℝ)
  have J0 := J.cast_nonneg (α := ℝ)
  have jw : (j + 1 : ℝ) ≤ w := by exact_mod_cast n.jw
  have t2 := n.t2
  have B4 : 4 ≤ B := by nlinarith [n.eB]
  have B0 : 0 ≤ B := by linarith
  have Bd : B * t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact n.Bt
  have s₁ := (abs_le_of_sq_le_sq' ((nS k D hZ n m).trans n.B2) B0).2
  have s₂ := nrm_S k f.disj (D.wo k) (fun i => mean_boxSum_eq_zero (m i)) (J + 1)
  have s₃ := fun {i z} => inner_le_inner_boxSum k f.disj (D.wo k) (fun i => mean_boxSum_eq_zero (m i)) (n := J + 1) (i := i) (z := z)
  generalize JetTheory.boxSum (BandLiftCombination j u) (J + 1) = S at *
  choose φ φ₁ φ₂ using fun i => dist_reduction_singleJetSum_le_on_average (hx i) (by linarith)
  choose ψ ψ₁ ψ₂ using fun i => dist_reduction_singleJetSum_le_on_average (hY i) (by linarith)
  have a₁ : ∑ r ∈ range (j + 1), (o - 5 - B * e) ≤ ip F S := ((sum_le_sum fun r c => by
    have c := mem_range.1 c
    have d := abs_le.1 (n.om r c)
    have wt : (J + 1) * w * t ≥ 1 * 1 * t := by gcongr <;> linarith
    linarith [D.mass k hZ c lF dF nF (Real.sqrt_le_iff.2 ⟨B0, by linarith [n.ot, n.B2]⟩) (hm r c)]).trans (JetTheory.sum_inner_le_inner_boxSum F (u 0) (j + 1))).trans
      (s₃ J.succ_pos (wo k lF le_rfl) (.inl rfl))
  have a₂ := (product_sub_product_le S F (x 0)).trans (mul_le_mul s₁ ((dist_triangle_right _ _ _).trans (add_le_add dF x0)) dist_nonneg B0)
  have a₃ := (abs_le.1 (nY k D hZ n 0).1).2
  have a₄ : ∑ i ∈ range J, (j * o - 14 * (j + 1) * (B * e)) ≤ ∑ i ∈ range J, nrm (BandLiftCombination j u (i + 1)) ^ 2 := sum_le_sum fun i _ => by
    have := (abs_le.1 (nY k D hZ n (i + 1)).1).1
    rw [show nn j (i + 1) = j from rfl] at this; linarith
  rw [show nn j 0 = j + 1 from rfl] at a₃
  rw [coneInner_comm S, coneInner_comm S] at a₂
  simp only [sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at a₁ a₃ a₄
  refine ((average_const₂ ((J + 1) * (14 * (j + 1) * (B * e)) + 2 * (j + 1) * (5 + B * e) + 4)).add
    ((primeAverageBound_sum (n := J) fun i _ => ((φ₁ i).add (ψ₁ i)).mul B0).mul zero_le_two)).mono (fun q l => ?_) (le_trans ?_ n.eX)
  · have a₅ : ∑ i ∈ range J, (nrm (BandLiftCombination j u (i + 1)) ^ 2 - B * (φ i q + ψ i q)) ≤ ∑ i ∈ range J, ip (A.reduceFiltration q (x (i + 1))) (A.reduceFiltration q S) := sum_le_sum fun i c => by
      obtain ⟨E, c₁, c₂⟩ := hat_all f (i + 1) (q.1 ^ w) q.2.two_le (hq q l).2.1 D.le
      have c₃ := Unif.one c₁ (.last _)
      have b₁ := (product_sub_product_le (A.reduceFiltration q S) _ _).trans (mul_le_mul ((Sh.red_nrm q S).trans_le s₁) ((dist_triangle_right _ _ _).trans
        (add_le_add (ψ₂ i q l (hq q l).1 _ c₃ (c₂ _)) (φ₂ i q l (hq q l).1 _ c₃ (c₂ _)))) dist_nonneg B0)
      have b₂ := (s₃ (Nat.succ_lt_succ (mem_range.1 c)) (D.wo k _) (.inr (mean_boxSum_eq_zero (m i)))).trans (Sh.inner_le_inner_reduction q _ _)
      rw [coneInner_comm (A.reduceFiltration q S), coneInner_comm (A.reduceFiltration q S)] at b₁
      rw [coneInner_self] at b₂; linarith
    rw [sum_sub_distrib] at a₅
    rw [Sh.red_nrm, s₂, sum_range_succ', sum_range_succ']
    linarith [Sh.inner_le_inner_reduction q (x 0) S]
  · have : 4 ≤ B * e := by nlinarith
    rw [sum_const, Finset.card_range, nsmul_eq_mul, show B * (e + e) = 2 * (B * e) by ring]
    generalize B * e = y at *
    nlinarith [mul_nonneg J0 j0, mul_nonneg (mul_nonneg J0 j0) (by linarith : 0 ≤ y)]
theorem last {v : A.M.F} {e₀ B₀ : ℝ} (e0 : 0 < e₀) (B0 : 0 ≤ B₀) (hB : 2 * w * t ≤ B₀ ^ 2) (ho : o = om a₀ T)
    (h₁ : PrimeAverageBound 𝒬 (e₀ ^ 2) fun q => dist (A.reduceFiltration q v) (A.reduceFiltration q (JetTheory.boxSum (BandLiftCombination j u) (J + 1))) ^ 2) {φ} (φ0 : ∀ q, 0 ≤ φ q) (h₂ : PrimeAverageBound 𝒬 (e₀ ^ 2) φ)
    (h₃ : ∀ q ∈ 𝒬, ∀ h E, JetTheory.Unif E → JetTheory.pr (fun ω => E ω ≠ JetTheory.rs _ (Vz f 0) ω) ≤ (q.1 : ℝ)⁻¹ →
      dist (projLivesOn (f.I 0) (A.reduceFiltration q v)) (z1 (𝒮 q h).1 a₀ T (j + 1) E) ^ 2 ≤ φ q) : ReadsInMean 𝒮 𝒬 a₀ T (j + 1) (Vz f 0) (X + 2 * B₀ * (e₀ + e₀)) (BandLiftCombination j u 0) := by
  obtain ⟨a₁, a₂⟩ := nY k D hZ n 0
  have a₃ := (abs_le_of_sq_le_sq' (a₂.trans hB) B0).2
  have X0 : 14 * (j + 1) * (B * e) ≤ X := by nlinarith [n.eX, mul_nonneg J.cast_nonneg ((abs_nonneg _).trans a₁), (abs_nonneg _).trans a₁]
  refine ⟨_, fun q => add_nonneg (((abs_nonneg _).trans a₁).trans X0) (by positivity),
    (average_const₂ X).add (((h₁.sq e0).add (h₂.rt e0 φ0)).mul (by positivity)), fun q l h E c d => ?_⟩
  have g := (hZ.2 _ _ _ (𝒮 q h).1 a₀ T).gram (fun _ : Unit => j + 1) (fun _ => j + 1) (fun _ => E) a₀ T (unif1 c) (fun _ => ⟨n.jw, n.jw⟩) (hq q l).2.2
  have b₁ := Real.le_sqrt_of_sq_le (h₃ q l h E c d)
  have b₂ := (inner_le_inner_boxSum k f.disj (D.wo k) (fun i => mean_boxSum_eq_zero (m i)) J.succ_pos (D.wo k 0) (.inl rfl)).trans (Sh.inner_le_inner_reduction q _ _)
  have b₃ : _ ≤ ip (projLivesOn _ _) _ := (proj_cone (cone_livesOn _).1 (cone_livesOn _).2 (A.reduceFiltration q v)).2.2.1 _
    (Sh.red_on q (k.lo_on _ _ _ _ (D.wo k 0).exists.choose_spec))
  rw [← Sh.red_nrm q] at a₃
  have b₄ := (product_sub_product_le _ _ _).trans (mul_le_mul a₃ b₁ dist_nonneg B0)
  have b₅ := (product_sub_product_le _ _ _).trans (mul_le_mul a₃ (dist_comm (A.reduceFiltration q (JetTheory.boxSum (BandLiftCombination j u) (J + 1))) (A.reduceFiltration q v)).le dist_nonneg B0)
  simp only [coneInner_self, max_self, min_self, univ_unique, sum_singleton, ← ho] at g b₂
  rw [coneInner_comm, coneInner_comm (projLivesOn _ _)] at b₃
  rw [dist_sq_eq, Sh.red_nrm, show nrm (z1 (𝒮 q h).1 a₀ T (j + 1) E) ^ 2 = nn j 0 * o from g]
  linarith [(abs_le.1 a₁).1]
end Gh

end JetModuleSystems.U
