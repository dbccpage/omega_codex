import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.GhostLifts.Averages


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Gh
open Finset
variable {A : Arith} {dg : Degree A} {C : ℕ}
structure BandLiftData (dg : Degree A) (C : ℕ) (𝒮 : PrimeJetSystems A 1) (𝓛 : Finset Nat.Primes) {β β' : ℕ} (f : CompanionConfiguration β β') (j J : ℕ) (a b : ℕ → ℝ) (H R e : ℝ)
    (u : ℕ → ℕ → A.M.F) : Prop where
  lo : ∀ i, ∀ r < nn j i, Lo dg (f.I i) H R (u i r) ∧ ReadsInMean 𝒮 𝓛 (a r) (b r) 1 (Vz f i) (e ^ 2) (u i r)
  pr : ∀ q ∈ 𝓛, 7 ≤ q.1 ∧ q.1 * q.1 ^ 1 ≤ β' ∧ ∀ r < j + 1, 2 * b r ≤ q.1
  le : β' ≤ β
  dis : ∀ r r', r < r' → b r ≤ a r'
  e1 : 1 ≤ e
  H1 : 1 ≤ H
  R2 : 2 ≤ R
  jR : (j + 1 : ℕ) ≤ R
  JR : (J + 1 : ℕ) ≤ R
  card : ((R ^ C) ^ C) ^ C * (C * ((R ^ C) ^ (C * (J + 1)) * (R ^ (C * (j + 1)) * H))) ≤ 𝓛.card
def BandLiftCombination (j : ℕ) (u : ℕ → ℕ → A.M.F) (i : ℕ) : A.M.F := JetTheory.boxSum (u i) (nn j i)
theorem nn_le (j i) : nn j i ≤ j + 1 := by unfold nn; split_ifs <;> omega
variable (k : HeightReductionLaws dg C) {𝒮 : PrimeJetSystems A 1} {𝓛 : Finset Nat.Primes} {β β' : ℕ} {f : CompanionConfiguration β β'} {j J : ℕ} {a b : ℕ → ℝ} {H R e : ℝ} {u : ℕ → ℕ → A.M.F}
  (D : BandLiftData dg C 𝒮 𝓛 f j J a b H R e u)
include k D
theorem BandLiftData.num : R ≤ R ^ C ∧ R ≤ (R ^ C) ^ C ∧ H ≤ R ^ C * H ∧ R ^ C * H ≤ R ^ (C * (j + 1)) * H ∧
    R ^ (C * (j + 1)) * H ≤ (R ^ C) ^ (C * (J + 1)) * (R ^ (C * (j + 1)) * H) ∧ (R ^ C) ^ (C * (J + 1)) * (R ^ (C * (j + 1)) * H) ≤ 𝓛.card ∧ 𝓛.Nonempty := by
  have C1 := one_le k
  have R1 : 1 ≤ R := by linarith [D.R2]
  have H0 : 0 < H := by linarith [D.H1]
  have p := fun n => one_le_pow₀ (n := n) R1
  have a₁ := le_self_pow₀ R1 (n := C) (by omega)
  have a₂ : (R ^ C) ^ (C * (J + 1)) * (R ^ (C * (j + 1)) * H) ≤ 𝓛.card := ((le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 C1)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ (p _))))).trans D.card
  exact ⟨a₁, a₁.trans (le_self_pow₀ (p _) (by omega)), le_mul_of_one_le_left H0.le (p _),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ R1 (Nat.le_mul_of_pos_right _ j.succ_pos)) H0.le,
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (p _)), a₂, card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) a₂))⟩
theorem BandLiftData.sum {I N y} {H' R' : ℝ} (R2 : 2 ≤ R') (NR : (N : ℕ) ≤ R') (H1 : 1 ≤ H') (l : ∀ i < N, Lo dg I H' R' (y i)) {H₂} (h : R' ^ (C * N) * H' ≤ H₂) (h' : H₂ ≤ 𝓛.card) :
    ∃ x g, Lo dg I H₂ (R' ^ C) x ∧ dist x (JetTheory.boxSum y N) ≤ 1 ∧ PrimeAverageBound 𝓛 (1 + 1) g ∧
      ∀ q, dist (A.reduceFiltration q x) (JetTheory.boxSum (fun i => A.reduceFiltration q (y i)) N) ≤ g q := by
  obtain ⟨x, a, -, c, g, m, d⟩ := k.lo_sum I H' R' N y R2 NR H1 l
  have i : R'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact ⟨x, _, k.lo_mono _ _ _ _ _ _ _ le_rfl h le_rfl a, c.trans i,
    (average_const₂ 1).add ((average_le_one_of_le_card m (fun _ => sq_nonneg _) (fun q l => (D.pr q l).1) (h.trans h')).sq one_pos), fun q => (d q).trans (by linarith)⟩
theorem BandLiftData.inner : ∃ (x : ℕ → A.M.F) (g : ℕ → Nat.Primes → ℝ) (φ : ℕ → ℕ → Nat.Primes → ℝ), ∀ i, (Lo dg (f.I i) (R ^ (C * (j + 1)) * H) (R ^ C) (x i) ∧
    dist (x i) (BandLiftCombination j u i) ≤ 1 ∧ PrimeAverageBound 𝓛 (1 + 1) (g i) ∧ ∀ q, dist (A.reduceFiltration q (x i)) (JetTheory.boxSum (fun r => A.reduceFiltration q (u i r)) (nn j i)) ≤ g i q) ∧
    ∀ r < nn j i, PrimeAverageBound 𝓛 e (φ i r) ∧ ∀ q ∈ 𝓛, ∀ h E, JetTheory.Unif E → JetTheory.pr (fun ω => E ω ≠ JetTheory.rs _ (Vz f i) ω) ≤ (q.1 : ℝ)⁻¹ →
      dist (A.reduceFiltration q (u i r)) (z1 (𝒮 q h).1 (a r) (b r) 1 E) ≤ φ i r q := by
  obtain ⟨-, -, -, -, n₁, n₂, -⟩ := D.num k
  choose x g h using fun i => D.sum k D.R2 ((Nat.cast_le.2 (nn_le j i)).trans D.jR) D.H1 (fun r l => (D.lo i r l).1) (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [D.R2]) (Nat.mul_le_mul_left C (nn_le j i))) (by linarith [D.H1])) (n₁.trans n₂)
  choose! φ h' using fun i r (l : r < nn j i) => dist_reduction_singleJetSum_le_on_average (D.lo i r l).2 (by linarith [D.e1])
  exact ⟨x, g, φ, fun i => ⟨h i, h' i⟩⟩
omit k in
theorem BandLiftData.hat {q} (l : q ∈ 𝓛) (i) : ∃ E : NameSampleSpace → ZMod (q.1 ^ 1), JetTheory.Unif E ∧ JetTheory.pr (fun ω => E ω ≠ JetTheory.rs _ (Vz f i) ω) ≤ (q.1 : ℝ)⁻¹ :=
  let ⟨E, c, d⟩ := hat_all f i (q.1 ^ 1) q.2.two_le (D.pr q l).2.1 D.le; ⟨_, Unif.one c (.last i), d _⟩
variable (hZ : JetSumStatement)
include hZ
theorem BandLiftData.nrm (i) : |nrm (BandLiftCombination j u i) - √(∑ r ∈ range (nn j i), om (a r) (b r))| ≤ 3 + (j + 1) * e := by
  obtain ⟨x, g, φ, h⟩ := D.inner k
  obtain ⟨⟨-, a₁, a₂, a₃⟩, a₄⟩ := h i
  refine ((((average_const₂ 1).add a₂).add (primeAverageBound_sum fun r l => (a₄ r l).1)).le (D.num k).2.2.2.2.2.2 fun q l => ?_).trans ?_
  · obtain ⟨E, c, d⟩ := D.hat l i
    have h7 := (D.pr q l).1
    rw [← norm_boxSum_singleJetSum_sq (hZ.2 _ _ _ (𝒮 q h7).1) le_rfl (fun r m => (D.pr q l).2.2 r (m.trans_le (nn_le j i))) D.dis c, Real.sqrt_sq (nrm_nonneg _), ← Sh.red_nrm q]
    exact (abs_dist_sub_le _ _ _).trans ((dist_triangle4 _ _ _ _).trans (add_le_add_three ((Sh.red_lip q _ _).trans (dist_comm (x i) _ ▸ a₁)) (a₃ q)
      (lipschitz_dist_boxSum_le_sum _ _ _ fun r m => (a₄ r m).2 q l h7 E c d)))
  · have : (nn j i : ℝ) ≤ j + 1 := by exact_mod_cast nn_le j i
    rw [sum_const, Finset.card_range, nsmul_eq_mul]; nlinarith [D.e1]
theorem BandLiftData.mass {F : A.M.F} {B d : ℝ} {r} (lr : r < j + 1) (lF : Lo dg (f.I 0) H R F) (dF : dist F (FZ A.toLeveledPartitionPartyModel (coord β f.l)) ≤ d) (nF : HCone.nrm F ≤ B)
    (o : √(om (a r) (b r)) ≤ B) (hm : ∀ q ∈ 𝓛, ∀ h E, JetTheory.Unif E → JetTheory.pr (fun ω => E ω ≠ JetTheory.rs _ (Vz f 0) ω) ≤ (q.1 : ℝ)⁻¹ →
      om (a r) (b r) - 1 ≤ ip (FZ (A.res q) (coord β f.l)) (z1 (𝒮 q h).1 (a r) (b r) 1 E)) : om (a r) (b r) - 2 - B * d - B * e ≤ ip F (u 0 r) := by
  obtain ⟨-, -, -, n₀, n₁, n₂, n₃⟩ := D.num k
  obtain ⟨φ, a₁, a₂⟩ := dist_reduction_singleJetSum_le_on_average (D.lo 0 r lr).2 (by linarith [D.e1])
  have B0 := (nrm_nonneg _).trans nF
  have p := fun q => sub_nonneg.2 (pow_le_pow_left₀ dist_nonneg (Sh.red_lip q F (u 0 r)) 2)
  have := ((average_le_one_of_le_card (k.lo_box _ _ _ _ _ D.R2 D.H1 lF (D.lo 0 r lr).1).2.2 p (fun q l => (D.pr q l).1) ((n₀.trans n₁).trans n₂)).add (a₁.mul B0)).le n₃
    (e' := om (a r) (b r) - 1 - B * d - ip F (u 0 r)) fun q l => by
      obtain ⟨E, c, m⟩ := D.hat l 0
      have h7 := (D.pr q l).1
      have n := norm_boxSum_singleJetSum_sq (hZ.2 _ _ _ (𝒮 q h7).1) (a := fun i => a (r + i)) (b := fun i => b (r + i)) (n := 1) le_rfl (fun i m => (D.pr q l).2.2 _ (by omega))
        (fun _ _ m => D.dis _ _ (by omega)) c
      simp only [JetTheory.boxSum, zero_box, add_zero, sum_range_one] at n
      rw [← n, Real.sqrt_sq (nrm_nonneg _)] at o
      have b₁ := hm q l h7 E c m
      have b₂ := a₂ q l h7 E c m
      rw [← reduction_varFiltration q ⟨_, Vars.dependsOn_coord _ _⟩] at b₁
      generalize z1 (𝒮 q h7).1 (a r) (b r) 1 E = z at *
      have b₃ := (product_sub_product_le z _ _).trans (mul_le_mul o ((Sh.red_lip q _ F).trans (dist_comm F _ ▸ dF)) dist_nonneg B0)
      have b₄ := (product_sub_product_le _ z _).trans (mul_le_mul ((Sh.red_nrm q F).trans_le nF) (dist_comm z _ ▸ b₂) dist_nonneg B0)
      have b₅ := p q
      rw [dist_sq_eq, dist_sq_eq, Sh.red_nrm, Sh.red_nrm] at b₅ ⊢
      rw [coneInner_comm z, coneInner_comm z] at b₃
      linarith
  linarith
theorem BandLiftData.dv (hT : BasicLawsStatement) {q : Nat.Primes} {l ν p i n : ℕ} {μ ε ρ : ℝ} (iJ : i < J) (νq : ν < q.1) (νp : ν < p)
    (hH : ((ν + 1) * q.1 ^ l : ℕ) * (1 + Real.log (2 * p)) ≤ H) (hμ : (p + ν : ℕ) * β' / β ≤ μ) (c1 : ε + ρ * √(n / ((ν + 1) * q.1 ^ l : ℕ)) ≤ 1)
    (hP : ∀ P ∈ 𝓛, ν < P.1 ∧ (P.1 : ℝ)⁻¹ ≤ μ ∧ 16 * (2 * √(4 * μ) + 4 * μ * (1 : ℕ) * Real.log P.1) ≤ 1 ^ 2 ∧ ∀ h E E', JetTheory.Unif (pair E E') →
      Vb.Cv1 (fun s => zt (𝒮 P h).1 (a j) (b j) ![1, 1 - 1] ![fun ω => E ω + s * E' ω, E']) n (q.1 ^ l) ε ρ) :
    dv ν p (f.B i).g (A.reduceFiltration q (JetTheory.boxSum (BandLiftCombination j u) (J + 1))) ≤ 20 * (J + 1) * (j + 1) * e := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := D.num k
  obtain ⟨x, g, φ, h⟩ := D.inner k
  have sub : ∀ i ≤ J, f.I i ⊆ f.all J := fun i l => subset_biUnion_of_mem f.I (mem_range_succ_iff.2 l)
  obtain ⟨S, g', s₁, s₂, s₃, s₄⟩ := D.sum k (D.R2.trans n₁) (D.JR.trans n₁) (D.H1.trans (n₃.trans n₄))
    (fun i l => k.lo_mono _ _ _ _ _ _ _ (sub i (by omega)) le_rfl le_rfl (h i).1.1) le_rfl n₆
  obtain ⟨ψ, p₁, p₂, p₃⟩ := interpDist_le_reduction_add_sqrt hT k (g := (f.B i).g) (fun s => ((f.B i).ren s).mono
    (insert_subset (sub 0 J.zero_le (f.lX i ▸ f.mem₀)) (singleton_subset_iff.2 (sub _ iJ (f.mem i))))) s₁ (D.R2.trans n₂) νp (one_le k) (hH.trans ((n₃.trans n₄).trans n₅))
  have c := (dist_triangle _ _ _).trans (add_le_add s₂ (lipschitz_dist_boxSum_le_sum _ _ _ fun i _ => (h i).1.2.1))
  rw [interpDist_frobenius (hT _ _) (nzP νq) q.1 l]
  simp only [← Sh.red_g]
  refine (interpDist_reduction_le hT k νq _).trans ((lipschitz_interpDist_le_add_two_mul (hT _ _) nzQ (z' := fun s => (f.B i).g s • S) fun s _ => ((_root_.dist_smul _ _ _).trans (dist_comm _ _)).trans_le c).trans ?_)
  have := (((average_const₂ 1).add (((s₃.add (primeAverageBound_sum (n := J + 1) fun i _ => (h i).1.2.2.1)).add (primeAverageBound_sum (n := J + 1) fun i _ =>
    primeAverageBound_sum fun r l => ((h i).2 r l).1.add (average_const₂ 1))).mul zero_le_two)).add ((average_le_one_of_le_card p₂ p₁ (fun q l => (D.pr q l).1) D.card).rt one_pos p₁)).le n₇ fun P m => by
      obtain ⟨b₁, b₂, b₃, b₄⟩ := hP P m
      obtain ⟨h7, b₅, -⟩ := D.pr P m
      obtain ⟨E, d₁, d₂⟩ := hat_all f J (P.1 ^ 1) P.2.two_le b₅ D.le (I := @Pi.instFintype _ _ (fun _ _ => propDecidable _) _ _)
      have v : ∀ i ≤ J, (Fin.ofNat (J + 1) i).1 = i := fun i l => Nat.mod_eq_of_lt (by omega)
      refine (p₃ P b₁).trans (add_le_add_left ((atP (hZ.2 _ _ _ (𝒮 P h7).1) (α := Fin.ofNat (J + 1)) (V := Vz f) (fun γ => ⟨γ, Nat.le_of_lt_succ γ.2, by simp⟩)
        (fun i a r c e => (v i a).symm.trans ((congrArg _ e).trans (v r c))) (hT _ _) (nzP b₁) iJ d₁ (fun _ => loc_iv _ _)
        (fun i l => le_trans (by simpa only [v i l] using d₂ (Fin.ofNat (J + 1) i)) b₂)
        (fun s l i _ => (wrap f (le_trans (by nlinarith) b₅) D.le _ s i).trans (le_trans (by gcongr) hμ)) zero_le_one b₃
        (fun i l r c => ((h i).2 r c).2 P m h7 _ (Unif.one (by convert d₁) _) (by simpa only [v i l] using d₂ (Fin.ofNat (J + 1) i)))
        ((dist_triangle _ _ _).trans (add_le_add (s₄ P) (lipschitz_dist_boxSum_le_sum _ _ _ fun i _ => (h i).1.2.2.2 P))) (b₄ h7)).trans (add_le_add_left c1 _)) _)
  have e1 := D.e1
  have t : ∑ i ∈ range (J + 1), ∑ r ∈ range (nn j i), (e + 1) ≤ ∑ i ∈ range (J + 1), (j + 1) * (2 * e) := sum_le_sum fun i _ => by
    rw [sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul (by exact_mod_cast nn_le j i) (by linarith) (by linarith) (by positivity)
  simp only [sum_const (s := range (J + 1)), Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this t ⊢
  have J0 := J.cast_nonneg (α := ℝ)
  have : 1 ≤ (j + 1) * e := one_le_mul_of_one_le_of_one_le (by simp) e1
  nlinarith
end Gh

end JetModuleSystems.U
