import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetInduction.BoxSums
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.Centering


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables
namespace G
section
variable {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {𝒥 : Jets W w (1 / 8) (AbuttingWindows p)} {a b : ℝ} {d j N : ℕ} [NeZero N]
theorem dist_mean_coeffJetSum_sq_le (Z : ZtLaws 𝒥 a b) {E : NameSampleSpace → Fin (d + 1) ⊕ Fin N × Fin d → ZMod (p ^ w)} (u : JetTheory.Unif E) (hj : j ≤ w) (hb : 2 * b ≤ p) (v : ZMod (p ^ w))
    {U : Fin N → NameSampleSpace → Fin (d + 1) → ZMod (p ^ w)} (hU : ∀ r ω, U r ω = tm _ v *ᵥ ((fun α => E ω (.inl α)) + sf v fun i => E ω (.inr (r, i)))) :
    (∀ r, JetTheory.Unif (U r)) ∧ dist (sN (fun r => boxJetSum 𝒥 a b j (U (Fin.ofNat _ r))) N) (z1 𝒥 a b j fun ω => (tm _ v *ᵥ fun α => E ω (.inl α)) 0) ^ 2 ≤
      w ^ 2 * Real.log p / N := by
  let f : (Fin (d + 1) ⊕ Fin N × Fin d → ZMod (p ^ w)) →+ Option (Fin N × Fin d) → ZMod (p ^ w) :=
    AddMonoidHom.mk' (fun x o => o.elim ((tm _ v *ᵥ fun α => x (.inl α)) 0) fun y => (tm _ v *ᵥ fun α => x (.inl α)) y.2.succ + (tm _ v *ᵥ fun i => x (.inr (y.1, i))) y.2)
      fun x y => funext fun o => by cases o <;> simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib, add_add_add_comm]
  have uF : JetTheory.Unif fun ω o => f (E ω) o := unif_hom u f fun c => by
    obtain ⟨x, hx⟩ := (taylorShift_mulVec_bijective (k := d + 1) v).2 (Fin.cons (c none) 0)
    choose y hy using fun r => (taylorShift_mulVec_bijective v).2 fun i => c (some (r, i))
    exact ⟨Sum.elim x fun z => y z.1 z.2, funext fun o => by cases o <;> simp [f, hx, hy]⟩
  let e : Fin N → Fin (d + 1) ↪ Option (Fin N × Fin d) := fun r => ⟨Fin.cons none fun i => some (r, i),
    Fin.cons_injective_iff.2 ⟨by simp, fun _ _ h => by simpa using h⟩⟩
  have k : ∀ r ω α, U r ω α = f (E ω) (e r α) := fun r ω α => by
    rw [hU, mulVec_add, taylorShift_mulVec_linearFactor]; refine Fin.cases ?_ (fun _ => ?_) α <;> simp [e, f]
  have uU : ∀ r, JetTheory.Unif (U r) := fun r => by
    rw [show U r = _ from funext₂ (k r)]
    exact unif_hom uF (AddMonoidHom.mk' (· ∘ e r) fun _ _ => rfl) (e r).injective.surjective_comp_right
  let D : Fin N → Option (Fin N × Fin d) → ℕ := fun r o => o.elim j fun y => if y.1 = r then j - (y.2 + 1) else 0
  have hD : ∀ r o, D r o ≤ w := fun r o => by cases o <;> simp only [D, Option.elim] <;> (try split_ifs) <;> omega
  have eq : ∀ r, boxJetSum 𝒥 a b j (U r) = zt 𝒥 a b (D r) fun o ω => f (E ω) o := fun r => by
    refine Eq.symm ((Z.sub (e r) _ _ (ui uF) ?_).trans (congrArg₂ _ (funext fun α => ?_) (funext₂ fun α ω => (k r ω α).symm)))
    · rintro (_ | ⟨r', i⟩) h
      exacts [⟨0, rfl⟩, ⟨i.succ, by rw [by_contra fun n : r' ≠ r => h (if_neg n)]; rfl⟩]
    · refine Fin.cases ?_ (fun _ => ?_) α <;> simp [e, D]
  obtain ⟨𝒦, F, m, -⟩ := Z.flat (fun o ω => f (E ω) o) (ui uF)
  refine ⟨uU, ?_⟩
  rw [show (fun ω => (tm _ v *ᵥ fun α => E ω (.inl α)) 0) = (fun o ω => f (E ω) o) none from rfl, z1_eq Z (ui uF)]
  have g := fun d d' h => Z.gram d d' (fun o ω => f (E ω) o) a b (ui uF) h hb
  refine mean_le F (fun r => eq _ ▸ m _ _ _) (NeZero.pos N) (m _ _ _) (fun r _ => ⟨?_, ?_⟩) fun r l r' l' n => ?_
  · rw [eq, g _ _ fun o => ⟨by split_ifs <;> omega, hD _ o⟩, g _ _ fun o => by split_ifs <;> omega]; simp [D]
  · rw [coneInner_self]
    refine (Z.nrm_le _ _ (ui (uU _))).1.trans (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg p))
    rw [← Finset.sum_range (fun i => j - i)]
    have : ∑ i ∈ Finset.range (d + 1), (j - i) ≤ ∑ i ∈ Finset.range w, (j - i) :=
      Finset.sum_le_sum_of_ne_zero fun i _ n => Finset.mem_range.2 (by omega)
    exact_mod_cast this.trans ((Finset.sum_le_card_nsmul _ _ w fun _ _ => by omega).trans_eq (by simp [sq]))
  · have n' : Fin.ofNat N r ≠ Fin.ofNat N r' := fun e => n (by simpa [Nat.mod_eq_of_lt, l, l'] using congrArg Fin.val e)
    rw [eq, eq, g _ _ fun o => ⟨hD _ o, hD _ o⟩, g _ _ fun o => by split_ifs <;> omega, Fintype.sum_option, Fintype.sum_option,
      Finset.sum_eq_zero fun y _ => by simp only [D, Option.elim]; split_ifs with h h' <;> first | exact absurd (h.symm.trans h') n' | simp]
    simp [D]
end

section
variable {ι : Type} [Fintype ι] {f g : ι → ℝ} {ε ε' : ℝ}
def L2 (f : ι → ℝ) (ε : ℝ) : Prop := 0 ≤ ε ∧ ∑ q, f q ^ 2 ≤ ε ^ 2 * card ι
theorem L2.add (h : L2 f ε) (h' : L2 g ε') : L2 (fun q => f q + g q) (ε + ε') := ⟨add_nonneg h.1 h'.1, by
  have := h.1; have := h'.1
  have k := (abs_le_of_sq_le_sq' (b := ε * ε' * card ι) ((Finset.sum_mul_sq_le_sq_mul_sq _ f g).trans
    ((mul_le_mul h.2 h'.2 (by positivity) (by positivity)).trans_eq (by ring))) (by positivity)).2
  simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; nlinarith [h.2, h'.2]⟩
theorem L2.const (h : 0 ≤ ε) : L2 (fun _ : ι => ε) ε := ⟨h, by simp [mul_comm]⟩
theorem L2.mono (h : L2 g ε) (l : ε ≤ ε') (k : ∀ q, 0 ≤ f q ∧ f q ≤ g q) : L2 f ε' := ⟨h.1.trans l,
  (Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (k q).1 (k q).2 2).trans (h.2.trans (by have := h.1; gcongr))⟩
theorem L2.sum {f : ℕ → ι → ℝ} {ε : ℕ → ℝ} : ∀ N, (∀ i < N, L2 (f i) (ε i)) → L2 (fun q => ∑ i ∈ Finset.range N, f i q) (∑ i ∈ Finset.range N, ε i)
  | 0, _ => L2.const le_rfl
  | N + 1, h => by simp only [Finset.sum_range_succ]; exact (L2.sum N fun i l => h i (by omega)).add (h N (by omega))
theorem pick [Nonempty ι] {A B K : ℝ} (A0 : 0 < A) (B0 : 0 < B) (K0 : 0 < K) (f0 : ∀ s, 0 ≤ f s) (g0 : ∀ s, 0 ≤ g s) (a : ∑ s, f s ≤ A * card ι)
    (b : ∑ s, g s ≤ B * card ι) : ∃ s, f s ≤ (1 + K⁻¹) * A ∧ g s ≤ (K + 1) * B := by
  obtain ⟨s, -, h⟩ := Finset.exists_le_of_sum_le (f := fun s => K * B * f s + A * g s) (g := fun _ => (K + 1) * A * B) Finset.univ_nonempty (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left a (by positivity)) (mul_le_mul_of_nonneg_left b A0.le)).trans_eq ?_
    rw [Finset.card_univ]; ring)
  refine ⟨s, le_of_mul_le_mul_left ?_ (mul_pos K0 B0), le_of_mul_le_mul_left ?_ A0⟩
  · rw [show K * B * ((1 + K⁻¹) * A) = (K + 1) * A * B by field_simp]; linarith [mul_nonneg A0.le (g0 s)]
  · linarith [mul_nonneg (mul_pos K0 B0).le (f0 s)]
end

variable {A : Arith} {dg : Degree A} {C w : ℕ} {𝒬 : Finset Nat.Primes} {I : Finset Name} {H S ε : ℝ}
theorem mk_l2 (h7 : ∀ q : 𝒬, 7 ≤ q.1.1) {f : Nat.Primes → ℝ} (m : HasTotalWeightAtMost H fun q => f q ^ 2) (l : H ≤ 𝒬.card) : L2 (fun q : 𝒬 => f q) 1 := ⟨zero_le_one, by
  rw [card_coe, one_pow, one_mul]
  refine le_trans ?_ ((m 𝒬).trans l)
  rw [← Finset.sum_coe_sort 𝒬]
  refine Finset.sum_le_sum fun q _ => le_mul_of_one_le_left (sq_nonneg _) ?_
  have : (7 : ℝ) ≤ q.1.1 := by exact_mod_cast h7 q
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]⟩
theorem isLowFamily_mono {ι : Type} [Fintype ι] [Nonempty ι] {x : IndexedFiltrationSpace _ ι} {H'} (h : IsLowFamily dg I H S x) (l : H ≤ H') : IsLowFamily dg I H' S x :=
  ⟨h.1, h.2.1, fun c => ⟨(h.2.2 c).1, (h.2.2 c).2.trans (by gcongr)⟩⟩
theorem grade (T : BasicLawsStatement) (k : HeightReductionLaws dg C) (h7 : ∀ q : 𝒬, 7 ≤ q.1.1) [Nonempty 𝒬] {n : ℕ} {t₀ t₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} {K : ℝ} (K0 : 0 < K)
    (S2 : 2 ≤ S) (CS : C ≤ S) (KS : K + 1 ≤ S) (H1 : 1 ≤ H) (nH : Real.log (n + 1) ^ 2 ≤ H) (e₀ : Ent H t₀) (e₁ : Ent H t₁) (hc : S ^ (C + 3) * H ≤ 𝒬.card)
    (b : ∀ q : 𝒬, Bij (intCastMatrix₂ (Kbar q) t₀) ∧ Bij (intCastMatrix₂ (Kbar q) t₁)) {x : A.M.F} (l : Lo dg I H S x) {g : Fin (n + 1) → Ren} (r : ∀ s, Renaming (g s).1 I)
    {z z' : ∀ q : 𝒬, Fin (n + 1) → (A.res q).M.F} {α : 𝒬 → ℝ} (hα : L2 α ε) (a : ∀ (q : 𝒬) s, dist (g s • A.reduceFiltration q x) (z q s) ≤ α q)
    (c : ∀ q : 𝒬, dist (op (intCastMatrix₂ (Kbar q) t₁ * (intCastMatrix₂ (Kbar q) t₀)⁻¹) (ds (z q))) (ds (z' q)) ≤ 3) :
    ∃ s y, Lo dg I (S ^ (C + 3) * H) S y ∧ L2 (fun q : 𝒬 => dist (A.reduceFiltration q y) (z' q s)) ((1 + K⁻¹) * (ε + 4)) := by
  obtain ⟨q₀⟩ := ‹Nonempty 𝒬›
  have b₀ := (k.rd_op _ _ (b q₀).1).1
  have S1 : 1 ≤ S := by linarith
  have up : ∀ {H : ℝ}, 1 ≤ H → H ≤ S * H ∧ C * H ≤ S * H := fun h => ⟨le_mul_of_one_le_left (by linarith) S1, by gcongr⟩
  have n1 : Real.log (card (Fin (n + 1))) ^ 2 ≤ H := by simpa using nH
  have n2 : Real.log (card (Fin (n + 1))) ≤ H := by nlinarith
  have iv : ∀ {K : Type} [Field K] {t : Matrix (Fin (n + 1)) (Fin (n + 1)) K}, Bij t → Bij t⁻¹ ∧ IsUnit t.det := fun h =>
    ⟨bij_u.2 (isUnit_nonsing_inv_iff.2 (bij_u.1 h)), (isUnit_iff_isUnit_det _).1 (bij_u.1 h)⟩
  set X := op (intCastMatrix₂ ℚ t₀)⁻¹ (ds fun s => g s • x) with hX
  have e : op (intCastMatrix₂ ℚ t₀) X = ds fun s => g s • x := by rw [hX, ← (T _ _).op_mul _ _ b₀ (iv b₀).1, mul_nonsing_inv _ (iv b₀).2, (T _ _).op_one]
  have l₁ := isLowFamily_mono ((k.lo_op I H S t₀ X n2 H1 e₀ b₀).2 (e ▸ k.low_directSum I H S g x r l)) (up H1).2
  have H2 := H1.trans (up H1).1
  have l₂ := isLowFamily_mono ((k.lo_op I _ S t₁ X (n2.trans (up H1).1) H2 (fun a b => (e₁ a b).trans (Real.exp_le_exp.2 (up H1).1)) (k.rd_op _ _ (b q₀).2).1).1 l₁) (up H2).2
  obtain ⟨⟨h, s, hl⟩, m⟩ := k.lo_gr I _ S _ S2 ((n1.trans (up H1).1).trans (up H2).1) (H2.trans (up H2).1) l₂
  have eH : S ^ (C + 3) * H = S * (S ^ C * (S * (S * H))) := by ring
  have P : 0 < S ^ C * (S * (S * H)) := by positivity
  have L := ((mk_l2 h7 m ((le_mul_of_one_le_left P.le S1).trans (eH ▸ hc))).add (hα.add (L2.const zero_le_three))).mono
    (f := fun q : 𝒬 => dist (ds fun s => A.reduceFiltration q (gr (op (intCastMatrix₂ ℚ t₁) X) s)) (ds (z' q))) (ε' := ε + 4) (by linarith) fun q => ⟨dist_nonneg, by
      refine (dist_triangle _ _ _).trans (add_le_add_right ?_ _)
      have B := bij_u.2 ((bij_u.1 (b q).2).mul (bij_u.1 (iv (b q).1).1))
      have : rd q (op (intCastMatrix₂ ℚ t₁) X) = op (intCastMatrix₂ (Kbar q) t₁ * (intCastMatrix₂ (Kbar q) t₀)⁻¹) (ds fun s => g s • A.reduceFiltration q x) := by
        simp only [← k.red_rn]
        rw [← k.reduction_directSum₂, ← e, (k.rd_op _ _ (b q).1).2, (k.rd_op _ _ (b q).2).2, ← (T _ _).op_mul _ _ B (b q).1, nonsing_inv_mul_cancel_right _ _ (iv (b q).1).2]
      conv_lhs => rw [← (T _ _).graded_directSum (z' q)]
      refine ((T _ _).gr_lip _ _).1.trans ((dist_triangle _ _ _).trans (add_le_add ?_ (c q)))
      rw [this, ((T _ _).op_iso _ B).1.dist_eq]; exact (T _ _).ds_le _ _ _ (a q)⟩
  have ε0 := hα.1
  have c0 : (0 : ℝ) < card 𝒬 := Nat.cast_pos.2 card_pos
  obtain ⟨s, s₁, s₂⟩ := pick (f := fun s => ∑ q : 𝒬, dist (A.reduceFiltration q (gr (op (intCastMatrix₂ ℚ t₁) X) s)) (z' q s) ^ 2) (A := (ε + 4) ^ 2 * card 𝒬) (by positivity) P K0
    (fun _ => by positivity) (fun s => (hl s).1) (by
      have := L.2
      simp only [(T _ _).dist_sq_directSum, ← Finset.sum_div] at this
      rw [Finset.sum_comm]; exact (div_le_iff₀ (Nat.cast_pos.2 card_pos)).1 this) s
  refine ⟨s, _, k.lo_mono _ _ _ _ _ _ _ le_rfl (s₂.trans (eH ▸ by gcongr)) le_rfl (hl s).2, by positivity, s₁.trans ?_⟩
  rw [mul_pow, mul_assoc]
  have := inv_pos.2 K0
  gcongr; nlinarith
theorem sum (k : HeightReductionLaws dg C) (h7 : ∀ q : 𝒬, 7 ≤ q.1.1) {N : ℕ} {y : ℕ → A.M.F} (S2 : 2 ≤ S) (NS : N ≤ S) (H1 : 1 ≤ H) (l : ∀ i < N, Lo dg I H S (y i))
    (hc : S ^ (C * N) * H ≤ 𝒬.card) : ∃ x, Lo dg I (S ^ (C * N) * H) (S ^ C) x ∧
      L2 (fun q : 𝒬 => dist (A.reduceFiltration q x) (JetTheory.boxSum (fun i => A.reduceFiltration q (y i)) N)) 2 := by
  obtain ⟨x, a, -, -, f, m, b⟩ := k.lo_sum I H S N y S2 NS H1 l
  exact ⟨x, a, ((L2.const (ε := S⁻¹) (by positivity)).add (mk_l2 h7 m hc)).mono (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ S)]) fun q => ⟨dist_nonneg, b q⟩⟩
theorem norm (k : HeightReductionLaws dg C) {x : A.M.F} (l : Lo dg I H S x) {r : ℝ≥0} (r3 : 3 ≤ r) : ∃ y, Lo dg I H (r ^ 3) y ∧ y.mean = 0 ∧
    ∀ q z, z.mean = 0 → dist (A.reduceFiltration q y) z ≤ 1 + dist (A.reduceFiltration q x) z + dist z (z.clip r) := by
  obtain ⟨y, -, -, a, b⟩ := k.lo_norm I H S r x r3 l
  refine ⟨y.ctr, b, Fil.mean_centered (L := A.M.Sub Unit) A.mass y, fun q z m => ?_⟩
  have e : A.reduceFiltration q y.ctr = (A.reduceFiltration q y).ctr := by
    rw [Fil.ctr, Fil.ctr, show (A.reduceFiltration q y).mean = y.mean by rw [Fil.mean, Fil.mean, Arith.reduceFiltration, Fil.law_mapVal]]; rfl
  have c := Fil.dist_centered_le₂ (L := (A.res q).M.Sub Unit) (A.res q).mass (A.reduceFiltration q y) z
  rw [show z.ctr = z by rw [Fil.ctr, m, neg_zero, Fil.addConst_zero], ← e] at c
  have c₁ : dist (A.reduceFiltration q y) (A.reduceFiltration q (x.clip r)) ≤ _ := ((Fil.mapVal_lip (A.red q) (A.reduction_length q) (A.red_top_unit q)).dist_le_mul y _).trans_eq (one_mul _)
  rw [show A.reduceFiltration q (x.clip r) = (A.reduceFiltration q x).clip r from Fil.mapVal_clip_comm _ _ _ _ _] at c₁
  have c₂ := ((Fil.lipschitzWith_one_clip r).dist_le_mul (A.reduceFiltration q x) z).trans_eq (one_mul _)
  have c₃ := dist_triangle4 (A.reduceFiltration q y) ((A.reduceFiltration q x).clip r) (z.clip r) z
  have : (3 : ℝ) ≤ r := r3
  linarith [dist_comm z (z.clip r), inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ r)]
end G

end JetModuleSystems.U
