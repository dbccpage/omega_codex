import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.CoefficientSubrings
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.Monomials
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem normalFormsFromLogarithms_of (hN1 : N1) (hN3 : N3) (hL3 : L3) : NormalFormsFromLogarithms := by
  intro l f r r' _ k ρ R _ P S S' W n w Z₁ Z₂ hw hZ₁ hZ₂ hh₁ hh₂ hsum
  have hp : l.Prime := Fact.out
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρl : (l : ℝ)⁻¹ ≤ ρ := P.ul.2.2.1
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hp.one_lt
  have hl0 : (0 : ℝ) < l := by linarith
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 hl0.le) hρl
  have : IsUltrametricDist W.K := W.C.um.1
  have Q₀ := PTs_QlW W hL3 (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) forall_const_mem_rationalSeriesSubring
  have Q₁ := PTs_QlW W hL3 (RationalPart S S.C.A) (isClosed_rationalPart_A S) (const_mem_rationalPart_A hL3)
  have Q₂ := PTs_QlW W hL3 (RationalPart S S.C.B) (isClosed_rationalPart_B S) (const_mem_rationalPart_B hL3)
  have hn : ∀ x : W.K, ‖(l : W.K) * x‖ = ‖x‖ / l := norm_natCast_mul_laurent W.C.toLr l hp.pos (norm_natCast_mul_laurent S.C.toLr l hp.pos (norm_prime_mul_padicComplex l))
  have hnp : ∀ (m : ℕ) (x : W.K), ‖(l : W.K) ^ m * x‖ = ‖x‖ / (l : ℝ) ^ m := by
    intro m; induction m with
    | zero => intro x; simp
    | succ m ih => intro x; rw [pow_succ', mul_assoc, hn, ih, pow_succ, div_div]
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max ‖Z₁‖ ‖Z₂‖ * (l : ℝ) ^ 2) hl1
  have h2 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hsm : ∀ x : W.K, ‖x‖ ≤ max ‖Z₁‖ ‖Z₂‖ → ‖(l : W.K) ^ m * x‖ ≤ ((l : ℝ) ^ 2)⁻¹ := by
    intro x hx
    rw [hnp, div_le_iff₀ (by positivity)]
    calc ‖x‖ ≤ max ‖Z₁‖ ‖Z₂‖ := hx
      _ ≤ ((l : ℝ) ^ 2)⁻¹ * (l : ℝ) ^ m := by rw [inv_mul_eq_div, le_div_iff₀ h2]; exact hm.le
  have hl2ρ : ((l : ℝ) ^ 2)⁻¹ ≤ ρ := le_trans (by rw [inv_le_inv₀ h2 hl0]; nlinarith) hρl
  have hlm : ∀ Z : W.K, (l : W.K) ^ m * Z = (l ^ m : ℕ) • Z := fun Z => by rw [nsmul_eq_mul, Nat.cast_pow]
  have hz₁m : (l : W.K) ^ m * Z₁ ∈ CoeffSubringSeries W.C (RationalPart S S.C.A) (isClosed_rationalPart_A S) :=
    Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ l) m) hZ₁
  have hz₂m : -((l : W.K) ^ m * Z₂) ∈ CoeffSubringSeries W.C (RationalPart S S.C.B) (isClosed_rationalPart_B S) :=
    Subring.neg_mem _ (Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ l) m) hZ₂)
  have hb₁ := hsm Z₁ (le_max_left _ _)
  have hb₂ : ‖-((l : W.K) ^ m * Z₂)‖ ≤ ((l : ℝ) ^ 2)⁻¹ := by rw [norm_neg]; exact hsm Z₂ (le_max_right _ _)
  obtain ⟨e₁, he₁n, he₁lo⟩ := ((hN3 l _ _ Q₁).2.1 ⟨_, hz₁m⟩ hb₁).exists
  obtain ⟨e₂, he₂n, he₂lo⟩ := ((hN3 l _ _ Q₂).2.1 ⟨_, hz₂m⟩ hb₂).exists
  have he₁ρ : ‖(e₁ : W.K) - 1‖ ≤ ρ := he₁n.trans (hb₁.trans hl2ρ)
  have he₂ρ : ‖(e₂ : W.K) - 1‖ ≤ ρ := he₂n.trans (hb₂.trans hl2ρ)
  have lo₁ : lo l (e₁ : W.K) = (l ^ m : ℕ) • Z₁ := by
    rw [padicLog_coe_subring W.C _ _ _ hN3 Q₁ e₁ (lt_of_le_of_lt he₁ρ hρ1), he₁lo]; exact hlm Z₁
  have lo₂ : lo l (e₂ : W.K) = -((l ^ m : ℕ) • Z₂) := by
    rw [padicLog_coe_subring W.C _ _ _ hN3 Q₂ e₂ (lt_of_le_of_lt he₂ρ hρ1), he₂lo]; show -((l : W.K) ^ m * Z₂) = _; rw [hlm]
  have e₁P : (e₁ : W.K) ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) := mem_series_rationalSeriesSubring_of_rationalPart W S.C.A (isClosed_subring_A₂ S.C.toCe) e₁.2
  have e₂P : (e₂ : W.K) ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) := mem_series_rationalSeriesSubring_of_rationalPart W S.C.B S.C.um.2.2.2 e₂.2
  obtain ⟨ι₁, hι₁P, he₁ι, hι₁n⟩ := exists_inv_mem_subring_of_norm_sub_one_lt W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) e₁P (lt_of_le_of_lt he₁ρ hρ1)
  have hι₁ρ : ‖ι₁ - 1‖ ≤ ρ := by
    have e : ι₁ - 1 = -(ι₁ * ((e₁ : W.K) - 1)) := by linear_combination he₁ι
    rw [e, norm_neg]
    calc ‖ι₁ * ((e₁ : W.K) - 1)‖ ≤ ‖ι₁‖ * ‖(e₁ : W.K) - 1‖ := norm_mul_le _ _
      _ ≤ 1 * ρ := mul_le_mul hι₁n he₁ρ (norm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ
  have huP : (∏ i, w i) ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) := Subring.prod_mem _ fun i _ => (hw i).2
  have huρ : ‖(∏ i, w i) - 1‖ ≤ ρ := norm_prod_sub_one_le₂ hρ0 hρ1.le _ _ fun i _ => (hw i).1
  have hPρ := norm_pow_sub_one_le₅ hρ0 hρ1.le huρ (l ^ m)
  have hPι := norm_mul_sub_one_le₄ hρ0 hρ1.le hPρ hι₁ρ
  have hqρ := norm_mul_sub_one_le₄ hρ0 hρ1.le hPι he₂ρ
  have hPP : (∏ i, w i) ^ l ^ m ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) := Subring.pow_mem _ huP _
  have hPιP : (∏ i, w i) ^ l ^ m * ι₁ ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) := Subring.mul_mem _ hPP hι₁P
  have hqP : (∏ i, w i) ^ l ^ m * ι₁ * (e₂ : W.K) ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) := Subring.mul_mem _ hPιP e₂P
  have u1 : ∀ x : W.K, ‖x - 1‖ ≤ ρ → U1 x := fun x hx => lt_of_le_of_lt hx hρ1
  have lo_ι : lo l ι₁ = -lo l (e₁ : W.K) := by
    have h := padicLog_mul_of_mem_subring W.C _ _ _ hN3 Q₀ e₁P hι₁P (u1 _ he₁ρ) (u1 _ hι₁ρ) (by rw [he₁ι]; show ‖(1 : W.K) - 1‖ < 1; rw [sub_self, norm_zero]; exact one_pos)
    rw [he₁ι, padicLog_one₂] at h
    linear_combination -h
  have lo_q : lo l ((∏ i, w i) ^ l ^ m * ι₁ * (e₂ : W.K)) = (l ^ m : ℕ) • ∑ i, lo l (w i) + lo l ι₁ + lo l (e₂ : W.K) := by
    rw [padicLog_mul_of_mem_subring W.C _ _ _ hN3 Q₀ hPιP e₂P (u1 _ hPι) (u1 _ he₂ρ) (u1 _ hqρ),
      padicLog_mul_of_mem_subring W.C _ _ _ hN3 Q₀ hPP hι₁P (u1 _ hPρ) (u1 _ hι₁ρ) (u1 _ hPι),
      padicLog_pow_of_mem_subring W.C _ _ _ hN3 Q₀ hρ0 hρ1 huP huρ, padicLog_prod_of_mem_subring W.C _ _ _ hN3 Q₀ hρ0 hρ1 _ _ fun i _ => ⟨(hw i).2, (hw i).1⟩]
  have hq0 : W.C.h (lo l ((∏ i, w i) ^ l ^ m * ι₁ * (e₂ : W.K))) = 0 := by
    rw [lo_q, lo_ι, lo₁, lo₂]
    simp only [map_add, map_neg, map_nsmul, map_sum]
    rw [hsum, hh₁, hh₂, smul_add]; abel
  obtain ⟨c, x, y, x', y', hxA, hx'A, hyB, hy'B, hxx, hyy, hqc⟩ :=
    exists_pow_pow_eq_mul_units_of_log (CoeffSubringSplitting W.C _ _ _) hN1 hN3 Q₀ hρ1 (q := ⟨_, hqP⟩) hqρ (by
      apply Subtype.ext
      rw [coe_coeffSubringSplitting_h, ← padicLog_coe_subring W.C _ _ _ hN3 Q₀ ⟨_, hqP⟩ (u1 _ hqρ)]
      simpa using hq0)
  have hV₁ρ : ‖(e₁ ^ l ^ c : CoeffSubringSeries W.C (RationalPart S S.C.A) (isClosed_rationalPart_A S)) - 1‖ ≤ ρ := norm_pow_sub_one_le₅ hρ0 hρ1.le he₁ρ _
  have hV₂ρ : ‖(e₂ ^ l ^ c : CoeffSubringSeries W.C (RationalPart S S.C.B) (isClosed_rationalPart_B S)) - 1‖ ≤ ρ := norm_pow_sub_one_le₅ hρ0 hρ1.le he₂ρ _
  obtain ⟨z₁, a₁, b₁, a₁', b₁', hz₁h, hz₁ρ, ha₁A, ha₁'A, hb₁B, hb₁'B, haa₁, hbb₁, hV₁⟩ := exists_normalForm_one_add_mul_units (CoeffSubringSplitting W.C _ _ (integer_image_mem_of_const_mem W _ (const_mem_rationalPart_A hL3))) hN1 hρ0 hρ1 hV₁ρ
  obtain ⟨z₂, a₂, b₂, a₂', b₂', hz₂h, hz₂ρ, ha₂A, ha₂'A, hb₂B, hb₂'B, haa₂, hbb₂, hV₂⟩ := exists_normalForm_one_add_mul_units (CoeffSubringSplitting W.C _ _ (integer_image_mem_of_const_mem W _ (const_mem_rationalPart_B hL3))) hN1 hρ0 hρ1 hV₂ρ
  have hv₁m : 1 + (z₁ : W.K) ∈ CoeffSubringSeries W.C (RationalPart S S.C.A) (isClosed_rationalPart_A S) := Subring.add_mem _ (Subring.one_mem _) z₁.2
  have hv₂m : 1 + (z₂ : W.K) ∈ CoeffSubringSeries W.C (RationalPart S S.C.B) (isClosed_rationalPart_B S) := Subring.add_mem _ (Subring.one_mem _) z₂.2
  have hz₁ρ' : ‖(1 + (z₁ : W.K)) - 1‖ ≤ ρ := by rw [add_sub_cancel_left]; exact hz₁ρ
  have hz₂ρ' : ‖(1 + (z₂ : W.K)) - 1‖ ≤ ρ := by rw [add_sub_cancel_left]; exact hz₂ρ
  obtain ⟨u₁, hu₁m, hvu₁, hu₁n⟩ := exists_inv_mem_subring_of_norm_sub_one_lt W.C _ _ hv₁m (u1 _ hz₁ρ')
  obtain ⟨u₂, hu₂m, hvu₂, hu₂n⟩ := exists_inv_mem_subring_of_norm_sub_one_lt W.C _ _ hv₂m (u1 _ hz₂ρ')
  have EQ := congrArg Subtype.val hqc
  have EI : ((e₁ : W.K) * ι₁) ^ l ^ c = 1 := by rw [he₁ι, one_pow]
  have E1 := congrArg Subtype.val hV₁
  have E2 := congrArg Subtype.val hV₂
  have G := congrArg Subtype.val haa₂
  have H := congrArg Subtype.val hbb₂
  simp only [Subring.coe_mul, Subring.coe_add, Subring.coe_one, SubmonoidClass.coe_pow] at EQ E1 E2 G H
  rw [mul_pow, mul_pow] at EQ
  rw [mul_pow] at EI
  refine ⟨l ^ m * l ^ c, 1 + z₁, u₁, 1 + z₂, u₂, a₁ * x * a₂', a₁' * x' * a₂, b₁ * y * b₂', b₁' * y' * b₂,
    Nat.mul_pos (pow_pos hp.pos _) (pow_pos hp.pos _), ?_, hvu₁, hvu₂, ?_, ?_, ?_, ?_, hz₁ρ', hz₂ρ', hu₁n, hu₂n, hv₁m, hu₁m, hv₂m, hu₂m,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_mul]
    linear_combination (-(((∏ i, w i) ^ l ^ m) ^ l ^ c * (1 + (z₂ : W.K)) * a₂ * a₂')) * H
      + (-(((∏ i, w i) ^ l ^ m) ^ l ^ c * (1 + (z₂ : W.K)))) * G
      + (-((a₂' : W.K) * b₂' * ((∏ i, w i) ^ l ^ m) ^ l ^ c)) * E2
      + ((a₂' : W.K) * b₂' * (e₁ : W.K) ^ l ^ c) * EQ
      + (-((a₂' : W.K) * b₂' * ((∏ i, w i) ^ l ^ m) ^ l ^ c * (e₂ : W.K) ^ l ^ c)) * EI
      + ((a₂' : W.K) * b₂' * x * y) * E1
  · have h1 := congrArg Subtype.val haa₁
    have h2 := congrArg Subtype.val hxx
    simp only [Subring.coe_mul, Subring.coe_one] at h1 h2
    linear_combination ((x : W.K) * x' * a₂' * a₂) * h1 + (a₂' * a₂) * h2 + (1 : W.K) * G
  · have h1 := congrArg Subtype.val hbb₁
    have h2 := congrArg Subtype.val hyy
    simp only [Subring.coe_mul, Subring.coe_one] at h1 h2
    linear_combination ((y : W.K) * y' * b₂' * b₂) * h1 + (b₂' * b₂) * h2 + (1 : W.K) * H
  · have := (coe_coeffSubringSplitting_h W.C _ _ (integer_image_mem_of_const_mem W _ (const_mem_rationalPart_A hL3)) z₁); rw [hz₁h] at this
    rw [add_sub_cancel_left]; exact this.symm
  · have := (coe_coeffSubringSplitting_h W.C _ _ (integer_image_mem_of_const_mem W _ (const_mem_rationalPart_B hL3)) z₂); rw [hz₂h] at this
    rw [add_sub_cancel_left]; exact this.symm
  · exact W.C.A.mul_mem (W.C.A.mul_mem ha₁A hxA) ha₂'A
  · exact W.C.A.mul_mem (W.C.A.mul_mem ha₁'A hx'A) ha₂A
  · exact Subring.mul_mem _ (Subring.mul_mem _ (mem_series_rationalSeriesSubring_of_rationalPart W S.C.A (isClosed_subring_A₂ S.C.toCe) a₁.2) x.2)
      (mem_series_rationalSeriesSubring_of_rationalPart W S.C.B S.C.um.2.2.2 a₂'.2)
  · exact Subring.mul_mem _ (Subring.mul_mem _ (mem_series_rationalSeriesSubring_of_rationalPart W S.C.A (isClosed_subring_A₂ S.C.toCe) a₁'.2) x'.2)
      (mem_series_rationalSeriesSubring_of_rationalPart W S.C.B S.C.um.2.2.2 a₂.2)
  · exact W.C.B.mul_mem (W.C.B.mul_mem hb₁B hyB) hb₂'B
  · exact W.C.B.mul_mem (W.C.B.mul_mem hb₁'B hy'B) hb₂B
end PadicSections.G.LocalCurveModels.Q
