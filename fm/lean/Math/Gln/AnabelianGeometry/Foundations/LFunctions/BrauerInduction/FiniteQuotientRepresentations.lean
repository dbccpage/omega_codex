import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.CyclicInduction
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.InductiveInvariant
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FiniteQuotientRepresentations
open HE HR
open InductionInGroup BrauerInductionTensorProduct CyclicInduction InductiveInvariant
variable {G R A : Type} [Group G] [CommRing R] [CommGroup A] {l : ℕ} [Fact l.Prime] [Algebra (PadicAlgClosureIntegers₅ l) R]
def IsRepresentationTrivialOn (N H : Subgroup G) {d : ℕ} (f : MatrixValuedFunction G R d) : Prop := IsMultiplicativeOn₄ H f ∧ ∀ g ∈ N, f g = 1
theorem hm_o1_one (H : Subgroup G) : IsMultiplicativeOn₄ H (o1 (1 : G → R)) := isMultiplicativeOn_rankOne_iff.2 ⟨rfl, fun _ _ _ _ => by simp⟩
theorem rn_sc {N H : Subgroup G} {d : ℕ} {f : MatrixValuedFunction G R d} {χ : G → PadicAlgClosureIntegers₅ l} (h1 : IsMultiplicativeOn₄ H (o1 χ)) (h2 : IsMultiplicativeOn₄ H f)
    (h : ∀ g ∈ N, χ g = 1 ∧ f g = 1) : IsRepresentationTrivialOn N H (sc (fun g => algebraMap _ R (χ g)) f) :=
  ⟨hm_sc_algebraMap h1 h2, fun g hg => by simp [sc, h g hg]⟩
theorem ba_pow_o1_one {H : Subgroup G} {μ : G → PadicAlgClosureIntegers₅ l} (h : IsMultiplicativeOn₄ H (o1 μ)) {q : ℕ} (hq : IsUnit (q : R)) (h2 : ∀ g ∈ H, μ g ^ q = 1) (i : ℕ) :
    Ba H (μ ^ i) (o1 (1 : G → R)) := by
  rw [isMultiplicativeOn_rankOne_iff] at h
  refine ⟨isMultiplicativeOn_rankOne_iff.2 ⟨by simp [h.1], fun a ha b hb => by simp [h.2 a ha b hb, mul_pow]⟩, hm_o1_one H, q, 1, hq, one_ne_zero,
    fun r hr hd => absurd (Nat.dvd_one.1 hd) hr.ne_one, fun g hg => ⟨?_, by rw [pow_one]; exact o1_one.2 rfl⟩⟩
  rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, h2 g hg, one_pow]
variable [IsLocalRing R]
theorem mo (hM : Monomiality) (hR : IsAdmissibleCoefficientRing l R) {N H : Subgroup G} [N.FiniteIndex] (hl : N ≤ H) (hn : IsNilpotentSubquotient N H) {d : ℕ} {f : MatrixValuedFunction G R d} (hf : IsRepresentationTrivialOn N H f) :
    ∃ (n : ℕ) (H' : Fin n → Subgroup G) (χ : Fin n → G → PadicAlgClosureIntegers₅ l) (e : Fin n → ℕ) (M : ∀ i, MatrixValuedFunction G R (e i)),
    (∀ i, N ≤ H' i ∧ H' i ≤ H ∧ IsUnit ((H' i).relIndex H : R) ∧ Ba (H' i) (χ i) (M i) ∧ ∀ g ∈ N, χ i g = 1 ∧ M i g = 1) ∧
    ∀ d' (W : MatrixValuedFunction G R d'), IsMultiplicativeOn₄ H W → ∀ g : H, k2 f W g = ∏ i, ik (H' i) H (k2 (sc (fun g => algebraMap _ R (χ i g)) (M i)) W) g := by
  obtain ⟨_, h⟩ := hn.out
  exact hM l R hR G H N d f hl inferInstance h hf.1 hf.2
theorem dec (hB : B1) (hM : Monomiality) (hR : IsAdmissibleCoefficientRing l R) {N H : Subgroup G} [N.FiniteIndex] (hl : N ≤ H) [(N.subgroupOf H).Normal]
    {d : ℕ} {f : MatrixValuedFunction G R d} (hf : IsRepresentationTrivialOn N H f) : ∃ (ι : Type) (_ : Fintype ι) (Hs : ι → Subgroup G) (χ : ι → G → PadicAlgClosureIntegers₅ l) (e : ι → ℕ)
    (M : ∀ i, MatrixValuedFunction G R (e i)) (ε : ι → ℤ), (∀ i, N ≤ Hs i ∧ Hs i ≤ H ∧ Ba (Hs i) (χ i) (M i) ∧ ∀ g ∈ N, χ i g = 1 ∧ M i g = 1) ∧
    ∑ i, ε i * (e i * (Hs i).relIndex H) = d ∧ ∀ (A : Type) [CommGroup A] Cn (Φ : Subgroup G → (G → R[X]) → A → Prop), IsInductiveInvariant N H Cn Φ →
      ∀ d' (W : MatrixValuedFunction G R d'), IsMultiplicativeOn₄ H W → Cn H (k2 f W) → ∀ x : ι → A,
      (∀ i, Φ (Hs i) (k2 (sc (fun g => algebraMap _ R (χ i g)) (M i)) W) (x i)) → Φ H (k2 f W) (∏ i, x i ^ ε i) := by
  obtain ⟨n, U, μ, s, h1, h2⟩ := br l hB N H hl
  choose m V χ e M h3 h4 using fun i => mo hM hR (h1 i).1 (h1 i).2.2.1
    (rn_sc (h1 i).2.2.2.1 (isMultiplicativeOn_of_le hf.1 (h1 i).2.1) fun g hg => ⟨(h1 i).2.2.2.2 g hg, hf.2 g hg⟩)
  refine ⟨Σ i, Fin (m i), inferInstance, fun j => V j.1 j.2, fun j => χ j.1 j.2, fun j => e j.1 j.2, fun j => M j.1 j.2,
    fun j => if j.1 ∈ s then 1 else -1, fun j => ⟨(h3 _ _).1, (h3 _ _).2.1.trans (h1 _).2.1, (h3 _ _).2.2.2⟩, ?_⟩
  refine (and_iff_right_of_imp fun key => ?_).2 fun A _ Cn Φ T d' W hW hc x hx => ?_
  · have T := ty_dg_of_finiteIndex (R := R) N H
    have := T.uniq (key _ _ _ T _ _ (hm_o1_one H) trivial _ fun j => dg_k2_mul_relIndex H _
      (hm_sc_algebraMap (h3 j.1 j.2).2.2.2.1.1 (h3 j.1 j.2).2.2.2.1.2.1).1) (dg_k2_mul_relIndex H H hf.1.1)
    simpa [toAdd_prod, apply_ite Multiplicative.toAdd, mul_comm] using congrArg Multiplicative.toAdd this
  · have := T.br hl s (fun i => ⟨(h1 i).1, (h1 i).2.1⟩) (fun i => (T.mono (h1 i).2.1).sum (h1 i).1 Finset.univ
      (fun j => ⟨(h3 i j).1, (h3 i j).2.1⟩) (fun j => hx ⟨i, j⟩) (h4 i _ W (isMultiplicativeOn_of_le hW (h1 i).2.1))) hc (h2 R _ _ f W hf.1 hW)
    rw [Fintype.prod_sigma]
    simpa only [← Finset.prod_zpow] using this
variable {N H₀ : Subgroup G} [N.FiniteIndex] {Cn Cn' : Subgroup G → (G → R[X]) → Prop} {Φ Ψ : Subgroup G → (G → R[X]) → A → Prop}
  {r : ℕ} {σ : MatrixValuedFunction G R r} {τ : Subgroup G → A} (T : IsInductiveInvariant N H₀ Cn Φ) (T' : IsInductiveInvariant N H₀ Cn' Ψ) (hσ : IsMultiplicativeOn₄ H₀ σ)
  (base : ∀ H, N ≤ H → H ≤ H₀ → ∀ (χ : G → PadicAlgClosureIntegers₅ l) e (M : MatrixValuedFunction G R e), Ba H χ M → (∀ g ∈ N, χ g = 1 ∧ M g = 1) → ∀ y,
    Ψ H (k2 (sc (fun g => algebraMap _ R (χ g)) M) (o1 1)) y → Φ H (k2 (sc (fun g => algebraMap _ R (χ g)) M) σ) (τ H ^ e * y))
  (tot : ∀ H, N ≤ H → H ≤ H₀ → ∀ d (W : MatrixValuedFunction G R d), IsRepresentationTrivialOn N H W → ∃ y, Ψ H (k2 W (o1 1)) y)
include T T' hσ base tot
theorem chain {H' : Subgroup G} (h1 : N ≤ H') (n : ℕ) : ∀ H, H'.relIndex H = n → H' ≤ H → H ≤ H₀ → IsNilpotentSubquotient N H → IsUnit (n : R) →
    τ H' = τ H ^ n := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro H hn h2 h3 hN hu
  by_cases h : H' = H
  · rw [← hn, h, Subgroup.relIndex_self, pow_one]
  obtain ⟨M, μ, m1, m2, hq, m3, m4, m5, m6⟩ := ps l h1 h2 h hN
  have e := (Subgroup.relIndex_mul_relIndex H' M H m1 m2).trans hn
  have n0 : n ≠ 0 := fun h => by rw [h, Nat.cast_zero] at hu; exact not_isUnit_zero hu
  rw [← e, Nat.cast_mul] at hu
  have b := ba_pow_o1_one m3 (isUnit_of_mul_isUnit_right hu) m4
  have b' : ∀ i, ∀ g ∈ N, (μ ^ i) g = 1 ∧ o1 (1 : G → R) g = 1 := fun i g hg => ⟨by simp [m5 g hg], o1_one.2 rfl⟩
  have b0 := ba_pow_o1_one (isMultiplicativeOn_of_le m3 m2) (isUnit_of_mul_isUnit_right hu) (fun g hg => m4 g (m2 hg)) 0
  choose y hy using fun i => tot H (h1.trans h2) h3 _ _ (rn_sc (b i).1 (b i).2.1 (b' i))
  obtain ⟨z, hz⟩ := tot M (h1.trans m1) (m2.trans h3) _ _ (rn_sc b0.1 b0.2.1 (b' 0))
  have hz' := base M (h1.trans m1) (m2.trans h3) _ _ _ b0 (b' 0) z hz
  have h5 : sc (fun g : G => algebraMap (PadicAlgClosureIntegers₅ l) R ((μ ^ 0) g)) (o1 1) = o1 1 := by funext x; simp [sc]
  rw [h5] at hz hz'
  have e1 := T'.uniq ((T'.mono h3).prod (h1.trans h2) (Finset.range (M.relIndex H)) hy) (T'.ind (h1.trans m1) m2 h3 hz
    fun g => by rw [m6 R _ _ _ _ (hm_o1_one H) (hm_o1_one H), Finset.prod_apply])
  have e2 := T.uniq ((T.mono h3).prod (h1.trans h2) (Finset.range (M.relIndex H))
    fun i => base H (h1.trans h2) h3 _ _ _ (b i) (b' i) _ (hy i)) (T.ind (h1.trans m1) m2 h3 hz'
    fun g => by rw [m6 R _ _ _ _ (hm_o1_one H) (isMultiplicativeOn_of_le hσ h3), Finset.prod_apply])
  rw [Finset.prod_mul_distrib, e1, mul_left_inj, Finset.prod_const, Finset.card_range, pow_one, pow_one] at e2
  rw [ih _ ?_ M rfl m1 (m2.trans h3) (hN.le m2) (isUnit_of_mul_isUnit_left hu), ← e2, ← pow_mul, mul_comm, e]
  rw [← e] at n0 ⊢
  exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul n0)) hq.one_lt
theorem nil (hM : Monomiality) (hR : IsAdmissibleCoefficientRing l R) {H : Subgroup G} (h1 : N ≤ H) (h2 : H ≤ H₀) (hN : IsNilpotentSubquotient N H) {d : ℕ} {W : MatrixValuedFunction G R d} (hW : IsRepresentationTrivialOn N H W) :
    ∃ y, Ψ H (k2 W (o1 1)) y ∧ Φ H (k2 W σ) (τ H ^ d * y) := by
  obtain ⟨n, V, χ, e, M, h3, h4⟩ := mo hM hR h1 hN hW
  have hs : ∀ i, N ≤ V i ∧ V i ≤ H := fun i => ⟨(h3 i).1, (h3 i).2.1⟩
  have hr := fun i => rn_sc (h3 i).2.2.2.1.1 (h3 i).2.2.2.1.2.1 (h3 i).2.2.2.2
  choose y hy using fun i => tot _ (hs i).1 ((hs i).2.trans h2) _ _ (hr i)
  have D := ty_dg_of_finiteIndex (R := R) N H
  have e1 := congrArg Multiplicative.toAdd (D.uniq (D.sum h1 Finset.univ hs (fun i => dg_k2_mul_relIndex H _ (hr i).1.1) (h4 _ _ (hm_o1_one H)))
    (dg_k2_mul_relIndex H H hW.1.1))
  simp only [toAdd_prod, toAdd_ofAdd, Subgroup.relIndex_self, mul_one, ← Nat.cast_sum, Nat.cast_inj] at e1
  refine ⟨_, (T'.mono h2).sum h1 Finset.univ hs hy (h4 _ _ (hm_o1_one H)), ?_⟩
  have := (T.mono h2).sum h1 Finset.univ hs (fun i => base _ (hs i).1 ((hs i).2.trans h2) _ _ _ (h3 i).2.2.2.1 (h3 i).2.2.2.2 _ (hy i))
    (h4 _ _ (isMultiplicativeOn_of_le hσ h2))
  rw [Finset.prod_mul_distrib] at this
  convert this using 2
  rw [← e1, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [chain T T' hσ base tot (hs i).1 _ H rfl (hs i).2 h2 hN (h3 i).2.2.1, ← pow_mul, mul_comm]
theorem rwa (hB : B1) (hM : Monomiality) (hR : IsAdmissibleCoefficientRing l R) (hl : N ≤ H₀) [(N.subgroupOf H₀).Normal]
    (hC : ∀ d (W : MatrixValuedFunction G R d), IsRepresentationTrivialOn N H₀ W → Cn H₀ (k2 W σ) ∧ Cn' H₀ (k2 W (o1 1))) {d : ℕ} {W : MatrixValuedFunction G R d} (hW : IsRepresentationTrivialOn N H₀ W) :
    ∃ y, Ψ H₀ (k2 W (o1 1)) y ∧ Φ H₀ (k2 W σ) (τ H₀ ^ d * y) := by
  obtain ⟨n, U, μ, s, h1, h2⟩ := br l hB N H₀ hl
  have key : ∀ d (W : MatrixValuedFunction G R d), IsRepresentationTrivialOn N H₀ W → ∃ y, Ψ H₀ (k2 W (o1 1)) y ∧
      Φ H₀ (k2 W σ) ((∏ i, τ (U i) ^ (if i ∈ s then 1 else -1 : ℤ)) ^ d * y) := by
    intro d W hW
    choose y hy hy' using fun i => nil T T' hσ base tot hM hR (h1 i).1 (h1 i).2.1 (h1 i).2.2.1
      (rn_sc (h1 i).2.2.2.1 (isMultiplicativeOn_of_le hW.1 (h1 i).2.1) fun g hg => ⟨(h1 i).2.2.2.2 g hg, hW.2 g hg⟩)
    refine ⟨_, T'.br hl s (fun i => ⟨(h1 i).1, (h1 i).2.1⟩) hy (hC _ _ hW).2 (h2 R _ _ _ _ hW.1 (hm_o1_one _)), ?_⟩
    convert T.br hl s (fun i => ⟨(h1 i).1, (h1 i).2.1⟩) hy' (hC _ _ hW).1 (h2 R _ _ _ _ hW.1 hσ) using 1
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_zpow, ← zpow_natCast, ← zpow_natCast, zpow_comm]
  have b := ba_pow_o1_one (R := R) (hm_o1_one (R := PadicAlgClosureIntegers₅ l) H₀) (q := 1) (by simp) (by simp) 0
  have b' : ∀ g ∈ N, ((1 : G → PadicAlgClosureIntegers₅ l) ^ 0) g = 1 ∧ o1 (1 : G → R) g = 1 := fun g _ => ⟨by simp, o1_one.2 rfl⟩
  obtain ⟨y, hy, hy'⟩ := key _ _ (rn_sc b.1 b.2.1 b')
  have := T.uniq hy' (base _ hl le_rfl _ _ _ b b' y hy)
  rw [mul_left_inj, pow_one, pow_one] at this
  rw [← this]
  exact key d W hW

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FiniteQuotientRepresentations
