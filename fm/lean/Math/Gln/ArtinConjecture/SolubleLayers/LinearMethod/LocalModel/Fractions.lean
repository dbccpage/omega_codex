import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SupersingularCover
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.MeromorphicFractions
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.C.Rec.Disc
open L.Loc
variable {p : ℕ} [Fact p.Prime] {ι κ X Y V V' : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {Z Z' : Set X}
  {g g' w : X → ℂ_[p]}


variable [DecidableEq ι] [TopologicalSpace V] [TopologicalSpace V'] {f : ι → X → ℂ_[p]} {v : V → X} {Ψ Ψ' : V → ℂ_[p]}

theorem dfrac_monomial (m : ι →₀ ℕ) (c : ℂ_[p]) :
    D.dfrac f v Ψ g (MvPolynomial.monomial m c) = (c * ∏ i, ((m i).factorial : ℂ_[p])) • D.rationalFractionSymbol (fun i => f i ^ (m i + 1)) v Ψ g := by
  rw [show MvPolynomial.monomial m c = c • MvPolynomial.basisMonomials ι ℂ_[p] m by simp [MvPolynomial.smul_monomial], map_smul, dfrac,
    Module.Basis.constr_basis, smul_smul]

namespace RF
open MvPolynomial

theorem ext {a b : MvPolynomial ι ℂ_[p] →ₗ[ℂ_[p]] M p ι} (h : ∀ m, a (monomial m 1) = b (monomial m 1)) : a = b :=
  (basisMonomials ι ℂ_[p]).ext h

theorem aeval_hol (h : ∀ i, f i ∈ D.hol) (P : MvPolynomial ι ℂ_[p]) : aeval f P ∈ D.hol :=
  eval₂_mem (fun _ _ => ReciprocityFractions.cmem _) h

variable {K : Type} [Field K]

theorem deriv_ind {S : MvPolynomial ι K → Prop} (zero : S 0) (step : ∀ P, (∀ i, S (pderiv i P)) → S P) (P) : S P := by
  obtain ⟨n, h⟩ : ∃ n, ∀ m : ι →₀ ℕ, n ≤ m.degree → P.coeff m = 0 := ⟨P.totalDegree + 1, fun _ h => CompatibilityTheory.MvPolynomial.coeff_eq_zero_of_totalDegree_lt h⟩
  induction n generalizing P with
  | zero => rwa [show P = 0 from MvPolynomial.ext _ _ fun m => h m (Nat.zero_le _)]
  | succ n ih => exact step P fun i => ih _ fun m hm => by rw [CompatibilityTheory.MvPolynomial.coeff_pderiv, h _ (by simpa)]; simp

theorem eq_C [CharZero K] {P : MvPolynomial ι K} (h : ∀ i, pderiv i P = 0) : P = .C (P.coeff 0) := by
  ext m
  rcases eq_or_ne m 0 with rfl | m0
  · simp
  rw [CompatibilityTheory.MvPolynomial.coeff_C, if_neg m0.symm]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 m0
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + .single i 1 := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))
  simpa [CompatibilityTheory.MvPolynomial.coeff_pderiv, Nat.cast_add_one_ne_zero] using congrArg (MvPolynomial.coeff m) (h i)

theorem coeff_lin (A : Matrix ι ι K) (P : MvPolynomial ι K) : (linSubst A P).coeff 0 = P.coeff 0 := by
  change constantCoeff _ = constantCoeff _
  induction P using MvPolynomial.induction_on <;> simp_all [linSubst]

theorem chain {A B : Matrix ι ι K} (h : B * A = 1) (i : ι) (P : MvPolynomial ι K) :
    ∑ j, B i j • pderiv j (linSubst A.transpose P) = linSubst A.transpose (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ a b => simp [Finset.sum_add_distrib, a, b]
  | mul_X P k ih =>
    have : ∑ j, B i j • pderiv j (linSubst A.transpose (.X k)) = linSubst A.transpose (pderiv i (.X k)) := by
      simp [linSubst, Pi.single_apply, smul_smul, ← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply, eq_comm]
    simp only [map_mul, pderiv_mul, map_add, ← ih, ← this, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm]

theorem split (m : ι →₀ ℕ) {F : MvPolynomial ι K} (h : F.IsHomogeneous (m.degree + 1)) :
    ∃ G : ι → MvPolynomial ι K, (∀ j, (G j).IsHomogeneous (m.degree - m j)) ∧ ∑ j, G j * .X j ^ (m j + 1) = F := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, fun _ => isHomogeneous_zero _ _ _, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨G, a, rfl⟩ := a
    obtain ⟨G', b, rfl⟩ := b
    exact ⟨G + G', fun j => (a j).add (b j), by simp [_root_.add_mul, Finset.sum_add_distrib]⟩
  | monomial b c hb =>
    have hb : b.degree = m.degree + 1 := by rw [← hb, Finsupp.degree_eq_weight_one]; rfl
    obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := .univ) (f := m) (g := b) (by simp only [← Finsupp.degree_eq_sum]; omega)
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + .single j (m j + 1) := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 hj)
    rw [map_add, Finsupp.degree_single] at hb
    refine ⟨fun i => if i = j then monomial b c else 0, fun i => ?_, by rw [monomial_add_single]; simp⟩
    beta_reduce; split_ifs with e
    · exact isHomogeneous_monomial _ (by rw [e]; omega)
    · exact isHomogeneous_zero _ _ _
end RF

namespace IsRationalFractionData
variable (h : D.IsRationalFractionData f v Ψ g) (P : MvPolynomial ι ℂ_[p])
include h

theorem isFin : D.IsFin (D.dfrac f v Ψ g P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c => rw [dfrac_monomial]; exact RF.fin_smul (RF.fin (RF.isRationalFractionData_pow h m)) _
  | add _ _ a b => rw [map_add]; exact a.add b
theorem add_left (h' : D.IsRationalFractionData f v Ψ' g) : D.dfrac f v (Ψ + Ψ') g = D.dfrac f v Ψ g + D.dfrac f v Ψ' g := RF.ext fun m => by
  simp only [LinearMap.add_apply, dfrac_monomial, RF.add_left (RF.isRationalFractionData_pow h m) (RF.isRationalFractionData_pow h' m), smul_add]
theorem smul_left (c : ℂ_[p]) : D.dfrac f v (c • Ψ) g = c • D.dfrac f v Ψ g := RF.ext fun m => by
  obtain ⟨w, k⟩ := h.rat
  have h := RF.isRationalFractionData_pow h m
  rw [LinearMap.smul_apply, dfrac_monomial, dfrac_monomial, smul_comm c, RF.eq h k, ← (RF.ok h k).frac_smul,
    RF.eq (Ψ := c • Ψ) ⟨h.zeros, h.smooth.comp (c * ·), h.compact.comp_left (g := (c * ·)) (by simp), one_mem _⟩
      (k.mono (Set.image_mono (support_const_smul_subset c Ψ)))]
theorem add_right (h' : D.IsRationalFractionData f v Ψ g') : D.dfrac f v Ψ (g + g') = D.dfrac f v Ψ g + D.dfrac f v Ψ g' := RF.ext fun m => by
  simp only [LinearMap.add_apply, dfrac_monomial, RF.add (RF.isRationalFractionData_pow h m) h'.rat, smul_add]
theorem smul_right (c : ℂ_[p]) : D.dfrac f v Ψ (c • g) = c • D.dfrac f v Ψ g := RF.ext fun m => by
  rw [LinearMap.smul_apply, dfrac_monomial, dfrac_monomial, RF.smul (RF.isRationalFractionData_pow h m), smul_comm c]
theorem congr_right (hw : w ∈ D.hol) (h0 : ∀ a, Ψ a ≠ 0 → w (v a) ≠ 0) (e : ∀ x, w x ≠ 0 → g' x = g x) :
    D.dfrac f v Ψ g' = D.dfrac f v Ψ g := RF.ext fun m => by
  rw [dfrac_monomial, dfrac_monomial, RF.congr' (RF.isRationalFractionData_pow h m) hw h0 e]
theorem mul_dfrac (hw : w ∈ D.hol) : D.mul w (D.dfrac f v Ψ g P) = D.dfrac f v Ψ (w * g) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c => rw [dfrac_monomial, dfrac_monomial, RF.mul_smul' (RF.fin (RF.isRationalFractionData_pow h m)) hw, RF.mul' (RF.isRationalFractionData_pow h m) hw]
  | add _ _ a b => rw [map_add, map_add, (h.isFin _).mul_add (h.isFin _) hw, a, b]
theorem dfrac_pderiv (i : ι) : D.dfrac f v Ψ (f i * g) P = D.dfrac f v Ψ g (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on' with
  | add _ _ a b => simp only [map_add, a, b]
  | monomial m c =>
    rw [MvPolynomial.pderiv_monomial, dfrac_monomial, dfrac_monomial]
    by_cases e : m i = 0
    · have := RF.kill (RF.isRationalFractionData_pow h m) i
      simp only [e, zero_add, pow_one] at this
      simp [this, e]
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + .single i 1 := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (by omega))
    rw [add_tsub_cancel_right, ← RF.cancel h m (.single i 1), show ∏ j, f j ^ Finsupp.single i 1 j = f i by simp [Finsupp.single_apply],
      Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i,
      Finset.prod_congr rfl (g := fun j => ((m j).factorial : ℂ_[p])) fun j hj => by simp_all]
    simp [Nat.factorial_succ, mul_assoc]
theorem pull_dfrac {E : Disc p ι Y} {φ : Y → X} {v' : V' → Y} {s : V' → V} (hφ : E.IsAdic D φ) (hs : φ ∘ v' = v ∘ s)
    (h' : E.IsRationalFractionData (f · ∘ φ) v' (Ψ ∘ s) (g ∘ φ)) :
    E.pull D φ (D.dfrac f v Ψ g P) = E.dfrac (f · ∘ φ) v' (Ψ ∘ s) (g ∘ φ) P := by
  induction P using MvPolynomial.induction_on' with
  | add _ _ a b => simp only [map_add, a, b]
  | monomial m c =>
    obtain ⟨w, k⟩ := h.rat
    have k' : E.IsDen (v' '' support (Ψ ∘ s)) (g ∘ φ) (w ∘ φ) :=
      ⟨hφ.1.comp_mem k.mem, Set.forall_mem_image.2 fun a ha => k.ne _ ⟨s a, ha, (congrFun hs a).symm⟩, hφ.1.comp_mem k.num⟩
    rw [dfrac_monomial, dfrac_monomial, map_smul, RF.eq (RF.isRationalFractionData_pow h m) k, RF.eq (RF.isRationalFractionData_pow h' m) k',
      (RF.ok (RF.isRationalFractionData_pow h m) k).pull_frac hφ hs (RF.ok (RF.isRationalFractionData_pow h' m) k')]
    rfl
theorem dfrac_ne_zero (hP : P ≠ 0) {a : V} (hΨ : Ψ a ≠ 0) (hg : g (v a) ≠ 0) : D.dfrac f v Ψ g P ≠ 0 := by
  induction P using RF.deriv_ind with
  | zero => exact (hP rfl).elim
  | step P ih =>
    intro z
    have e := RF.eq_C fun i => not_not.1 fun c => ih i c (by
      rw [← h.dfrac_pderiv, ← h.mul_dfrac _ (h.zeros.mem i), z]; simpa using RF.mul_smul' (h.isFin P) (h.zeros.mem i) 0)
    rw [e, MvPolynomial.C_apply, dfrac_monomial] at z
    exact hP (e.trans (by simpa [RF.ne_zero h hΨ hg] using z))
theorem tendsto_dfrac {S : Type} {l : Filter S} {u : κ → X → ℂ_[p]} (hu : ∀ j, u j ∈ D.hol)
    (h1 : ∀ j a, Ψ a ≠ 0 → ‖u j (v a)‖ = 1) {n : S → κ → ℤ} (hn : ∀ j, ∀ d : ℕ, 0 < d → ∀ᶠ s in l, (d : ℤ) ∣ n s j) :
    Tendsto (fun s => D.dfrac f v Ψ ((∏ j, u j ^ n s j) * g) P) l (𝓝 (D.dfrac f v Ψ g P)) := by
  induction P using MvPolynomial.induction_on' with
  | add _ _ a b => simpa only [map_add] using a.add b
  | monomial m c =>
    simp only [dfrac_monomial]
    refine .const_smul (Metric.tendsto_nhds.2 fun ε hε => ?_) _
    obtain ⟨δ, δ0, δ1⟩ := exists_pos_mul_lt hε ‖D.rationalFractionSymbol (fun i => f i ^ (m i + 1)) v Ψ g‖
    obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt ℂ_[p] (lt_min one_pos δ0)
    rw [lt_min_iff] at c1
    choose N N0 H using fun j => RF.zpow_near (RF.isRationalFractionData_pow h m) (hu j) (h1 j) c0 c1.1
    filter_upwards [eventually_all.2 fun j => hn j _ (N0 j)] with s hs
    refine ((prod_mem (t := .univ) fun j _ => H j _ (hs j)).2 g h.rat).trans_lt (lt_of_le_of_lt ?_ δ1)
    rw [_root_.mul_comm]; exact mul_le_mul_of_nonneg_left c1.2.le (norm_nonneg _)

open MvPolynomial in
theorem exists_change {A B : Matrix ι ι ℂ_[p]} {f' : ι → X → ℂ_[p]} (z : D.IsZeros f' v) (hA : ∀ i, ∑ j, A i j • f j = f' i)
    (hB : ∀ i, ∑ j, B i j • f' j = f i) : ∃ Q, A.det • D.dfrac f' v Ψ g P = D.dfrac f v Ψ g Q ∧ Q.coeff 0 = P.coeff 0 := by
  have h' : D.IsRationalFractionData f' v Ψ g := { h with zeros := z }
  induction P using MvPolynomial.induction_on' with
  | add _ _ a b =>
    obtain ⟨⟨Q, a⟩, Q', b⟩ := And.intro a b
    exact ⟨Q + Q', by simp [a, b]⟩
  | monomial m c =>
  rcases eq_or_ne m 0 with rfl | m0
  · have := RF.transform h (A := (algebraMap ℂ_[p] _).mapMatrix A) (fun _ _ => ReciprocityFractions.cmem _) z (funext hA)
    rw [← RingHom.map_det, ← Algebra.smul_def, RF.smul h'] at this
    refine ⟨_, ?_, rfl⟩
    rw [dfrac_monomial, dfrac_monomial, smul_comm]; simp [this]
  have l (A : Matrix ι ι ℂ_[p]) (i) : (∑ j, A i j • .X j : MvPolynomial ι ℂ_[p]).IsHomogeneous 1 :=
    .sum _ _ _ fun j _ => (homogeneousSubmodule ι ℂ_[p] 1).smul_mem _ (isHomogeneous_X _ j)
  choose G G1 G2 using fun i => RF.split m (by simpa only [_root_.one_mul] using (l B i).pow (m.degree + 1) :
    ((∑ j, B i j • .X j : MvPolynomial ι ℂ_[p]) ^ (m.degree + 1)).IsHomogeneous (m.degree + 1))
  let N : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => m.degree
  have T := RF.transform (RF.isRationalFractionData_pow h' m) (A := (aeval f').mapMatrix (Matrix.of G)) (fun _ _ => RF.aeval_hol z.mem _) (RF.isRationalFractionData_pow h N).zeros
    (funext fun i => by simpa [hB, N, Matrix.mulVec, dotProduct] using congrArg (aeval f') (G2 i))
  have hd : (Matrix.of G).det.IsHomogeneous (∑ j, (m.degree - m j)) := by
    rw [Matrix.det_apply]
    exact .sum _ _ _ fun σ _ => (homogeneousSubmodule ι ℂ_[p] _).smul_of_tower_mem _ (IsHomogeneous.prod _ _ _ fun j _ => G1 _ j)
  have c0 := (hd.aeval _ (l A)).coeff_eq_zero (d := N) (by
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 m0
    rw [_root_.one_mul, Finsupp.degree_eq_sum]
    exact (Finset.sum_lt_sum (fun _ _ => Nat.sub_le _ _) ⟨j, by simp, Nat.sub_lt_self (Nat.pos_of_ne_zero hj) (m.le_degree j)⟩).ne')
  rw [← AlgHom.map_det, show aeval f' (Matrix.of G).det = aeval f (aeval (fun i => (∑ j, A i j • .X j : MvPolynomial ι ℂ_[p])) (Matrix.of G).det) by
    rw [comp_aeval_apply]; simp [hA]] at T
  generalize aeval (fun i => (∑ j, A i j • .X j : MvPolynomial ι ℂ_[p])) (Matrix.of G).det = H at T c0
  let K := (LinearMap.ker (lcoeff ℂ_[p] (0 : ι →₀ ℕ))).map (D.dfrac f v Ψ g)
  suffices A.det • D.dfrac f' v Ψ g (monomial m c) ∈ K from
    let ⟨Q, a, b⟩ := this; ⟨Q, b.symm, Eq.trans a (by simp [m0])⟩
  rw [dfrac_monomial, ← T, H.as_sum]
  refine K.smul_mem _ (K.smul_mem _ ?_)
  have o (H) := RF.ratOk_hol_mul (RF.isRationalFractionData_pow h N) (RF.aeval_hol h.zeros.mem H)
  refine Finset.sum_induction _ (fun H : MvPolynomial ι ℂ_[p] => D.rationalFractionSymbol (fun i => f i ^ (N i + 1)) v Ψ (aeval f H * g) ∈ K)
    (fun H H' a b => ?_) ?_ fun b hb => ?_
  · rw [map_add, _root_.add_mul, RF.add (o H) (o H').rat]; exact add_mem a b
  · have := RF.smul (o 0) 0
    simp only [zero_smul] at this
    simp [this]
  have pm (s : Finset ι) : ∏ i ∈ s, f i ^ b i ∈ D.hol := prod_mem fun i _ => pow_mem (h.zeros.mem i) _
  rw [aeval_monomial, Finsupp.prod_pow, mul_assoc, ← Algebra.smul_def, RF.smul (RF.ratOk_hol_mul (RF.isRationalFractionData_pow h N) (pm _))]
  refine K.smul_mem _ ?_
  by_cases le : b ≤ N
  · obtain ⟨k, hk⟩ := le_iff_exists_add'.1 le
    have k0 : k ≠ 0 := by rintro rfl; exact mem_support_iff.1 hb (by simpa [hk] using c0)
    rw [hk, RF.cancel h]
    exact ⟨monomial k (∏ i, ((k i).factorial : ℂ_[p]))⁻¹, by simp [k0], by
      rw [dfrac_monomial, inv_mul_cancel₀ (by simp [Finset.prod_eq_zero_iff, Nat.factorial_ne_zero]), one_smul]⟩
  · obtain ⟨i, hi⟩ := not_forall.1 le
    obtain ⟨k, hk⟩ : ∃ k, b i = N i + 1 + k := Nat.exists_eq_add_of_le (not_le.1 hi)
    rw [Fintype.prod_eq_mul_prod_compl i, hk, pow_add, mul_assoc, mul_assoc,
      RF.kill (RF.ratOk_hol_mul (RF.ratOk_hol_mul (RF.isRationalFractionData_pow h N) (pm _)) (pow_mem (h.zeros.mem i) k)) i]
    exact zero_mem _

theorem dfrac_linSubst {A : Matrix ι ι ℂ_[p]} (hA : A.det ≠ 0) :
    A.det • D.dfrac (fun i => ∑ j, A i j • f j) v Ψ g (linSubst A.transpose P) = D.dfrac f v Ψ g P := by
  obtain ⟨f', hf⟩ : ∃ f', (fun i => ∑ j, A i j • f j) = f' := ⟨_, rfl⟩
  have BA := A.nonsing_inv_mul hA.isUnit
  generalize A⁻¹ = B at BA
  have back (i) : ∑ j, B i j • f' j = f i := by
    simp only [← hf, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, ← Matrix.mul_apply, BA, Matrix.one_apply]
  have z : D.IsZeros f' v := { h.zeros with
    mem := fun i => by rw [← hf]; exact sum_mem fun j _ => Div.smul_hol _ (h.zeros.mem j)
    zero := by simp [← hf, h.zeros.zero]
    near := fun ρ hρ U a b => h.zeros.near ρ hρ U a fun i => by
      rw [← back, Finset.sum_fn]; simpa using tendsto_finsetSum .univ fun j _ => (b j).const_mul (B i j) }
  rw [hf]
  have o {g} (h : D.IsRationalFractionData f v Ψ g) : D.IsRationalFractionData f' v Ψ g := { h with zeros := z }
  by_cases Ψ0 : Ψ = 0
  · rw [show Ψ = (0 : ℂ_[p]) • Ψ by simpa, h.smul_left, (o h).smul_left]; simp
  obtain ⟨a, ha⟩ := Function.ne_iff.1 Ψ0
  suffices H : ∀ g, D.IsRationalFractionData f v Ψ g → g (v a) ≠ 0 → A.det • D.dfrac f' v Ψ g (linSubst A.transpose P) = D.dfrac f v Ψ g P by
    by_cases c : g (v a) = 0
    · have h1 := RF.to' h (one_mem _)
      simpa [h.add_right h1, (o h).add_right (o h1), H 1 h1 (by simp)] using H (g + 1) (RF.to' h (add_mem h.rat h1.rat)) (by simp [c])
    · exact H g h c
  intro g h hg
  induction P using RF.deriv_ind with
  | zero => simp
  | step P ih =>
    obtain ⟨Q, Q1, Q2⟩ := h.exists_change (linSubst A.transpose P) z (congrFun hf) back
    have lin (i) (s : Finset ι) (P) : D.dfrac f' v Ψ ((∑ j ∈ s, B i j • f' j) * g) P =
        D.dfrac f' v Ψ g (∑ j ∈ s, B i j • MvPolynomial.pderiv j P) := by
      induction s using Finset.cons_induction with
      | empty => simpa using LinearMap.congr_fun ((o h).smul_right 0) P
      | cons j s _ ih =>
        have m (j) := Div.smul_hol (B i j) (z.mem j)
        rw [Finset.sum_cons, Finset.sum_cons, _root_.add_mul, (RF.ratOk_hol_mul (o h) (m j)).add_right (RF.ratOk_hol_mul (o h) (sum_mem fun j _ => m j)),
          smul_mul_assoc, (RF.ratOk_hol_mul (o h) (z.mem j)).smul_right, LinearMap.add_apply, LinearMap.smul_apply, ih, (o h).dfrac_pderiv, map_add, map_smul]
    have := RF.eq_C (P := Q - P) fun i => not_not.1 fun c => h.dfrac_ne_zero _ c ha hg (by
      rw [map_sub, map_sub, sub_eq_zero, ← ih, ← h.dfrac_pderiv, ← h.mul_dfrac _ (h.zeros.mem i), ← Q1,
        RF.mul_smul' ((o h).isFin _) (h.zeros.mem i), (o h).mul_dfrac _ (h.zeros.mem i), ← back, lin, RF.chain BA])
    rw [CompatibilityTheory.MvPolynomial.coeff_sub, Q2, RF.coeff_lin, sub_self, map_zero, sub_eq_zero] at this
    rw [Q1, this]

end IsRationalFractionData
end ArtinSoluble.C.Rec.Disc
