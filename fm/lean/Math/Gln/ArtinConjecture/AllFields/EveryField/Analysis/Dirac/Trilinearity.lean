import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.DistributionDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
namespace ArtinAllFields.EF.An.Dir
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology Function
variable {p N : ℕ} [hp : Fact p.Prime] {κ : Type} [Fintype κ]

section
open C.Rec
variable {ι X V : Type} [Fintype ι] {D : Disc p ι X} [DecidableEq ι] [TopologicalSpace V] {f : ι → X → ℂ_[p]} {v : V → X} {Ψ : V → ℂ_[p]}
  {g : X → ℂ_[p]} {w : κ → X → ℂ_[p]} (h : D.IsRationalFractionData f v Ψ g) (hw : ∀ i, w i ∈ D.hol) (lt : ∀ i a, Ψ a ≠ 0 → ‖w i (v a)‖ < 1)
include h hw lt

theorem rationalFractionSymbol_bdd (T : Finset κ) : ∃ B, ∀ m : κ → ℕ, ‖D.rationalFractionSymbol f v Ψ (∏ i ∈ T, w i ^ m i)‖ ≤ B := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨‖D.rationalFractionSymbol f v Ψ 1‖, by simp⟩
  | cons i T _ ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨A, hA⟩ := LocalModelProperties.rationalFractionSymbol_poly h (add_mem (hw i) (one_mem _)) fun a ha => by
      have := (lt i a ha).trans_eq (norm_one (α := ℂ_[p])).symm
      exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne).trans ((max_eq_right this.le).trans norm_one)
    refine ⟨|A| * B, fun m => ?_⟩
    have := (hA _ (Disc.hol_le_ratOn (prod_mem (t := T) fun i _ => pow_mem (hw i) (m i))) ((.X - 1) ^ m i)).2
    rw [map_pow, map_sub, map_one, Polynomial.aeval_X, add_sub_cancel_right] at this
    grw [Finset.prod_cons, this, ← hB m, ← le_abs_self]

theorem dfrac_bdd (Q) : ∃ B, ∀ m : κ → ℕ, ‖D.dfrac f v Ψ (∏ i, w i ^ m i) Q‖ ≤ B := by
  induction Q using MvPolynomial.induction_on' with
  | add _ _ a b => exact ⟨_, fun m => (congrArg norm (map_add _ _ _)).trans_le (norm_add_le_of_le (a.choose_spec m) (b.choose_spec m))⟩
  | monomial k c =>
    obtain ⟨B, hB⟩ := rationalFractionSymbol_bdd (Disc.RF.isRationalFractionData_pow h k) hw lt .univ
    simp only [Disc.dfrac_monomial, norm_smul]
    exact ⟨_, fun m => mul_le_mul_of_nonneg_left (hB m) (norm_nonneg _)⟩
end

variable {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {Ψ Ψ' : Matrix (Fin N) (Fin N) K → ℂ_[p]}

def mv : MvPolynomial (F.Idx N) ℂ_[p] →ₐ[ℂ_[p]] (F.Idx N → 𝔈.X) → ℂ_[p] :=
  AlgHom.pi fun x => MvPolynomial.aeval fun i => F.coord s (F.emb (!s, i.1)) x i.2.1 i.2.2

theorem mv_mem (g) : mv F s g ∈ (𝔈.disc (F.Idx N)).hol := by
  rw [MvPolynomial.aeval_unique (mv F s)]
  refine C.Rec.Disc.RF.aeval_hol (fun i => ?_) g
  convert F.coord_mem s (F.emb (!s, i.1)) i.2.1 i.2.2 using 1
  exact funext fun x => MvPolynomial.aeval_X _ _

theorem cvec_eq_cls_mv (g Q) : polynomialClassVector F s Ψ g Q = F.cls s Ψ (mv F s g) Q := rfl
theorem ok (h : IsCc Ψ) (g) : F.Ok s Ψ (mv F s g) := ⟨F.isZeros s, h.1, h.2, C.Rec.Disc.hol_le_ratOn (mv_mem F s g)⟩

theorem polynomialClassVector_smul (h : IsCc Ψ) (c : ℂ_[p]) (g Q) : polynomialClassVector F s Ψ (c • g) Q = c • polynomialClassVector F s Ψ g Q := by
  rw [cvec_eq_cls_mv, map_smul]; exact LinearMap.congr_fun ((ok F s h g).smul_right c) Q
theorem polynomialClassVector_add (h : IsCc Ψ) (g g' Q) : polynomialClassVector F s Ψ (g + g') Q = polynomialClassVector F s Ψ g Q + polynomialClassVector F s Ψ g' Q := by
  rw [cvec_eq_cls_mv, map_add]; exact LinearMap.congr_fun ((ok F s h g).add_right (ok F s h g')) Q

theorem tendsto_cvec_prod_pow_zero (h : IsCc Ψ) (Y : κ → MvPolynomial (F.Idx N) ℂ_[p]) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1)
    (le : ∀ j x, Ψ x ≠ 0 → ‖(Y j).eval fun i => embIn ℂ_[p] (F.emb (!s, i.1)) (x i.2.1 i.2.2)‖ ≤ r) (Q) :
    Tendsto (fun m : κ → ℕ => polynomialClassVector F s Ψ (∏ i, Y i ^ m i) Q) cofinite (𝓝 0) := by
  classical
  obtain ⟨c, c0, c1⟩ : ∃ c : ℂ_[p], r < ‖c‖ ∧ ‖c‖ < 1 := by
    obtain ⟨z, z0, z1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one z0 r1
    have n0 : n ≠ 0 := by rintro rfl; simpa using hn.trans z1
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero n0)
    rw [norm_pow] at hn z1
    exact ⟨c, lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) hn, (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 z1⟩
  obtain ⟨B, hB⟩ := dfrac_bdd (ok F s h 1) (fun i => mv_mem F s (c⁻¹ • Y i)) (fun i x hx => by
    rw [map_smul, Pi.smul_apply, norm_smul, norm_inv, inv_mul_lt_one₀ (r0.trans_lt c0)]
    simpa [mv, F.coord_pt] using (le i x hx).trans_lt c0) Q
  have t : Tendsto (fun m : κ → ℕ => ∑ i, m i) cofinite atTop := tendsto_atTop.2 fun n => eventually_cofinite.2 <|
    (Set.finite_Iic fun _ : κ => n).subset fun m hm i => (Finset.single_le_sum (f := m) (by simp) (Finset.mem_univ i)).trans (le_of_not_ge hm)
  refine squeeze_zero_norm (a := fun m => ‖c ^ ∑ i, m i‖ * B) (fun m => ?_)
    (by simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one c1).comp t).norm.mul_const B)
  have e : ∏ i, Y i ^ m i = (c ^ ∑ i, m i) • ∏ i, (c⁻¹ • Y i) ^ m i := by
    simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_smul, ← smul_pow, smul_inv_smul₀ (norm_pos_iff.1 (r0.trans_lt c0))]
  rw [e, polynomialClassVector_smul F s h, norm_smul, cvec_eq_cls_mv, map_prod]
  simp only [map_pow]
  exact mul_le_mul_of_nonneg_left (hB m) (norm_nonneg _)

variable (d : GL (Fin N) K →₀ C.Rec.M p (F.Idx N))

def err (Ψ g Q) := (d.sum fun x v => cfn F s Ψ g Q x • v) - polynomialClassVector F s Ψ g Q

variable {F s d}

theorem err_of_add {Ψ g Q Ψ₁ g₁ Q₁ Ψ₂ g₂ Q₂} (b : polynomialClassVector F s Ψ g Q = polynomialClassVector F s Ψ₁ g₁ Q₁ + polynomialClassVector F s Ψ₂ g₂ Q₂)
    (a : ∀ x, cfn F s Ψ g Q x = cfn F s Ψ₁ g₁ Q₁ x + cfn F s Ψ₂ g₂ Q₂ x) : err F s d Ψ g Q = err F s d Ψ₁ g₁ Q₁ + err F s d Ψ₂ g₂ Q₂ := by
  simp only [err, a, b, add_smul, Finsupp.sum_add]; abel

theorem err_of_smul {Ψ g Q Ψ₁ g₁ Q₁} {c : ℂ_[p]} (b : polynomialClassVector F s Ψ g Q = c • polynomialClassVector F s Ψ₁ g₁ Q₁)
    (a : ∀ x, cfn F s Ψ g Q x = c * cfn F s Ψ₁ g₁ Q₁ x) : err F s d Ψ g Q = c • err F s d Ψ₁ g₁ Q₁ := by
  simp only [err, a, b, mul_smul, smul_sub, Finsupp.smul_sum]

theorem err_add (h : IsCc Ψ) (g g' Q) : err F s d Ψ (g + g') Q = err F s d Ψ g Q + err F s d Ψ g' Q :=
  err_of_add (polynomialClassVector_add F s h g g' Q) fun x => by simp only [cfn, map_add]; ring
theorem err_smul (h : IsCc Ψ) (c : ℂ_[p]) (g Q) : err F s d Ψ (c • g) Q = c • err F s d Ψ g Q :=
  err_of_smul (polynomialClassVector_smul F s h c g Q) fun x => by simp only [cfn, MvPolynomial.smul_eval]; ring
theorem err_add' (g Q Q') : err F s d Ψ g (Q + Q') = err F s d Ψ g Q + err F s d Ψ g Q' :=
  err_of_add (LinearMap.map_add _ _ _) fun x => by simp only [cfn, map_add]; ring
theorem err_smul' (c : ℂ_[p]) (g Q) : err F s d Ψ g (c • Q) = c • err F s d Ψ g Q :=
  err_of_smul (LinearMap.map_smul _ _ _) fun x => by simp only [cfn, MvPolynomial.smul_eval]; ring

theorem err_sum {ι : Type} (T : Finset ι) (c : ι → ℂ_[p]) {Ψ : ι → Matrix (Fin N) (Fin N) K → ℂ_[p]} (h : ∀ i, IsCc (Ψ i)) (g Q) :
    err F s d (∑ i ∈ T, c i • Ψ i) g Q = ∑ i ∈ T, c i • err F s d (Ψ i) g Q := by
  have sm {Ψ} (h : IsCc Ψ) (c : ℂ_[p]) : err F s d (c • Ψ) g Q = c • err F s d Ψ g Q :=
    err_of_smul (LinearMap.congr_fun ((ok F s h g).smul_left c) Q) fun x => by simp only [cfn, Pi.smul_apply, smul_eq_mul]; ring
  refine And.right (a := IsCc (∑ i ∈ T, c i • Ψ i)) ?_
  induction T using Finset.cons_induction with
  | empty =>
    have z : IsCc (0 : Matrix (Fin N) (Fin N) K → ℂ_[p]) := ⟨.const 0, .zero⟩
    exact ⟨z, by simpa using sm z 0⟩
  | cons i T _ ih =>
    have k : IsCc (c i • Ψ i) := ⟨(h i).1.comp (c i * ·), (h i).2.comp_left (mul_zero (c i))⟩
    rw [Finset.sum_cons, Finset.sum_cons, ← ih.2, ← sm (h i)]
    exact ⟨⟨k.1.add ih.1.1, k.2.add ih.1.2⟩, err_of_add (LinearMap.congr_fun ((ok F s k g).add_left (ok F s ih.1 g)) Q)
      fun x => by simp only [cfn, Pi.add_apply]; ring⟩

open Metric in
theorem cc_balls {X : Type} [MetricSpace X] [IsUltrametricDist X] {Ψ : X → ℂ_[p]} (h : IsCc Ψ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → ∃ T : Finset X, ∑ a ∈ T, Ψ a • (closedBall a r).indicator 1 = Ψ := by
  classical
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric h.2 h.1.isOpen_fiber fun x _ => Set.mem_iUnion.2 ⟨Ψ x, rfl⟩
  filter_upwards [eventually_lt_nhds δ0] with r lt r0
  obtain ⟨S, sub, cov⟩ := h.2.elim_nhds_subcover (closedBall · r) fun x _ => closedBall_mem_nhds x r0
  obtain ⟨T, le, inj, im⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := (closedBall · r)) S (S.image (closedBall · r)) (by simp [Set.surjOn_image])
  have c {a x} (ha : a ∈ T) (hx : x ∈ closedBall a r) : Ψ a = Ψ x := by
    obtain ⟨y, hy⟩ := hδ a (sub a (le ha))
    exact (hy (mem_ball_self δ0)).trans (hy (closedBall_subset_ball lt hx)).symm
  refine ⟨T, funext fun x => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply]
  by_cases k : ∃ a ∈ T, x ∈ closedBall a r
  · obtain ⟨a, ha, hx⟩ := k
    rw [Finset.sum_eq_single_of_mem a ha, Set.indicator_of_mem hx, c ha hx]
    · simp
    · intro b hb ne
      rw [Set.indicator_of_notMem, smul_zero]
      exact fun m => ne (inj hb ha ((IsUltrametricDist.closedBall_eq_of_mem m).trans (IsUltrametricDist.closedBall_eq_of_mem hx).symm))
  · rw [Finset.sum_eq_zero fun a ha => by rw [Set.indicator_of_notMem fun m => k ⟨a, ha, m⟩, smul_zero], eq_comm]
    by_contra ne
    obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.1 (cov (subset_tsupport _ ne))
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 (im.ge (Finset.mem_image_of_mem _ ha))
    exact k ⟨b, hb, e ▸ hx⟩

end ArtinAllFields.EF.An.Dir
