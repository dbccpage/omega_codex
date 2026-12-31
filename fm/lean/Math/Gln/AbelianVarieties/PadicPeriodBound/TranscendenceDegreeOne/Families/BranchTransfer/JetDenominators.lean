import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.GridCoordinateSizes
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.BlockMatrices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Tf
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
theorem num {n B T m u H Q : ℕ} (t : 2 * n + 2 ≤ T) (q : Q ≤ Real.exp (2 * T)) (q' : Q ≤ 3 ^ (T + 1)) (a : (m + u) * T ^ 4 ≤ H) (a' : H * T ≤ Q) (b : T ^ 3 ≤ m) :
    (∀ x ≤ m + u, (x ^ n : ℕ) ≤ Real.exp (T ^ 2) ∧ x ≤ Real.exp (T ^ 2) ∧ (x : ℝ) * T ^ 2 ≤ H) ∧
      ((((T ^ 3 : ℕ) : ℝ) + 1) * ((n * m : ℕ) + 1) * (B ^ (T * lb (n * m)) : ℕ)) ^ (2 * (n * m + T ^ 3)) ≤ Real.exp (8 * (n + 1) * (B + 1) * H) := by
  have t1 : 1 ≤ T := by omega
  have m1 : 1 ≤ m := (Nat.one_le_pow _ _ t1).trans b
  have e : ∀ i ≤ 4, (m + u) * T ^ i ≤ H := fun i l => (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right t1 l)).trans a
  have hQ : H ≤ Q := (Nat.le_mul_of_pos_right _ t1).trans a'
  have f : ∀ x ≤ Q, (x : ℝ) ≤ Real.exp (2 * T) := fun x l => (Nat.cast_le.2 l).trans q
  have e1 : (n + 2) * m ≤ Q := by have := e 1 (by omega); nlinarith
  have t' : (2 * n + 2 : ℝ) ≤ T := by exact_mod_cast t
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨fun x l => ?_, ?_⟩
  · have := f x (by have := e 0 (by omega); rw [pow_zero, mul_one] at this; omega)
    refine ⟨?_, this.trans (Real.exp_le_exp.2 (by nlinarith)), by exact_mod_cast (Nat.mul_le_mul_right _ l).trans (e 2 (by omega))⟩
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ x.cast_nonneg this n).trans (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by nlinarith))
  · have lb4 : lb (n * m) ≤ 4 * T := (Nat.log_mono_right (m := 2 ^ (4 * T)) (calc
      _ ≤ Q := by nlinarith
      _ ≤ (2 ^ 2) ^ (T + 1) := q'.trans (Nat.pow_le_pow_left (by norm_num) _)
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))).trans_eq (Nat.log_pow one_lt_two _)
    have N : ((B ^ (T * lb (n * m)) : ℕ) : ℝ) ≤ Real.exp (4 * T ^ 2 * B) := by
      rw [Nat.cast_pow]
      refine (pow_le_pow_left₀ B.cast_nonneg (b := Real.exp B) (by linarith [Real.add_one_le_exp B]) _).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by exact_mod_cast Nat.mul_le_mul_right _ (by nlinarith))
    have f1 := f (T ^ 3 + 1) (by nlinarith)
    have f2 := f (n * m + 1) (by nlinarith)
    rw [Nat.cast_succ] at f1 f2
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul (mul_le_mul f1 f2 (by positivity) (by positivity)) N (by positivity) (by positivity)) _).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    have : 2 * (n * m + T ^ 3) * (2 * T + 2 * T + 4 * T ^ 2 * B) ≤ 8 * (n + 1) * (B + 1) * H := calc
      _ ≤ 2 * ((n + 1) * m) * (4 * (B + 1) * T ^ 2) := Nat.mul_le_mul (by nlinarith) (by nlinarith)
      _ = 8 * (n + 1) * (B + 1) * (m * T ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by have := e 2 (by omega); nlinarith)
    exact Real.exp_le_exp.2 (by exact_mod_cast this)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ : ExponentialSizeIndexSets c.b} {p : BoxSides c.b Ax} {a₀ : BoxSides c.b c.V}
  {s : c.NodeClassWithJet} {W : Set Ax} {m m' h H : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {i : ℕ} {D₀ : NodeJetData Φ K s.z} (𝒥 : BranchDataOverField r i D₀)
variable (r p H) in
def Lw (t : Mat (fun _ => K) κ ι) : Prop := ∃ C : ℕ, ∀ᶠ j in c.UU, ∃ d : K, d ≠ 0 ∧ ∀ y x, t j y x = 0 ∨
  ∃ F y' x', t j y x = jetMatrixRepresentation (p.e j) (r.o.e j) F y' x' ∧ HasIntegralSize₂ (jetMatrixRepresentation (R := K) (p.e j) (r.o.e j)) (C * H j) (.C (.C d) * F)
theorem Lw.mem {t : Mat (fun _ => K) κ ι} (w : Lw p H r t) (q : c.S.AsymptoticMatrixCondition t) (y) : c.S.op t y ∈ c.BoundedElements₂ H κ ↔ y ∈ c.BoundedElements₂ H ι := by
  obtain ⟨C, w⟩ := w
  obtain ⟨θ, w⟩ := Lf.exists_fun_eventually_of_eventually_exists (P := fun j => Matrix (κ.ι j) (ι.ι j) (𝓞 K) × K) (r := fun j θ => θ.2 ≠ 0 ∧ θ.2 • t j = up θ.1 ∧ HasEntriesOfHouseLe (C * c.hb H j) θ.1) (w.mono fun j ⟨d, z, w⟩ => by
    have : ∀ y x, IsIntegral ℤ (d * t j y x) ∧ ∀ σ : K →+* ℂ, ‖σ (d * t j y x)‖ ≤ Real.exp (C * H j) := fun y x => by
      obtain e | ⟨F, y', x', e, w⟩ := w y x
      · simp [e, isIntegral_zero, Real.exp_nonneg]
      · have := w y' x'
        rw [map_mul, jetRepresentation_C, show jm _ _ = _ from jetHom_C _ d, kronecker_smul, one_kronecker_one, smul_mul, Matrix.one_mul, Matrix.smul_apply, ← e] at this
        exact ⟨this.1, fun σ => (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (card_pos_iff.2 ⟨y'⟩))).trans (this.2 σ)⟩
    exact ⟨(fun y x => ⟨_, (this y x).1⟩, d), z, rfl, fun y x σ => ((this y x).2 σ).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_right _ _) C.cast_nonneg))⟩)
  have u := admissible_scalar q (w.mono fun _ a => a.1)
  obtain ⟨a, a'⟩ := qC u (w.mono fun _ a => a.2.1)
  rw [← (lw.op_smul _ _ u).2, ← a']
  exact c.g.toGlobalLocalConeSystem.int_mem _ ι κ _ C (c.heightBound_admissible H) a (w.mono fun _ a => a.2.2) y
variable (z : SizeConditions (c := c) m m' h H) (d : Sid a₀ m) (o : Side p 1)
include z d o in
theorem low : ∃ C : ℕ, ∀ᶠ j in c.UU, ∃ d₁ d₂ : K, d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ IsUnit (𝒥.G j) ∧ (∀ x x', ∀ t ∈ insert (𝒥.D j).U (insert (𝒥.G j) (Set.range fun u => 𝒥.G j * (𝒥.D j).e u)),
    HasIntegralSize₂ (jetMatrixRepresentation (R := K) (p.e j) (r.o.e j)) (C * H j) (.C (.C d₁) * .C (t x x'))) ∧
    ∀ (t : r.a.ix.ι j) (x : a₀.ix.ι j), HasIntegralSize₂ (jetMatrixRepresentation (R := K) (p.e j) (r.o.e j)) (C * H j) (.C (.C d₂) * (𝒥.D j).ev (t ·) (.monomial (mon x) 1)) := by
  obtain ⟨B, B0, hB⟩ := 𝒥.hur
  obtain ⟨d₀, d0, y0⟩ : ∃ d₀ : ℕ, d₀ ≠ 0 ∧ ∀ i, IsIntegral ℤ (d₀ * s.y i) := by
    obtain ⟨y, a, e⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image s.y)
    refine ⟨y.natAbs, Int.natAbs_ne_zero.2 a, fun i => ?_⟩
    have := e _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [zsmul_eq_mul] at this
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases abs_choice y with u | u <;> rw [u]
    exacts [this, by simpa using this.neg]
  obtain ⟨Y, hY⟩ := (Set.finite_range fun x : Fin n × (K →+* ℂ) => ⌈‖x.2 (d₀ * s.y x.1)‖⌉₊).bddAbove
  refine ⟨1 + 8 * (n + 1) * (B + 1) + card c.V * (2 + (4 * n + 5)), ?_⟩
  filter_upwards [hB, z, d, o, r.side.1, r.side.2, r.ok, c.τ_top.eventually_ge_atTop (2 * n + 2 + d₀ + Y), c.eventually_logScale_le₂, c.two_pow, c.κ_pos,
    c.κτ_Q₀ 3 (r := 0) (by have := c.E_pos; omega) 1, c.Q_top.eventually_gt_atTop 0, (c.sc_top (i := 1) (by omega)).eventually_ge_atTop 1] with j hB z d o so sa ok T lg tp κ0 tq Q0 s1
  have b : c.τ j ^ 3 ≤ m j := by simp only [pow_zero] at tq; omega
  obtain ⟨u, v⟩ := num (n := n) (B := B) (by omega) ((Real.log_le_iff_le_exp (Nat.cast_pos.2 Q0)).1 lg) tp.2 z.2.2.1 z.2.2.2 b
  have sm : c.sc 1 j ≤ m j := (Nat.div_le_self _ _).trans z.1
  have T3 : c.τ j ≤ m j := (Nat.le_self_pow three_ne_zero _).trans b
  have cd : card (ExponentBox₅ (p.e j) × ExponentBox₅ (r.o.e j)) ≤ Real.exp (c.τ j ^ 2) := by simpa [o, so] using (u (m j) (by omega)).1
  have LH : (c.τ j : ℝ) ^ 2 ≤ H j := by simpa using (u 1 (by omega)).2.2
  have pt := fun (t : r.a.ix.ι j) (x : Ax) => sz_pt cd (one_le_pow₀ (Nat.one_le_cast.2 (by omega))) (t := t x) (d := r.d j) (b := r.b j x) (w := r.w j x) (u d₀ (by omega)).2.1
    (u _ (by have := (t x).2; have := sa x; omega)).2.1 (u (h j + 1) (by nlinarith)).1 fun i => ⟨y0 i, fun σ => (Nat.le_ceil _).trans (u _ ((hY ⟨(i, σ), rfl⟩).trans (by omega))).2.1⟩
  have pt' := (sz_pt cd (one_le_pow₀ (Nat.one_le_cast.2 (by omega))) (t := 0) (h := 0) (d := 0) (b := 0) (w := 0) (u d₀ (by omega)).2.1
    (u _ (by omega)).2.1 (u _ (by omega)).1 fun i => ⟨y0 i, fun σ => (Nat.le_ceil _).trans (u _ ((hY ⟨(i, σ), rfl⟩).trans (by omega))).2.1⟩).1
  let D : c.V → K := Sum.elim (fun _ => d₀) fun _ => r.d j * ∏ _ : Fin n, d₀ ^ h j
  have H0 : (0 : ℝ) ≤ H j := Nat.cast_nonneg _
  refine ⟨((B ^ (c.τ j * lb (n * m j))) ^ (n * m j + c.τ j ^ 3) * (n * m j).factorial : ℕ), ∏ x, D x ^ a₀.e j x, Nat.cast_ne_zero.2 (by positivity),
    Finset.prod_ne_zero_iff.2 fun x _ => pow_ne_zero _ (by cases x <;> simp [D, d0, ok.1]), hB.1, fun x x' t ht => ?_, fun t x => ?_⟩
  · rw [← map_mul]
    refine (sz_C cd (s := 8 * (n + 1) * (B + 1) * H j) fun β l => ?_).mono (by
      have : (0 : ℝ) ≤ card c.V * (2 + (4 * n + 5)) * H j := by positivity
      push_cast; linarith)
    obtain ⟨a, e, f⟩ := (hurwitz_series_holds n (n * m j) _ (pow_ne_zero _ B0)).2.2.2.2.2.2 K _ (t x x') β (by
      obtain rfl | rfl | ⟨w, rfl⟩ := ht
      exacts [(hB.2 _ x x').1, (hB.2 _ x x').2.1, (hB.2 _ x x').2.2 w]) (by simpa [so] using l)
    rw [MvPowerSeries.coeff_C_mul, ← e]
    exact ⟨a.2, fun σ => (f σ).trans v⟩
  · have := HasIntegralSize₂.mon (L := c.τ j ^ 2) (by simpa using sz_nat (K := K) cd (x := 1) (s := 0) (by simp)) (D := fun x => .C (.C (D x))) (F := (𝒥.D j).pt (t ·)) (e := a₀.e j) (a := (x ·))
      (s := Sum.elim (fun _ => 4 * c.τ j ^ 2) fun _ => (4 * n + 5) * (h j + 1) * c.τ j ^ 2) fun w => by
      refine and_assoc.1 ⟨?_, (x w).2.le⟩
      cases w
      · simp only [NodeFrameData.pt, D, Sum.elim_inl, map_natCast, (𝒥.is j).2.2.1]
        exact ⟨(sz_nat cd (u d₀ (by omega)).2.1).mono (by nlinarith), pt' _⟩
      · simp only [NodeFrameData.pt, D, Sum.elim_inr, (𝒥.is j).2.2.2.1]
        exact (pt t _).2 (ok.2.1 _) _ (o _) _ rfl
    rw [ev_mon, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_prod, map_prod]
    simp only [map_pow]
    refine this.mono ((add_le_add LH (Finset.sum_le_card_nsmul _ _ ((2 + (4 * n + 5)) * H j : ℝ) fun w _ => ?_)).trans (by
      have : (0 : ℝ) ≤ 8 * (n + 1) * (B + 1) * H j := by positivity
      rw [nsmul_eq_mul, Finset.card_univ]; push_cast; linarith))
    have n0 : (0 : ℝ) ≤ n * H j := by positivity
    rw [d w]
    cases w
    · have := (u (m j) (by omega)).2.2
      simp only [Sum.elim_inl]; linarith
    · have := mul_le_mul_of_nonneg_left (u (c.sc 1 j * (h j + 1)) (by nlinarith)).2.2 (by positivity : (0 : ℝ) ≤ 4 * n + 5)
      simp only [Sum.elim_inr]; push_cast at this; linarith
include z d o in
theorem xi_jetDenominator_condition : Lw p H r (xi 𝒥.D p r.o r.a ι a₀) := let ⟨C, a⟩ := low 𝒥 z d o
  ⟨C + C, a.mono fun j ⟨d₁, d₂, a₁, a₂, _, u, v⟩ => ⟨d₁ * d₂, mul_ne_zero a₁ a₂, fun y x => by
    rw [xi]; split_ifs
    · refine .inr ⟨_, _, _, rfl, ?_⟩
      rw [map_mul, map_mul, mul_mul_mul_comm, Nat.cast_add, add_mul]
      exact (u _ _ _ (.inl rfl)).mul (v _ _)
    · exact .inl rfl⟩⟩
theorem datumMatrix_one {j} (D : c.NodeFrameData j K) {P : Type} [Subsingleton P] [i : DecidableEq P] : sI D (1 : Matrix P P _) = fun y x => .C (D.e ((c.eF j x.1.1)⁻¹ * c.eF j y.1.1) y.2 x.2) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  ext1 y x
  rw [sI, ite_self, Subsingleton.elim y.1.2 x.1.2, one_apply_eq, mul_one]
theorem isUnit_sigmaMatrix (j) : IsUnit (sM 𝒥.D p r.o r.a (M := one c.b) 1 j) := by
  have e := (𝒥.is j).2.2.2.2.1.idm
  rw [sheetMatrix_eq]
  refine isUnit_localBlockMatrix fun _ => .of_mul_eq_one (fun y x => .C ((𝒥.D j).e ((c.eF j y.1.1)⁻¹ * c.eF j x.1.1) y.2 x.2)) (Matrix.ext fun y x => ?_)
  have : ∑ w, (𝒥.D j).e ((c.eF j w)⁻¹ * c.eF j y.1.1) * (𝒥.D j).e ((c.eF j w)⁻¹ * c.eF j x.1.1) = if y.1.1 = x.1.1 then 1 else 0 := by
    simp only [(e.2 _).1, mul_right_inj, (c.eF j).apply_eq_iff_eq]
    split_ifs
    · rw [← e.1]; exact sum_equiv ((c.eF j).trans (((Equiv.inv _).trans (Equiv.mulRight (c.eF j y.1.1))).trans (c.eF j).symm)) _ _ fun _ => by simp
    · simp
  have := congrArg (fun t => (MvPolynomial.C (t y.2 x.2) : Aj Ax n K)) this
  simp only [Matrix.sum_apply, mul_apply, map_sum, map_mul] at this
  rw [Pi.one_apply, Pi.one_apply, datumMatrix_one]
  simp only [Matrix.mul_apply, sum_prod_type, sum_unique, this]
  by_cases f : y = x
  · rw [f, if_pos rfl, one_apply_eq, one_apply_eq, map_one]
  · rw [one_apply_ne f]; split_ifs with u
    exacts [by rw [one_apply_ne fun v => f (Prod.ext (Prod.ext u rfl) v), map_zero], map_zero _]
abbrev Un' (t : Mat (fun _ => K) ι ι) (j : ℕ) : Prop := IsUnit (t j)
theorem isUnit_sheetMatrix (j) : Un' (sM 𝒥.D p r.o r.a (M := one c.b) 1) j := by unfold Un'; convert isUnit_sigmaMatrix (p := p) 𝒥 j
include z d o in
theorem sheetMatrix_apply_mem (y) : c.S.op (sM 𝒥.D p r.o r.a (M := one c.b) 1) y ∈ c.BoundedElements₂ H _ ↔ y ∈ c.BoundedElements₂ H _ := by
  obtain ⟨C, a⟩ := low 𝒥 z d o
  let t : Mat (fun _ => K) ((c.Fx.mul (one c.b)).mul (BranchTransferAuxiliary p r.o r.a)) ((c.Fx.mul (one c.b)).mul (BranchTransferAuxiliary p r.o r.a)) := fun j =>
    bm _ _ _ fun _ => (1 : Matrix ((c.Fx.mul (one c.b)).ι j) _ _) ⊗ₖ (𝒥.G j).map MvPolynomial.C
  have q : c.S.AsymptoticMatrixCondition t := qU (a.mono fun j ⟨_, _, _, _, u, _⟩ => by
    convert isUnit_localBlockMatrix (κ := (c.Fx.mul (one c.b)).ι j) (β' := c.β.ι j) (p := p.e j) (a := r.a.e j) (o := r.o.e j) (t := fun _ => 1 ⊗ₖ (𝒥.G j).map MvPolynomial.C)
      fun _ => isUnit_one.kronecker (u.map (RingHom.mapMatrix MvPolynomial.C)))
  have q' : c.S.AsymptoticMatrixCondition (sM 𝒥.D p r.o r.a (M := one c.b) 1) := qU (.of_forall (isUnit_sheetMatrix 𝒥))
  rw [← Lw.mem (r := r) (p := p) ⟨C, a.mono fun j ⟨d₁, _, a₁, _, _, u, _⟩ => ⟨d₁, a₁, fun y x => ?_⟩⟩ q, ← lw.op_mul _ _ q q']
  · refine Lw.mem (r := r) (p := p) ⟨C, a.mono fun j ⟨d₁, _, a₁, _, _, u, _⟩ => ⟨d₁, a₁, fun y x => ?_⟩⟩ (lw.qi_mul _ _ q q') y
    simp only [t]
    rw [sheetMatrix_eq, localBlockMatrix_mul, bm]; split_ifs
    · refine .inr ⟨_, _, _, rfl, ?_⟩
      convert u y.2.1 x.2.1 _ (.inr (.inr ⟨(c.eF j x.1.1)⁻¹ * c.eF j y.1.1, rfl⟩))
      rw [Pi.one_apply, Pi.one_apply, datumMatrix_one, one_kronecker_mul_apply]; simp only [Matrix.mul_apply, map_sum, map_mul]; rfl
    · exact .inl rfl
  · simp only [t, bm, kronecker_apply, one_apply]; split_ifs
    exacts [.inr ⟨_, _, _, rfl, by rw [one_mul]; exact u _ _ _ (.inr (.inl rfl))⟩, .inl (by simp), .inl rfl]

end TranscendenceDegreeOne.E.Tf
