import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.CanonicalGenerator

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
section
variable {O : Subgroup Q} {ψ c c' e : Q → ℂ_[p]}
theorem is_c1 (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : c 1 = 0 := by
  have := (z.2.2.2 1 (one_mem _) 1 (one_mem _)).2
  rw [mul_one, z.2.2.1, one_mul] at this
  exact left_eq_add.1 this
theorem is_e1 (h : HeisenbergCochainCondition O ψ c c' e) : e 1 = 0 := by
  have := h.2.2.2 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, is_c1 h.1, mul_zero, add_zero] at this
  exact left_eq_add.1 this
theorem is_ne (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {g : Q} (hg : g ∈ O) : ψ g ≠ 0 := fun k => by
  have := (z.2.2.2 g hg _ (inv_mem hg)).1
  rw [mul_inv_cancel, z.2.2.1, k, zero_mul] at this
  exact one_ne_zero this
theorem character_conj_of_cocycle (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {g w : Q} (hg : g ∈ O) (hw : w ∈ O) : ψ (g * w * g⁻¹) = ψ w := by
  have := (z.2.2.2 _ (mul_mem (mul_mem hg hw) (inv_mem hg)) g hg).1
  rw [inv_mul_cancel_right, (z.2.2.2 g hg w hw).1, mul_comm] at this
  exact (mul_right_cancel₀ (is_ne z hg) this).symm
theorem conj_invariant_of_vanishing_values (h : HeisenbergCochainCondition O ψ c c' e) {g w : Q} (hg : g ∈ O) (hw : w ∈ O) (h1 : ψ w = 1) (h2 : c w = 0) (h3 : c' w = 0) : e (g * w * g⁻¹) = e w := by
  have m := mul_mem (mul_mem hg hw) (inv_mem hg)
  have a := (h.2.1.2.2.2 _ m g hg).2
  have b := h.2.2.2 _ m g hg
  rw [inv_mul_cancel_right, (h.2.1.2.2.2 g hg w hw).2, h3, Pi.inv_apply ψ (_ * _), character_conj_of_cocycle h.1 hg hw, h1, inv_one] at a
  rw [inv_mul_cancel_right, h.2.2.2 g hg w hw, h2, show c' (g * w * g⁻¹) = 0 by linear_combination -a] at b
  linear_combination -b
theorem is_p1 (h : HeisenbergCochainCondition O ψ c c' e) {y : Q} (hy : y ∈ O) (j : ℕ) : ψ (y ^ j) = ψ y ^ j ∧ c (y ^ j) * (ψ y - 1) = c y * (ψ y ^ j - 1) ∧
    c' (y ^ j) * ψ y ^ j * (ψ y - 1) = c' y * ψ y * (ψ y ^ j - 1) ∧
    e (y ^ j) * (ψ y - 1) ^ 2 = j * (e y * (ψ y - 1) ^ 2 - c' y * ψ y * c y * (ψ y - 1)) + c' y * ψ y * c y * (ψ y ^ j - 1) := by
  induction j with
  | zero => simp [h.1.2.2.1, is_c1 h.1, is_c1 h.2.1, is_e1 h]
  | succ j ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have m := pow_mem hy j
    have q := inv_mul_cancel₀ (pow_ne_zero j (is_ne h.1 hy))
    rw [pow_succ y, (h.1.2.2.2 _ m y hy).1, (h.1.2.2.2 _ m y hy).2, (h.2.1.2.2.2 _ m y hy).2, h.2.2.2 _ m y hy, Pi.inv_apply, i1]
    push_cast
    exact ⟨by ring, by linear_combination i2, by linear_combination ψ y * i3 + c' y * ψ y * (ψ y - 1) * q, by linear_combination i4 + c y * (ψ y - 1) * i3⟩
theorem is_p2 (h : HeisenbergCochainCondition O ψ c c' e) {g y : Q} (hg : g ∈ O) (hy : y ∈ O) (n : ψ y ≠ 1) (j : ℕ) (k : ψ (g * y ^ j * g⁻¹) = 1) :
    e (g * y ^ j * g⁻¹) = j * (e y - c' y * ψ y * c y / (ψ y - 1)) := by
  obtain ⟨i1, i2, i3, i4⟩ := is_p1 h hy j
  rw [character_conj_of_cocycle h.1 hg (pow_mem hy j)] at k
  have n' := sub_ne_zero.2 n
  rw [← i1, k, sub_self, mul_zero] at i2 i3 i4
  rw [conj_invariant_of_vanishing_values h hg (pow_mem hy j) k (by simpa [n'] using i2) (by simpa [n'] using i3)]
  field_simp
  exact mul_right_cancel₀ n' (by linear_combination i4)
theorem is_p3 (h : HeisenbergCochainCondition O 1 c c' e) {g y : Q} (hg : g ∈ O) (hy : y ∈ O) (a : c y = 0) (b : c' y = 0) (j : ℕ) : e (g * y ^ j * g⁻¹) = j * e y := by
  have : c (y ^ j) = 0 ∧ c' (y ^ j) = 0 ∧ e (y ^ j) = j * e y := by
    induction j with
    | zero => simp [is_c1 h.1, is_c1 h.2.1, is_e1 h]
    | succ j ih =>
      have m := pow_mem hy j
      rw [pow_succ y, (h.1.2.2.2 _ m y hy).2, (h.2.1.2.2.2 _ m y hy).2, h.2.2.2 _ m y hy, ih.1, ih.2.1, ih.2.2, a, b]
      push_cast
      exact ⟨by ring, by ring, by ring⟩
  rw [conj_invariant_of_vanishing_values h hg (pow_mem hy j) rfl this.1 this.2.1, this.2.2]
theorem is_lin (a : ℂ_[p]) (x : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (y : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c') : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (a • c + c') :=
  ⟨x.1, (x.2.1.const_smul a).add y.2.1, x.2.2.1, fun u hu v hv => ⟨(x.2.2.2 u hu v hv).1, by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [(x.2.2.2 u hu v hv).2, (y.2.2.2 u hu v hv).2]; ring⟩⟩
end
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {X : ClosedCurveField p} (hp : p ≠ 2) (A : Cu X Q) (O : OpenSubgroup Q)
include hp
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem is_fld : ∃ L : IntermediateField (Qb p) X.Ω, L.FG ∧ X.PointwiseFixingSubgroup L = co_sub A.mp O.toSubgroup ∧ (L : Set X.Ω) = A.LayerFunctionSet O.toSubgroup ∧ A.t ∈ L ∧
    (X.PointwiseFixingSubgroup L).relIndex (X.PointwiseFixingSubgroup (insert A.t X.ConstantField₃)) ≠ 0 := by
  have ft : ∀ s ∈ A.J, s A.t = A.t := fun s hs => mem_Fx_iff_forall_apply_eq.1 (A.mp.ft hs) _ rfl
  obtain ⟨i, L, a, b, c, -⟩ := exists_fg_intermediateField_fx_eq ev_holds₂ hp A.mp.rc.1 (J := co_sub A.mp O.toSubgroup)
    (fun s hs => mem_Fx_insert_Cs_iff.2 ⟨ft s hs.1, fun a => mem_Fx_iff_forall_apply_eq.1 (A.mp.rc.2.2.1 hs.1) _ ⟨a, rfl⟩⟩) (gm_mem_of_rc (co_rc0 A.mp O))
  exact ⟨L, a, b, c, c.ge fun s hs => ft s hs.1, b ▸ i⟩
theorem is_key {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1) → Q} (mc : A.IsCuspMarking O.toSubgroup a b y) (O' : OpenSubgroup Q) (le : O' ≤ O) {c c' e : Q → ℂ_[p]}
    (he : HeisenbergCochainCondition O'.toSubgroup 1 c c' e) (z : A.bz 1 c = 0) (z' : A.bz 1 c' = 0) (T : Fin (n + 1) → ℂ_[p])
    (hT : ∀ k, ∀ q ∈ O, ∀ m : ℕ, q * y k ^ m * q⁻¹ ∈ O' → e (q * y k ^ m * q⁻¹) = m * T k) : ∑ k, T k = 0 := by
  classical
  obtain ⟨L, fg, hL, cL, tL, -⟩ := is_fld hp A O
  obtain ⟨L', fg', hL', cL', tL', fi⟩ := is_fld hp A O'
  obtain ⟨-, ⟨L0, e0, gn⟩, V, s, hV, cu⟩ := mc
  obtain rfl : L = L0 := SetLike.coe_injective (cL.trans e0.symm)
  rw [← cL] at hV
  have mL : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.J ∧ A.π s ∈ O := fun s => by rw [hL]; rfl
  have mL' : ∀ s, s ∈ X.PointwiseFixingSubgroup L' ↔ s ∈ A.J ∧ A.π s ∈ O' := fun s => by rw [hL']; rfl
  have ll : X.PointwiseFixingSubgroup L' ≤ X.PointwiseFixingSubgroup L := fun s hs => (mL s).2 ⟨((mL' s).1 hs).1, le ((mL' s).1 hs).2⟩
  have l : L ≤ L' := fun f hf => cL'.ge fun s hs => cL.le hf s ⟨hs.1, le hs.2⟩
  obtain ⟨n', V', s', -, ⟨r1, r2⟩, cg', -⟩ := inertia_presentation_of_base padicSimpson_w0 SurfaceActionWeightCriterion.curveGroupComparison_holds p X hp A.t A.B L g tL A.mp.ne gn (hL ▸ co_rc0 A.mp O)
  have pm : ∀ W, (∃ w w', IsParameterWithDlog A.t A.B W w w') → ∀ d ∈ X.PointwiseFixingSubgroup L, ∃ w w', IsParameterWithDlog A.t A.B (d • W) w w' := fun W ⟨w, w', h⟩ d hd =>
    ⟨w, w', (transcendental_and_mem_adjoin_and_pm_smul A.mp.rc.1 h).2.2.2.2.2.2.2 d (fx_le_fx_insert_Cs tL hd)⟩
  replace r2 : ∀ W, (∃ w w', IsParameterWithDlog A.t A.B W w w') → ∃! i, ∃ d ∈ X.PointwiseFixingSubgroup L, d • V' i = W := fun W ⟨w, w', h⟩ => r2 W w w' h
  have cp : ∀ W, A.IsCuspPlace W → ∃ w w', IsParameterWithDlog A.t A.B W w w' := fun W ⟨v, d, h1, h2, h3⟩ => exists_pm_iff_pl_and_notMem_PP.2 ⟨v, fun k => h3 (A.mp.ur W k d h1 h2)⟩
  choose j d dm hd using fun k => (r2 _ (cp _ (hV k).1)).exists
  have ji : Function.Injective j := fun k k' h => (cu _ (hV k').1).unique ⟨_, (mL _).1 (mul_mem (dm k') (inv_mem (dm k))), by
    rw [← hd k, ← hd k', h, mul_smul, inv_smul_smul]⟩ ⟨1, (mL _).1 (one_mem _), one_smul _ _⟩
  have alt : ∀ i, (∃ f ∈ X.PointwiseFixingSubgroup L, f • V' i = j.extend V V' i) ∧ IsCanonicalInertiaGenerator X L (j.extend V V' i) (j.extend s s' i) ∧ ∀ q ∈ O, ∀ m : ℕ,
      q * A.π (j.extend s s' i) ^ m * q⁻¹ ∈ O' → e (q * A.π (j.extend s s' i) ^ m * q⁻¹) = m * j.extend T 0 i := fun i => by
    by_cases h : ∃ k, j k = i
    · obtain ⟨k, rfl⟩ := h
      simp only [ji.extend_apply, (hV k).2.2]
      exact ⟨⟨_, dm k, hd k⟩, (hV k).2.1, hT k⟩
    simp only [Function.extend_apply' _ _ _ h]
    have : A.π (s' i) = 1 := by_contra fun k => by
      obtain ⟨k, ⟨f, f1, f2⟩, -⟩ := cu (V' i) ⟨(exists_pm_iff_pl_and_notMem_PP.1 (r1 i)).1, _, ((mL _).1 (cg' i).1).1, (cg' i).2.1, k⟩
      exact h ⟨k, (r2 _ (r1 i)).unique ⟨_, mul_mem ((mL f).2 f1) (dm k), by rw [mul_smul, hd, f2]⟩ ⟨1, one_mem _, one_smul _ _⟩⟩
    exact ⟨⟨1, one_mem _, one_smul _ _⟩, cg' i, fun q _ m _ => by simp [this, is_e1 he]⟩
  rw [Fintype.sum_of_injective j ji T (j.extend T 0) (fun i h => Function.extend_apply' _ _ _ h) fun k => (ji.extend_apply _ _ _).symm]
  generalize j.extend T 0 = T', j.extend s s' = σ, j.extend V V' = U at alt ⊢
  choose a1 a2 a3 using alt
  choose f fm hf using a1
  obtain ⟨N, D, κ, γ, D0, γm, rp, ct⟩ := is_cnt ll (fun k => fi (by rw [← Subgroup.relIndex_mul_relIndex _ _ _ ll (fx_le_fx_insert_Cs tL), k, zero_mul])) U (fun W => ∃ w w', IsParameterWithDlog A.t A.B W w w')
    (fun i i' q hq k => (r2 _ (r1 i')).unique ⟨_, mul_mem (inv_mem (fm i')) (mul_mem hq (fm i)), by rw [mul_smul, mul_smul, hf, k, ← hf, inv_smul_smul]⟩ ⟨1, one_mem _, one_smul _ _⟩)
    fun W w => by
      obtain ⟨i, ⟨q, hq, k⟩, -⟩ := r2 W w
      exact ⟨i, _, mul_mem hq (inv_mem (fm i)), by rw [← hf, mul_smul, inv_smul_smul, k]⟩
  have pU : ∀ i, ∃ w w', IsParameterWithDlog A.t A.B (γ i • U (κ i)) w w' := fun i => pm _ (hf _ ▸ pm _ (r1 _) _ (fm _)) _ (γm i)
  have cU := fun i => canonicalGenerator_pow_on_covering hp tL A.mp.rc.1 fg fg' l (exists_pm_iff_pl_and_notMem_PP.1 (pU i)).1 (canonicalGenerator_conj (γm i) (a2 (κ i)))
  have zc' : NodalCurveWithGroup.IsCharacterCocyclePair O'.toSubgroup 1 c' := inv_one (G := Q → ℂ_[p]) ▸ he.2.1
  obtain ⟨C, hC⟩ := O'.isClosed.isCompact.exists_bound_of_continuousOn zc'.2.1
  obtain ⟨u, u0, u1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (|C| + 1)⁻¹) (by positivity)
  have rc := co_rc A.mp O' (ρ := fun q => !![1, u * c' q, u * e q; 0, 1, c q; 0, 0, 1]) (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
      fin_cases i <;> fin_cases j
      exacts [continuousOn_const, zc'.2.1.const_smul u, he.2.2.1.const_smul u, continuousOn_const, continuousOn_const, he.1.2.1, continuousOn_const, continuousOn_const, continuousOn_const])
    (by simp [is_c1 he.1, is_c1 zc', is_e1 he, Matrix.one_fin_three]) fun v hv w hw => by
      rw [Matrix.mul_fin_three, (he.1.2.2.2 v hv w hw).2, (zc'.2.2.2 v hv w hw).2, he.2.2.2 v hv w hw]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have z2 := ((co_holds p X hp A.t A.B A.J Q A.π A.mp O').2 1 c' zc').2.1 (u - 1) c' zc'
  rw [show CocycleForm X A.t A.B A.π 1 c' = 0 from z', smul_zero, add_zero, show (u - 1) • c' + c' = fun q => u * c' q by ext; simp; ring] at z2
  have H := hz_holds₃ p X hp A.t A.B L' (fun s => u * c' (A.π s)) (c ∘ A.π) (fun s => u * e (A.π s)) 0 _ _ _ tL' A.mp.ne (hL' ▸ rc) (fun v hv => by
      have := (hC _ ((mL' v).1 hv).2).trans (le_abs_self C)
      rw [← one_div, lt_div_iff₀ (by positivity)] at u1
      rw [norm_mul]; nlinarith) (fun W w => congrFun z2 ⟨W, w⟩)
    (fun W w => A.mp.ne.imp fun b hb => ⟨hb, by rw [show cr X A.t 1 (c ∘ A.π) W = 0 from congrFun z ⟨W, w⟩]; simp⟩) (fun i => ⟨cU i, pU i⟩) fun W w w' h => rp W ⟨w, w', h⟩
  rw [mul_zero, norm_le_zero_iff, ← Finset.mul_sum, mul_eq_zero_iff_left (norm_pos_iff.1 u0)] at H
  refine (mul_eq_zero_iff_left (Nat.cast_ne_zero.2 D0)).1 ?_
  rw [← ct, ← H]
  refine Finset.sum_congr rfl fun i _ => ?_
  let π' : A.J →* Q := MonoidHom.mk' (fun s => A.π s) fun a b => A.mp.mul a a.2 b b.2
  have m1 := (mL _).1 (γm i)
  have k : ∀ m : ℕ, A.π ((γ i * σ (κ i) * (γ i)⁻¹) ^ m) = A.π (γ i) * A.π (σ (κ i)) ^ m * (A.π (γ i))⁻¹ := fun m => by
    have := map_pow π' (⟨_, m1.1⟩ * ⟨_, ((mL _).1 (a2 (κ i)).1).1⟩ * ⟨_, m1.1⟩⁻¹) m
    rwa [map_mul, map_mul, map_inv, conj_pow (a := π' _)] at this
  have m2 := ((mL' _).1 (cU i).1).2
  rw [k] at m2 ⊢
  exact (a3 _ _ m1.2 _ m2).symm
end ProPGrothendieck.HyperbolicCurves
