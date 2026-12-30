import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Uniqueness

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace ProPGrothendieck.SenTheoryCharts
theorem le_span_fixed_vectors_of_stable {G C n : Type} [Group G] [Field C] [MulSemiringAction G C] [Fintype n] (U : Set G) (V : Submodule C (n → C))
    (h : ∀ g ∈ U, ∀ v ∈ V, (fun i => g • v i) ∈ V) : V ≤ Submodule.span C {v | v ∈ V ∧ ∀ g ∈ U, (fun i => g • v i) = v} := by
  classical
  suffices k : ∀ S : Finset n, ∀ v ∈ V, (∀ i ∉ S, v i = 0) → v ∈ Submodule.span C {v | v ∈ V ∧ ∀ g ∈ U, (fun i => g • v i) = v} from
    fun v hv => k Finset.univ v hv (by simp)
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro v hv hS
    by_cases c : ∃ w ∈ V, w ≠ 0 ∧ ∃ i ∈ S, ∀ j ∉ S.erase i, w j = 0
    · obtain ⟨w, hw, w0, i, hi, hj⟩ := c
      obtain ⟨j, j0⟩ := Function.ne_iff.1 w0
      have j0 : w j ≠ 0 := j0
      have jS : j ∈ S := Finset.mem_of_mem_erase (by_contra fun e => j0 (hj j e))
      have a := ih _ (Finset.erase_ssubset hi) w hw hj
      have b := ih _ (Finset.erase_ssubset jS) (v - (v j / w j) • w) (V.sub_mem hv (V.smul_mem _ hw)) fun l hl => by
        by_cases e : l = j
        · subst e; simp [j0]
        · have l1 : l ∉ S := fun z => hl (Finset.mem_erase.2 ⟨e, z⟩)
          simp [hS l l1, hj l fun z => l1 (Finset.mem_of_mem_erase z)]
      simpa using Submodule.add_mem _ b (Submodule.smul_mem _ (v j / w j) a)
    · by_cases v0 : v = 0
      · simp [v0]
      obtain ⟨j, j0⟩ := Function.ne_iff.1 v0
      have j0 : v j ≠ 0 := j0
      have jS : j ∈ S := by_contra fun e => j0 (hS j e)
      have hw := V.smul_mem (v j)⁻¹ hv
      have : v = v j • (v j)⁻¹ • v := by simp [smul_smul, j0]
      rw [this]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨hw, fun g hg => ?_⟩)
      by_contra e
      refine c ⟨_, V.sub_mem (h g hg _ hw) hw, sub_ne_zero.2 e, j, jS, fun l hl => ?_⟩
      by_cases e : l = j
      · subst e; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ j0, smul_one, sub_self]
      · simp [hS l fun z => hl (Finset.mem_erase.2 ⟨e, z⟩)]
theorem mulVec_sub_smul_eq_nilpotentPart_mulVec {C n : Type} [Field C] [Fintype n] [DecidableEq n] {Θ ν : Matrix n n C} (h1 : IsNilpotent ν) (h2 : Commute Θ ν)
    (h3 : Module.End.IsSemisimple (toLin' (Θ - ν))) {z : C} {v : n → C} {m : ℕ} (h : (Θ - z • 1) ^ m *ᵥ v = 0) : Θ *ᵥ v - z • v = ν *ᵥ v := by
  obtain ⟨r, hr⟩ := h1.neg
  have c : Commute (-ν) (Θ - z • 1) := (h2.symm.sub_right ((Commute.one_right ν).smul_right z)).neg_left
  have e : (-ν + (Θ - z • 1)) ^ (r + m) *ᵥ v = 0 := by
    rw [c.add_pow', sum_mulVec]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx : x.1 + x.2 = r + m := by simpa using hx
    rw [smul_mulVec, ← mulVec_mulVec]
    rcases le_total r x.1 with a | a
    · rw [pow_eq_zero_of_le a hr]; simp
    · obtain ⟨d, hd⟩ : ∃ d, x.2 = d + m := ⟨x.2 - m, by omega⟩
      rw [hd, pow_add, ← mulVec_mulVec, h]; simp
  have m1 : v ∈ Module.End.maxGenEigenspace (toLin' (Θ - ν)) z := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨r + m, ?_⟩
    rw [← e, ← toLin'_apply, toLin'_pow]
    congr 2
    simp only [map_add, map_sub, map_neg, map_smul, toLin'_one]
    rw [Module.End.one_eq_id]; abel
  rw [h3.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff, toLin'_apply, sub_mulVec] at m1
  rw [← m1]; abel
variable {p : ℕ} [Fact p.Prime]
theorem exists_mulVec_sub_eq_exp_mulVec_sub (hp : p ≠ 2) {n : Type} [Fintype n] [DecidableEq n] (M : Mx n ℂ_[p]) (hM : ‖M‖ ≤ (p : ℝ)⁻¹) {z : ℂ_[p]} (hz : ‖z‖ ≤ (p : ℝ)⁻¹)
    (V : Submodule ℂ_[p] (n → ℂ_[p])) (hV : ∀ v ∈ V, mulVec M v ∈ V) {u} (hu : u ∈ V) : ∃ h ∈ V, mulVec M h - z • h = mulVec (exp M : Mx n ℂ_[p]) u - exp z • u := by
  let N : Matrix n n ℂ_[p] := M
  let f : (n → ℂ_[p]) →ₗ[ℂ_[p]] n → ℂ_[p] := N.mulVecLin - z • LinearMap.id
  show _ ∈ V.map f
  let g : Mx n ℂ_[p] →+ n → ℂ_[p] := AddMonoidHom.mk' (fun x => mulVec x u) fun a b => add_mulVec (a : Matrix n n ℂ_[p]) b u
  have gc : Continuous g := Continuous.matrix_mulVec (X := Matrix n n ℂ_[p]) continuous_id continuous_const
  have s1 := ((ex_holds₂ p _ hp (Mx.one_le (by simp))).1 M M hM hM).1.map g gc
  have s2 := ((ex_holds₂ p ℂ_[p] hp (by simp)).1 z z hz hz).1.smul_const u
  have k : ∀ j : ℕ, (N ^ j) *ᵥ u ∈ V ∧ (N ^ j) *ᵥ u - z ^ j • u ∈ V.map f := fun j => by
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      rw [pow_succ', ← mulVec_mulVec]
      refine ⟨hV _ ih.1, ?_⟩
      convert Submodule.add_mem _ (Submodule.mem_map_of_mem ih.1) (Submodule.smul_mem _ z ih.2) using 1
      simp only [f, LinearMap.sub_apply, mulVecLin_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_sub, smul_smul, pow_succ']
      abel
  refine (V.map f).closed_of_finiteDimensional.mem_of_tendsto (s1.sub s2) (.of_forall fun S => Submodule.sum_mem _ fun j _ => ?_)
  have := ((V.map f).restrictScalars ℚ_[p]).smul_mem (j.factorial : ℚ_[p])⁻¹ (k j).2
  rw [smul_sub, ← smul_mulVec, ← smul_assoc] at this
  exact this
theorem norm_mul_intCast_le_inv_prime (k : ℤ) {z : ℂ_[p]} (hz : ‖z‖ ≤ (p : ℝ)⁻¹) : ‖z * k‖ ≤ (p : ℝ)⁻¹ := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ k)).trans hz
theorem padic_exp_mul_intCast (hp : p ≠ 2) (k : ℤ) {z : ℂ_[p]} (hz : ‖z‖ ≤ (p : ℝ)⁻¹) : exp (z * k) = exp z ^ k := by
  have z0 := (exp_unit ex_holds₂ hp (by simp) hz).ne_zero
  have a : ∀ j : ℤ, exp (z * (j + 1 : ℤ)) = exp (z * j) * exp z := fun j => by
    rw [← ((ex_holds₂ p ℂ_[p] hp (by simp)).1 _ _ (norm_mul_intCast_le_inv_prime j hz) hz).2.2 (Commute.all _ _)]; push_cast; rw [mul_add_one]
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih => rw [a, ih, zpow_add_one₀ z0]
  | pred j ih => rw [zpow_sub_one₀ z0, ← ih, eq_mul_inv_iff_mul_eq₀ z0, ← a, sub_add_cancel]
theorem exists_openSubgroup_of_eventually_nhds_one {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {Z : H → Prop} (h : ∀ᶠ t in nhds 1, Z t) : ∃ U : OpenSubgroup H, ∀ t ∈ U, Z t := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  obtain ⟨S, h1, h2, h3⟩ := eventually_nhds_iff.1 h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h2 h3
  exact ⟨U.toOpenSubgroup, fun t ht => h1 t (hU ht)⟩
theorem exists_mem_openSubgroup_cH_ne_one (eg : SenEigenvectors) (hp : p ≠ 2) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (U : OpenSubgroup H) : ∃ t ∈ U, cH t ≠ 1 := by
  by_contra c
  push Not at c
  have := eg p H Unit 1 0 1 1 hp hH continuous_const ⟨1, .of_forall fun s l _ _ => by simp; exact Matrix.map_one _ (smul_zero s.1.1) (smul_one s.1.1)⟩ (by
    filter_upwards [U.mem_nhds_one] with s hs
    rw [c s hs]; ext; simp; exact smul_one s.1.1)
  simpa using congrFun this ()
theorem mulVec_mem_and_exists_of_stable_submodule (eg : SenEigenvectors) (hp : p ≠ 2) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {n : Type} [Fintype n] [DecidableEq n] {ρ : H →* Matrix n n ℚ_[p]} {Θ}
    (h : IsSenOperator ρ Θ) {Z : H → Prop} (hZ : ∀ᶠ t in nhds 1, Z t) : ∃ (P : GL n ℂ_[p]) (A : Matrix n n ℂ_[p]) (U : OpenSubgroup H), Θ * P = P * A ∧ ∀ t ∈ U, Z t ∧ A.map (t.1 • ·) = A ∧
      ∃ M M' : Matrix n n ℂ_[p], bc (ρ t) * P.1.map (t.1 • ·) = P * M ∧ M' * M = 1 ∧ ∀ V : Submodule ℂ_[p] (n → ℂ_[p]), (∀ v ∈ V, A *ᵥ v ∈ V) → ∀ u ∈ V, M' *ᵥ u ∈ V ∧
        ∀ k : ℤ, ∃ h ∈ V, A *ᵥ h - (k : ℂ_[p]) • h = M *ᵥ u - zC p (cH t) ^ k • u := by
  obtain ⟨P, h⟩ := h
  let Q : (Mx n ℂ_[p])ˣ := P
  let T : Mx n ℂ_[p] := Θ
  let A : Mx n ℂ_[p] := Q⁻¹.1 * (T * Q)
  let R : H → Mx n ℂ_[p] := fun t => bc (ρ t)
  have q : T * Q = Q * A := (Units.mul_inv_cancel_left _ _).symm
  have e : ∀ (l : ℤ_[p]) (x : Matrix n n ℂ_[p]), zC p l • x = (l : ℚ_[p]) • x := fun l x => Matrix.ext fun i j => (Algebra.smul_def (l : ℚ_[p]) (x i j)).symm
  have o : ‖(1 : Mx n ℂ_[p])‖ ≤ 1 := Mx.one_le (by simp)
  have iso : ∀ (σ : padicAbsGaloisGroup p) (x : Mx n ℂ_[p]), ‖σ • x‖ = ‖x‖ := Mx.iso norm_padicAbsGalois_smul
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  obtain ⟨ε, ε0, hε⟩ := exists_pos_forall_norm_smul_le (p := p) A p0
  have sm : ∀ᶠ t : H in nhds 1, ‖(cH t : ℤ_[p]) - 1‖ < min 1 ε :=
    (((inertiaCyclotomicChar_cont.comp continuous_subtype_val).sub continuous_const).norm.continuousAt (x := (1 : H))).eventually_lt continuousAt_const (by simp [ε0])
  obtain ⟨U, hU⟩ := exists_openSubgroup_of_eventually_nhds_one hH (h.and (sm.and hZ))
  have a : ∀ t ∈ U, ∀ l : ℤ_[p], ‖l‖ < 1 → exp (l : ℚ_[p]) = (cH t : ℤ_[p]) → R t * t.1.1 • Q.1 = Q * exp ((l : ℚ_[p]) • A) := fun t ht l a b => by
    have := (hU t ht).1 l a ((exp_zC_eq_zC_iff ex_holds₂ hp a).2 b)
    rw [e] at this
    rw [← exp_smul_mul_unit_eq_unit_mul_exp_smul Q q]
    exact this
  have b : ∀ t ∈ U, ∃ l : ℤ_[p], ‖l‖ < 1 ∧ exp (l : ℚ_[p]) = (cH t : ℤ_[p]) ∧ ‖(l : ℚ_[p]) • A‖ ≤ (p : ℝ)⁻¹ := fun t ht => by
    have := lt_min_iff.1 (hU t ht).2.1
    obtain ⟨l, l1, l2, l3⟩ := exp_log ex_holds₂ hp ((PadicInt.norm_lt_one_iff_dvd _).1 this.1)
    exact ⟨l, l1, l2, hε l (l3 ▸ this.2.le)⟩
  obtain ⟨t, t1, g2⟩ := exists_mem_openSubgroup_cH_ne_one eg hp hH U
  obtain ⟨m, m1, m2, m3⟩ := b t t1
  have m0 : (m : ℚ_[p]) ≠ 0 := fun z => g2 (Units.ext (Subtype.ext (by rw [z, exp_zero] at m2; exact m2.symm)))
  refine ⟨P, A, U, q, fun s s1 => ⟨(hU s s1).2.2, ?_⟩⟩
  obtain ⟨l, l1, l2, l3⟩ := b s s1
  have l4 : ‖-((l : ℚ_[p]) • A)‖ ≤ (p : ℝ)⁻¹ := by rwa [norm_neg]
  refine ⟨?_, (exp ((l : ℚ_[p]) • A) : Mx n ℂ_[p]), (exp (-((l : ℚ_[p]) • A)) : Mx n ℂ_[p]), a s s1 l l1 l2, ?_, fun V hV u hu => ?_⟩
  · have c := a (s * t) (mul_mem s1 t1) (l + m) ((PadicInt.nonarchimedean _ _).trans_lt (max_lt l1 m1)) (by
      rw [PadicInt.coe_add, ((ex_holds₂ p ℚ_[p] hp (by simp)).1 _ _ (norm_coe_le_inv_prime_of_norm_lt_one l1) (norm_coe_le_inv_prime_of_norm_lt_one m1)).2.2 (Commute.all _ _), l2, m2]; simp [cH])
    have u : R (s * t) = R s * R t := by
      simp only [R, map_mul]; exact Matrix.map_mul
    have f : s.1.1 • R t = R t := Matrix.ext fun _ _ => padicAbsGalois_smul_algebraMap _ _
    rw [u, show (s * t).1.1 = s.1.1 * t.1.1 from rfl, mul_smul, mul_assoc, ← f, ← smul_mul', a t t1 m m1 m2, smul_mul', ← mul_assoc, a s s1 l l1 l2, PadicInt.coe_add, add_smul,
      ((ex_holds₂ p _ hp o).1 _ _ l3 m3).2.2 (((Commute.refl A).smul_left _).smul_right _), mul_assoc, Units.mul_right_inj,
      (exp_unit ex_holds₂ hp o l3).mul_right_inj, act_exp ex_holds₂ hp o iso _ m3] at c
    have := ((ex_holds₂ p _ hp o).1 _ _ ((iso s.1.1 _).trans_le m3) m3).2.1
    rw [c, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, act_smul iso] at this
    exact smul_right_injective _ m0 this
  · have := ((ex_holds₂ p _ hp o).1 _ _ l4 l3).2.2 (Commute.refl _).neg_left
    rw [neg_add_cancel, exp_zero] at this
    exact this.symm
  have w : ∀ v, mulVec ((l : ℚ_[p]) • A : Mx n ℂ_[p]) v = mulVec A (zC p l • v) := fun v => by
    have : ∀ B : Matrix n n ℂ_[p], ((l : ℚ_[p]) • B) *ᵥ v = B *ᵥ (zC p l • v) := fun B => by rw [mulVec_smul, ← smul_mulVec, e]
    exact this A
  have w' : ∀ v ∈ V, mulVec (-((l : ℚ_[p]) • A) : Mx n ℂ_[p]) v ∈ V := fun v hv =>
    (neg_mulVec v ((l : ℚ_[p]) • A : Mx n ℂ_[p])).symm ▸ V.neg_mem (w v ▸ hV _ (V.smul_mem _ hv))
  have zl : ‖zC p l‖ ≤ (p : ℝ)⁻¹ := (padicComplex_norm_algebraMap _).trans_le (norm_coe_le_inv_prime_of_norm_lt_one l1)
  refine ⟨?_, fun k => ?_⟩
  · obtain ⟨y, hy, ey⟩ := exists_mulVec_sub_eq_exp_mulVec_sub hp _ l4 (z := 0) (by simp) V w' hu
    rw [← sub_eq_iff_eq_add.1 ey.symm |>.symm]
    exact V.add_mem (V.sub_mem (w' y hy) (V.smul_mem _ hy)) (V.smul_mem _ hu)
  · obtain ⟨y, hy, ey⟩ := exists_mulVec_sub_eq_exp_mulVec_sub hp _ l3 (norm_mul_intCast_le_inv_prime k zl) V (fun v hv => w v ▸ hV _ (V.smul_mem _ hv)) hu
    rw [padic_exp_mul_intCast hp k zl, (exp_zC_eq_zC_iff ex_holds₂ hp l1).2 l2, w, mul_comm, ← smul_smul] at ey
    exact ⟨_, V.smul_mem _ hy, ey⟩
theorem le_span_eigenvectors_mod_nilpotentPart (eg : SenEigenvectors) (hp : p ≠ 2) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {n : Type} [Fintype n] [DecidableEq n] {ρ : H →* Matrix n n ℚ_[p]} {Θ ν}
    (h : IsSenOperator ρ Θ) (h1 : IsNilpotent ν) (h2 : Commute Θ ν) (h3 : Module.End.IsSemisimple (toLin' (Θ - ν))) (W : Submodule ℂ_[p] (n → ℂ_[p])) (hW : ∀ x ∈ W, Θ *ᵥ x ∈ W)
    (hs : ∀ᶠ t : H in nhds 1, ∀ x ∈ W, bc (ρ t) *ᵥ (fun i => t.1 • x i) ∈ W) (hz : ∀ x ∈ W, x ≠ 0 → ∀ z : ℂ_[p], Θ *ᵥ x = z • x → ∃ k : ℤ, z = k) :
    ∃ U : OpenSubgroup H, W ≤ Submodule.span ℂ_[p] {x | x ∈ W ∧ ∃ k : ℤ, ∀ t ∈ U, ∃ h ∈ W, bc (ρ t) *ᵥ (fun i => t.1 • x i) - zC p (cH t) ^ k • x = ν *ᵥ h} := by
  obtain ⟨P, A, U, q, hU⟩ := mulVec_mem_and_exists_of_stable_submodule eg hp hH h hs
  refine ⟨U, ?_⟩
  have mv : ∀ (t : H) (B : Matrix n n ℂ_[p]) y, (fun i => t.1 • (B *ᵥ y) i) = B.map (t.1 • ·) *ᵥ fun i => t.1 • y i := fun t B y =>
    funext fun i => RingHom.map_mulVec (MulSemiringAction.toRingHom _ ℂ_[p] t.1.1) B y i
  have ge : ∀ z x, x ∈ Module.End.genEigenspace (toLin' Θ) z ⊤ ↔ ∃ m, (Θ - z • 1) ^ m *ᵥ x = 0 := fun z x => by
    refine (Module.End.mem_maxGenEigenspace _ _ _).trans (exists_congr fun m => ?_)
    rw [← toLin'_apply, toLin'_pow, map_sub, map_smul, toLin'_one, Module.End.one_eq_id]
  have pz : ∀ y, P.1 *ᵥ y = 0 ↔ y = 0 := fun y => ⟨fun e => by
    have := congrArg (P⁻¹.1 *ᵥ ·) e
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] using this, fun e => by rw [e, mulVec_zero]⟩
  have pa : ∀ y, P.1 *ᵥ A *ᵥ y = Θ *ᵥ P.1 *ᵥ y := fun y => by rw [mulVec_mulVec, mulVec_mulVec, q]
  refine (Submodule.eq_iSup_inf_genEigenspace (f := toLin' Θ) ⊤ hW (Module.End.iSup_maxGenEigenspace_eq_top _)).le.trans (iSup_le fun z x hx => ?_)
  by_cases x0 : x = 0
  · simp [x0]
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, z = k := by
    obtain ⟨m, hm⟩ := (ge z x).1 hx.2
    have hx := hx.1
    induction m generalizing x with
    | zero => exact absurd (by simpa using hm) x0
    | succ m ih =>
      rw [pow_succ, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec] at hm
      by_cases e : Θ *ᵥ x - z • x = 0
      · exact hz x hx x0 z (sub_eq_zero.1 e)
      · have := W.sub_mem (hW x hx) (W.smul_mem z hx)
        exact ih _ ⟨this, (ge _ _).2 ⟨m, hm⟩⟩ e hm this
  let V := (W ⊓ Module.End.genEigenspace (toLin' Θ) (k : ℂ_[p]) ⊤).comap P.1.mulVecLin
  have pk : ∀ m y, (Θ - (k : ℂ_[p]) • 1) ^ m *ᵥ P.1 *ᵥ y = 0 ↔ (A - (k : ℂ_[p]) • 1) ^ m *ᵥ y = 0 := fun m y => by
    have : SemiconjBy P.1 (A - (k : ℂ_[p]) • 1) (Θ - (k : ℂ_[p]) • 1) := by
      unfold SemiconjBy; rw [mul_sub, sub_mul, q]; simp
    rw [mulVec_mulVec, ← (this.pow_right m).eq, ← mulVec_mulVec, pz]
  have hV : ∀ y, y ∈ V ↔ P.1 *ᵥ y ∈ W ∧ ∃ m, (A - (k : ℂ_[p]) • 1) ^ m *ᵥ y = 0 := fun y => and_congr Iff.rfl ((ge _ _).trans (exists_congr fun m => pk m y))
  have aV : ∀ y ∈ V, A *ᵥ y ∈ V := fun y hy => by
    obtain ⟨a, m, b⟩ := (hV y).1 hy
    refine (hV _).2 ⟨pa y ▸ hW _ a, m, ?_⟩
    have : Commute (A - (k : ℂ_[p]) • 1) A := (Commute.refl A).sub_left ((Commute.one_left A).smul_left _)
    rw [mulVec_mulVec, (this.pow_left m).eq, ← mulVec_mulVec, b, mulVec_zero]
  have d := le_span_fixed_vectors_of_stable (G := padicAbsGaloisGroup p) ((fun t : H => t.1.1) '' U) V (by
    rintro _ ⟨t, ht, rfl⟩ y hy
    obtain ⟨a, m, b⟩ := (hV y).1 hy
    obtain ⟨c1, c2, M, M', c3, c4, c5⟩ := hU t ht
    refine (hV fun i => t.1 • y i).2 ⟨?_, m, ?_⟩
    · have := c1 _ a
      rw [mv, mulVec_mulVec, c3, ← mulVec_mulVec] at this
      have := (c5 (W.comap P.1.mulVecLin) (fun v hv => show P.1 *ᵥ _ ∈ W from pa v ▸ hW _ hv) _ this).1
      rwa [mulVec_mulVec, c4, one_mulVec] at this
    · have f : ((A - (k : ℂ_[p]) • 1) ^ m).map (t.1 • ·) = (A - (k : ℂ_[p]) • 1) ^ m := by
        let g := (MulSemiringAction.toRingHom _ ℂ_[p] t.1.1).mapMatrix (m := n)
        show g _ = _
        rw [Int.cast_smul_eq_zsmul, map_pow, map_sub, map_zsmul, map_one, show g A = A from c2]
      rw [← f, ← mv, b]
      exact funext fun _ => smul_zero t.1.1)
  obtain ⟨y, rfl⟩ : ∃ y, x = P.1 *ᵥ y := ⟨P⁻¹.1 *ᵥ x, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  refine (Submodule.mem_comap (f := P.1.mulVecLin) (x := y)).1 (Submodule.span_le.2 ?_ (d hx))
  rintro u ⟨hu, fu⟩
  refine Submodule.subset_span ⟨hu.1, k, fun t ht => ?_⟩
  obtain ⟨-, -, M, M', c3, -, c5⟩ := hU t ht
  obtain ⟨w, hw, e⟩ := (c5 V aV u hu).2 k
  obtain ⟨m, hm⟩ := (ge _ _).1 hw.2
  refine ⟨_, hw.1, ?_⟩
  rw [← mulVec_sub_smul_eq_nilpotentPart_mulVec h1 h2 h3 hm, mulVecLin_apply, mulVecLin_apply, mv, show (fun i => t.1 • u i) = u from fu _ ⟨t, ht, rfl⟩, mulVec_mulVec, c3, ← mulVec_mulVec,
    ← pa, ← mulVec_smul, ← mulVec_smul, ← mulVec_sub, ← mulVec_sub, e]
variable {X : Fr p} {n : Type} [Fintype n]
def functionCombinationMap (φ : n → X.Q → ℚ_[p]) : (n → ℂ_[p]) →ₗ[ℂ_[p]] X.F where
  toFun := cb φ
  map_add' a b := funext fun q => by simp [cb, Finset.sum_add_distrib]
  map_smul' c a := funext fun q => by simp [cb, Finset.mul_sum]
theorem basisCombinationMap_injective {φ : n → X.Q → ℚ_[p]} (h : LinearIndependent ℚ_[p] φ) : Function.Injective (functionCombinationMap φ) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ_[p] (c i)).1 fun f => ?_
  refine Fintype.linearIndependent_iff.1 h (fun i => f (c i)) (funext fun q => ?_) i
  have := congrArg f (show cb φ c q = 0 from congrFun hc q)
  simpa [cb, mul_comm] using this
theorem transformsBy_inertia_hom_property [DecidableEq n] {H : Subgroup (padicInertiaSubgroup p)} (s : H →* X.E) {ρ φ} (h : TransformsBy (n := n) ρ φ) (t : H) (x : n → ℂ_[p]) :
    sa s t (functionCombinationMap φ x) = functionCombinationMap φ (bc (ρ.comp s t) *ᵥ fun i => t.1 • x i) := funext fun q => by
  show t.1.1 • ∑ i, φ i _ • x i = ∑ k, φ k q • ∑ i, algebraMap _ _ (ρ (s t) k i) * t.1.1 • x i
  refine (Finset.smul_sum.trans (Finset.sum_congr rfl fun i _ => act_smul norm_padicAbsGalois_smul _ _ _)).trans ?_
  simp only [Finset.smul_sum, (h.2 _).2, Finset.sum_smul, ← Algebra.smul_def, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]
  rfl
theorem stableFunctionSpaceDescent_of_senEigenvectors : LogarithmConvergenceBounds → SenTheoryOnInertia → SenEigenvectors → StableFunctionSpaceDescent₂ := by
  intro an _ eg p _ X H s Θ ⟨hH, hs, _, _, sn⟩ T O c hT hO
  obtain ⟨-, -, d, ρ, φ, tf, li, pl, -⟩ := (an p X).2 O c hO
  have inj := basisCombinationMap_injective li
  have op : ∀ {ν T}, IsInducedOperator ν T → ∀ x, T (functionCombinationMap φ x) = functionCombinationMap φ (ν _ ρ *ᵥ x) := fun h x => h _ ρ φ tf x
  have pl : ∀ f, IsKilledByAugmentationPower O c f → ∃ x, f = functionCombinationMap φ x := pl
  refine ⟨fun f k hf h => ?_, fun ν T' W np hT' hW h1 h2 => ?_⟩
  · obtain ⟨x, rfl⟩ := pl f hf
    rw [op hT, eg p H _ _ _ k x X.odd hH (tf.1.comp hs) (sn _ ρ tf.1) (h.mono fun t ht => inj (by rw [← transformsBy_inertia_hom_property s tf, ht, map_smul])), map_smul]
  obtain ⟨n1, n2, n3⟩ := np _ ρ
  obtain ⟨U, hU⟩ := le_span_eigenvectors_mod_nilpotentPart eg X.odd hH (sn _ ρ tf.1) n1 n2 n3 (W.comap (functionCombinationMap φ)) (fun x hx => show functionCombinationMap φ _ ∈ W from op hT x ▸ (hW _ hx).2)
    (h1.mono fun t ht x hx => show functionCombinationMap φ _ ∈ W from transformsBy_inertia_hom_property s tf t x ▸ ht _ hx)
    fun x hx x0 z e => h2 _ hx (fun e => x0 (inj (e.trans (map_zero _).symm))) z (by rw [op hT, e, map_smul])
  refine ⟨U, fun f hf => ?_⟩
  obtain ⟨x, rfl⟩ := pl f (hW f hf).1
  refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (hU hf))
  rintro u ⟨hu, k, hk⟩
  refine Submodule.subset_span ⟨hu, k, fun t ht => ?_⟩
  obtain ⟨w, hw, e⟩ := hk t ht
  exact ⟨_, hw, by rw [transformsBy_inertia_hom_property s tf, op hT', ← e, map_sub, map_smul]⟩
end ProPGrothendieck.SurfaceGroupOuterActions.C
