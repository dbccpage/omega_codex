import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.InvarianceUnderPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] {N : Subgroup Q} {ι J : Type} [Fintype ι] [DecidableEq ι] {b : ι → Q → ℂ_[p]} {g : J → Q → ℂ_[p]} {M L : Matrix ι ι ℂ_[p]} {C : Matrix J ι ℂ_[p]} {κ m : MulAut Q}
variable (N b g C) in
def P4R : Prop := ∀ u ∈ N, (fun j => g j u) = C *ᵥ fun k => b k u
variable (N b) in
def P4I : Prop := ∃ u : ι → Q, (∀ k, u k ∈ N) ∧ (Matrix.of fun j k => b j (u k)).det ≠ 0
variable (N κ) in
def P4C (c : Q → ℂ_[p]) : Prop := ∀ u ∈ N, Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (c ((κ ^ p ^ k) u) - c u)) atTop (𝓝 (lg κ c u))
theorem p4_I {d : ℕ} {b : Fin d → Q → ℂ_[p]} (h : ∀ v, (∀ u ∈ N, v ⬝ᵥ (fun k => b k u) = 0) → v = 0) : P4I N b := by
  obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' ℂ_[p] fun (u : N) k => b k u
  have t : ⊤ ≤ Submodule.span ℂ_[p] (Set.range fun (u : N) k => b k u) := by
    by_contra n
    obtain ⟨φ, f0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 (mt top_le_iff.2 n))
    have := h (fun k => φ fun j => if k = j then 1 else 0) fun u hu => by
      have : φ _ = 0 := hφ (Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at this
      rw [dotProduct_comm]; exact this
    exact f0 (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; exact Finset.sum_eq_zero fun k _ => by rw [congrFun this k]; simp)
  let e := (Module.Basis.mk li (sp ▸ t)).indexEquiv (Pi.basisFun ℂ_[p] (Fin d))
  exact ⟨fun k => a (e.symm k), fun k => (a _).2, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 (li.comp _ e.symm.injective))).ne_zero⟩
omit [DecidableEq ι] in
theorem p4_at (r : P4R N b g C) {I : Type} {u : I → Q} (h : ∀ k, u k ∈ N) : (Matrix.of fun j k => g j (u k)) = C * Matrix.of fun j k => b j (u k) :=
  Matrix.ext fun j k => congrFun (r _ (h k)) j
theorem p4_lim (i : P4I N b) {T : Type} {F : Filter T} {G : T → J → Q → ℂ_[p]} {A : T → Matrix J ι ℂ_[p]} (r : ∀ᶠ e in F, P4R N b (G e) (A e))
    (t : ∀ j, ∀ u ∈ N, Tendsto (G · j u) F (𝓝 (g j u))) : ∃ D, Tendsto A F (𝓝 D) ∧ (F.NeBot → P4R N b g D) ∧ ∀ C, P4R N b g C → D = C := by
  obtain ⟨u, h, d⟩ := i
  have e : ∀ (g : J → Q → ℂ_[p]) C, P4R N b g C → (Matrix.of fun j k => g j (u k)) * (Matrix.of fun j k => b j (u k))⁻¹ = C := fun g C r => by
    rw [p4_at r h, Matrix.mul_nonsing_inv_cancel_right _ _ d.isUnit]
  have a : Tendsto A F (𝓝 ((Matrix.of fun j k => g j (u k)) * (Matrix.of fun j k => b j (u k))⁻¹)) :=
    (((continuous_id.matrix_mul continuous_const).tendsto _).comp (tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => t j _ (h k))).congr' (r.mono fun x => e _ _)
  exact ⟨_, a, fun _ v hv => tendsto_nhds_unique (tendsto_pi_nhds.2 fun j => t j v hv)
    ((((continuous_id.matrix_mulVec continuous_const).tendsto _).comp a).congr' (r.mono fun x r => (r v hv).symm)), e g⟩
theorem relationMatrix_unique_of_independent (i : P4I N b) {C' : Matrix J ι ℂ_[p]} (r : P4R N b g C) (r' : P4R N b g C') : C = C' :=
  let ⟨_, _, _, h⟩ := p4_lim (F := (⊥ : Filter Unit)) (G := fun _ => g) (A := fun _ => C) i eventually_bot fun _ _ _ => tendsto_bot; (h _ r).symm.trans (h _ r')
theorem p4_id : P4R N b b 1 := fun _ _ => (Matrix.one_mulVec _).symm
theorem p4_unit (i : P4I N b) (k : ∀ u, κ u ∈ N ↔ u ∈ N) (r : P4R N b (fun j => b j ∘ κ) M) : IsUnit M.det := by
  obtain ⟨u, h, d⟩ := i
  have := p4_at r (u := fun j => κ.symm (u j)) fun j => (k _).1 (by simpa using h j)
  simp only [Function.comp, MulEquiv.apply_symm_apply] at this
  rw [this, Matrix.det_mul] at d
  exact (left_ne_zero_of_mul d).isUnit
theorem independent_comp_of_preserves_subgroup (i : P4I N b) (k : ∀ u, κ u ∈ N ↔ u ∈ N) : P4I N fun j => b j ∘ κ :=
  let ⟨u, h, d⟩ := i; ⟨fun j => κ.symm (u j), fun j => (k _).1 (by simpa using h j), by simpa using d⟩
omit [Fact p.Prime] in
theorem p4_mem (k : ∀ u, κ u ∈ N ↔ u ∈ N) (n : ℕ) (u) : (κ ^ n) u ∈ N ↔ u ∈ N := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', MulAut.mul_apply, k, ih]
theorem p4_pow (k : ∀ u, κ u ∈ N ↔ u ∈ N) (r : P4R N b (fun j => b j ∘ κ) M) (n : ℕ) : P4R N b (fun j => b j ∘ ⇑(κ ^ n)) (M ^ n) := by
  induction n with
  | zero => exact p4_id
  | succ n ih =>
    intro u hu
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← ih u hu]
    exact r _ ((p4_mem k n u).2 hu)
omit [DecidableEq ι] in
theorem relationMatrix_log (k : ∀ u, κ u ∈ N ↔ u ∈ N) (c : ∀ j, P4C N κ (b j)) (r : P4R N b g C) : P4R N (fun j => lg κ (b j)) (fun j => lg κ (g j)) C := fun u hu => funext fun j => by
  refine Tendsto.limUnder_eq ((tendsto_finsetSum _ fun i _ => (c i u hu).const_mul (C j i)).congr fun n => ?_)
  rw [congrFun (r u hu) j, congrFun (r _ ((p4_mem k _ u).2 hu)) j]
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem relationMatrix_differenceQuotient {n : ℕ} (r : P4R N b (fun j => b j ∘ κ) M) : P4R N b (fun j u => ((p : ℂ_[p]) ^ n)⁻¹ * (b j (κ u) - b j u)) (((p : ℂ_[p]) ^ n)⁻¹ • (M - 1)) := fun u hu => by
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, ← r u hu, Matrix.one_mulVec]
  rfl
theorem p4_L (i : P4I N b) (k : ∀ u, κ u ∈ N ↔ u ∈ N) (c : ∀ j, P4C N κ (b j)) (r : P4R N b (fun j => b j ∘ κ) M) (l : P4R N b (fun j => lg κ (b j)) L) : P4L M L :=
  let ⟨_, a, _, e⟩ := p4_lim i (.of_forall fun n => relationMatrix_differenceQuotient (n := n) (p4_pow k r (p ^ n))) c; e _ l ▸ a
theorem p4_ex (i : P4I N b) (c : ∀ j, P4C N κ (b j)) (r : ∀ᶠ n in atTop, ∃ M, P4R N b (fun j => b j ∘ ⇑(κ ^ p ^ n)) M) : ∃ L, P4R N b (fun j => lg κ (b j)) L := by
  obtain ⟨A, h⟩ := r.choice
  obtain ⟨D, -, a, -⟩ := p4_lim i (h.mono fun n r => relationMatrix_differenceQuotient (n := n) r) c
  exact ⟨D, a inferInstance⟩
theorem p4_near (i : P4I N b) {T : Type} {F : Filter T} {k : T → MulAut Q} (r : ∀ᶠ e in F, ∃ M, P4R N b (fun j => b j ∘ k e) M) (t : ∀ j, ∀ u ∈ N, Tendsto (fun e => b j (k e u)) F (𝓝 (b j u))) :
    ∀ᶠ e in F, ∃ M, P4R N b (fun j => b j ∘ k e) M ∧ P4S M ∧ ‖M.det - 1‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨A, h⟩ := Filter.skolem.1 r
  obtain ⟨D, a, -, e⟩ := p4_lim i h t
  rw [e _ p4_id] at a
  exact (h.and (a.eventually p4_S)).mono fun x r => ⟨_, r⟩
theorem p4_to {c : Q → ℂ_[p]} (h : P4C N κ c) : ∀ u ∈ N, Tendsto (fun n : ℕ => c ((κ ^ p ^ n) u)) atTop (𝓝 (c u)) := fun u hu => by
  have := (p4_p0.mul (h u hu)).add_const (c u)
  rw [zero_mul, zero_add] at this
  exact this.congr fun n => by rw [mul_inv_cancel_left₀ (prime_pow_ne_zero_padicComplex n), sub_add_cancel]
theorem logMatrix_conj_eq (i : P4I N b) (k : ∀ u, κ u ∈ N ↔ u ∈ N) (k' : ∀ u, m u ∈ N ↔ u ∈ N) (c : ∀ j, P4C N κ (b j)) (r : P4R N b (fun j => b j ∘ m) M) (l : P4R N b (fun j => lg κ (b j)) L)
    {L' : Matrix ι ι ℂ_[p]} (l' : P4R N b (fun j => lg (m * κ * m⁻¹) (b j)) L') : L' = M * L * M⁻¹ := by
  have : L' * M = M * L := relationMatrix_unique_of_independent i (g := fun j => lg κ (b j ∘ m)) (fun u hu => by
    rw [← Matrix.mulVec_mulVec, ← r u hu]
    refine Eq.trans ?_ (l' _ ((k' u).2 hu))
    simp [lg, conj_pow]) fun u hu => by rw [← Matrix.mulVec_mulVec, ← l u hu, relationMatrix_log k c r u hu]
  rw [← this, Matrix.mul_nonsing_inv_cancel_right _ _ (p4_unit i k' r)]
end ProPGrothendieck.HyperbolicCurves
