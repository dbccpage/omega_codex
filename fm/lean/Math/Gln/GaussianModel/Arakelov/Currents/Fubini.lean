import Gln.GaussianModel.Arakelov.Currents.CycleModels.SpherePreservingMaps

noncomputable section
namespace Arakelov.Locus
open Filter Topology Finset Real
variable {σ ι A σ' ι' A' σ'' ι'' A'' : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [Fintype σ'] [Fintype ι'] [DecidableEq ι'] [Nonempty ι']
  [CommRing A'] [Algebra ℂ A'] [Fintype σ''] [Fintype ι''] [DecidableEq ι''] [Nonempty ι''] [CommRing A''] [Algebra ℂ A''] {Y : Locus σ ι A} {Y' : Locus σ' ι' A'}
  {Y'' : Locus σ'' ι'' A''}

variable (Y) in
structure Under (f g : (σ → ℂ) → ℝ) : Prop where
  left : Y.Smooth f
  right : Y.Smooth g
  mem (v) : f v ∈ Set.Icc 0 1 ∧ g v ∈ Set.Icc 0 1
  one (v) : 0 < f v → g v = 1

def Map.Smooth (p : Y.Map Y') : Prop := ∀ {f : _ → ℝ}, Y'.Smooth f → Y.Smooth (f ∘ p.fn)

theorem sum_transition (n : ℕ) (y : ℝ) : (y ≤ n + 1 → y ≤ ∑ k ∈ range n, smoothTransition (y - k) + 1) ∧ (-1 ≤ y → ∑ k ∈ range n, smoothTransition (y - k) ≤ y + 1) := by
  induction n generalizing y with
  | zero => simp; grind
  | succ n ih =>
    have e : ∑ k ∈ range (n + 1), smoothTransition (y - k) = ∑ k ∈ range n, smoothTransition (y - 1 - k) + smoothTransition y := by simp [sum_range_succ', sub_sub, add_comm]
    refine ⟨fun l => ?_, fun l => ?_⟩
    · obtain h | h := le_total y 1
      · exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => smoothTransition.nonneg _) h
      · linarith [(ih (y - 1)).1 (by simpa using l), smoothTransition.one_of_one_le h]
    obtain h | h := le_total y 0
    · rw [sum_eq_zero fun k _ => smoothTransition.zero_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])]; linarith
    · linarith [(ih (y - 1)).2 (by linarith), smoothTransition.le_one y]

theorem IsVolume.measure_mul {v ρ v' ρ' v'' ρ''} (h : Y.IsVolume v ρ) (a : Y'.IsVolume v' ρ') (b : Y''.IsVolume v'' ρ'') {p : Y.Map Y'} {q : Y.Map Y''} (sp : p.Smooth) (sq : q.Smooth)
    {D D' D''} (m : D ∈ Y.ball (inner σ)) (m' : D' ∈ Y'.ball (inner σ')) (m'' : D'' ∈ Y''.ball (inner σ'')) (mass : ρ D.1 = ρ' D'.1 * ρ'' D''.1)
    (le : ∀ f F g G, Y'.Under f F → Y''.Under g G → a.measure D' f * b.measure D'' g ≤ h.measure D (F ∘ p.fn * G ∘ q.fn)) {f g} (s : Y'.Smooth f) (t : Y''.Smooth g) :
    h.measure D (f ∘ p.fn * g ∘ q.fn) = a.measure D' f * b.measure D'' g := by
  let B := ((LinearMap.mul ℝ _).compl₁₂ (.funLeft ℝ ℝ p.fn) (.funLeft ℝ ℝ q.fn)).compr₂ (h.measure D)
  have hlayerCake {σ ι A : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] {Y : Locus σ ι A} {v ρ D f} (h : Y.IsVolume v ρ) (m : D ∈ Y.ball (inner σ))
      (s : Y.Smooth f) (l : ∀ v : Y.sphere, 1 ≤ f v) {ε} (pos : ε ∈ Set.Ioo (0 : ℝ) 1) : ∃ (n : ℕ) (F G : ℕ → _), (∀ k, Y.Under (F k) (G k)) ∧
      h.measure D (f - ε • 1) ∈ Set.Icc 0 (ε * ∑ k ∈ range n, h.measure D (F k)) ∧ ∀ v : Y.sphere, ε * ∑ k ∈ range n, G k v ∈ Set.Icc 0 (f v + 2 * ε * 1) := by
    obtain ⟨c, le⟩ := exists_abs_le (Smooth.mem (D := (0, f)) s)
    obtain ⟨pos, lt⟩ := pos
    have u (k : ℕ) : Y.Under (fun v => smoothTransition (f v / ε - k)) fun v => smoothTransition (f v / ε + 1 - k) :=
      ⟨s.comp (ψ := fun y => smoothTransition (y / ε - k)) (by fun_prop), s.comp (ψ := fun y => smoothTransition (y / ε + 1 - k)) (by fun_prop),
        by simp [smoothTransition.nonneg, smoothTransition.le_one], fun _ l => smoothTransition.one_of_one_le (by linarith [not_le.1 (mt smoothTransition.zero_of_nonpos l.ne')])⟩
    refine ⟨⌈c / ε⌉₊, _, _, u, ⟨(map_zero _).ge.trans (h.measure_mono m (.const 0) (s.sub (.const (ε * 1))) fun v => by simpa using lt.le.trans (l v)), ?_⟩, fun v =>
      ⟨mul_nonneg pos.le (sum_nonneg fun _ _ => smoothTransition.nonneg _), ?_⟩⟩
    · rw [← map_sum, ← smul_eq_mul, ← map_smul, sum_fn]
      refine h.measure_mono m (s.sub (.const (ε * 1))) ((Smooth.const ε).mul (.sum (u · |>.1) _)) fun v => ?_
      simpa [div_le_iff₀' pos, mul_add] using (sum_transition ⌈c / ε⌉₊ (f v / ε)).1 (by grw [← Nat.le_ceil, le_of_abs_le (le v)]; simp)
    · grw [(sum_transition ..).2 (by linarith [div_nonneg (zero_le_one.trans (l v)) pos.le])]; field_simp; linarith
  have low {f g} (s : Y'.Smooth f) (t : Y''.Smooth g) (l : ∀ v : Y'.sphere, 1 ≤ f v) (k : ∀ v : Y''.sphere, 1 ≤ g v) : a.measure D' f * b.measure D'' g ≤ B f g := by
    suffices Set.Ioo 0 1 ⊆ {ε : ℝ | a.measure D' (f - ε • 1) * b.measure D'' (g - ε • 1) ≤ B (f + (2 * ε) • 1) (g + (2 * ε) • 1)} by
      simpa using @closure_minimal _ _ _ _ this (isClosed_le (by simp; fun_prop) (by simp; fun_prop)) 0 (by simp)
    intro ε pos
    obtain ⟨⟨n, f, F, u, l, x⟩, j, g, G, w, k, y⟩ := hlayerCake a m' s l pos, hlayerCake b m'' t k pos
    have := pos.1
    calc _ ≤ _ := mul_le_mul l.2 k.2 k.1 (l.1.trans l.2)
      _ ≤ B (ε • ∑ k ∈ range n, F k) (ε • ∑ k ∈ range j, G k) := by
        simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
        rw [mul_left_comm, mul_sum (range j)]; simp only [mul_assoc, sum_mul]; gcongr; exact le _ _ _ _ (u _) (w _)
      _ ≤ _ := by
        rw [sum_fn, sum_fn]
        exact h.measure_mono m ((sp ((Smooth.const ε).mul (.sum (u · |>.2) _))).mul (sq ((Smooth.const ε).mul (.sum (w · |>.2) _))))
          ((sp (s.add (.const (2 * ε * 1)))).mul (sq (t.add (.const (2 * ε * 1))))) fun v => mul_le_mul (x (p.pt v)).2 (y (q.pt v)).2 (y (q.pt v)).1 ((x (p.pt v)).1.trans (x _).2)
  obtain ⟨⟨c, l⟩, d, k⟩ := exists_abs_le (Smooth.mem (D := (0, f)) s), exists_abs_le (Smooth.mem (D := (0, g)) t)
  have one : B 1 1 = a.measure D' 1 * b.measure D'' 1 := (h.measure_const m (1 * 1)).trans (by simp [Pi.one_def, a.measure_const m', b.measure_const m'', mass])
  have low (x y : ℝ) (e : |x| = 1) (e' : |y| = 1) := @low (x • f + (c + 1) • 1) (y • g + (d + 1) • 1) (((Smooth.const x).mul s).add (.const ((c + 1) * 1))) (((Smooth.const y).mul t).add (.const ((d + 1) * 1)))
    (fun v => by have := neg_abs_le (x * f v); simp [e] at this ⊢; linarith [l v]) fun v => by have := neg_abs_le (y * g v); simp [e'] at this ⊢; linarith [k v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, one] at low
  change B f g = _
  linarith [low 1 1 (by simp) (by simp), low 1 (-1) (by simp) (by simp), low (-1) 1 (by simp) (by simp), low (-1) (-1) (by simp) (by simp)]

end Arakelov.Locus
