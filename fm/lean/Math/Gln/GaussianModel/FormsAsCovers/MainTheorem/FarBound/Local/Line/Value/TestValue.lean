import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RankExtension

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (irreg)

section
variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {U V W : C}

theorem isoError_eq_sub (f : U ⟶ V) : isoError f = len U + len V - 2 * rank f := by rw [isoError, len_kernel, len_cokernel]; ring

def inexact (f : U ⟶ V) (g : V ⟶ W) : ℝ := len U + len V + len W - 2 * (rank f + rank g)

end

variable {r N N' : ℕ} {l : Stage r} {M : l.Mod} {a η η' : ℝ} {t : l.Cx → ℝ} {σ : l.Mod → ℝ}

structure IsNearlyRegularModule (l : Stage r) (N : ℕ) (M : l.Mod) (η : ℝ) : Prop where
  kill : ∀ y ∈ l.κ.kill, ∀ n ∈ Icc 1 N, M.act (n • l.h) (n • l.h + y.g) y.x = 0
  thick : ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, l.Covers N M θ ε
  bounded : ∃ m, ∀ c ∈ l.window N, len (M.obj c) ≤ m
  flaw : ∀ n ∈ Icc 1 N, koszulHomologyLength₃ l.ample.axes M (n • l.h) ≤ η

structure IsTestValue (l : Stage r) (N : ℕ) (a : ℝ) (t : l.Cx → ℝ) (σ : l.Mod → ℝ) : Prop where
  sum (M M' : l.Mod) : σ (M ⊞ M') = σ M + σ M'
  near {M M' : l.Mod} {η : ℝ} (f : M ⟶ M') : (∀ n ∈ Icc 1 N, isoError (f.app (n • l.h)) ≤ η) → |σ M - σ M'| ≤ a * (N * η)
  rows {Q : l.Cx} {η : ℝ} : l.κ.Has l.h Q → (∀ n ∈ Icc 1 N, irreg Q (n • l.h) ≤ η) → |σ (coh 0 Q) - t Q| ≤ a * (N * η)
  add {M₁ M₂ M₃ : l.Mod} {η : ℝ} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) : f ≫ g = 0 → IsNearlyRegularModule l N M₁ η → IsNearlyRegularModule l N M₂ η → IsNearlyRegularModule l N M₃ η →
    (∀ n ∈ Icc 1 N, inexact (f.app (n • l.h)) (g.app (n • l.h)) ≤ η) → |σ M₂ - σ M₁ - σ M₃| ≤ a * (N * η)

theorem window_mono (le : N ≤ N') : l.window N ⊆ l.window N' := fun _ m => ⟨m.1, nef_trans (nef_sub l.ample.nef le) m.2⟩

theorem IsNearlyRegularModule.mono (h : IsNearlyRegularModule l N' M η) (le : N ≤ N') (k : η ≤ η') : IsNearlyRegularModule l N M η' :=
  ⟨fun y m n k => h.kill y m n (Icc_subset_Icc_right le k), fun ε p => (h.thick ε p).mono fun _ h s u m c x y => h s u m c (window_mono le x) (window_mono le y),
    h.bounded.imp fun _ h c m => h c (window_mono le m), fun n m => (h.flaw n (Icc_subset_Icc_right le m)).trans k⟩

theorem exists_upper (r : ℕ) [NeZero r] : ∃ N ≥ (1 : ℕ), ∀ {l : Stage r} {t : l.Cx → ℝ}, l.κ.unit = ∅ → l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → l.κ.IsAdditive l.h t →
    (∀ Q, l.κ.Has l.h Q → |t Q| ≤ size l.h Q) → ∃ σ : l.Mod → ℝ, (∀ M M', σ (M ⊞ M') = σ M + σ M') ∧
      (∀ {M M' : l.Mod} {η} (f : M ⟶ M'), (∀ n ∈ Icc 1 N, isoError (f.app (n • l.h)) ≤ η) → |σ M - σ M'| ≤ N * (N * η)) ∧
      (∀ {Q η}, l.κ.Has l.h Q → (∀ n ∈ Icc 1 N, irreg Q (n • l.h) ≤ η) → |σ (coh 0 Q) - t Q| ≤ N * (N * η)) ∧
      ∀ {M₁ M₂ M₃ : l.Mod} {η} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃), f ≫ g = 0 → (∀ n ∈ Icc 1 N, inexact (f.app (n • l.h)) (g.app (n • l.h)) ≤ η) →
        σ M₂ ≤ σ M₁ + σ M₃ + 2 * (N * (N * η)) := by
  obtain ⟨N, h, one⟩ := ((exists_rank r).and (eventually_ge_atTop 1)).exists
  refine ⟨N, one, fun {l t} none small add bound => ?_⟩
  obtain ⟨σ, h⟩ := h (pure ()) (L := fun _ => l) (t := fun _ => t) (.of_forall fun _ => small) ⟨.of_forall fun _ => add, fun Q q ε p =>
    (q 1 one_pos).exists.elim fun _ h => h.mono fun _ h => le_add_of_le_of_nonneg (bound _ h.1) p.le⟩
  have fit (M : l.Mod) : IsFit (pure ()) N (L := fun _ => l) fun _ => M := ⟨∑ n ∈ Icc 1 N, len (M.obj (n • l.h)), .of_forall fun _ n m =>
    ⟨single_le_sum (f := fun n : ℕ => len (M.obj (n • l.h))) (fun _ _ => len_nonneg _) m, by simp [Kind.Inverts, none]⟩⟩
  have sum {f : ℕ → ℝ} {η} (h : ∀ n ∈ Icc 1 N, f n ≤ η) : ∑ n ∈ Icc 1 N, f n ≤ N * η := by simpa using sum_le_card_nsmul _ _ _ h
  have near {M M' : l.Mod} {η} (f : M ⟶ M') (k : ∀ n ∈ Icc 1 N, isoError (f.app (n • l.h)) ≤ η) := h.near (fun _ => f) (fit M) (fit M') (.of_forall fun _ => sum k)
  refine ⟨fun M => σ fun _ => M, fun M M' => h.sum (fit M) (fit M'), near, fun {Q η} q k => le_of_forall_pos_le_add fun ε p => ?_, fun {M₁ M₂ M₃ η} f g z k => ?_⟩
  · have lim : Tendsto (l.κ.gauge l.h · Q) (𝓝[>] 0) (𝓝 0) := by
      simpa [Kind.gauge] using q.thick.add ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))).mul_const (size l.h Q))
    obtain ⟨_, e⟩ := (h.rows (Q := fun _ => Q) (fun ε p => (lim.eventually_le_const p).mono fun _ h => .of_forall fun _ => ⟨q, h⟩) p).exists
    exact e.trans (by grw [sum k])
  have ex : (ShortComplex.mk _ _ (cokernel.condition (kernel.ι g))).ShortExact := ⟨ShortComplex.exact_cokernel _⟩
  have key (c) : isoError ((kernel.lift g f z).app c) + isoError ((cokernel.desc _ g (kernel.condition g)).app c) ≤ inexact (f.app c) (g.app c) := by
    have x : len (M₂.obj c) = len ((kernel g).obj c) + len ((cokernel (kernel.ι g)).obj c) := isAdditive_len.comp (GrMod.eval _ _ c) _ ex
    have u : rank (f.app c) ≤ rank ((kernel.lift g f z).app c) := le_of_eq_of_le (congrArg _ (GrMod.congr_app (kernel.lift_ι g f z).symm c)) (rank_comp_le_left ..)
    have v : rank (g.app c) ≤ rank ((cokernel.desc _ g (kernel.condition g)).app c) :=
      le_of_eq_of_le (congrArg _ (GrMod.congr_app (cokernel.π_desc _ g (kernel.condition g)).symm c)) (rank_comp_le_right ..)
    rw [isoError_eq_sub, isoError_eq_sub, inexact]; linarith
  have x := h.ext (T := fun _ => .mk _ _ (cokernel.condition (kernel.ι g))) (.of_forall fun _ => ex) (fit _) (fit _)
  have u := abs_le.1 (near (kernel.lift g f z) fun n m => (le_add_of_nonneg_right (isoError_nonneg _)).trans ((key _).trans (k n m)))
  have v := abs_le.1 (near (cokernel.desc _ g (kernel.condition g)) fun n m => (le_add_of_nonneg_left (isoError_nonneg _)).trans ((key _).trans (k n m)))
  dsimp only at x ⊢
  linarith

theorem small_of_le (s : l.κ.Small l.A ((N' : ℝ)⁻¹ • l.h)) (one : 1 ≤ N) (le : N ≤ N') : l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) :=
  s.mono l.ample.nef (inv_anti₀ (by positivity) (by simpa))

theorem exists_isTestExtension (r : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ {l : Stage r} {t : l.Cx → ℝ} {a : ℝ}, l.κ.unit = ∅ → l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) →
    l.κ.IsAdditive l.h t → 0 ≤ a → (∀ Q, l.κ.Has l.h Q → |t Q| ≤ a * size l.h Q) → ∃ σ, IsTestValue l N a t σ := by
  obtain ⟨K, one, upper⟩ := exists_upper r
  obtain ⟨L, bare, pos⟩ := ((exists_bare r K).and (eventually_ge_atTop 1)).exists
  filter_upwards [eventually_ge_atTop (K + L), eventually_ge_atTop (K * (K * (12 * L + 2)))] with N long big l t a none small add a0 bound
  replace big : (K * (K * (12 * L + 2)) : ℝ) ≤ N := mod_cast big
  have le Q (q : l.κ.Has l.h Q) : |t Q / a| ≤ size l.h Q := by
    rw [abs_div, abs_of_nonneg a0]; exact div_le_of_le_mul₀ a0 (size_nonneg ..) ((bound Q q).trans_eq (mul_comm ..))
  have sub : Icc 1 K ⊆ Icc 1 N := Icc_subset_Icc_right (by omega)
  have first : 1 ∈ Icc 1 N := sub (by simpa)
  obtain ⟨σ, sum, near, rows, ext⟩ := upper (t := (t · / a)) none (small_of_le small one (by omega)) (fun _ _ _ e x y z => by simp only [add e x y z, add_div]) le
  obtain ⟨τ, -, near', rows', ext'⟩ := upper (t := fun Q => -(t Q / a)) none (small_of_le small one (by omega))
    (fun _ _ _ e x y z => by simp only [add e x y z, add_div, neg_add]) (by simpa using le)
  have scale {x η : ℝ} (p : 0 ≤ η) (h : |x| ≤ K * (K * η)) : |a * x| ≤ a * (N * η) := by
    grw [abs_mul, abs_of_nonneg a0, h, ← big]
    exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ K * (K * ((12 * L + 1) * η)) by positivity]) a0
  have both {M η} (h : IsNearlyRegularModule l N M η) : |σ M + τ M| ≤ 4 * (K * (K * (L * η))) := by
    obtain ⟨Q, q⟩ := bare l l.ample.axes rfl M
    have k := h.mono (N := L) (by omega) le_rfl
    obtain ⟨⟨m, b⟩, Z, u, v, c⟩ := And.intro k.bounded q.near
    have has := q.has b none (small_of_le small pos (by omega)) k.kill k.thick
    replace c n (m : n ∈ Icc 1 K) := (c (n • l.h) (nsmul_mem l.ample.nef n) (nef_sub l.ample.nef (mem_Icc.1 m).2)).imp_right fun c =>
      c η fun j _ => ⟨h.flaw _ (by grind), add_smul n j l.h ▸ h.flaw _ (by grind)⟩
    have x (n : ℕ) (m : n ∈ Icc 1 K) : isoError (u.app (n • l.h)) ≤ 0 := by have := (c n m).1; rw [isoError_eq_sub]; linarith [rank_of_mono (u.app (n • l.h)), rank_of_epi (u.app (n • l.h))]
    have y n m := (le_add_of_nonneg_right (side_nonneg.trans pos_le_irreg)).trans (c n m).2
    have z n m := (le_add_of_nonneg_left (isoError_nonneg _)).trans (c n m).2
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [abs_le.1 (near u x), abs_le.1 (near' u x), abs_le.1 (near v y), abs_le.1 (near' v y), abs_le.1 (rows has z), abs_le.1 (rows' has z)]
  refine ⟨(a * σ ·), fun _ _ => by rw [sum, mul_add], fun f h => ?_, fun {Q η} q h => ?_, fun {M₁ M₂ M₃ η} f g z x y w h => ?_⟩
  · rw [← mul_sub]; exact scale ((isoError_nonneg _).trans (h 1 first)) (near f fun n m => h n (sub m))
  · rw [← mul_div_cancel_of_imp' (a := t Q) (b := a) fun e => by simpa [e] using bound Q q, ← mul_sub]
    exact scale ((side_nonneg.trans pos_le_irreg).trans (h 1 first)) (rows q fun n m => h n (sub m))
  have := koszulHomologyLength_nonneg₂.trans (x.flaw 1 first)
  grw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg a0, ← big]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) a0 <;>
    linarith [abs_le.1 (both x), abs_le.1 (both y), abs_le.1 (both w), ext f g z fun n m => h n (sub m), ext' f g z fun n m => h n (sub m)]

end FormsAsCovers.Summit.Far.Line
