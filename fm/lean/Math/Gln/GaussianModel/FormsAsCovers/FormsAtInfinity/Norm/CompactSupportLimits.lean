import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Length
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.CompactSupportGreenForm

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Filter Topology
open scoped ContDiff

variable {P J : Type} {Y : Space P} {n m : ℕ} {x : Point n} {v w : Point n → ExteriorFockSpace (Idx n)}

theorem jet_congr (e : v =ᶠ[𝓝 x] w) : jet v x = jet w x := by
  simp only [jet, D₁_eq, D₂_eq, e.self_of_nhds, (Dif_congr e _).self_of_nhds, (Dif_congr (Dif_congr e true) false).self_of_nhds]

theorem jet_linear (f : ContDiff ℝ ∞ v) (g : ContDiff ℝ ∞ w) (c : ℂ) : jet (c • v + w) x = c • jet v x + jet w x := by
  have d {v w : Point n → ExteriorFockSpace (Idx n)} (f : ContDiff ℝ ∞ v) (g : ContDiff ℝ ∞ w) (s) : Dif s (c • v + w) = c • Dif s v + Dif s w := by
    ext1 x
    show Dif s (fun x => c • v x + w x) x = c • Dif s v x + Dif s w x
    simp only [Dif, der, Newton.wirtingerDeriv_add (diff (f.const_smul c)) (diff g), Newton.wirtinger_const_smul (diff f), map_add, map_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
  simp only [jet, D₁_eq, D₂_eq, d f g, d (contDiff_Dif f _) (contDiff_Dif g _)]; rfl

@[simp] theorem jet_zero : jet 0 x = 0 := by
  have e (s) : Dif (n := n) s 0 = 0 := funext ((closed_const₂ 0).2 s)
  simp [jet, D₁_eq, D₂_eq, e]

theorem jet_smul (f : ContDiff ℝ ∞ v) (c : ℂ) : jet (c • v) x = c • jet v x := by simpa using jet_linear (x := x) (w := 0) f contDiff_const c

theorem jet_add (f : ContDiff ℝ ∞ v) (g : ContDiff ℝ ∞ w) : jet (v + w) x = jet v x + jet w x := by simpa using jet_linear (x := x) f g 1

namespace Atlas

variable {F : Fibre Y} (A : Atlas n F)

structure JetLE (x : Point n) (m : ℕ) (w : Jet n) (c : ℝ) : Prop where
  val : Size (A.short x) (2 * m) w.1 c
  one : Size (A.short x) (2 * m + 1) w.2.1 c
  two : Size (A.short x) (2 * m + 1) w.2.2.1 c
  both : Size (A.short x) (2 * m + 2) w.2.2.2 c

def Limit (Z : P → ℝ) (m : ℕ) (η : Point n → Jet n) : Prop := ∀ ε > 0, ∃ w, A.Piece m w ∧ ∀ x ∈ A.points Z, A.JetLE x m (η x - jet w x) ε

def Sums (x : Point n) (m : ℕ) (w : J → Jet n) (η : Jet n) : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (Λ : Jet n →ₗ[ℝ] E) (K),
  (∀ w c, A.JetLE x m w c → ‖Λ w‖ ≤ c * K) → HasSum (fun j => Λ (w j)) (Λ η)

variable {A} {a b : Jet n} {c d : ℝ} {Z : P → ℝ} {η η' : Point n → Jet n}

theorem sums_of_hasSum {w : J → Jet n} (h : HasSum w a) : A.Sums x m w a := fun _ _ _ Λ _ _ => h.map Λ Λ.continuous_of_finiteDimensional

theorem Small.jetLE (h : A.Small x m w c) : A.JetLE x m (jet w x) c := ⟨h.1, h.2, h.3, h.4⟩
theorem jetLE_zero : A.JetLE x m 0 0 := ⟨.zero, .zero, .zero, .zero⟩
theorem JetLE.congr (h : A.JetLE x m a c) (e : b = a) (l : c ≤ d) : A.JetLE x m b d := e ▸ ⟨h.1.of_le l, h.2.of_le l, h.3.of_le l, h.4.of_le l⟩
theorem JetLE.add (h : A.JetLE x m a c) (k : A.JetLE x m b d) : A.JetLE x m (a + b) (c + d) := ⟨h.1.plus k.1, h.2.plus k.2, h.3.plus k.3, h.4.plus k.4⟩
theorem JetLE.sub (h : A.JetLE x m a c) (k : A.JetLE x m b d) : A.JetLE x m (a - b) (c + d) := ⟨h.1.sub k.1, h.2.sub k.2, h.3.sub k.3, h.4.sub k.4⟩
theorem JetLE.smul (h : A.JetLE x m a c) (t : ℂ) : A.JetLE x m (t • a) (‖t‖ * c) := ⟨h.1.smul t, h.2.smul t, h.3.smul t, h.4.smul t⟩

theorem Piece.linear (h : A.Piece m v) (k : A.Piece m w) (t : ℂ) : A.Piece m (t • v + w) := by
  obtain ⟨⟨K, s, c, p⟩, L, r, d, q⟩ := And.intro h.compact k.compact
  refine ⟨(h.1.const_smul t).add k.1, (leafForms n).add_mem ((leafForms n).smul_mem t h.2) k.2, fun x s ne => by simp [h.3 x s ne, k.3 x s ne],
    fun γ m x => by simp [h.4 γ m x, k.4 γ m x], _, Set.union_subset s r, c.union d, fun x ne => ?_⟩
  by_cases z : v x = 0
  · exact (q x (by simpa [z] using ne)).imp fun _ => .imp_left .inr
  · exact (p x z).imp fun _ => .imp_left .inl

theorem Piece.limit (h : A.Piece m w) : A.Limit Z m (jet w) := fun _ e => ⟨w, h, fun _ _ => jetLE_zero.congr (sub_self _) e.le⟩

theorem Limit.linear (h : A.Limit Z m η) (k : A.Limit Z m η') (t : ℂ) : A.Limit Z m (t • η + η') := fun ε e => by
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (‖t‖ + 1)
  obtain ⟨⟨v, a, b⟩, w, c, d⟩ := And.intro (h δ p) (k δ p)
  exact ⟨_, a.linear c t, fun x m => (((b x m).smul t).add (d x m)).congr (by rw [jet_linear a.1 c.1, Pi.add_apply, Pi.smul_apply]; module) (by linarith)⟩

theorem limit_of_near (h : ∀ ε > 0, ∃ η', A.Limit Z m η' ∧ ∀ x ∈ A.points Z, A.JetLE x m (η x - η' x) ε) : A.Limit Z m η := fun ε e => by
  obtain ⟨η', l, a⟩ := h _ (half_pos e)
  obtain ⟨w, p, b⟩ := l _ (half_pos e)
  exact ⟨w, p, fun x m => ((a x m).add (b x m)).congr (by abel) (by simp)⟩

theorem Limit.exists_series (h : A.Limit Z m η) : ∃ (v : _) (w : ℕ → _) (c : ℕ → ℝ), A.Piece m v ∧ (∀ j, A.Piece m (w j)) ∧ 0 ≤ c ∧ Summable c ∧
    ∀ x ∈ A.points Z, (∀ j, A.JetLE x m (jet (w j) x) (c j)) ∧ A.Sums x m (fun j => jet (w j) x) ((η - jet v) x) := by
  choose w p le using fun j : ℕ => h ((1 / 2) ^ j) (by positivity)
  have s := summable_geometric_two.mul_left 2
  have e (j x) : jet ((-1 : ℂ) • w j + w (j + 1)) x = jet (w (j + 1)) x - jet (w j) x := by rw [jet_linear (p _).1 (p _).1]; module
  refine ⟨w 0, _, _, p 0, fun j => (p j).linear (p (j + 1)) (-1), fun j => by simp, s, fun x mem => ?_⟩
  have k (j) : A.JetLE x m (jet (w (j + 1)) x - jet (w j) x) (2 * (1 / 2) ^ j) :=
    ((le j x mem).sub (le (j + 1) x mem)).congr (by abel) (by rw [pow_succ]; linarith [pow_pos one_half_pos (M₀ := ℝ) j])
  simp only [e]
  refine ⟨k, fun E _ _ Λ K b => (hasSum_iff_tendsto_nat_of_summable_norm ((s.mul_right K).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => b _ _ (k j))).2 ?_⟩
  simp only [← map_sum, Finset.sum_range_sub fun j => jet (w j) x]
  simp only [Pi.sub_apply, map_sub]
  refine (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
    (summable_geometric_two.mul_right K).tendsto_atTop_zero)).sub_const _
  rw [norm_sub_rev, ← map_sub]; exact b _ _ (le j x mem)

end Atlas

end FormsAsCovers.Infinity.Norm
