import Gln.GaussianModel.FormsAsCovers.HallTheorem.ThickModules.Defs
import Gln.GaussianModel.FormsAsCovers.HallTheorem.ThickModules.FinitePointEvaluation
import Gln.GaussianModel.AllRanks.Variety.NarrowDenominators

noncomputable section

namespace FormsAsCovers.Hall

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology Pad
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K F L E : Type} [OpField K] [OpField F] [OpField L] [AddCommGroup E] [Module ℚ E] {X : Pads K E} {D D' : Val E → ℝ} {δ ε t : ℝ}
  {T : Set GaussianFoundations.Site}

variable (X) in
def Padded (D : Val E → ℝ) (t δ : ℝ) (s : X.Lim) : Prop := ∃ T₀ : Set GaussianFoundations.Site, T₀.Countable ∧ ∀ T ⊇ T₀, T.Countable →
  Nonempty (PointEvaluationData (cst X) T δ s {α ∈ X.𝒜 (t • X.H) | Lies Tᶜ α} {β ∈ X.𝒜 (D + t • X.H) | Lies Tᶜ β})

theorem Pad.PointEvaluationData.move {c : K →+* F} {s : F} {A B} (d : PointEvaluationData c T δ s A B) (φ : F →+* L) {τ y : L} (unit : IsUnit τ) (comm : Commute (φ s) τ)
    {A' B' : Set L} (hA : ∀ a ∈ A, ∃ α ∈ A', y ∣ τ * φ a - α) (hB : ∀ b ∈ B, ∃ β ∈ B', y ∣ τ * φ b - β) (l : δ + 2 * ‖y‖ ≤ ε) :
    Nonempty (PointEvaluationData (φ.comp c) T ε (φ s) A' B') := by
  choose α mα dα using fun i => hA _ (d.α_mem i)
  choose β mβ dβ using fun i => hB _ (d.β_mem i)
  refine ⟨{ d with α, β, α_mem := mα, β_mem := mβ, small := ?_, large := ?_ }⟩
  · obtain ⟨y₀, l₀, h⟩ := d.small
    obtain ⟨w, dvd, small⟩ := exists_dvd_all .univ ![τ * φ y₀, φ s * y, y]
    simp only [Fin.sum_univ_three, Matrix.cons_val] at small
    refine ⟨w, by linarith [rank_mul_le_right τ (φ y₀), rank_mul_le_right (φ s) y, norm_hom φ y₀], fun x e => ?_⟩
    convert dvd_add ((dvd 0 (by simp)).trans (mul_dvd_mul_left τ (map_dvd φ (h x e)))) (Finset.dvd_sum (s := .univ) fun i _ =>
      (dvd_sub ((dvd 2 (by simp)).trans (dβ i)) ((dvd 1 (by simp)).trans (mul_dvd_mul_left (φ s) (dα i)))).mul_right (φ (c (x i)))) using 1
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_sub, RingHom.comp_apply, mul_sub, sub_mul, mul_assoc, comm.left_comm]; abel
  obtain ⟨x, e, large⟩ := d.large
  obtain ⟨u, h⟩ := Finset.dvd_sum (s := .univ) fun i _ => (dα i).mul_right (φ (c (x i)))
  replace h : τ * φ (∑ i, d.α i * c (x i)) = ∑ i, α i * φ.comp c (x i) + y * u := by simp [← h, sub_mul, Finset.mul_sum, mul_assoc]
  have := congr(‖$h‖).trans_le (norm_add_le ..)
  rw [rank_unit_mul unit, norm_hom] at this
  exact ⟨x, e, by linarith [rank_mul_le_left y u, norm_nonneg y]⟩

theorem Pad.exists_common (h : X.Axioms) {A B : Set X.F} (f : (A ∪ B).Finite) (a : X.Moves D t ε A) (b : X.Moves D' t ε B) :
    ∃ τ y : X.Lim, IsUnit τ ∧ ‖y‖ ≤ 2 * ε ∧ (∀ a ∈ A, ∃ α ∈ X.𝒜 (t • X.H + (D + t • X.H)), y ∣ τ * UltraPower.diag late a - α) ∧
      ∀ b ∈ B, ∃ β ∈ X.𝒜 (t • X.H + (D' + t • X.H)), y ∣ τ * UltraPower.diag late b - β := by
  obtain ⟨σ, mσ, uσ, y, hy, a⟩ := a
  obtain ⟨τ, mτ, uτ, z, hz, b⟩ := b
  obtain ⟨T, cT, oT⟩ := exists_lies_all (f.image (UltraPower.diag late)).countable
  obtain ⟨g, eg⟩ := exists_move_on even (f.image (UltraPower.diag late)).countable
  have := f.to_subtype
  have ap (σ : X.Lim) : (fun a : ↑(A ∪ B) => ev (UltraPower.diag late a.1)) ⫫ od σ := pi_apart.2 fun _ => evenEmbedding_apart_oddEmbedding ..
  obtain ⟨k, fix, new⟩ := (ap τ).exists_copy (od σ)
  replace fix a (m : a ∈ A) : k • ev (UltraPower.diag late a) = ev (UltraPower.diag late a) := congrFun fix ⟨a, .inl m⟩
  obtain ⟨w, w₁, w₂, l⟩ := exists_gcd (od τ * k • y) (k • od σ * z)
  have back {a α} (m : a ∈ A ∪ B) (d : w ∣ od τ * k • od σ * ev (UltraPower.diag late a) - α) :
      g⁻¹ • w ∣ g⁻¹ • (od τ * k • od σ) * UltraPower.diag late a - g⁻¹ • α := by
    rw [show ev _ = _ from eg _ ⟨a, m, rfl⟩] at d
    simpa [smul_sub] using map_dvd (MulSemiringAction.toRingHom _ _ g⁻¹) d
  refine ⟨g⁻¹ • (od τ * k • od σ), g⁻¹ • w, ((uτ.map od).mul ((uσ.map od).map (MulSemiringAction.toRingHom _ _ k))).map (MulSemiringAction.toRingHom _ _ g⁻¹), ?_,
    fun x m => ?_, fun x m => ?_⟩
  · grw [rank_smul, l, rank_mul_le_right, rank_mul_le_right, rank_smul]; linarith
  · obtain ⟨α, mα, d⟩ := a x m
    refine ⟨_, h.copy_mem _ (X.mul_mem (h.move_mem odd mτ) (h.copy_mem k mα)), back (α := od τ * k • α) (.inl m) (Dvd.intro _ w₁ |>.trans ?_)⟩
    rw [(commute_evenEmbedding_oddEmbedding ..).eq] at d
    rw [mul_assoc, ← mul_sub]
    exact mul_dvd_mul_left _ (by simpa only [MulSemiringAction.toRingHom_apply, smul_sub, smul_mul', fix x m] using map_dvd (MulSemiringAction.toRingHom _ _ k) d)
  obtain ⟨β, mβ, d⟩ := b x m
  refine ⟨_, h.copy_mem _ (X.mul_mem (h.copy_mem k (h.move_mem odd mσ)) mβ), back (α := k • od σ * β) (.inr m) (Dvd.intro _ w₂ |>.trans ?_)⟩
  rw [(commute_evenEmbedding_oddEmbedding ..).eq] at d
  rw [← new.commute.eq, mul_assoc, ← mul_sub]
  exact mul_dvd_mul_left _ d

theorem eventually_padded (h : X.Axioms) (D) (t0 : 0 < t) (δ0 : 0 < δ) : ∀ᶠ N in X.sections D, ∀ s ∈ N, Padded X D t δ (UltraPower.diag late s) := by
  obtain ⟨r, r0, lt⟩ := exists_rat_btwn (show 0 < t / 4 by positivity)
  obtain ⟨v, v0, rich⟩ := h.stable r (mod_cast r0)
  obtain ⟨n, n0, sub⟩ := X.exists_pad_subset (D + (2 * r : ℝ) • X.H)
  obtain ⟨C, C0, few⟩ := h.stable n (by simpa)
  obtain ⟨θ, θ0, tie⟩ := exists_tie_of_rich K X.F (C := 2 * C) (by positivity) v0 (half_pos δ0)
  filter_upwards [(X.tendsto_sections.1 tendsto_id).2 r r0 _ (half_pos θ0)] with N near s ms
  obtain ⟨T₀, c₀, tie⟩ := tie s
  obtain ⟨T₁, c₁, os⟩ := exists_lies s
  refine ⟨T₀ ∪ T₁, c₀.union c₁, fun T big cT => ?_⟩
  replace os := os.mono (subset_union_right.trans big)
  have moves D := (h.tendsto_pad D).eventually (h.eventually_move D r0 (ε := δ / 8) (by positivity))
  obtain ⟨i, near, rich, few, a, b⟩ := (near.and <| ((rich v v0).eventually_const_le (u := 1 - δ / 2 / 2) (by simpa [v0.ne'])).and <|
    ((few (2 * C / θ) (by positivity)).eventually_lt_const (u := θ) (min_lt_of_right_lt (by field_simp; simp))).and <|
    (moves ((r : ℝ) • X.H)).and (moves (D + (2 * r : ℝ) • X.H))).exists
  obtain ⟨τ, y, unit, small, a, b⟩ := exists_common h ((X.finite_pad ..).union (X.finite_pad ..)) a b
  have := cT.to_subtype
  obtain ⟨g, eg⟩ : ∃ g : Sym, ∀ x : T, g x = even x := GaussianFoundations.Site.exists_perm (by simp)
  rw [Subtype.forall] at eg
  have es : g⁻¹ • ev s = s := inv_smul_eq_iff.2 (move_eq even os eg)
  have off {L : Type} [OpField L] (z : L) : Lies Tᶜ (g⁻¹ • od z) := ((lies_range_odd_oddEmbedding z).image g⁻¹).mono <| by
    rintro _ ⟨x, o, rfl⟩ m
    exact disjoint_halves.notMem_of_mem_right o ⟨_, (eg _ m).symm.trans (by simp)⟩
  obtain ⟨d⟩ := tie T (subset_union_left.trans big) cT (X.κ i) (Nat.one_le_cast.2 (X.κ_pos i)) ((g⁻¹ • ·) '' (od '' X.pad ((r : ℝ) • X.H) i))
    ((g⁻¹ • ·) '' (od '' X.pad (D + (2 * r : ℝ) • X.H) i)) (((X.finite_pad ..).image _).image _) (((X.finite_pad ..).image _).image _)
    (by rintro _ (⟨_, ⟨_, _, rfl⟩, rfl⟩ | ⟨_, ⟨_, _, rfl⟩, rfl⟩) <;> apply off)
    (by
      refine lt_of_le_of_lt (le_trans (excess_mono le_rfl ?_ le_rfl) ((excess_copy g⁻¹ ..).trans_le near)) (half_lt_self θ0)
      rintro _ ⟨_, ⟨_, ⟨z, m, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, mul_mem_tens ms m, by simp only [smul_mul', es]⟩)
    (by
      have := (excess_copy (K := K) (Λ := X.κ i * (2 * C / θ)) g⁻¹ ..).trans (excess_image_oddEmbedding (X.finite_pad (D + (2 * r : ℝ) • X.H) i) finite_empty)
      rw [image_empty, image_empty] at this
      exact this.trans_lt ((excess_mono le_rfl (by simpa using sub i) le_rfl).trans_lt few))
    (by
      have := (excess_copy (K := K) (Λ := X.κ i * v) g⁻¹ ..).trans (excess_image_oddEmbedding (X.finite_pad ((r : ℝ) • X.H) i) finite_empty)
      rw [image_empty, image_empty] at this
      exact rich.trans this.ge)
  have key {A D D'} (l : D ≤ D') (k : ∀ a ∈ A, ∃ α ∈ X.𝒜 D, y ∣ τ * UltraPower.diag late a - α) : ∀ a ∈ insert 0 ((g⁻¹ • ·) '' (od '' A)),
      ∃ α ∈ {α ∈ X.𝒜 D' | Lies Tᶜ α}, g⁻¹ • od y ∣ g⁻¹ • od τ * UltraPower.diag late a - α := by
    rintro _ (rfl | ⟨_, ⟨a, m, rfl⟩, rfl⟩)
    · exact ⟨0, ⟨zero_mem _, .of_fixed smul_zero⟩, by simp⟩
    obtain ⟨α, m, d⟩ := k a m
    refine ⟨g⁻¹ • od α, ⟨h.copy_mem _ (h.move_mem odd (X.𝒜_mono l m)), off _⟩, ?_⟩
    simpa only [map_sub, map_mul, MulSemiringAction.toRingHom_apply, map_smul, map_oddEmbedding] using map_dvd (MulSemiringAction.toRingHom _ _ g⁻¹) (map_dvd od d)
  refine d.move (UltraPower.diag late).toRingHom ((unit.map od).map (MulSemiringAction.toRingHom _ _ g⁻¹))
    (Apart.commute ⟨T, (UltraPower.diag late).lies_iff.2 os, off _⟩) (key (fun G => ?_) a) (key (fun G => ?_) b) (by rw [rank_smul, norm_hom]; linarith) <;>
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [X.H_nonneg G]

theorem padded_of_mem (h : X.Axioms) {s : X.F} (m : UltraPower.diag late s ∈ X.𝒜 D) (t0 : 0 < t) (δ0 : 0 < δ) : Padded X D t δ (UltraPower.diag late s) :=
  (((h.mk_mem_iff (s := fun _ => s)).1 m).eventually (eventually_padded h D t0 δ0)).exists.choose_spec s rfl

end FormsAsCovers.Hall
