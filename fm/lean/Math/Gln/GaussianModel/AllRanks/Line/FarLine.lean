import Gln.GaussianModel.AllRanks.Line.FarLineFrames
import Gln.GaussianModel.AllRanks.Line.RankTransfer
import Gln.GaussianModel.AllRanks.Line.FreeOrbitDivisors

noncomputable section
namespace Grand.FarSites
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Function Line
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)

variable {I : Type} {𝒰 : Ultrafilter I} {σ : I → Scale} {R : ∀ i, (σ i → Qbar) → Prop} {G : HaarGroup} {A Λ : Type} [AddCommGroup A] [Module ℚ A] [MulAction G A]
  [Translates G A] [AddCommGroup Λ] [Module ℚ Λ] (S : FarSites 𝒰 R G A Λ)

theorem exists_vector {E : Divisor G A} (p : 0 < E.mass) : ∃ t : I → Λ, ∀ᶠ i in 𝒰, 0 < E (S.addr i (t i)) :=
  Filter.skolem.1 <| ((S.tendsto E).eventually_const_lt p).mono fun i h =>
    (Finset.nonempty_of_sum_ne_zero ((div_pos_iff_of_pos_right (S.density_pos i)).1 h).ne').imp fun _ => S.mem_vectors.1

variable [Countable I] [∀ i, PolyClosed (R i)] {k : I → Lin} [∀ i, Tensor (k i)] {𝓜 : ∀ i, Ordinary (R i) (k i)} {Q : ∀ i, Width (σ i)} [∀ i, (Q i).Linear]
  (F : ∀ i, (𝓜 i).Frame (Q i)) {w : ℝ} (p : 0 < w)

theorem exists_substitution {a : ℤ} (n : a ≠ 0) (t : I → Λ) (h : ∀ᶠ i in 𝒰, Powers (R i) (a : Qbar)⁻¹ ∧ Powers (R i) (S.site i (t i))) :
    ∃ f : (FieldUltraproduct 𝒰 k).Map Unit Unit, ∀ E L : Divisor G A, (∀ᶠ i in 𝒰, ∀ x, L (a • x + S.addr i (t i)) ≤ E x) → (S.frame F p).K E ≤ f.image ((S.frame F p).K L) := by
  refine ⟨ultralimitMap 𝒰 fun i => (F i).affine Unit a (S.site i (t i)), fun E L l => ?_⟩
  rw [frame_K_eq, frame_K_eq, ← ultralimit_image]
  refine ultralimit_mono₄ ?_
  filter_upwards [h, l, S.all_powers E] with i h l e
  have q := mul_pos p (S.density_pos i)
  let f : Λ ≃ Λ := (DistribMulAction.toAddEquiv₀ Λ (a : ℚ) (by simpa)).toEquiv.trans (.addRight (t i))
  have f' (u) : f u = a • u + t i := congrArg (· + t i) (Int.cast_smul_eq_zsmul ℚ a u)
  replace l (u) : L (S.addr i (f u)) ≤ E (S.addr i u) := by simpa [f'] using l _
  rw [← (F i).image_affine_model e (by simpa) (.int a) h.1 h.2, (F i).model_support (S := S.vectors i L) (S' := (S.vectors i E).map f) fun u z => ?_, (F i).model_finsetMap]
  · refine Lin.Map.image_mono _ (((F i).model_mono (fun u m => ((Powers.int a).mul (e u m)).add h.2) le_rfl fun u _ => div_le_div_of_nonneg_right (l u) q.le).trans_eq ?_)
    exact (F i).model_congr (by simp [f']) fun _ _ => rfl
  · rw [div_pos_iff_of_pos_right q] at z; simpa [z] using z.trans_le (by simpa using l (f.symm u))

variable [∀ i, Complete (k i)] [∀ i, IsRich (k i)] [NoncompactSpace G]

theorem isCopy_plus (y : A) : ((S.frame F p).plus y).IsCopy (S.frame F p) := .of_sends rfl fun _ J _ E δ z => by
  have near (j) : ∀ᶠ η in 𝓝 0, rk ((S.frame F p).K (((E j).plus y).lower η)) ≤ rk ((S.frame F p).K (E j)) + δ / 2 := by
    simp only [Frame.rk_K, ← Divisor.mass_plus (E := E j) (b := y)]
    exact ((((Divisor.tendsto_mass_lower _).const_sub _).max tendsto_const_nhds).const_mul _).eventually_le_const (lt_add_of_pos_right _ (half_pos z))
  obtain ⟨η, q, near⟩ := (eventually_all.2 near).exists_gt
  obtain ⟨α, a, small⟩ := (thin_mass_pos.and (thin_support (inv_mem_nhds_one G (eventually_all.2 fun j => ((E j).plus y).eventually_le_add q)))).exists
  obtain ⟨t, h⟩ := S.exists_vector (E := α.about y) (by simpa)
  obtain ⟨f, l⟩ := S.exists_substitution F p one_ne_zero t ((h.and (S.powers (α.about y))).mono fun i h => ⟨by simpa using Powers.nat (R := R i) 1, h.2 _ h.1⟩)
  refine ⟨⊤, ⊤, Copying.rk_pos.1 (by simp), rfl, by simp, f.graph, trivial, fun j => ?_⟩
  replace l := l (E j) (((E j).plus y).lower η) <| h.mono fun i h x => by
    obtain ⟨g, z, e⟩ := Divisor.about_pos.1 h
    simpa [← e, add_comm x, ← Translates.smul_add, q.le] using small (subset_tsupport _ z.ne') j (g • (y + x))
  have le : ((E j).plus y).lower η ≤ (E j).plus y := Divisor.le_def.2 (by simp)
  have r : rk ((S.frame F p).K ((E j).plus y)) = rk ((S.frame F p).K (E j)) := by simp only [Frame.rk_K, Divisor.mass_plus]
  suffices dist (f.image ((S.frame F p).K ((E j).plus y))) ((S.frame F p).K (E j)) ≤ δ by simpa using! this
  grw [dist_triangle_right _ _ (f.image ((S.frame F p).K (((E j).plus y).lower η))), dist_of_le l, f.rk_image_le, f.dist_image_le, dist_of_le (Frame.K_anti _ le)]
  linarith [near j]

theorem isCopy_dilate {n : ℤ} (z : n ≠ 0) {e : G ≃ₜ* G} (m) (pow : ∀ g, e g = g ^ n) (i : Injective (orbitHom G (0 : A))) :
    (dilate ((S.frame F p).restrict _ i) e m).IsCopy ((S.frame F p).restrict _ i) := by
  obtain ⟨φ, one, -⟩ := exists_profile_nhds (univ_mem (f := 𝓝 (1 : G)))
  obtain ⟨ψ, a, d⟩ := (φ.about 0).exists_disjoint (0 : A) zero_le_one
  obtain ⟨t, h⟩ := S.exists_vector (E := ψ.about 0) (by simp [a])
  obtain ⟨Z, c⟩ := exists_cover (ψ.about (0 : A)) n 0
  obtain ⟨f, l⟩ := S.exists_substitution F p z 0 <| by
    filter_upwards [h, S.powers (ψ.about 0), S.distinct Z] with i h a b
    have ⟨u, v⟩ := b (n • t i) (by simpa using c _ _ h h) <| Int.cast_smul_eq_zsmul ℚ n (t i) ▸ smul_ne_zero (by simpa) fun e => by
      rw [e, map_zero] at h
      simpa [one.self_of_nhds, (Divisor.disjoint_def.1 d 0).resolve_left h.ne'] using Translates.about_smul φ 1 (0 : A)
    rw [map_zsmul, zsmul_eq_mul] at u v
    exact ⟨by simpa [right_ne_zero_of_mul u] using (a _ h).mul v, by simpa using Powers.zero⟩
  refine isCopy_of_image f rfl rfl fun ψ => ?_
  simp only [dilate, Frame.restrict_K, push_orbit]
  refine (eq_of_le_of_rk_le (l _ _ (.of_forall fun _ x => not_lt.1 fun l => ?_)) ((f.rk_image_le _).trans (by simp only [Frame.rk_K, Divisor.mass_about, ψ.mass_image m, le_rfl]))).symm
  obtain ⟨g, -, h⟩ := Divisor.about_pos.1 ((Divisor.nonneg ..).trans_lt l)
  obtain ⟨g, rfl⟩ := e.surjective g
  obtain rfl : g • 0 = x := smul_right_injective A (show (n : ℚ) ≠ 0 by simpa) (by simpa [Int.cast_smul_eq_zsmul, pow, Translates.zpow_zero] using h)
  rw [← h] at l; simp at l

variable {l : I → ℝ} (𝓜) (z : ∀ i, 0 < l i)

include z in
theorem exists_line : ∃ C : Maass.Curve (FieldUltraproduct 𝒰 k) G A, C.IsLine ∧ C.IsAffine ∧ C.IsFull ∧
    ∀ {Q : ∀ i, Width (σ i)} [∀ i, (Q i).Linear] (F : ∀ i, (𝓜 i).Frame (Q i)) {w} (p : 0 < w), (∀ i, (Q i).scale = w * l i) →
      S.frame F p ∈ C.frames ∧ ∀ E e, (S.frame F p).K E ⊓ C.KernelAtInfinity (S.frame F p) e = ulim 𝒰 fun i => S.model i (F i).toActs w E (w - e) := by
  let s := {T | ∃ (Q : ∀ i, Width (σ i)) (_ : ∀ i, (Q i).Linear) (F : ∀ i, (𝓜 i).Frame (Q i)) (w : ℝ) (p : 0 < w), (∀ i, (Q i).scale = w * l i) ∧ (S.polys F p).polynomialFlaggedFrame = T}
  have widths (w) (p : w > 0) : ∃ T ∈ s, T.width = w := by
    choose Q _ e using fun i => exists_width (σ i) (mul_pos p (z i))
    exact ⟨_, ⟨Q, ‹_›, fun i => (Ordinary.Frame.exists_fresh _ (𝓜 i) Set.countable_empty).choose, w, p, e, rfl⟩, rfl⟩
  obtain ⟨C, _, f, h⟩ := exists_additive s (Translates.comm A) (by
    rintro _ ⟨Q, _, F, w, p, e, rfl⟩ g
    exact ⟨Q, ‹_›, fun i => (F i).move g, w, p, e, Flagged.ext (funext fun _ => (congrArg _ (funext fun i => (F i).map_model _)).trans (ultralimit_perm _ g)) rfl rfl
      (by simp [polys, Polys.polynomialFlaggedFrame, Set.image_iUnion]) (funext fun _ => (congrArg _ (funext fun i => polys_move (F i) g _)).trans (ultralimit_perm _ g))⟩) widths <| by
    rintro _ ⟨Q, _, F, w, p, e, rfl⟩ _ ⟨Q', _, F', w', p', e', rfl⟩ d
    obtain ⟨D, h⟩ := S.exists_diagonals F p F' p' z e e' d
    exact ⟨h.meet, h.cross, h.bezout (Translates.smul_injective 0)⟩
  have wide (w : ℝ) : ∃ T ∈ s, w ≤ T.width := (widths _ (lt_max_of_lt_right (b := w) one_pos)).imp fun _ h => ⟨h.1, (le_max_left ..).trans h.2.ge⟩
  refine ⟨C, .of_wide 0 fun n z e m pow w => ?_, .of_wide f fun w => ?_, f, fun F w p s => (h _ ⟨_, ‹_›, F, w, p, s, rfl⟩).imp_right fun h E e =>
    (congrArg _ (h e)).trans (S.K_inf_polys F p E _)⟩ <;> obtain ⟨T, t, l⟩ := wide w <;> have mem := (h T t).1 <;> obtain ⟨Q, _, F, _, p, -, rfl⟩ := t
  · obtain ⟨U, u, r⟩ := C.exists_extend _ _ mem (S.isCopy_dilate F p z m pow (orbit_injective C 0)).symm
    exact ⟨_, mem, l, U, u, .of_restrict r⟩
  · exact ⟨_, mem, l, fun y => f _ mem _ (S.isCopy_plus F p y).symm⟩

def line : Maass.Curve (FieldUltraproduct 𝒰 k) G A := (S.exists_line 𝓜 z).choose

instance : (S.line 𝓜 z).IsLine := (S.exists_line 𝓜 z).choose_spec.1
instance : (S.line 𝓜 z).IsAffine := (S.exists_line 𝓜 z).choose_spec.2.1
theorem isFull : (S.line 𝓜 z).IsFull := (S.exists_line 𝓜 z).choose_spec.2.2.1

variable {𝓜} (s : ∀ i, (Q i).scale = w * l i)
include s

theorem frame_mem : S.frame F p ∈ (S.line 𝓜 z).frames := ((S.exists_line 𝓜 z).choose_spec.2.2.2 F p s).1

theorem K_inf_kernelAtInfty_eq_ulim (E e) : (S.frame F p).K E ⊓ (S.line 𝓜 z).KernelAtInfinity (S.frame F p) e = ulim 𝒰 fun i => S.model i (F i).toActs w E (w - e) :=
  ((S.exists_line 𝓜 z).choose_spec.2.2.2 F p s).2 E e

end Grand.FarSites
