import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Extension
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.NearbyPoints
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Algebraic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set MeasureTheory Hecke
open scoped Pointwise

namespace Interpolation
variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} {C : Coordinates F d} {ι : Qbar →+* ℂ}
  {R : AffineModel C} {X Z : IntermediateField Qbar F} {t u : Set F} {s : F} {r : ℝ}

theorem pow_subset_ring (h : u ⊆ R.ring) (n : ℕ) : u ^ n ⊆ R.ring := by
  induction n with
  | zero => simp
  | succ n ih => exact pow_succ u n ▸ mul_subset_iff.2 fun _ ha _ hb => mul_mem (ih ha) (h hb)

theorem eventually_dominated (hu : IsLinearSystem X u) {f : F} (hf : f ∈ sections Z u) :
    ∀ᶠ c in atTop, ∀ ι : Qbar →+* ℂ, Dominated (NumberField.place ι) u c f := by
  obtain ⟨n, -, hn⟩ := exists_dominated hu.finite hu.nonempty hf
  exact (eventually_ge_atTop (n : ℝ)).mono fun c hc ι => ((hn _).2 (by simp)).mono hc

theorem exists_affine_interpolates {J : Type} [Fintype J] (τ : J ↪ F) {o : J} {x : Fin d → J} (ho : τ o = 1)
    (hx : ∀ i, C.x i = τ (x i)) (hu : IsLinearSystem X u) (hτ : ∀ j, τ j ∈ u)
    (hD : ∀ f ∈ u, ∀ i, C.D i f ∈ chart X u 1) (hr : 0 < r) : ∃ c > 0, ∃ n ≠ 0, ∀ (ι : Qbar →+* ℂ) (R : AffineModel C),
      u ⊆ R.ring → (∀ f ∈ R.ring, IsIntegral (Algebra.adjoin Qbar u) f) →
        Interpolates (fun (p : R.domain ι) j => value (τ j) p) r fun p => (c * size (u ^ (n : ℕ)) p) ^ 2 := by
  have h1 : 1 ∈ u := ho ▸ hτ o
  obtain ⟨k, hk⟩ := ((tendsto_add_atTop_nat 1).eventually (hu.finite.eventually_all.2 fun f hf =>
    eventually_all.2 fun i => eventually_mul_pow_mem_sections hu h1 (hD f hf i))).exists
  simp only [one_pow, mul_one] at hk
  obtain ⟨m, hm0, hm⟩ := ((eventually_ge_atTop 0).and (hu.finite.eventually_all.2 fun f hf =>
    eventually_all.2 fun i => eventually_dominated (hu.pow _) (hk f hf i))).exists
  obtain ⟨g, rfl⟩ := hu.finite.exists_finset_coe
  have hg : (1 : ℝ) ≤ g.card := by exact_mod_cast Finset.card_pos.2 ⟨1, h1⟩
  obtain ⟨c, hc, n, H⟩ := exists_interpolates o x hr k (2 * g.card * (d * m))
  refine ⟨√(c * g.card ^ (n + 1)), by positivity, n + 1, n.succ_ne_zero, fun ι R hR hi => ?_⟩
  let N (p : R.domain ι) := ∑ f ∈ g, ‖value f p‖ ^ 2
  have hsq p f (hf : f ∈ g) : ‖value f p‖ ^ 2 ≤ N p :=
    Finset.single_le_sum (f := fun f => ‖value f p‖ ^ 2) (fun _ _ => sq_nonneg _) hf
  have hN1 p : 1 ≤ N p := by simpa using hsq p 1 h1
  have hle p f (hf : f ∈ g) : ‖value f p‖ ≤ N p := by nlinarith [hsq p f hf, hN1 p]
  have hN p : SmoothAt ℝ N p := .sum fun f _ => (smoothAt_value p f).real.norm_sq
  have hd p f (hf : f ∈ g) ξ : ‖diff (value f) p ξ‖ ≤ d * m * N p ^ (k + 1) * ‖ξ‖ := by
    obtain ⟨f', hf', he⟩ := exists_size_eq p hu.finite hu.nonempty
    have := hN1 p
    rw [diff_value p (hR hf)]
    refine (norm_sum_le_of_le _ (n := fun _ => m * N p ^ (k + 1) * ‖ξ‖) fun i _ => ?_).trans_eq (by simp; ring)
    grw [norm_mul, norm_le_pi_norm ξ i, norm_value_le p (hu.pow _).finite (pow_subset_ring hR _) (hm f hf i ι),
      size_pow p hu.finite hR, he, hle p f' hf']
  refine (H _ R.isPseudoconvex _ N (fun p j => smoothAt_value p _) (by simp [ho])
    (fun p i => by rw [proj_apply, hx]) hN
    (fun p => smoothPshAt_log_sum_norm_sq (fun f _ => smoothAt_value p f) (one_pos.trans_le (hN1 p)).ne')
    (fun p => ?_) (fun c => (isCompact_of_isIntegral hR hi c).of_isClosed_subset
      (isClosed_le (continuous_of_smoothAt hN) continuous_const) fun p hp f hf => (hle p f hf).trans hp)
    (fun p ξ => ?_) fun p j ξ => ?_).mono (fun p => by have := hN1 p; positivity) (fun p => ?_)
    ((continuous_const.mul (continuous_size (hu.pow _).finite)).pow 2)
  · rw [← Finset.sum_map _ τ fun f => ‖value f p‖ ^ 2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa [Finset.subset_iff] using hτ) fun _ _ _ => sq_nonneg _
  · rw [diff_sum ξ fun f _ => (smoothAt_value p f).real.norm_sq]
    refine (norm_sum_le_of_le _ (n := fun _ => 2 * (N p * (d * m * N p ^ (k + 1) * ‖ξ‖))) fun f hf => ?_).trans_eq
      (by simp; ring)
    rw [diff_comp ξ (smoothAt_value p f).real (hasStrictFDerivAt_norm_sq _).hasFDerivAt]
    change ‖2 • inner ℝ (value f p) (diff (value f) p ξ)‖ ≤ _
    grw [norm_nsmul_le, norm_inner_le_norm, hd p f hf, hle p f hf, Nat.cast_ofNat]
  · refine (hd p _ (hτ j) ξ).trans ?_
    gcongr ?_ * _ * _
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · have : N p ≤ g.card * size g p ^ 2 :=
      (Finset.sum_le_sum fun f hf => pow_le_pow_left₀ (norm_nonneg _) (norm_le_size p hu.finite hf) 2).trans (by simp)
    grw [pow_le_pow_right₀ (hN1 p) (n.le_add_right 1), this, size_pow p hu.finite hR, mul_pow √_,
      Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)

theorem exists_continuous_complexPoint (ht : IsLinearSystem Z t) (hs : s ∈ t) (hR : chart Z t s ≤ R.ring) :
    ∃ y : R.domain ι → ComplexPoint ι Z t, Continuous y ∧ ∀ p, (y p).InChart s ∧
      ∀ b ∈ chart Z t s, value b p ≠ 0 → ∀ f, b * f ∈ chart Z t s →
        f ∈ (y p).ring ∧ y p f = value (b * f) p / value b p := by
  choose y hy hv using fun p : R.domain ι => (ComplexPoint.existsUnique_of_hom ht hs
    ((eval p).comp (Subalgebra.inclusion hR).toRingHom) (value_algebraMap p)).exists
  replace hv p f (hf : f ∈ chart Z t s) : y p f = value f p := hv p ⟨f, hf⟩
  have key p b (hb : b ∈ chart Z t s) (h0 : value b p ≠ 0) f (hf : b * f ∈ chart Z t s) :
      f ∈ (y p).ring ∧ y p f = value (b * f) p / value b p := by
    have h := ((hy p).mem_ring_iff ht).2 ⟨b, hb, hv p b hb ▸ h0, hf⟩
    exact ⟨h, by rw [← hv p _ hf, (y p).value_mul b ((hy p).2 hb) f h, hv p b hb, mul_div_cancel_left₀ _ h0]⟩
  refine ⟨y, continuous_generateFrom_iff.2 ?_, fun p => ⟨hy p, key p⟩⟩
  rintro _ ⟨f, O, hO, rfl⟩
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨b, hb, h0, hf⟩ := ((hy p).mem_ring_iff ht).1 hp.1
  rw [hv p b hb] at h0
  have hc := (continuous_value (R := R) (ι := ι) b).continuousAt (x := p)
  have hO' : O ∈ 𝓝 (value (b * f) p / value b p) := hO.mem_nhds ((key p b hb h0 f hf).2 ▸ hp.2)
  filter_upwards [hc.eventually_ne h0, ((continuous_value (b * f)).continuousAt.div hc h0).eventually_mem hO']
    with q h1 h2
  exact ⟨(key q b hb h1 f hf).1, (key q b hb h1 f hf).2 ▸ h2⟩

theorem near_of_close (ht : IsLinearSystem Z t) (hs : s ∈ t) (hR : chart Z t s ≤ R.ring) {z z' : Point F}
    {hz : R.ring ≤ z.subalgebra} {hz' : R.ring ≤ z'.subalgebra} {k : t} {V : Set (R.domain ι)}
    (hk : ∀ j : t, ‖value (j / s) (point ι z hz)‖ ≤ ‖value (k / s) (point ι z hz)‖) (hV : IsPreconnected V)
    (h : point ι z hz ∈ V) (h' : point ι z' hz' ∈ V)
    (hc : ∀ p ∈ V, Close k r (fun j : t => value (j / s) (point ι z hz)) fun j => value (j / s) p) :
    Near ι Z t r z z' := by
  obtain ⟨y, hyc, hy⟩ := exists_continuous_complexPoint (ι := ι) ht hs hR
  have hcentre (z : Point F) hz : IsCentre (y (point ι z hz)) z := fun f hf => by
    obtain ⟨b, hb, h0, hf⟩ := ((hy _).1.mem_ring_iff ht).1 hf
    rw [((hy _).2 1 (one_mem _) (by simp) b (by rwa [one_mul])).2, one_mul, value_one, div_one] at h0
    have hzb : z b ≠ 0 := by simpa [value_point z hz (hR hb)] using h0
    have he := mul_div_cancel_left₀ f (z.ne_zero_of_value_ne_zero hzb)
    refine ⟨he ▸ z.div_mem (hz (hR hf)) hzb, ?_⟩
    rw [((hy _).2 b hb h0 f hf).2, value_point z hz (hR hf), value_point z hz (hR hb), ← map_div₀,
      ← z.value_div (hz (hR hf)) hzb, he]
  have key p (hp : p ∈ V) j (hj : j ∈ t) : j / k ∈ (y p).ring ∧ y p (j / k) = value (j / s) p / value (k / s) p := by
    have he : k / s * (j / k) = j / s := by have := ht.ne_zero k.2; field_simp
    simpa only [he] using (hy p).2 _ (div_mem_chart ht hs k.2) (hc p hp).1 (j / k) (he ▸ div_mem_chart ht hs hj)
  have hval j (hj : j ∈ t) := ((hcentre z hz _ (key _ h j hj).1).2).symm.trans (key _ h j hj).2
  refine ⟨k, y '' V, hV.image _ hyc.continuousOn, ⟨_, mem_image_of_mem y h, hcentre z hz⟩,
    ⟨_, mem_image_of_mem y h', hcentre z' hz'⟩, fun j hj => ?_, forall_mem_image.2 fun p hp =>
      ⟨(ComplexPoint.inChart_iff ht).2 ⟨k.2, fun j hj => (key p hp j hj).1⟩, fun j hj => ?_⟩⟩
  · rw [hval j hj, norm_div]
    exact div_le_one_of_le₀ (hk ⟨j, hj⟩) (norm_nonneg _)
  · rw [hval j hj, (key p hp j hj).2]
    exact (hc p hp).2 ⟨j, hj⟩

theorem exists_exact {I : Type} [Fintype I] (hu : IsLinearSystem X u) (z : I → Point F) (hz : ∀ i, u ⊆ (z i).ring)
    (a : I → Qbar) {c : ℝ}
    (h : ∀ ε > 0, ∃ f ∈ Z, Dominated (NumberField.place ι) u c f ∧ ∀ i, ‖ι (a i - z i f)‖ ≤ ε) :
    ∃ f ∈ Z, Dominated (NumberField.place ι) u (c + 1) f ∧ ∀ i, z i f = a i := by
  classical
  choose b hb using fun f : sections Z u => (eventually_dominated hu f.2).exists
  let L : sections Z u →ₗ[Qbar] I → Qbar :=
    { toFun f i := z i f
      map_add' f g := funext fun i => (z i).value_add ((hb f ι).mem_ring (hz i)) ((hb g ι).mem_ring (hz i))
      map_smul' c f := funext fun i => (z i).value_smul c f }
  obtain ⟨Q, hQ⟩ : ∃ Q : (I → Qbar) →ₗ[Qbar] sections Z u, ∀ f, L (Q (L f)) = L f := by
    obtain ⟨P, hP⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
    obtain ⟨Q, rfl⟩ := P.exists_extend
    exact ⟨Q, fun f => congr(($hP (L.rangeRestrict f)).1)⟩
  let e (i j : I) : Qbar := if i = j then 1 else 0
  have ha : a ∈ LinearMap.range L := by
    by_contra hn
    obtain ⟨l, hl, hl0⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨ε, hε, hlt⟩ := exists_pos_mul_lt (norm_pos_iff.2 ((map_ne_zero ι).2 hl)) (∑ i, ‖ι (l (e i))‖)
    obtain ⟨f, hf, hd, hfa⟩ := h ε hε
    refine hlt.not_ge ?_
    rw [show l a = l (a - L ⟨f, hd.mem_sections hf⟩) by rw [map_sub, LinearMap.mem_ker.1 (hl0 ⟨_, rfl⟩), sub_zero],
      l.pi_apply_eq_sum_univ, map_sum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [smul_eq_mul, map_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hfa i) (norm_nonneg _)
  obtain ⟨ε, hε, hlt⟩ := exists_pos_mul_lt one_pos (∑ i, b (Q (e i)))
  obtain ⟨f, hf, hd, hfa⟩ := h ε hε
  let g : sections Z u := ⟨f, hd.mem_sections hf⟩
  have he : L (g + Q (a - L g)) = a := by
    obtain ⟨f, rfl⟩ := ha
    rw [← map_sub, map_add, hQ, map_sub, add_sub_cancel]
  refine ⟨_, mem_of_mem_sections (g + Q (a - L g)).2, hd.add (.mono ?_ hlt.le), congrFun he⟩
  rw [Q.pi_apply_eq_sum_univ, Submodule.coe_sum, Finset.sum_mul]
  refine .sum hu.nonempty _ fun i _ => ((hb (Q (e i)) ι).smul _).mono ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hfa i) (hb _ ι).nonneg

theorem Interpolates.exists_section {I J : Type} [Fintype I] {τ : R.domain ι → J → ℂ} {c : ℝ}
    (H : Interpolates τ r fun p => (c * size u p) ^ 2) (hc : 0 < c) (hu : IsLinearSystem X u) (hR : u ⊆ R.ring)
    (hZ : ∀ f ∈ R.ring, f ∈ Z) (z : I → Point F) (hz : ∀ i, R.ring ≤ (z i).subalgebra)
    (hi : Function.Injective fun i => point ι (z i) (hz i)) (hS : IsSeparated τ r (Finset.univ.map ⟨_, hi⟩))
    (a : I → Qbar) (ha : ∑ i, ‖ι (a i)‖ ^ 2 ≤ 1) :
    ∃ f ∈ Z, Dominated (NumberField.place ι) u (c + 1 + 1) f ∧ ∀ i, z i f = a i := by
  refine exists_exact hu z (fun i _ hf => hz i (hR hf)) a fun ε hε => ?_
  obtain ⟨a', ha'⟩ : ∃ a' : R.domain ι → ℂ, ∀ i, a' (point ι (z i) (hz i)) = ι (a i) :=
    ⟨_, hi.extend_apply (fun i => ι (a i)) 0⟩
  obtain ⟨h, h1, h2, h3, h4⟩ := H _ hS a' (by simpa [ha'] using ha) _ (half_pos hε)
  obtain ⟨b, -, hb, hspan⟩ := exists_finite_span (ι := ι) hu hR
  obtain ⟨η, hη, hη1, hηε⟩ : ∃ η > 0, η ≤ 1 ∧ ∀ i, η * size u (point ι (z i) (hz i)) ≤ ε / 2 :=
    ((eventually_le_nhds one_pos).and (eventually_all.2 fun i =>
      ((continuous_id.tendsto (0 : ℝ)).mul_const _).eventually_le_const (by simpa using hε))).exists_gt
  obtain ⟨f, hf, hd, hfh⟩ := exists_dominated_near hu hR (Submodule.span_mono (image_mono hb)
    (hspan h h1 ((h2.const_mul (c ^ 2)).congr (.of_forall fun p => by field_simp))))
    (fun p => le_of_sq_le_sq (h3 p) (mul_nonneg hc.le (size_nonneg p))) hη
  refine ⟨f, hZ f hf, hd.mono (by linarith), fun i => ?_⟩
  rw [map_sub, ← ha', ← value_point _ (hz i) hf, norm_sub_rev]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ((hfh _).trans (hηε i))
    (h4 _ (Finset.mem_map_of_mem _ (Finset.mem_univ i)))).trans_eq (add_halves ε))

end Interpolation

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
