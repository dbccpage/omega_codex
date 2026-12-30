import Gln.GaussianModel.AllRanks.Line.PolynomialLine
import Gln.GaussianModel.AllRanks.Line.Division

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Function Line
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)

variable {I : Type} {𝒰 : Ultrafilter I} {σ : I → Scale} {R : ∀ i, (σ i → Qbar) → Prop} {G : HaarGroup} {A Λ : Type} [AddCommGroup A] [Module ℚ A] [MulAction G A]
  [Translates G A] [AddCommGroup Λ] [Module ℚ Λ]

omit [Module ℚ A] in
theorem Line.exists_cover (E : Divisor G A) (m n : ℤ) : ∃ Z : Divisor G A, ∀ x y, 0 < E x → 0 < E y → 0 < Z (m • x + n • y) := by
  obtain ⟨K, s, c, f, h⟩ := E.eventually_zero
  refine (Divisor.exists_eq_one (G := G) (s := .image2 (m • · + n • ·) (support E) (support E))
    ⟨_, _, (c.prod c).image (f := fun g => g.1 ^ m * g.2 ^ n) (by fun_prop), f.image2 (m • · + n • ·) f, fun _ i => ?_⟩).imp
      fun Z h x y p q => by rw [h.1 _ ⟨x, p.ne', y, q.ne', rfl⟩]; exact one_pos
  obtain ⟨_, p, _, q, rfl⟩ := not_not.1 i
  obtain ⟨g, a, x, b, rfl⟩ := h p; obtain ⟨u, a', y, b', rfl⟩ := h q
  refine ⟨_, ⟨(g, u), ⟨a, a'⟩, rfl⟩, _, ⟨x, b, y, b', rfl⟩, ?_⟩
  beta_reduce
  rw [Translates.smul_eq, Translates.mul_smul_zero, Translates.zpow_zero, Translates.zpow_zero, Translates.smul_eq g x, Translates.smul_eq u y, zsmul_add, zsmul_add]
  exact add_add_add_comm ..

variable (𝒰 R G A Λ) in
structure FarSites where
  addr : I → Λ →ₗ[ℚ] A
  site : I → Λ →ₗ[ℚ] Qbar
  density : I → ℝ
  density_pos (i) : 0 < density i
  finite (i) (E : Divisor G A) : (support fun t => E (addr i t)).Finite
  tendsto_mass (E : Divisor G A) : Tendsto (fun i => (∑ᶠ t, E (addr i t)) / density i) 𝒰 (𝓝 E.mass)
  powers (E : Divisor G A) : ∀ᶠ i in 𝒰, ∀ t, 0 < E (addr i t) → Powers (R i) (site i t)
  distinct (E : Divisor G A) : ∀ᶠ i in 𝒰, ∀ t, 0 < E (addr i t) → t ≠ 0 → Distinct (R i) (site i t) 0

namespace FarSites
variable (S : FarSites 𝒰 R G A Λ)

def vectors (i : I) (E : Divisor G A) : Finset Λ := (S.finite i E).toFinset

@[simp] theorem mem_vectors {i E t} : t ∈ S.vectors i E ↔ 0 < E (S.addr i t) := by simp [vectors, Divisor.apply_pos]

def mass (i : I) (E : Divisor G A) : ℝ := (∑ t ∈ S.vectors i E, E (S.addr i t)) / S.density i

theorem mass_nonneg (i E) : 0 ≤ S.mass i E := div_nonneg (Finset.sum_nonneg fun _ _ => E.nonneg _) (S.density_pos i).le

theorem tendsto (E) : Tendsto (S.mass · E) 𝒰 (𝓝 E.mass) := (S.tendsto_mass E).congr fun i => by rw [finsum_eq_sum _ (S.finite i E)]; rfl

theorem sum_div (i E) (w : ℝ) : ∑ t ∈ S.vectors i E, E (S.addr i t) / (w * S.density i) = S.mass i E / w := by rw [mass, div_div, mul_comm, Finset.sum_div]

theorem all_powers (E) : ∀ᶠ i in 𝒰, ∀ t ∈ S.vectors i E, Powers (R i) (S.site i t) := by simpa using S.powers E

theorem all_distinct (E) : ∀ᶠ i in 𝒰, (S.vectors i E : Set Λ).Pairwise fun t u => Distinct (R i) (S.site i t) (S.site i u) :=
  let ⟨Z, z⟩ := exists_cover E 1 (-1)
  (S.distinct Z).mono fun i h t a u b n => by
    have ⟨a, b⟩ := h (t - u) (by simpa [sub_eq_add_neg] using z _ _ (S.mem_vectors.1 a) (S.mem_vectors.1 b)) (sub_ne_zero.2 n)
    exact ⟨by simpa [sub_eq_zero] using a, by simpa using b⟩

def model (i : I) {Q : Width (σ i)} {L : Lin} (𝒜 : RankTwoForms.Planes.Acts Q (R i) L) (w : ℝ) (E : Divisor G A) (v : ℝ) : L.Sub Unit :=
  𝒜.model (v / w) (S.vectors i E) (S.site i) fun t => E (S.addr i t) / (w * S.density i)

variable [Countable I] [∀ i, PolyClosed (R i)] {k : I → Lin} [∀ i, Tensor (k i)] {𝓜 : ∀ i, Ordinary (R i) (k i)} {Q : ∀ i, Width (σ i)} [∀ i, (Q i).Linear]
  (F : ∀ i, (𝓜 i).Frame (Q i)) {w : ℝ} (p : 0 < w)

include p in
theorem rk_model (E) {v} (l : v ≤ w) : rk (ulim 𝒰 fun i => S.model i (F i).toActs w E v) = w⁻¹ * max (v - E.mass) 0 :=
  rk_ultralimit_eq <| ((((S.tendsto E).const_sub v).max tendsto_const_nhds).const_mul _).congr' <| (S.all_powers E).mono fun i h => by
    beta_reduce
    rw [model, (F i).rk_model h ((div_le_one p).2 l) fun _ _ => div_nonneg (E.nonneg _) (mul_pos p (S.density_pos i)).le, S.sum_div, inv_mul_eq_div,
      ← max_div_div_right p.le, sub_div, zero_div]

omit [Module ℚ A] in
theorem ultralimit_polys {v : I → ℝ} {v₀} (t : Tendsto v 𝒰 (𝓝 v₀)) : ulim 𝒰 (fun i => (F i).polys Unit (v i)) = ulim 𝒰 fun i => (F i).polys Unit v₀ :=
  ultralimit_eq_iff.2 <| squeeze_zero (fun _ => dist_nonneg) (fun i => by
    simpa using! (F i).dist_model_le (S := (∅ : Finset Unit)) (s := 0) (by simp) (v i) v₀ 0 0) (tendsto_iff_dist_tendsto_zero.1 t)

@[simps] def frame : Frame (FieldUltraproduct 𝒰 k) G A where
  K E := ulim 𝒰 fun i => S.model i (F i).toActs w E w
  width := w
  unit := w⁻¹
  sites := ⋃ i, (F i).sites
  unit_pos := inv_pos.2 p
  countable := Set.countable_iUnion fun i => (F i).finite.countable
  on_K E := on_ultralimit <| (S.all_powers E).mono fun i h => On.mono ((F i).on_model h) (Set.subset_iUnion (fun i => (F i).sites) i)
  rk_K E := S.rk_model F p E le_rfl
  K_sup E E' := by
    rw [← ultralimit_inf]
    refine ultralimit_congr₄ (((S.all_powers (E ⊔ E')).and (S.all_distinct (E ⊔ E'))).mono fun i h => ?_)
    have q := mul_pos p (S.density_pos i)
    rw [model, model, model, (F i).model_support (S := S.vectors i E) (S' := S.vectors i (E ⊔ E')) (by simp +contextual [q]),
      (F i).model_support (S := S.vectors i E') (S' := S.vectors i (E ⊔ E')) (by simp +contextual [q]), ← (F i).model_sup h.1 h.2]
    exact (F i).model_congr (fun _ _ => rfl) fun _ _ => (max_div_div_right q.le ..).symm

theorem frame_K_zero : (S.frame F p).K 0 = ⊤ := by simp [model, RankTwoForms.Planes.Acts.model_of_nonpos, RankTwoForms.Planes.Acts.polys_eq_top, p.ne']

theorem frame_K_eq (E) : (S.frame F p).K E = ulim 𝒰 fun i => (F i).model 1 (S.vectors i E) (S.site i) fun t => E (S.addr i t) / (w * S.density i) := by
  simp [model, p.ne']

theorem K_inf_polys (E v) : (S.frame F p).K E ⊓ ulim 𝒰 (fun i => (F i).polys Unit (v / w)) = ulim 𝒰 fun i => S.model i (F i).toActs w E v := by
  rw [frame_K_eq, inf_comm, ← ultralimit_inf]; exact congrArg _ (funext fun i => (F i).model_eq_inf.symm)

variable [NoncompactSpace G]

def polys : Polys (FieldUltraproduct 𝒰 k) G A where
  toFrame := S.frame F p
  deg v := ulim 𝒰 fun i => (F i).polys Unit (v / w)
  mono _ _ _ := ultralimit_mono₄ (.of_forall fun i => (F i).polys_mono (by gcongr))
  K_zero := S.frame_K_zero F p
  deg_width := by simp [RankTwoForms.Planes.Acts.polys_eq_top, p.ne']
  on_deg _ := on_ultralimit <| .of_forall fun i => On.mono (F i).on_polys (Set.subset_iUnion (fun i => (F i).sites) i)
  rk_deg E v l := by rw [K_inf_polys]; exact S.rk_model F p E l
  divide E := ⟨ultralimitMap 𝒰 fun i => (F i).quo Unit ((Q i).equation (S.vectors i E) (S.site i) fun t => E (S.addr i t) / (w * S.density i)), fun B => by
    rw [frame_K_eq, frame_K_eq, frame_width, ← ultralimit_polys F (((S.tendsto E).const_sub w).div_const w), ← ultralimit_image, ← ultralimit_inf]
    refine ultralimit_congr₄ ((S.all_powers (E + B)).mono fun i h => ?_)
    have q := mul_pos p (S.density_pos i)
    rw [image_quo_model _ (S₂ := S.vectors i B) h (fun _ => div_nonneg (E.nonneg _) q.le) (fun t => div_nonneg (B.nonneg (S.addr i t)) q.le) (by simp [add_div]) (by simp [q])
      (by simp [q]) (by simp [q]), (F i).model_eq_inf, inf_comm, S.sum_div, one_sub_div p.ne']⟩

theorem exists_diagonals {Q' : ∀ i, Width (σ i)} [∀ i, (Q' i).Linear] (F' : ∀ i, (𝓜 i).Frame (Q' i)) {w'} (p' : 0 < w') {l : I → ℝ} (z : ∀ i, 0 < l i)
    (s : ∀ i, (Q i).scale = w * l i) (s' : ∀ i, (Q' i).scale = w' * l i) (d : Disjoint (⋃ i, (F i).sites) (⋃ i, (F' i).sites)) :
    ∃ D, (S.polys F p).Diagonals (S.polys F' p') 0 D := by
  have P (i) : Pair (F i) (F' i) := ⟨Set.disjoint_iUnion_right.1 (Set.disjoint_iUnion_left.1 d i) i⟩
  have pos (i) : 0 < (Q i).scale := s i ▸ mul_pos p (z i)
  have pos' (i) : 0 < (Q' i).scale := s' i ▸ mul_pos p' (z i)
  have le {v} (h : v ≤ w) (i) : v * l i ≤ (Q i).scale := s i ▸ mul_le_mul_of_nonneg_right h (z i).le
  have le' {v} (h : v ≤ w') (i) : v * l i ≤ (Q' i).scale := s' i ▸ mul_le_mul_of_nonneg_right h (z i).le
  have c (i) := div_pos (z i) (S.density_pos i)
  have nonneg (E : Divisor G A) (i t) : 0 ≤ E (S.addr i t) * (l i / S.density i) := mul_nonneg (E.nonneg _) (c i).le
  have width (v w : ℝ) (i) : v * l i / (w * l i) = v / w := mul_div_mul_right _ _ (z i).ne'
  have order (x w : ℝ) (i) : x * (l i / S.density i) / (w * l i) = x / (w * S.density i) := by have := z i; field_simp
  have sum (i E) : ∑ t ∈ S.vectors i E, E (S.addr i t) * (l i / S.density i) = S.mass i E * l i := by rw [← Finset.sum_mul, mass]; ring
  have one (i) : Powers (R i) 1 := by simpa using Powers.nat (R := R i) 1
  let H (ψ : Profile G) (i) := (Width.N (σ i)).equation (S.vectors i (ψ.about 0)) (S.site i) fun t => ψ.about 0 (S.addr i t) * (l i / S.density i)
  have q (ψ : Profile G) : ∀ᶠ i in 𝒰, IsMonic (R i) (.N _) (H ψ i) (S.mass i (ψ.about 0) * l i) := (S.all_powers _).mono fun i h => sum i _ ▸ .equation h fun _ _ => nonneg ..
  have t (ψ : Profile G) := ψ.mass_about (0 : A) ▸ S.tendsto (ψ.about 0)
  refine ⟨fun ψ v v' => ulim 𝒰 fun i => (P i).diag 1 (H ψ i) (S.mass i (ψ.about 0) * l i) (v * l i) (v' * l i), d, ?_, ?_, ?_, ?_, ?_,
    ultralimitMap 𝒰 fun i => (P i).oper fun _ => (shear (-1)).toLinearMap, ?_⟩ <;>
    simp only [polys, frame_K_eq, frame_width, frame_unit, ← ultralimit_sup, ← ultralimit_inf, ← ultralimit_image]
  · exact fun ψ a b => ultralimit_mono₄ <| (q ψ).mono fun i q => by simpa only [s, s', width] using (P i).diag_le (pos i) (pos' i) (le a i) (le' b i) (one i) q
  · refine fun ψ a b => rk_ultralimit_eq <| (((((t ψ).const_sub _).max tendsto_const_nhds).mul (((t ψ).const_sub _).max tendsto_const_nhds)).const_mul _).congr' <| (q ψ).mono fun i q => ?_
    have e (x : ℝ) : max (x * l i) 0 = max x 0 * l i := by rw [max_mul_of_nonneg _ _ (z i).le, zero_mul]
    have := z i
    simp only [(P i).rk_diag (pos i) (pos' i) (le a i) (le' b i) (one i) q, ← sub_mul, e, s, s']; field_simp
  · refine fun {v v' ψ E B} a b box => ultralimit_mono₄ ?_
    filter_upwards [q ψ, S.all_powers E, S.all_powers B, S.all_distinct E, S.all_distinct B] with i q h h' d d'
    refine (P i).le_model_sup h h' d d' fun t m u n => ?_
    have x := S.mem_vectors.1 m; have y := S.mem_vectors.1 n
    have e := map_sub (S.addr i) t u ▸ le_of_isBox box x y
    simpa only [s, s', order] using (P i).diag_le_kernel (pos i) (pos' i) (le a i) (le' b i) (one i) q (h t m) (h' u n) (nonneg E i t) (nonneg B i u)
      ((add_mul ..).ge.trans (mul_le_mul_of_nonneg_right e (c i).le)) fun j => by
        rw [one_mul, ← map_sub]; exact Finset.dvd_prod_of_mem _ (S.mem_vectors.2 ((add_pos x y).trans_le e))
  · refine fun {v v' α B E} a b m x y => le_of_tendsto_of_tendsto (tendsto_rk_ultralimit ..) ((((t α).mul (S.tendsto B)).const_sub _).const_mul _) ?_
    filter_upwards [S.all_powers (α.about 0), S.all_powers B, S.all_powers E, S.all_distinct (α.about 0), S.all_distinct B, (t α).eventually_lt_const x,
      (S.tendsto B).eventually_lt_const y] with i h h' e d d' x y
    have := (P i).rk_diag_sup (Y := (F i).model 1 (S.vectors i E) (S.site i) fun t => E (S.addr i t) / (w * S.density i)) (pos i) (pos' i) (le a i) (le' b i) (one i) h h'
      (fun t _ => nonneg (α.about 0) i t) (fun t _ => nonneg B i t) d d' (by simpa only [sum, mul_lt_mul_iff_left₀ (z i)]) (by simpa only [sum, mul_lt_mul_iff_left₀ (z i)])
      fun t x u y => by
        rw [S.mem_vectors] at x y
        have le := map_add (S.addr i) t u ▸ le_of_margin m x y
        have := S.density_pos i
        rw [one_mul, ← map_add, ← add_mul, s, order]
        exact model_le_kernel _ e (S.mem_vectors.2 ((add_pos x y).trans_le le)) (by positivity) (by gcongr)
    simp only [s, s', sum, width, order] at this
    exact this.trans_eq (by have := z i; field_simp)
  · intro ψ a b x y e
    have ta := min_eq_left (show a ≤ ψ.mass by linarith) ▸ tendsto_const_nhds.min (t ψ)
    refine le_trans ?_ (ultralimit_mono₄ (.of_forall fun i => sup_le_sup_left ((F' i).polys_mono (show (w' - (ψ.mass - a)) / w' ≤ _ by gcongr; linarith)) _))
    rw [ultralimit_sup, ← ultralimit_polys F ((ta.const_sub w).div_const w), ← ultralimit_polys F' ((((t ψ).sub ta).const_sub w').div_const w'), ← ultralimit_sup]
    exact ultralimit_mono₄ <| (q ψ).mono fun i q => by
      simpa only [← sub_mul, s, s', width] using (P i).diag_le_polys (pos i) (pos' i) (le le_rfl i) (le' le_rfl i) (one i) q
        (mul_nonneg (le_min x (S.mass_nonneg i (ψ.about 0))) (z i).le) (mul_nonneg (sub_nonneg.2 (min_le_right a (S.mass i (ψ.about 0)))) (z i).le) (by linarith)
  · intro ψ
    have e := ((S.all_powers (ψ.about 0)).mono fun i h => model_eq (F := F i) (v := 1) (pos i) h fun t _ => nonneg (ψ.about 0) i t).and (q ψ)
    simp only [s, order] at e
    constructor <;> refine ultralimit_mono₄ (e.mono fun i ⟨e, q⟩ => ?_) <;> rw [e]
    · simpa only [← mul_assoc, ← sub_mul, s, s', width, div_self p.ne'] using (P i).diag_le_shear (pos i) (pos' i) (le le_rfl i) (le' le_rfl i) (one i) q
    · simpa only [← sub_mul, s, s', width, div_self p.ne'] using (P i).shear_le_diag (pos i) (pos' i) (le le_rfl i) (le' le_rfl i) (one i) q

end FarSites
end Grand
