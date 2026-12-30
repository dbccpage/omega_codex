import Gln.GaussianModel.AllRanks.Line.KernelsAtInfinity
import Gln.GaussianModel.MaassForms.Curve.Ideals

noncomputable section
namespace Maass.Curve
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Line Filter Topology

variable {k : Lin} [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve k G P} {T T' : Frame k G P} {e : ℝ} {ψ : Profile G} {N : SubField k} {x : P}

theorem _root_.Grand.Line.mem_of_products {X : k.Sub Unit} {S : Set Site} (c : S.Countable) (o : On S X)
    (h : ∀ δ > 0, ∃ Q Y, 0 < rk Q ∧ On Sᶜ Q ∧ N Y ∧ dist Y (X ⊓ Q) ≤ δ * rk Q) : N X := N.closed.of_dist fun ε p => by
  obtain ⟨Q, Y, q, s, y, d⟩ := h (ε / 2 / (2 / ε + 1)) (by positivity)
  clear h
  have sum (n : ℕ) : ∃ R Z, On Sᶜ R ∧ N Z ∧ (1 - rk R) * (1 + n * rk Q) ≤ 1 ∧ dist Z (X ⊓ R) ≤ n * dist Y (X ⊓ Q) := by
    induction n with
    | zero => exact ⟨⊥, ⊥, by simp⟩
    | succ n ih =>
      obtain ⟨R, Z, r, z, a, b⟩ := ih
      obtain ⟨A, cA, _⟩ := exists_on R; obtain ⟨B, cB, oB⟩ := exists_on Q
      obtain ⟨D, -, i, _⟩ := Copying.exists_infinite (c.union cA)
      obtain ⟨g, f, into⟩ := Copying.exists_into (Ω := k) c cB i (by sites)
      have := (into oB).2 s
      refine ⟨R ⊔ perm g Q, Z ⊔ perm g Y, by sites, N.sup z (N.perm_mem g y), le_trans ?_ a, ?_⟩
      · rw [eq_sub_of_add_eq (rk_sup_add_inf ..), Indep.rk_inf (by sites), (perm g).rk_eq]; push_cast
        have : 0 ≤ 1 - rk R := by simpa using rk_le_card R
        linarith [show 0 ≤ (1 - rk R) * (n + 1) * rk Q ^ 2 by positivity]
      · have e := sup_inf_pow (show Indep R X by sites) (show Indep (perm g Q) X by sites)
        simp only [Lin.Sub.pow_unit, inf_comm _ X] at e
        grw [e, dist_sup_sup, b, ← (perm g).dist_eq Y, (perm g).map_inf, On.fixed o f]; push_cast; linarith
  obtain ⟨R, Z, r, z, a, b⟩ := sum ⌈2 / ε / rk Q⌉₊
  have one : rk Q ≤ 1 := by simpa using rk_le_card Q
  have lo := (div_le_iff₀ q).1 (Nat.le_ceil (2 / ε / rk Q))
  have hi : ⌈2 / ε / rk Q⌉₊ * rk Q ≤ 2 / ε + 1 := by grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ q.ne', one_mul, one]
  have u : 1 - rk R < ε / 2 := by
    grw [(le_div_iff₀ (by positivity)).2 a, ← lo, div_lt_iff₀ (by positivity)]; field_simp; linarith
  have v : dist X (X ⊓ R) ≤ 1 - rk R := by
    rw [dist_comm, dist_of_le inf_le_left, (On.indep_compl o r).rk_inf]
    nlinarith [show rk X ≤ 1 by simpa using rk_le_card X, show rk R ≤ 1 by simpa using rk_le_card R]
  grw [d, mul_left_comm, hi, div_mul_cancel₀ _ (by positivity)] at b
  exact ⟨Z, z, by linarith [dist_triangle_right X Z (X ⊓ R)]⟩

variable [Complete k] [IsRich k] [C.IsAdditive]

theorem Var.h0_kernel (v : C.Var) (m : T ∈ v.frames) (ψ : Profile G) (w) : v.h0 (T.K (ψ.about v.pt)) w = T.unit * (max (T.width - ψ.mass) 0 * max (w - ψ.mass) 0) := by
  obtain ⟨U, u, rfl, d⟩ := v.exists_frame w T.countable
  refine mul_left_cancel₀ U.unit_pos.ne' ?_
  rw [← v.rk_Γ u (Values.dom_K v m d.symm ψ), v.Γ_K u m d, IsAdditive.rk_D m.1 u.1 d.symm]; ring

theorem Var.ht_K (v : C.Var) (m : T ∈ v.frames) (ψ : Profile G) : v.ht (T.K (ψ.about v.pt)) = T.unit * (ψ.mass * max (T.width - ψ.mass) 0) :=
  tendsto_nhds_unique (v.tendsto_ht (v.subbundle_kernel m ψ)) <| tendsto_const_nhds.congr' <| (eventually_ge_atTop ψ.mass).mono fun w l => by
    simp only [v.h0_kernel m, T.rk_K, Divisor.mass_about, max_eq_left (sub_nonneg.2 l)]; ring

variable (C) in
include C in
theorem about_smul_eq (ψ : Profile G) (g : G) (x : P) : ψ.about x (g • x) = ψ g := Divisor.about_eq_single fun _ _ e => C.smul_injective x e

theorem meet (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) : Meet T T' := ⟨d, fun ψ => (IsAdditive.rk_D m m' d ψ).ge, fun {α A E} h l l' => by
  simpa [IsAdditive.bound_eq] using excess_box_le (E := E) m m' d (α.mass_nonneg.trans l.le) l'.le (fun x y p q => by
    obtain ⟨u, z, rfl⟩ := Divisor.about_pos.1 p; rw [C.about_smul_eq]; exact h u x z q) fun u x _ _ => C.about_smul_eq α u x⟩

theorem K_le_sup_D (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) {A B : Divisor G P} (l : A.mass + ψ.mass ≤ T.width) (_ : ψ.mass ≤ T'.width)
    (h : ∀ y x, 0 < A y → 0 < ψ.about x y → A y + ψ.about x y ≤ B x) : T.K 0 ⊓ T'.K B ≤ T.K A ⊔ T.D T' ψ := by
  obtain ⟨Ω, _, _, P', _, _, ⟨C', e, v, W, b, -, -, -, r, f⟩⟩ := C.exists_functionField
  have := e.isAdditive b
  have n : e.frame T ∈ v.frames := f ▸ ⟨T, m, rfl⟩
  have n' : e.frame T' ∈ v.frames := f ▸ ⟨T', m', rfl⟩
  have s : Disjoint (e.frame T).sites (e.frame T').sites := by rwa [e.sites_eq m, e.sites_eq m']
  have div (E : Divisor G P) : v.Div (E.push e.pt e.injective) := fun _ n => let ⟨y, e⟩ := Divisor.mem_range_of_push _ _ n; e ▸ r y
  have c := Ground.const_K n' (div B)
  have o (E) := On.compl ((e.frame T').on_K E) s
  have le := W.K_vanishes (γ := ψ.star) n' (div B) (div A) (fun x y p q => by
    obtain ⟨x, rfl⟩ := Divisor.mem_range_of_push _ _ q.ne'
    obtain ⟨u, -, rfl⟩ := Divisor.about_pos.1 p
    rw [← map_smul, ← Divisor.push_about _ e.injective] at p ⊢
    simp only [Divisor.push_apply, Divisor.about_star] at *
    linarith [h _ _ q p]) fun u x _ _ => C'.about_smul_eq _ u x
  have z := (W.length_sub_excess_mem n (div A) (W.bdl_iff.2 (Values.bundle_const₂ v c)) (o _) (W.bdl_iff.2 (v.subbundle_kernel n' ψ.star)) (o _) 1).1
  rw [Sheaf.len_of_le (by simpa using le.trans (sup_le_sup_left inf_le_right _)), Var.h1, v.ht_K n', v.h0_kernel n', v.Γ_const n c (o _), v.Γ_K n n' s, Frame.D_symm,
    ← C.lineFamily.value_D (valueAt_ext e m (Points.nonempty G).some) (valueAt_ext e m' _) m m' n.1 n'.1 d, Frame.rk_K, e.K_push m, e.K_push m', e.K_zero m] at z
  simp only [Divisor.mass_about, Divisor.mass_push, Divisor.mass_star, e.width_eq m, max_eq_left (show 0 ≤ T.width - A.mass - ψ.mass by linarith)] at z
  rw [← excess_eq_zero₂, ← e.emb.excess_hom_eq, inf_comm, sup_comm]
  refine (exc_nonneg ..).antisymm' ((div_le_div_iff_of_pos_right (e.frame T).unit_pos).1 ?_)
  simp at z ⊢; linarith

open scoped Pointwise in
theorem kernelAtInfty_mem_of_wide (wide : ∀ w, ∃ U ∈ C.frames, w ≤ U.width ∧ U.Over N x) {w : ℝ} (p : 0 < w) : ∃ W, ∀ T ∈ C.frames, W ≤ T.width → T.Over N x → N (C.KernelAtInfinity T (2 * w)) := by
  have := noncompact_of_points G P
  obtain ⟨ψ, α, a, b, s⟩ := exists_disjoint_pair G p.le p.le
  obtain ⟨χ, one, -⟩ := exists_profile (α.hasCompactSupport.isCompact.inv.mul ψ.hasCompactSupport) isOpen_univ (Set.subset_univ _)
  obtain ⟨c, top⟩ := (ψ ⊔ α).exists_apply_le
  set B := ((2 * c) • χ).about x
  refine ⟨B.mass + 2 * w, fun T m l o => mem_of_products T.countable (on_kernelAtInfty m _) fun δ q => ?_⟩
  obtain ⟨U, u, oU, rfl, d⟩ : ∃ U ∈ C.frames, U.Over N x ∧ U.width = w ∧ Disjoint U.sites T.sites :=
    let ⟨U, u, e⟩ := (C.familyOver N x wide).widths p; let ⟨g, d⟩ := Site.exists_disjoint U.countable T.countable; ⟨_, C.move_mem u.1 g, u.2.1.move g, e, d.symm⟩
  have := T.unit_pos; have := U.unit_pos; have := B.mass_nonneg
  obtain ⟨t, t0, t1, small⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ δ / (2 * U.width * T.unit) := ⟨min _ _, by positivity, min_le_left .., min_le_right ..⟩
  have a' : ((1 - t) • ψ).mass = (1 - t) * U.width := by simp [a, t1]
  have b' : (t • α).mass = t * U.width := by simp [b, t0.le]
  have la : (1 - t) • ψ ≤ ψ := Divisor.le_def.2 fun g => mul_le_of_le_one_left (ψ.nonneg g) (by simp [t0.le])
  have lb : t • α ≤ α := Divisor.le_def.2 fun g => mul_le_of_le_one_left (α.nonneg g) (by simp [t1])
  replace s := s.mono la lb
  generalize (1 - t) • ψ = φ at *; generalize t • α = β at *
  have tw := mul_pos t0 p; have tw' := mul_le_of_le_one_left p.le t1
  have M := K_le_sup_D (ψ := β) (A := φ.about x) (B := B) u m d (by simp; linarith) (by linarith) fun y z p' q => by
    obtain ⟨g, p, rfl⟩ := Divisor.about_pos.1 p'; obtain ⟨h, q, e⟩ := Divisor.about_pos.1 q
    rw [C.about_smul_eq, ← e, C.about_smul_eq, eq_inv_smul_iff.2 e, ← mul_smul, C.about_smul_eq, Divisor.smul_apply,
      one _ (Set.mul_mem_mul (Set.inv_mem_inv.2 (subset_tsupport _ (q.trans_le (lb h)).ne')) (subset_tsupport _ (p.trans_le (la g)).ne'))]
    linarith [le_max_left (2 * c) 0, show φ g ≤ c from (la g).trans (le_of_max_le_left (top g)), show β h ≤ c from (lb h).trans (le_of_max_le_right (top h))]
  have all : (φ ⊔ β).mass = U.width := by rw [Divisor.sup_eq_add s, Divisor.mass_add]; linarith
  have bez := C.isInfinity.bezout u m d all.le
  rw [s.eq_bot, show (⊥ : Profile G) = 0 from rfl, D_zero_eq u m d, inf_assoc, inf_of_le_right (kernelAtInfty_le m _)] at bez
  have rQ : rk (U.K (φ.about x)) = U.unit * (t * U.width) := by rw [U.rk_K_of_le (by simp; linarith), Divisor.mass_about, a']; ring
  have i (E) {Y : k.Sub Unit} (y : On T.sites Y) := On.indep (U.on_K E) y d
  have n := mem_D u m d oU o
  refine ⟨U.K (φ.about x), (U.D T φ ⊔ U.D T β) ⊓ (U.K (φ.about x) ⊓ T.K 0), by rw [rQ]; positivity, On.compl (U.on_K _) d.symm,
    N.inf (N.sup (n φ) (n β)) (N.inf (oU φ) o.K_zero), ?_⟩
  have fill : T.K 0 ⊓ U.K 0 ≤ U.D T φ ⊔ U.D T β ⊔ U.K (φ.about x) ⊓ T.K 0 := by
    have e := sup_inf_pow (i 0 (T.on_K B)).symm (i 0 (on_kernelAtInfty m (2 * U.width))).symm
    rw [K_sup_kernelAtInfty m (by positivity) l, Lin.Sub.pow_unit, inf_comm (T.K B), inf_comm (C.KernelAtInfinity ..)] at e
    refine e.trans_le (sup_le ((le_inf M (inf_le_right.trans (T.K_le B))).trans ?_) (le_sup_of_le_left bez))
    rw [sup_comm (U.K _), sup_inf_assoc_of_le _ ((U.D_le ..).trans inf_le_right), sup_assoc]; exact le_sup_right
  have r₁ := rk_sup_add_inf (U.D T φ ⊔ U.D T β) (U.K (φ.about x) ⊓ T.K 0)
  have r₂ := rk_sup_le (U.D T φ) (U.D T β)
  replace fill := rk_mono fill
  rw [dist_comm, inf_comm (C.KernelAtInfinity ..), dist_of_le (le_inf ((inf_le_inf_right _ (U.K_le _)).trans bez) (inf_le_inf_left _ (kernelAtInfty_le m _))), (i _ (on_kernelAtInfty m _)).rk_inf,
    rk_kernelAtInfty m (by positivity), max_eq_left (by linarith), rQ]
  rw [(i _ (T.on_K 0)).rk_inf, rQ, rk_whole T (by linarith)] at r₁
  rw [(i _ (T.on_K 0)).symm.rk_inf, rk_whole U p.le, rk_whole T (by linarith)] at fill
  rw [IsAdditive.rk_D u m d, IsAdditive.rk_D u m d, a', b', max_eq_left, max_eq_left, max_eq_left, max_eq_left] at r₂ <;>
    linarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 small) (mul_pos U.unit_pos tw).le]

theorem kernelAtInfty_mem_subField (m : T ∈ C.frames) {N : SubField k} {x : P} (wide : ∀ w, ∃ U ∈ C.frames, w ≤ U.width ∧ U.Over N x) (o : T.Over N x) (e) : N (C.KernelAtInfinity T e) := by
  obtain l | p := le_total e 0
  · exact kernelAtInfty_of_nonpos m l ▸ o.K_zero
  refine mem_of_products T.countable (on_kernelAtInfty m _) fun δ _ => ?_
  have := T.unit_pos
  obtain ⟨b, q, rfl⟩ : ∃ b > 0, T.unit * b = δ := ⟨δ / T.unit, by positivity, by field_simp⟩
  obtain ⟨W, h⟩ := kernelAtInfty_mem_of_wide wide (half_pos q)
  obtain ⟨U, u, l, oU, d⟩ : ∃ U ∈ C.frames, max W (e + 2 * b) ≤ U.width ∧ U.Over N x ∧ Disjoint T.sites U.sites :=
    let ⟨U, u, l, o⟩ := wide (max W (e + 2 * b)); let ⟨g, d⟩ := Site.exists_disjoint U.countable T.countable; ⟨_, C.move_mem u g, l, o.move g, d⟩
  specialize h U u (le_of_max_le_left l) oU
  rw [mul_div_cancel₀ b two_ne_zero] at h
  replace l := le_of_max_le_right l
  obtain ⟨φ, (w : U.width - _ = b)⟩ := exists_sub_width U (w := b) (by linarith) x
  obtain ⟨ψ, a⟩ := exists_profile_mass G (add_nonneg p q.le)
  have rQ : rk (U.K (φ.about x)) = U.unit * b := by rw [U.rk_K, w, max_eq_left q.le]
  have z : U.K (φ.about x) ⊓ C.KernelAtInfinity U b = ⊥ := rk_eq_zero.1 (by rw [rk_K_inf_kernelAtInfty u _ q.le, w]; simp)
  refine ⟨_, (T.D U ψ ⊔ C.KernelAtInfinity U b) ⊓ U.K (φ.about x), rQ ▸ mul_pos U.unit_pos q, On.compl (U.on_K _) d, N.inf (N.sup (mem_D m u d o oU ψ) h) (oU φ), ?_⟩
  have le : (T.D U ψ ⊔ C.KernelAtInfinity U b) ⊓ U.K (φ.about x) ≤ C.KernelAtInfinity T e ⊓ U.K (φ.about x) := by
    grw [C.isInfinity.box m u d p q.le a.ge, sup_right_idem]
    exact le_of_eq (by simpa [inf_comm (C.KernelAtInfinity U b), z] using sup_inf_eq (on_kernelAtInfty m e) (On _).top (On.compl (on_kernelAtInfty u b) d) (On.compl (U.on_K (φ.about x)) d))
  have r : exc (T.D U ψ) (C.KernelAtInfinity U b) ≤ rk ((T.D U ψ ⊔ C.KernelAtInfinity U b) ⊓ U.K (φ.about x)) := by
    grw [← excess_le_rk₂ _ (C.KernelAtInfinity U b), ← Values.excess_sup_eq_of_le (S := _ ⊓ _) le_rfl, inf_sup_assoc_of_le _ le_sup_right, K_sup_kernelAtInfty u q.le (by linarith)]
    exact excess_mono₃ (le_inf le_sup_left ((T.D_le ..).trans inf_le_right)) le_rfl
  rw [excess_eq_rank_sub_rank_inf₂, rk_D_inf_kernelAtInfty m u d ψ q.le, IsAdditive.rk_D m u d, a, max_eq_left (a := U.width - _) (by linarith), max_eq_left (a := U.width - b - _) (by linarith)] at r
  rw [dist_of_le le, (On.indep (on_kernelAtInfty m e) (U.on_K _) d).rk_inf, rk_kernelAtInfty m p, rQ]
  linarith [mul_le_mul_of_nonneg_left (show max (T.width - e) 0 ≤ max (T.width - (e + b)) 0 + b by grind) (mul_pos (mul_pos this U.unit_pos) q).le]

theorem Ground.const_kernelAtInfty {F : C.Ground} (m : T ∈ F.frames) (e) : F.const (C.KernelAtInfinity T e) := kernelAtInfty_mem_subField m.1 F.wide m.2 e

end Maass.Curve
