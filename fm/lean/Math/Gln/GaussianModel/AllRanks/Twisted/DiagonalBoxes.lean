import Gln.GaussianModel.AllRanks.Twisted.FillingFrames
import Gln.GaussianModel.AllRanks.Twisted.OscillatingProfileCalculus
import Gln.GaussianModel.AllRanks.Twisted.Swap

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P I : Type} [MulAction G P] [Points G P] {R : Set Site} {c M δ t : ℝ}

theorem excess_inf_sup {N K X Y : Ω.Sub Unit} (n : On R N) (k : On R K) (y : On Rᶜ Y) (x : On Rᶜ X) : exc (N ⊓ Y) (K ⊔ X) = exc N K * exc Y X := by
  have : N ⊓ Y ⊓ (K ⊔ X) = N ⊓ K ⊓ Y ⊔ N ⊓ (Y ⊓ X) := by
    refine le_antisymm ?_ (by order)
    have a := inf_sup_pow (On.indep_compl n x) (On.indep_compl k x)
    have b := inf_sup_pow (X := Y) (X' := X) (Q := N ⊓ K) (by sites) (by sites)
    rw [pow_unit] at a b
    have : N ⊓ Y ⊓ (K ⊔ X) ≤ N ⊓ K ⊔ X := by rw [a]; order
    rw [sup_comm (N ⊓ K ⊓ Y), ← sup_inf_assoc_of_le _ (by order), sup_comm _ (N ⊓ K), inf_comm N (Y ⊓ X), ← sup_inf_assoc_of_le _ inf_le_left, sup_comm (N ⊓ K), b]
    order
  have r := rk_sup_add_inf (N ⊓ K ⊓ Y) (N ⊓ (Y ⊓ X))
  have m {A B : Ω.Sub Unit} (a : On R A) (b : On Rᶜ B) := (On.indep_compl a b).rk_inf
  have nk := Class.inf _ n k; have yx := Class.inf _ y x
  rw [show N ⊓ K ⊓ Y ⊓ (N ⊓ (Y ⊓ X)) = N ⊓ K ⊓ (Y ⊓ X) by order, m nk yx, m nk y, m n yx] at r
  rw [excess_eq_rank_sub_rank_inf₂, this, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, m n y]; linarith

theorem rk_boxes_le {K X : I → Ω.Sub Unit} {N Y : Ω.Sub Unit} (s : Finset I) (k : ∀ i, On R (K i)) (n : On R N) (x : ∀ i, On Rᶜ (X i)) (y : On Rᶜ Y)
    (z : N ⊓ s.inf K = ⊥) (h : ∀ i, rk (Y ⊓ X i) ≤ c) : rk (N ⊓ Y ⊓ s.inf fun i => K i ⊔ X i) ≤ c * rk N := by
  induction s using Finset.cons_induction generalizing N with
  | empty => simp_all
  | cons i s _ ih =>
    rw [Finset.inf_cons] at z ⊢
    have a := ih (Class.inf _ n (k i)) (by rwa [inf_assoc])
    generalize (s.inf fun i => K i ⊔ X i) = B at a ⊢
    have b := excess_inf_right_le (N ⊓ Y ⊓ (K i ⊔ X i)) (N ⊓ K i ⊓ Y) B
    have e := excess_inf_sup n (k i) y (x i)
    rw [excess_of_ge₂ (a := N ⊓ Y ⊓ (K i ⊔ X i)) (by order), (On.indep_compl (Class.inf _ n (k i)) y).rk_inf] at b
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, (On.indep_compl n y).rk_inf] at e
    rw [← inf_assoc]
    linarith [rk_le_rk_add_excess (N ⊓ Y ⊓ (K i ⊔ X i) ⊓ B) (N ⊓ K i ⊓ Y ⊓ B), mul_le_mul_of_nonneg_left (h i) (sub_nonneg.2 (rk_mono (inf_le_left : N ⊓ K i ≤ N)))]

variable [Fintype I]

structure IsDisjointBoxFamily (α : Profile G) (M δ : ℝ) (γ χ : I → Divisor G P) : Prop where
  disjoint : Pairwise (Disjoint on γ)
  wide : M ≤ ∑ i, (γ i).mass
  box (i) : IsBox α (γ i) (χ i)
  mass (i) : α.mass ≤ (χ i).mass + δ

theorem disjoint_smul {A B : Divisor G P} (d : Disjoint A B) (s t : ℝ) : Disjoint (s • A) (t • B) :=
  Divisor.disjoint_def.2 fun x => (Divisor.disjoint_def.1 d x).imp (mul_eq_zero_of_right _) (mul_eq_zero_of_right _)

namespace IsDisjointBoxFamily
variable {α : Profile G} {γ χ : I → Divisor G P} (h : IsDisjointBoxFamily α M δ γ χ) (T U : Frame Ω G P)
include h

theorem smul (p : 0 ≤ t) : IsDisjointBoxFamily (t • α) (t * M) (t * δ) (t • γ ·) (t • χ ·) := by
  refine ⟨fun i j n => disjoint_smul (h.disjoint n) t t, ?_, fun i y x a b => ?_, fun i => ?_⟩
  all_goals simp only [Divisor.mass_smul, max_eq_left p, ← Finset.mul_sum, ← mul_add, Divisor.about_smul, Divisor.smul_apply]; refine mul_le_mul_of_nonneg_left ?_ p
  exacts [h.wide, h.box i y x (pos_of_smul a) (pos_of_smul b), h.mass i]

theorem D_le [Complete Ω] : T.D U α ≤ glue (U.K <| χ ·) (T.K <| γ ·) :=
  Finset.le_inf fun i _ => (T.D_le_box U (h.box i)).trans (sup_le_sup inf_le_left inf_le_right)

theorem rk_le (w : T.width ≤ M) {X : I → Ω.Sub Unit} {Y} (x : ∀ i, On T.sitesᶜ (X i)) (y : On T.sitesᶜ Y) (l : ∀ i, rk (Y ⊓ X i) ≤ c) :
    rk (T.K 0 ⊓ Y ⊓ glue X (T.K <| γ ·)) ≤ c * rk (T.K 0) :=
  rk_boxes_le _ (fun _ => T.on_K _) (T.on_K 0) x y (by rw [← T.K_sum (h.disjoint.set_pairwise _), T.K_eq_bot, Divisor.mass_sum]; exact w.trans h.wide) l

end IsDisjointBoxFamily

theorem exc_le_add_unit_mul_of_subframes (T : Frame Ω G P) (X : Ω.Sub Unit) (p : 0 < t) (z : 0 ≤ c) (h : ∀ A : Divisor G P, A.mass + t = T.width → exc (T.K A) X ≤ c * rk (T.K A))
    (A) : exc (T.K A) X ≤ c * rk (T.K A) + T.unit * t := by
  obtain ⟨n, l⟩ := Archimedean.arch (T.width - A.mass) p
  induction n generalizing A with
  | zero => have := T.unit_pos; rw [T.K_eq_bot.2 (by simpa using l), excess_eq_zero₂.2 bot_le, rk_bot]; positivity
  | succ n ih =>
    obtain s | s := le_total (T.width - A.mass) t
    · linarith [excess_le_rk₂ (T.K A) X, T.rk_K A, mul_le_mul_of_nonneg_left (max_le s p.le) T.unit_pos.le, mul_nonneg z (rk_nonneg (T.K A))]
    obtain ⟨x⟩ := Points.nonempty G (P := P)
    obtain ⟨φ, e, -⟩ := Divisor.exists_disjoint A x p.le
    obtain ⟨ψ, f, d⟩ := Divisor.exists_disjoint (φ.about x) x (sub_nonneg.2 s)
    have a := h (A + ψ.about x) (by simp [f]; ring)
    have b := ih (A + φ.about x) (by rw [succ_nsmul] at l; simp only [Divisor.mass_add, Divisor.mass_about, e]; linarith)
    have m : (ψ.about x ⊔ φ.about x).mass = (T.sub A).width := by simp [Divisor.sup_eq_add d, e, f]
    have k := (T.sub A).K_inf m.le
    have r := rk_sup_add_inf ((T.sub A).K (ψ.about x)) ((T.sub A).K (φ.about x))
    have u := excess_sup_le₂ ((T.sub A).K (ψ.about x)) ((T.sub A).K (φ.about x)) X
    rw [← Frame.K_sup, (T.sub A).K_eq_bot.2 m.ge] at r; rw [← k, d.eq_bot] at r u
    simp only [Frame.sub_K, Divisor.bot_eq_zero, add_zero, rk_bot] at r u
    rw [r]; linarith

variable [Points G G] [Waves G]

theorem exists_isDisjointBoxFamily (α : PhaseProfile G) (E : Profile G) (M : ℝ) (p : 0 < δ) : ∃ (n : ℕ) (γ χ : Fin n → PhaseProfile G), ∀ᶠ ξ in cocompact G,
    IsDisjointBoxFamily (α.profileAtFrequency ξ) M δ (fun i => (γ i).profileAtFrequency ξ) (fun i => (χ i).profileAtFrequency ξ) ∧ ∀ i, Disjoint ((χ i).profileAtFrequency ξ) E := by
  obtain ⟨η, a, z⟩ := ((α.profile.tendsto_mass_lower.eventually_const_lt (sub_lt_self _ p)).and_frequently (frequently_gt_nhds 0)).exists
  obtain ⟨γ, b, g⟩ := ((α.profile.thin_margin z).and thin_mass_pos).exists
  obtain ⟨n, l⟩ := exists_lt_nsmul g M
  have : (far (Turn G) (Turn G)).NeBot := by
    have : NoncompactSpace G := cocompact_neBot_iff.1 (far_self (G := G) ▸ inferInstance)
    rw [far_self]; exact inferInstanceAs (cocompact (G × Circle)).NeBot
  obtain ⟨x, d, e⟩ := γ.exists_disjoint_cells ((α.profile.lower η).star.eventually_disjoint (PhaseProfile.flat E).profile).frequently
  refine ⟨n, fun i => .ofProfile (γ.about (x i)), fun i => .ofProfile ((α.profile.lower η).star.about (x i)), ?_⟩
  filter_upwards [(tendsto_finsetSum .univ fun (i : Fin n) _ => (PhaseProfile.ofProfile (γ.about (x i))).tendsto_mass).eventually_const_le (u := M) (by simpa using l),
    eventually_all.2 fun i : Fin n => α.tendsto_mass.eventually_lt ((PhaseProfile.ofProfile ((α.profile.lower η).star.about (x i))).tendsto_mass.add_const δ)
      (by simpa [sub_lt_iff_lt_add] using a)] with ξ w m
  refine ⟨⟨fun i j k => Divisor.disjoint_def.2 fun u => Divisor.disjoint_def.1 (e (Fin.val_injective.ne k)) (u, wave ξ u), w, fun i v u s t => ?_,
    fun i => (m i).le⟩, fun i => Divisor.disjoint_def.2 fun u => Divisor.disjoint_def.1 (d i) (u, wave ξ u)⟩
  refine (b.isBox (x i) (by simp) (v, wave ξ v) (u, wave ξ u) s t).trans (le_of_eq ?_)
  rw [Divisor.about_group_apply]
  exact (α.profile.about_group_apply _ _).trans (congrArg (α (v * u⁻¹)) (mul_inv_eq_iff_eq_mul.2 (by simp [← circleCharacterMul])))

variable [Complete Ω] [IsRich Ω] {C : Curve Ω G G} {V : Set G} {T U U' : Frame Ω G G} {W ε : ℝ} {α : Profile G}

omit [Waves G] [IsRich Ω] in
theorem Plain.excess_kernel_diagonal_le (pl : Plain V C) (t : Whole C W T) (u : Whole C ε U) (d : Disjoint T.sites U.sites) (α A) :
    exc (T.K A) (T.D U α) ≤ α.mass / ε * (rk (T.K A) + ε / W) := by
  have := t.pos; have := u.pos; have := α.mass_nonneg
  obtain l | l := le_total T.width A.mass
  · rw [T.K_eq_bot.2 l, excess_eq_zero₂.2 bot_le, rk_bot]; positivity
  have := Curve.excess_diagonal_le₂ t.mem u.mem d α (E' := 0) l (by simpa [u.width] using u.pos.le)
  rw [u.top, inf_top_eq] at this
  refine this.trans (le_of_eq ?_)
  simp only [T.rk_K_of_le l, pl.bound, t.unit, u.unit, u.width, Divisor.mass_zero, zero_mul, add_zero, sub_zero]; field_simp

omit [Waves G] [IsRich Ω] in
theorem Whole.rk_D_le (t : Whole C W T) (u : Whole C ε U) (d : Disjoint T.sites U.sites) (l : α.mass ≤ ε) : rk (T.D U α) ≤ 1 - α.mass / ε := by
  have := t.pos; have := u.pos; have := sub_nonneg.2 l
  have h := T.rk_D_inf_le d α 0 0
  simp only [t.top, u.top, inf_top_eq, t.unit, u.unit, t.width, u.width, Divisor.mass_zero, sub_zero, max_eq_left this] at h
  grw [h, max_le (sub_le_self W α.mass_nonneg) t.pos.le]; exact le_of_eq (by field_simp)

omit [Waves G] in
theorem IsDisjointBoxFamily.rigid {γ χ : I → Profile G} (h : IsDisjointBoxFamily α (ε * δ⁻¹) (ε * δ) γ χ) (pl : Plain V C) (t : Whole C W T) (u : Whole C ε U) (u' : Whole C ε U')
    (d : Disjoint T.sites U.sites) (d' : Disjoint T.sites U'.sites) (p : 0 < δ) (l : α.mass ≤ ε) (s : ε ≤ δ ^ 2 * W)
    (near : ∀ i, dist (U.K (χ i)) (U'.K (χ i)) ≤ δ) : dist (T.D U α) (T.D U' α) ≤ 10 * δ := by
  have := t.pos; have := u.pos; have := α.mass_nonneg
  have a₁ := (div_le_one u.pos).2 l
  have key := exc_le_add_unit_mul_of_subframes (t := ε * δ⁻¹) (c := α.mass / ε + 4 * δ) T (T.D U α ⊓ T.D U' α) (by positivity) (by positivity) (fun A e => ?_) 0
  · have : W⁻¹ * (ε * δ⁻¹) ≤ δ := by grw [s]; exact le_of_eq (by field_simp)
    simp only [t.top, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, t.unit] at key
    rw [dist_eq_rk]; linarith [rk_sup_add_inf (T.D U α) (T.D U' α), t.rk_D_le u d l, t.rk_D_le u' d' l]
  have r : ε / W = δ * rk (T.K A) := by rw [T.rk_K, ← e, add_sub_cancel_left, max_eq_left (by positivity), t.unit]; field_simp
  have up := h.rk_le (c := 1 - α.mass / ε + 2 * δ) (X := fun i => U.K (χ i) ⊔ U'.K (χ i)) (Y := ⊤) (T.sub A) (by simp [← e])
    (fun i => Class.sup _ (On.compl (U.on_K _) d) (On.compl (U'.on_K _) d')) (Class.top _) fun i => by
      have : α.mass / ε ≤ (χ i).mass / ε + δ := by grw [h.mass i]; exact le_of_eq (by field_simp)
      have : rk (U'.K (χ i)) ≤ 1 - α.mass / ε + δ := u'.rk_K _ ▸ max_le (by linarith) (by linarith)
      have k := (excess_le_dist₂ ..).trans (near i); rw [exc] at k
      rw [top_inf_eq]; linarith
  have sub {U} (u : Whole C ε U) (d : Disjoint T.sites U.sites) : T.K A ⊓ T.D U α ≤ glue (U.K <| χ ·) ((T.sub A).K <| γ ·) :=
    le_trans (by simpa [u.top, inf_comm] using (Curve.D_sub t.mem u.mem d A 0 α).ge) (h.D_le (T.sub A) U)
  rw [T.sub_K A 0, add_zero, inf_top_eq] at up
  replace up := (rk_mono (sup_le (le_inf inf_le_left ((sub u d).trans (Finset.inf_mono_fun fun i _ => sup_le_sup_left le_sup_left _)))
    (le_inf inf_le_left ((sub u' d').trans (Finset.inf_mono_fun fun i _ => sup_le_sup_left le_sup_right _))))).trans up
  have x := pl.excess_kernel_diagonal_le t u d α A; have y := pl.excess_kernel_diagonal_le t u' d' α A
  rw [excess_eq_rank_sub_rank_inf₂, r] at x y; rw [excess_eq_rank_sub_rank_inf₂, inf_inf_distrib_left]
  have := rk_nonneg (T.K A)
  linear_combination x + y + up - rk_sup_add_inf (T.K A ⊓ T.D U α) (T.K A ⊓ T.D U' α) + 2 * δ * rk (T.K A) * a₁

end Grand.Twisted
