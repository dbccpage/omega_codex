import Gln.GaussianModel.AllRanks.Theta.SecondLeg
import Gln.GaussianModel.AllRanks.Theta.FirstLeg.CrossRatios
import Gln.GaussianModel.AllRanks.Twisted.CommonBasisHypotheses
noncomputable section
namespace Grand.FarHeight
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology 𝔸 Far Function Theta Twisted
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n N : ℕ} [HasField n] (H : FarHeight W n) {R w b δ : ℝ}

theorem polys_mono (w : Pos) {u v : ℝ} (l : u ≤ v) : H.polys w u ≤ H.polys w v :=
  (H.to_polys w u).le (H.to_polys w v) fun _ => RankTwoForms.Planes.Acts.polys_mono _ (div_le_div_of_nonneg_right l w.2.le)

theorem model_le (w : Pos) (ψ v) : H.model w (ψ, v) ≤ H.model w (ψ, w) := (H.to_model w _).le (H.to_model w _) fun k => by
  rw [term, term]; refine Lin.Map.preimage_mono _ ?_
  rw [monomial, monomial, RankTwoForms.Planes.Acts.model_eq_inf, div_self w.2.ne']; exact inf_le_right

theorem _root_.Grand.Theta.box_mem_nhds (r : 1 ≤ R) (z : N ≠ 0) : Scalar.box n R N ∈ 𝓝 0 :=
  ((Continuous.tendsto' (by fun_prop) 0 0 (by simp) : Tendsto (‖real ·‖) _ _).eventually_le_const (by linarith)).and <|
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp) : Tendsto finite _ _).eventually ((isOpen_lattice (by simpa)).mem_nhds (zero_mem _))

theorem _root_.Grand.Theta.exists_auto_extends {Ω : Lin} [Tensor Ω] [Complete Ω] (rich : (⊤ : SubField Ω).Rich) {f : Ω.Map Unit Unit} {E : Ω.Sub Unit}
    (r : rk (f.image E) = rk E) : ∃ a : Auto Ω, ∀ x ∈ E, a.1 x = f x := by
  obtain ⟨a, -, b, d⟩ := rich.exists_bijective_near (R := f.graph ⊓ E.comap .fst) trivial
  rw [(graphIso_restrict r).kernel, (graphIso_restrict r).slack, dist_comm, dist_eq_two_mul_excess, Lin.Map.rk_graph, rk_bot] at d
  have : f.graph ⊓ E.comap .fst ≤ a.graph := excess_eq_zero₂.1 (le_antisymm (by linarith) (exc_nonneg ..))
  exact ⟨.ofMap a b, fun x m => Lin.Map.rel_graph.1 (rel_le_iff.1 this x (f x) (by simpa))⟩

variable [Integers.Large L] [IsRich L] [NeZero n] {ψ : Profile (FarGroup n)}

theorem lineFrame_top (w : Pos) : (H.lineFrame w).K 0 = ⊤ := eq_of_le_of_rk_le le_top (by simp [Frame.rk_K, w.2.le, w.2.ne'])

theorem thin_frames (B : Profile (FarGroup n)) (p : 0 < δ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ U ∈ H.line.frames, U.width = ε ∧ U.K 0 = ⊤ ∧
    ∀ χ ≤ ε • B, ∀ m, length m ≤ 1 → HasSize (U.K (χ.about (0, toOffsets m))) δ 0 := by
  obtain ⟨R, r, N, z, s⟩ := Height.exists_box (B.about 0).divisorProfile.hasCompactSupport
  obtain ⟨κ, le⟩ := B.exists_apply_le
  have κ0 := (B.nonneg 1).trans (le 1)
  have := basisConst_pos n; have := Real.log_nonneg r
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 0 (by simp) :
    Tendsto (fun ε => 2 * basisConst n * (3 + 3 + Real.log R + Real.log N) * (ε + ε * (κ + 1)) * 1) _ _).eventually_le_const p)] with ε (q : 0 < ε) small
  refine ⟨_, H.lineFrame_mem ⟨ε, q⟩, by simp, H.lineFrame_top _, fun χ l m one => ?_⟩
  replace l (g) : χ g ≤ ε * B g := by simpa [q.le] using Divisor.le_def.1 l g
  rw [lineFrame_K]
  refine (((H.isOffset_offsetOf m).mono (c' := 3) (by linarith)).hasSize_kernel _ r z (κ := ε * (κ + 1)) (fun x h => s (subset_tsupport _ fun e => h ?_))
    (by positivity) fun x => ?_).mono (le_trans (by gcongr; simp) small) le_rfl
  · simp only [Divisor.divisorProfile_apply, about_shift] at e ⊢; exact le_antisymm (by grw [l, e, mul_zero]) (χ.nonneg _)
  · simp only [Divisor.divisorProfile_apply, about_shift]; grw [l, le]; linarith

structure _root_.Grand.Theta.IsCell (R : ℝ) (N : ℕ) (w b δ : ℝ) (z A : Profile (FarGroup n)) : Prop where
  support {x} : A (shift x) ≠ 0 → x ∈ Scalar.box n R N
  le (g) : A g ≤ b
  disjoint : Disjoint z A
  mass : |A.mass - w| ≤ δ * w

def HasRatios (T : Frame H.world (FarGroup n) (Pts n)) (ψ : Profile (FarGroup n)) (R : ℝ) (N : ℕ) (w b s : ℝ) : Prop :=
  ∀ (z : Profile (FarGroup n)) (σ : Test (Fin n) ℝ) δ, (∀ x, z (shift x) = ψ (shift x) + σ x) → support σ ⊆ Scalar.box n R N → δ < 1 →
    |z.mass - ψ.mass| ≤ δ * w → ∃ f, ∀ A, IsCell R N w b δ (ψ + z) A → IsRatio T 0 ψ w δ s z f (fun g => H.scalar 0 (Test.translate (-shift.symm g) σ)) A

theorem small_ratioRel {V : Pos} {z : Profile (FarGroup n)} {σ : Test (Fin n) ℝ} (h : (z.about 0).divisorProfile.Fits V) (h' : (ψ.about 0).divisorProfile.Fits V)
    (e : ∀ x, z (shift x) = ψ (shift x) + σ x) (r : 1 ≤ R) (N0 : N ≠ 0) (s : support (ψ.about 0).divisorProfile ⊆ Scalar.box n R N) (s' : support σ ⊆ Scalar.box n R N)
    (p : 0 < w) (l : w ≤ b) (u) : ∃ U ∈ 𝓝 (shift u), ∀ β : Profile (FarGroup n), support β ⊆ U → (∀ x, β (shift x) ≠ 0 → x ∈ Scalar.box n R N) → (∀ g, β g ≤ b) →
      HasSize (ratioRel ((H.lineFrame V).K (β.about 0)) (H.polys V w) (H.mul V (z.about 0).divisorProfile) (H.mul V (ψ.about 0).divisorProfile * H.scalar 0 (Test.translate (-u) σ)))
        (V.1⁻¹ * β.mass * (8 * (ratioConst n * (R * N) ^ (n + 1) * b))) 0 := by
  obtain ⟨M, M0, d, d', m⟩ := (divisible_ne_zero.and <| (divisible_dvd σ.level_ne_zero).and <| (divisible_dvd N0).and (eventually_mem_lattice (finite u))).exists
  have := ratioConst_pos n; have b0 := p.trans_le l; have := V.2
  have q : 0 < ratioConst n * (R * N) ^ (n + 1) * b := by positivity
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt q (chebConst n * M ^ (n + 1))
  refine ⟨_, ((Test.tendsto_cheb_translate σ (-u)).comp (tendsto_neg u)).eventually_le_const η0, fun β sub box le => ?_⟩
  have size := H.origin.hasSize_ratioRel (β := (β.about 0).divisorProfile) (σ := σ) (φ := Test.translate (-u) σ) (δ := η) h h' (by simpa using by simp [e]) r N0
    (fun x k => by_contra fun n => k (by simpa [e, support_subset_iff'.1 s' x n] using support_subset_iff'.1 s x n)) s (fun x k => box x (by simpa using k))
    b0 (by simp [le]) p M0 fun x k => have k : β (shift x) ≠ 0 := by simpa using k
      ⟨Test.level_sub_dvd (level_translate_neg d (lattice_inv_le d' M0 (box x k).2)) (level_translate_neg d m), sub k⟩
  rw [neg_zero, integral_posPart_prof_eq_mass, Divisor.mass_about] at size
  have := β.mass_nonneg
  rw [lineFrame_K_zero, inv_mul_eq_div, mul_comm (_ / _)]
  exact size.mono (mul_le_mul_of_nonneg_right (by grw [l]; linarith) (by positivity)) le_rfl

theorem exists_model {χ : Test (Fin n) ℝ} (e : ∀ x, χ x = ψ (shift x)) (r : 1 ≤ R) (N0 : N ≠ 0) (s : support χ ⊆ Scalar.box n R N) (p : 0 < w) (l : w ≤ b) :
    ∃ T, IsModel H.line 0 T ψ (8 * (ratioConst n * (R * N) ^ (n + 1) * b)) ∧ IsStage T 0 ψ w ∧
      H.HasRatios T ψ R N w b (8 * (ratioConst n * (R * N) ^ (n + 1) * b)) := by
  classical
  obtain ⟨V, width⟩ : ∃ V : Pos, V = ψ.mass + w := ⟨⟨_, add_pos_of_nonneg_of_pos ψ.mass_nonneg p⟩, rfl⟩
  have fits : (ψ.about 0).divisorProfile.Fits V := ⟨⟨χ, by simpa⟩, by rw [integral_posPart_prof_eq_mass]; simpa [width]⟩
  replace s : support (ψ.about 0).divisorProfile ⊆ Scalar.box n R N := fun x m => s (by simpa [e] using m)
  have image {z : Profile (FarGroup n)} (h : (z.about 0).divisorProfile.Fits V) (l : z.mass ≤ V) :
      (H.mul V (z.about 0).divisorProfile).image (H.polys V (V - z.mass)) = (H.lineFrame V).K (z.about 0) := by
    rw [image_mul h (by linarith), integral_posPart_prof_eq_mass, Divisor.mass_about, sub_add_cancel, lineFrame_K_zero]
  have i := image fits (by linarith)
  rw [show V - ψ.mass = w by linarith] at i
  have rank := H.rk_polys V p.le (by simp [width])
  obtain ⟨a, ext⟩ := exists_auto_extends IsRich.out (f := H.mul V (ψ.about 0).divisorProfile) (E := H.polys V w) (by
    rw [i, rank, Frame.rk_K, lineFrame_unit, inv_mul_eq_div]; simp [width, p.le])
  obtain ⟨T, copy, unit, K⟩ := exists_frame_preimage (H.lineFrame V) a
  rw [lineFrame_unit] at unit
  have sub : T.K (ψ.about 0) = H.polys V w := by
    ext x; rw [K, ← i, Lin.Map.mem_preimage, Lin.Map.mem_image]
    exact ⟨fun ⟨y, m, e⟩ => (Auto.bijective a).1 ((ext y m).trans e) ▸ m, fun m => ⟨x, m, (ext x m).symm⟩⟩
  have stage : IsStage T 0 ψ w := ⟨H.rich_farHeight_constants, fun β β' => by ext; simp only [Divisor.sup_apply, about_offsets]; split <;> simp,
    by rw [K, lineFrame_top, Lin.Map.preimage_top], sub ▸ H.neutral_polys .., p, by rw [copy.width, lineFrame_width, width]⟩
  have := ratioConst_pos n; have b0 := p.trans_le l; have V0 := V.2
  refine ⟨T, ⟨H.isFull_line _ (H.lineFrame_mem V) _ copy, stage.top, stage.neutral, fun i => (0, toOffsets (.single i 1)),
    fun i j ne ⟨g, e⟩ => ne (Finsupp.single_left_injective one_ne_zero (congrArg Prod.snd e :).symm),
    fun i ⟨g, e⟩ => Finsupp.single_ne_zero.2 one_ne_zero (congrArg Prod.snd e :).symm, ?_, fun B δ p => (H.thin_frames B p).mono fun ε ⟨U, m, w, t, h⟩ =>
      ⟨U, m, w, t, fun χ l => by rintro _ (rfl | ⟨i, rfl⟩); exacts [h χ l 0 (by simp [length]), h χ l _ (by simp [length])]⟩⟩, stage, fun z σ δ e' s' lt mass => ?_⟩
  · filter_upwards [thin_le b0, thin_support (G := FarGroup n) (box_mem_nhds r N0)] with γ low box i
    have size := (((H.isOffset_offsetOf (.single i 1)).mono (c' := 3) (by norm_num [length])).hasSize_ratioRel (β := (γ.about 0).divisorProfile) (σ := 0) (φ := 0) (δ := 0)
      fits fits (by simp) r N0 s s (fun x m => @box (shift x) (subset_tsupport _ (by simpa using m))) b0 (by simp [low]) p one_ne_zero (by simp)).comap .inl
    rw [T.K_add (Divisor.disjoint_def.2 fun y => by by_cases h : y.2 = 0 <;> simp [about_offsets, h, eq_comm (b := toOffsets (Finsupp.single i (1 : ℤ)))]), sub, K, lineFrame_K]
    have := γ.mass_nonneg
    rw [integral_posPart_prof_eq_mass, Divisor.mass_about] at size
    convert size.mono ?_ le_rfl using 1
    · ext x; rw [mem_comap_inl]; simp +contextual [ext x]
    · grw [unit, l]; exact le_of_eq (by ring)
  have near := abs_le.1 mass
  have small : z.mass < V := by nlinarith
  have fits' : (z.about 0).divisorProfile.Fits V := ⟨⟨χ + σ, by simpa using by simp [e, e']⟩, by rwa [integral_posPart_prof_eq_mass, Divisor.mass_about]⟩
  have inv (x) : a.1 (a⁻¹.1 x) = x := congr($(a.mul_inv) x)
  refine ⟨a⁻¹.1.comp (H.mul V (z.about 0).divisorProfile), fun A cell => ⟨Lin.Map.image_le_iff.2 fun x m => ?_, ?_, mass, cell.mass, Divisor.disjoint_def.2 fun y => ?_,
    by positivity, fun _ => H.origin.on_scalar _, fun g _ => ?_⟩⟩
  · rw [K, Lin.Map.mem_preimage, Lin.Map.mem_preimage, Lin.Map.comp_apply, inv, lineFrame_K_zero]
    exact H.model_le _ _ _ ((image_mul fits' p.le).le (Lin.Map.mem_image.2 ⟨x, sub ▸ m, rfl⟩))
  · have l := H.polys_mono V (min_le_right w (V - z.mass))
    have z0 := z.mass_nonneg
    have h := (H.mul V (z.about 0).divisorProfile).excess_image_le₄ (H.polys V (V - z.mass)) (H.polys V (min w (V - z.mass)))
    rw [excess_of_ge₂ l, excess_of_ge₂ (Lin.Map.image_mono _ l), image fits' small.le, Frame.rk_K_of_le _ (by simpa using small.le),
      H.rk_polys V (by linarith) (by linarith), H.rk_polys V (by grind) (by grind)] at h
    simp only [lineFrame_unit, lineFrame_width, Divisor.mass_about, div_eq_inv_mul] at h
    grw [Lin.Map.image_comp, Lin.Map.rk_image_eq _ _ (Auto.bijective _).1, unit, sub, ← H.polys_mono V (min_le_left w (V - z.mass)),
      show w - δ * w ≤ min w (V - z.mass) by grind]
    linarith
  · rw [← Divisor.about_add]; simp only [about_offsets, about_shift]; split; exacts [Divisor.disjoint_def.1 cell.disjoint _, .inl rfl]
  refine (H.small_ratioRel fits' fits e' r N0 s s' p l (shift.symm g)).imp fun U h => ⟨h.1, fun β le sup => ?_⟩
  rw [unit]
  refine (congrArg (HasSize · _ 0) (rel_ext fun x y => ?_)).mp (h.2 β sup (fun x m => cell.support ((Divisor.apply_pos.2 m).trans_le (le _)).ne')
    fun g => (le g).trans (cell.le g))
  rw [rel_ratioRel, rel_ratioRel, sub, K, Lin.Map.mem_preimage, map_sub, Lin.Map.comp_apply, inv]
  exact and_congr_right fun m => by
    rw [ext _ ((Adic.image_of_indep ⟨∅, H.origin.on_scalar _, by simp⟩).le (Lin.Map.mem_image.2 ⟨y, m.2, rfl⟩)).2, Lin.Map.mul_apply]

end Grand.FarHeight
