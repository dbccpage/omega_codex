import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.FibreSquare
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Basic

noncomputable section
namespace FormsAsCovers.Summit.Diagonal.True
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Seeds
open FormsAsCovers.Cover.Model (Special)
open Submodule (span)
open scoped Pointwise

variable {P G ι : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {l : Filter G} {ρ : G → P → P} {w H D : P → ℝ} {ε : ℝ}

variable (l ρ w) in
structure IsBoundedNearIdentity : Prop where
  bound : ∃ C ≥ 1, ∀ᶠ g in l, ∀ p, w (ρ g p) ≤ C * w p
  unit {u} {ε : ℝ} : u ∈ units P → 0 < ε → ∀ᶠ g in l, ∀ p, |u (ρ g p) - u p| ≤ ε * w p

theorem IsBoundedNearIdentity.convex (h : IsBoundedNearIdentity l ρ X.weak) (c : IsConvex H) (z : 0 < ε) : ∀ᶠ g in l, ∀ p, |H (ρ g p) - H p| ≤ ε * X.weak p := by
  obtain ⟨C, -, bound⟩ := h.bound
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z (C + 2)
  obtain ⟨n, _, ⟨s, ne, rfl⟩, near⟩ := X.dense c δ pos
  filter_upwards [bound, s.eventually_all.2 fun φ _ => h.unit (X.unit n φ) pos] with g bound unit p
  have le {x y} (k : ∀ φ ∈ s, |X.val n x φ - X.val n y φ| ≤ δ * X.weak p) : s.sup' ne (X.val n x) ≤ s.sup' ne (X.val n y) + δ * X.weak p :=
    s.sup'_le _ _ fun φ m => by linarith [le_of_abs_le (k φ m), s.le_sup' (X.val n y) m]
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [le (unit · · p), le fun φ m => (abs_sub_comm ..).trans_le (unit φ m p), abs_le.1 (near p), abs_le.1 (near (ρ g p)),
    mul_le_mul_of_nonneg_left (bound p) pos.le, mul_lt_mul_of_pos_right small (X.weak_pos p)]

theorem IsBoundedNearIdentity.line (h : IsBoundedNearIdentity l ρ X.weak) : IsBoundedNearIdentity l (fun g => Prod.map (ρ g) id) X.line.weak := by
  refine ⟨h.bound.imp fun C k => ⟨k.1, k.2.mono fun g l p => (add_le_add (l p.1) (le_mul_of_one_le_left (abs_nonneg p.2) k.1)).trans (mul_add ..).ge⟩, fun m z => ?_⟩
  obtain ⟨_, ⟨u, o, rfl⟩, _, k, rfl⟩ := Submodule.mem_sup.1 m
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 k
  exact (h.unit o z).mono fun g l p => le_trans (by simpa using l p.1) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg p.2)) z.le)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι]

theorem Fibred.IsPlain.twice_eq {B : Fibred 𝓖 X ι} (h : B.IsPlain) {χ : X.F →ₒ X.F} (core : ∀ a ∈ B.core, χ a = a) (x : ∀ m φ, χ ((X.chart m).x φ) = (X.chart m).x φ)
    (c : IsConvex D) {s} (m : s ∈ secs X D) : twice χ s = s := by
  obtain ⟨s, rfl⟩ := mk₂_surjective s
  rw [twice_mk, ← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]
  refine le_of_forall_gt_imp_ge_of_dense fun ε z => le_of_tendsto (tendsto_mk₂ _) ?_
  obtain ⟨δ, pos, rfl⟩ : ∃ δ > 0, ε = 6 * δ := ⟨ε / 6, by positivity, by ring⟩
  have pad (Q) : ∀ᶠ i in iteratedPairUltrafilter, ∀ γ : 𝔖, ∀ a ∈ span X.kᵐᵒᵖ ((γ • ·) '' X.tailChartSectionSet Q i ∪ 1), ‖χ a - a‖ ≤ 2 * δ := by
    refine Variety.eventually_pair_iff_eventually_eventually.2 (.of_forall fun k => (h.pad k pos).mono fun i ⟨y, small, pad⟩ γ a m => ?_)
    obtain ⟨v, p, q, r⟩ := exists_gcd (χ y) y
    refine (norm_le_of_dvd (show γ • v ∣ _ from ?_)).trans (by simp only [OpHom.rank_map] at r; simpa using (by linarith : ‖v‖ ≤ 2 * δ))
    induction m using Submodule.span_induction with
    | mem a m =>
      obtain ⟨a, m, rfl⟩ | (rfl : a = 1) := m; swap; simp
      obtain ⟨w, f, k, dvd⟩ := pad _ a m
      obtain ⟨_, _, e, -⟩ := h.chart w
      have := dvd_sub ((Dvd.intro _ p).trans (map_dvd χ dvd)) ((Dvd.intro _ q).trans dvd)
      rw [map_sub, map_mul, core f k, ← e, x, sub_sub_sub_cancel_right] at this
      rw [map_smul, ← smul_sub]; exact map_dvd (MulSemiringAction.toRingHom 𝔖 _ γ) this
    | zero => simp
    | add a b _ _ x y => rw [map_add, add_sub_add_comm]; exact dvd_add x y
    | smul t a _ k => change _ ∣ χ (a * emb _ _ t.unop) - a * emb _ _ t.unop; rw [map_mul, core _ (B.small_mem ⟨_, B.tower t.unop⟩), ← sub_mul]; exact k.mul_right _
  obtain ⟨⟨Q, q⟩, T, r⟩ := And.intro (X.exists_near c) (X.exists_near X.isConvex_first)
  refine (((mk_mem_secs_iff_tendsto c).1 m).eventually (Model.systems_fraction q r X.vol_first pos)).mono fun j frac => ?_
  obtain ⟨i, ⟨σ, m, unit, γ, y, small, frac⟩, one, two⟩ := (frac.and ((pad T).and (pad (Q + T)))).exists
  obtain ⟨b, k, dvd⟩ := mem_sup_ideal.1 (frac _ rfl)
  replace one := one 1 σ (by simpa only [one_smul, image_id']); replace two := two γ b (Submodule.span_mono subset_union_left k); replace dvd := (norm_le_of_dvd dvd).trans small
  calc ‖χ (s j) - s j‖ = ‖ev (χ (s j) - s j) * od σ * od unit.unit⁻¹.1‖ := by rw [mul_assoc, ← map_mul od, unit.mul_val_inv, map_one, mul_one]; simp [-map_sub]
    _ ≤ ‖χ (ev (s j) * od σ - b) - (ev (s j) * od σ - b) + (χ b - b) - ev (χ (s j)) * od (χ σ - σ)‖ :=
      (rank_mul_le_left ..).trans_eq (congrArg _ (by simp only [map_sub, map_mul, map_ev, map_oddEmbedding]; noncomm_ring))
    _ ≤ _ := by grw [norm_sub_le, norm_add_le, norm_sub_le, rank_mul_le_right, show ‖od (χ σ - σ)‖ = ‖χ σ - σ‖ by simp [-map_sub], χ.rank_map]; linarith

variable {Γ : Set (Special n)} {turn : (ι → Special n) → P → P} {label : (ι → Special n) → X.F →ₒ X.F}

theorem Ready.moves (h : Ready 𝓖 X Γ turn label) {g} (mem : ∀ i, g i ∈ Γ ∧ (g i)⁻¹ ∈ Γ) (pulls : Exact.Pulls (turn g)) (back : ∀ p, turn g (turn g⁻¹ p) = p)
    (inv : ∀ m φ, label g (label g⁻¹ ((X.chart m).x φ)) = (X.chart m).x φ) : LatticeTranslates.Moves (X := X) (twice (label g)) (turn g) := by
  have a := h.isLabel g (mem · |>.1); have b := h.isLabel g⁻¹ (mem · |>.2)
  refine ⟨@pulls, fun m => ?_, fun {D s} c m => ⟨_, b.toScales.secs (pulls c) c (by simp [back]) m, ?_⟩⟩
  · obtain zero | ⟨V, c, l, k⟩ := m
    · rw [(map_eq_zero_iff _ (termwise X).injective).1 zero, map_zero]; exact zero_mem _
    exact sections_mono₂ (fun p => l (turn g p)) (a.toScales.secs c (pulls c) (by simp) (.inr ⟨V, c, le_rfl, k⟩))
  refine .trans ?_ (h.plain.twice_eq (χ := (label g).comp (label g⁻¹)) (fun _ => ?_) inv (pulls c) m)
  · obtain ⟨s, rfl⟩ := mk₂_surjective s; simp only [twice_mk]; rfl
  refine fun m => field_le (isSub_eq ((label g).comp (label g⁻¹)).toRingHom (.id _)) ?_ m
  rintro _ (⟨s, rfl⟩ | ⟨_, ⟨i, rfl⟩, s, rfl⟩) <;> change label g (label g⁻¹ _) = _
  · rw [b.small, a.small]; rfl
  rw [b.factor, a.factor]
  exact congrArg (h.B.T.f i) (Op.graph_inj.1 (by
    rw [Laurent.graph_ofFEmb, Laurent.graph_ofFEmb, Sht.act_act (a := restrictScalarsGL_mem ..) (b := restrictScalarsGL_mem ..)]; simp))

end FormsAsCovers.Summit.Diagonal.True
