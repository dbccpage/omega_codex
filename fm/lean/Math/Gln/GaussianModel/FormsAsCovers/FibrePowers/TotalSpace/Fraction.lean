import Gln.GaussianModel.FormsAsCovers.FibrePowers.Main

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F E E' : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {d : ℕ} {N A B : Set F} {ε : ℝ}

variable (K) in
def Spanned (A : Set F) (z : F) : Prop := ∃ g : 𝔖, g • z ∈ span Kᵐᵒᵖ A

theorem Spanned.map {G : Type} [OpField G] [Consts K G] (i : F →ₒ G) (c : ∀ a, i (emb K F a) = emb K G a) {z} (h : Spanned K A z) : Spanned K (i '' A) (i z) :=
  h.imp fun g m => map_smul i g z ▸ map_mem_span (.id K) i.toRingHom.toAddMonoidHom (by simp [c]) m

theorem exists_spanned {σ y : F} {g : 𝔖} (f : N.Finite) (m : σ ∈ span Kᵐᵒᵖ A) (u : IsUnit σ) (h : ∀ s ∈ N, ev s * od σ ∈ span Kᵐᵒᵖ ((g • ·) '' B) ⊔ ideal K y) :
    ∃ σ z : F, (IsUnit σ ∧ ∀ s ∈ N, Commute s σ) ∧ ‖z‖ = ‖y‖ ∧ Spanned K A σ ∧ ∀ s : N, ∃ β, Spanned K B β ∧ z ∣ s * σ - β := by
  obtain ⟨a, ea⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even f.countable
  obtain ⟨b, eb⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (countable_singleton σ)
  replace eb : od σ = b • σ := eb σ rfl
  refine ⟨a⁻¹ • od σ, a⁻¹ • y, ⟨(isUnit_copy_iff ..).2 (u.map od), fun s m => by
    simpa [Commute, SemiconjBy, show ev s = a • s from ea s m] using congrArg (a⁻¹ • ·) (commute_evenEmbedding_oddEmbedding s σ).eq⟩, rank_smul .., ⟨b⁻¹ * a, by simpa [mul_smul, eb]⟩, fun s => ?_⟩
  obtain ⟨β, i, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (h s s.2)
  rw [show ev s.1 = a • s.1 from ea s s.2] at e
  exact ⟨a⁻¹ • β, ⟨g⁻¹ * a, by simpa only [mul_smul, smul_inv_smul, image_image, inv_smul_smul, image_id'] using copy_mem_span g⁻¹ i⟩, a⁻¹ • w,
    sub_eq_of_eq_add' (by simpa using congrArg (a⁻¹ • ·) e.symm)⟩

theorem exists_tendsto {α β : Type} [Nonempty α] {ℱ : Filter β} [ℱ.IsCountablyGenerated] {f : ℕ → α → β} (h : ∀ U ∈ ℱ, ∀ᶠ n in late, ∃ a, f n a ∈ U) :
    ∃ a : ℕ → α, Tendsto (fun n => f n (a n)) late ℱ := by
  obtain ⟨U, b⟩ := ℱ.exists_antitone_basis
  exact (GaussianFoundations.exists_diagonal (l := (late : Filter ℕ)) (A := fun _ => α) (p := fun m n a => f n a ∈ U m) fun t =>
    h _ ((eventually_all_finset t).2 fun m _ => b.mem m)).imp fun a h => b.1.tendsto_right_iff.2 fun m _ => h m

variable {X : Pads K E} {D Q : Val E → ℝ}

theorem eventually_spanned {U} (u : U ∈ X.sections D) : ∀ᶠ A in X.sections D, ∀ z, Spanned K A z → {z} ∈ U :=
  (X.eventually_span u).mono fun _ h z ⟨g, m⟩ => h g _ (finite_singleton z) (by simpa)

theorem tendsto_union_one {A : ℕ → Set X.F} (h : Tendsto A late (X.sections D)) (z : 0 ≤ D) : Tendsto (A · ∪ 1) late (X.sections D) :=
  have one : Tendsto (fun _ : ℕ => (1 : Set X.F)) late (X.sections D) := tendsto_def.2 fun _ u => univ_mem' fun _ => X.one_mem_sections (X.sections_mono z u)
  (X.tendsto_union.comp (h.prodMk one) :)

theorem exists_sections (h : X.Axioms) {N : Set X.F} (f : N.Finite) (z : 0 ≤ Q) (l : D ≤ Q) (l' : D + D ≤ Q) (all : ∀ᶠ i in late, ∃ σ ∈ span Kᵐᵒᵖ (X.pad D i ∪ 1), IsUnit σ ∧
      ∃ (g : 𝔖) (y : X.F), ‖y‖ ≤ ε ∧ ∀ s ∈ N, ev s * od σ ∈ span Kᵐᵒᵖ ((g • ·) '' X.pad (D + D) i) ⊔ ideal K y) :
    ∃ σ ∈ X.𝒜 Q, IsUnit σ ∧ ∃ y : X.Lim, ‖y‖ ≤ ε ∧ ∀ s ∈ N, ∃ β ∈ X.𝒜 Q, y ∣ UltraPower.diag late s * σ - β ∧ Commute (UltraPower.diag late s) σ := by
  obtain ⟨a, all⟩ := Eventually.choice (r := fun i (a : X.F × X.F × (N → X.F × X.F)) => (IsUnit a.1 ∧ ∀ s ∈ N, Commute s a.1) ∧ ‖a.2.1‖ ≤ ε ∧ Spanned K (X.pad D i ∪ 1) a.1 ∧
    ∀ s, Spanned K (X.pad (D + D) i) (a.2.2 s).1 ∧ s * a.1 - (a.2.2 s).1 = a.2.1 * (a.2.2 s).2) <| all.mono fun i ⟨σ, m, u, g, y, n, h⟩ => by
      obtain ⟨σ, z, u, e, m, h⟩ := exists_spanned f m u h
      choose β b w h using h
      exact ⟨(σ, z, fun s => (β s, w s)), u, e.trans_le n, m, fun s => ⟨b s, h s⟩⟩
  have mem {A : ℕ → Set X.F} {s : ℕ → X.F} (t : Tendsto A late (X.sections Q)) (m : ∀ᶠ i in late, Spanned K (A i) (s i)) : UltraPower.mk late s ∈ X.𝒜 Q :=
    X.mk_mem fun U u => ((t.eventually (eventually_spanned u)).and m).mono fun _ h => h.1 _ h.2
  refine ⟨.mk late (a · |>.1), mem (tendsto_union_one ((h.tendsto_pad D).mono_right (X.sections_mono l)) z) (all.mono fun _ h => h.2.2.1),
    isUnit_iff_rank.2 (tendsto_nhds_unique (UltraPower.tendsto_rank ..) (tendsto_nhds_of_eventually_eq (all.mono fun _ h => isUnit_iff_rank.1 h.1.1))),
    .mk late (a · |>.2.1), le_of_tendsto (UltraPower.tendsto_rank ..) (all.mono fun _ h => h.2.1), fun s m =>
    ⟨_, mem ((h.tendsto_pad _).mono_right (X.sections_mono l')) (all.mono fun _ h => (h.2.2.2 ⟨s, m⟩).1), ⟨.mk late fun i => ((a i).2.2 ⟨s, m⟩).2, ?_⟩,
      by rw [commute_iff_eq, ← UltraPower.mk_const, ← map_mul, ← map_mul]; exact UltraPower.mk_congr _ (all.mono fun _ h => h.1.2 s m)⟩⟩
  change UltraPower.mk late (fun _ => s) * _ - _ = _
  rw [← map_mul, ← map_mul, ← map_sub, ← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  exact tendsto_nhds_unique (UltraPower.tendsto_rank ..) (tendsto_nhds_of_eventually_eq (all.mono fun _ h => norm_eq_zero.2 (sub_eq_zero.2 (h.2.2.2 ⟨s, m⟩).2)))

theorem IsRatio.exists_sections {N : Set X.F} (r : IsRatio X N) (h : X.Axioms) (f : N.Finite) (e : 0 < ε) :
    ∃ Q, IsPolytope Q ∧ ∃ σ ∈ X.𝒜 Q, IsUnit σ ∧ ∃ y : X.Lim, ‖y‖ ≤ ε ∧ ∀ s ∈ N, ∃ β ∈ X.𝒜 Q, y ∣ UltraPower.diag late s * σ - β ∧ Commute (UltraPower.diag late s) σ :=
  have ⟨D, p, all⟩ := r ε e
  ⟨0 ⊔ D ⊔ (D + D), (IsPolytope.zero.sup p).sup (p.add p), Powers.exists_sections h f (by order) (by order) le_sup_right all⟩

theorem exists_precision (e : 0 < ε) : ∃ δ > 0, ∀ {X : Pads K E} {Q N}, X.Axioms → IsEven X → IsPolytope Q → 0 ≤ Q → 0 < X.vol Q → Set.Finite N → IsNarrow X Q δ N →
    ∃ σ ∈ X.𝒜 (Q + Q), IsUnit σ ∧ ∃ y : X.Lim, ‖y‖ ≤ ε ∧ ∀ s ∈ N, ∃ β ∈ X.𝒜 (Q + Q), y ∣ UltraPower.diag late s * σ - β ∧ Commute (UltraPower.diag late s) σ := by
  obtain ⟨m, lt⟩ := exists_nat_one_div_lt (half_pos e)
  obtain ⟨θ, p, small⟩ := exists_pos_mul_lt (half_pos e) (m + 3)
  refine ⟨_, half_pos p, fun {X Q N} h even q z v f narrow => exists_sections h f (add_nonneg z z) (le_add_of_nonneg_left z) le_rfl ?_⟩
  filter_upwards [narrow, (even Q q _ v).eventually_const_le (u := 1 - θ) (by simpa [v.ne'])] with i h full
  obtain ⟨σ, a, u, g, y, n, b⟩ := exists_unit_denominator f (X.finite_pad Q i) (X.finite_pad (Q + Q) i) (mul_pos (Nat.cast_pos.2 (X.κ_pos i)) v)
    (h.trans_lt (half_lt_self p)) m.succ_pos
  exact ⟨σ, a, u, g, y, by push_cast [one_div] at n lt; linarith, b⟩

theorem mem_of_mul_mem (h : X.Axioms) {s : X.Lim} (all : ∀ t > (0 : ℝ), ∃ σ ∈ X.𝒜 (t • X.H), IsUnit σ ∧ s * σ ∈ X.𝒜 (D + t • X.H)) : s ∈ X.𝒜 D := fun D' ξ m => by
  suffices Rk ((X.Γ D').map (X.act s)) (X.Γ (D + D')) ≤ 0 from X.saturated_Γ _ (nonpos_iff_eq_zero.1 this) ⟨ξ, m, rfl⟩
  refine ge_of_tendsto (by simpa using (h.tendsto_Rk D').add (h.tendsto_Rk (D + D'))) (eventually_mem_nhdsWithin.mono fun t p => ?_)
  obtain ⟨σ, a, u, b⟩ := all t p
  refine (Rk.triangle _ (X.Γ (D + D' + t • X.H)) _).trans (add_le_add (le_trans ?_ (h.Rk_map_le u a D')) le_rfl)
  refine le_trans (Rk.anti_right ?_) (Rk.map_le (X.act s) ..)
  rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
  simpa [mul_smul, add_right_comm] using b D' ξ m

theorem tendsto_monomials {N : ℕ → Set X.F} {S : ℕ → Set E} (h : Tendsto N late (X.sections 0)) (f : ∀ i, (S i).Finite) (l : ∀ i, ∀ φ ∈ S i, ∀ G : Val E, G φ ≤ D G) :
    Tendsto (fun i => X.x '' S i * N i) late (X.sections D) := by
  refine X.tendsto_sections.2 ⟨(h.eventually (X.eventually_finite 0)).mono fun i => ((f i).image _).mul, fun t p ε e => ?_⟩
  filter_upwards [h.eventually (X.eventually_excess 0 (D + t • X.H) p e)] with n h
  filter_upwards [h, (f n).eventually_all.2 fun φ _ => X.mem_grid φ] with i h grid
  rw [zero_add, add_assoc, ← add_smul, ← two_mul] at h
  refine (excess_mono le_rfl (tens_subset.2 ?_) subset_rfl).trans h
  rintro _ ⟨_, ⟨φ, a, rfl⟩, s, b, rfl⟩ z c
  exact mem_tens.2 ⟨s, b, _, X.x_mul_mem (grid φ a) c fun G => add_le_add (l n φ a G) le_rfl, by simp [mul_assoc, (X.commute_x ..).left_comm]⟩

theorem map_mem {B : Pads K E'} (b : B.Axioms) (h : X.Axioms) (i : B.F →ₒ X.F) (const : ∀ a, i (emb K _ a) = emb K _ a) {g : E' →+ E}
    (pads : ∀ D, Tendsto (i '' B.pad D ·) late (X.sections fun G => D (G.comp g))) {D s} (m : s ∈ B.𝒜 D) : UltraPower.map late i s ∈ X.𝒜 fun G => D (G.comp g) := by
  refine mem_of_mul_mem h fun r r0 => ?_
  obtain ⟨t, p, le⟩ : ∃ t : ℚ, 0 < t ∧ ∀ G : Val E, 2 * t * B.H (G.comp g) ≤ r * X.H G := by
    obtain ⟨n, le⟩ := Pads.exists_le X (B.polytope.comp g)
    obtain ⟨t, p, lt⟩ := exists_pos_rat_lt (show 0 < r / (2 * (n + 1)) by positivity)
    refine ⟨t, p, fun G => ?_⟩
    have := X.H_nonneg G
    have := B.H_nonneg (G.comp g)
    grw [lt.le, show B.H (G.comp g) ≤ (n + 1) * X.H G from (le G).trans (by simpa [add_mul])]; exact le_of_eq (by field_simp)
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  obtain ⟨v, v0, stable⟩ := b.stable t p
  have pos (G : Val E) : 0 ≤ t * B.H (G.comp g) := mul_nonneg (by positivity) (B.H_nonneg _)
  obtain ⟨a, lim⟩ := exists_tendsto (ℱ := X.sections (r • X.H) ×ˢ X.sections ((fun G => D (G.comp g)) + r • X.H) ×ˢ 𝓝 (0 : X.F))
    (f := fun n (a : X.Fˣ × X.F) => ({a.1.1}, {a.2}, i (s n) * a.1 - a.2)) fun U u => by
      obtain ⟨U, u, _, w, sub⟩ := mem_prod_iff.1 u
      obtain ⟨V, v', W, w, sub'⟩ := mem_prod_iff.1 w
      obtain ⟨ε, e, ball⟩ := Metric.mem_nhds_iff.1 w
      obtain ⟨k, lt⟩ := exists_nat_one_div_lt (half_pos e)
      obtain ⟨θ, z, small⟩ := exists_pos_mul_lt (half_pos e) (k + 3)
      obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt z (max 1 v⁻¹)
      filter_upwards [(B.tendsto_sections.1 (b.mk_mem_iff.1 m)).2 t (by positivity) δ δ0] with n defect
      obtain ⟨j, defect, full, first, second⟩ := (defect.and <| ((stable v v0).eventually_const_le (u := 1 - θ) (by simpa [v0.ne'])).and <|
        (((tendsto_union_one (pads ((t : ℝ) • B.H)) pos).mono_right (X.sections_mono fun G => show _ * _ ≤ r * _ by linarith [le G, pos G])).eventually (eventually_spanned u)).and <|
        ((pads (D + (2 * t : ℝ) • B.H)).mono_right (X.sections_mono fun G => add_le_add le_rfl (le G))).eventually (eventually_spanned v')).exists
      obtain ⟨σ, a, unit, γ, y, norm, h⟩ := exists_unit_denominator (θ := θ) (finite_singleton (s n)) (B.finite_pad ((t : ℝ) • B.H) j) (B.finite_pad (D + (2 * t : ℝ) • B.H) j)
        (mul_pos (Nat.cast_pos.2 (B.κ_pos j)) v0) ((excess_le_mul (K := K) (le_max_left 1 v⁻¹)).trans_lt <| tiny.trans_le' <| mul_le_mul_of_nonneg_left
          ((excess_mono (by grw [← le_max_right, mul_inv_cancel_right₀ v0.ne']) subset_rfl subset_rfl).trans defect) (by positivity)) k.succ_pos
      obtain ⟨σ, y', ⟨unit, -⟩, eq, a, h⟩ := exists_spanned (finite_singleton _) a unit h
      obtain ⟨β, b, w, h⟩ := h ⟨_, rfl⟩
      refine ⟨((unit.map i).unit, i β), sub ⟨first _ (by simpa [image_union, singleton_one] using a.map i const), sub' ⟨second _ (b.map i const), ball ?_⟩⟩⟩
      simp only [mem_ball_zero_iff, IsUnit.unit_spec, ← map_mul, ← map_sub, i.rank_map, show s n * σ - β = _ from h]
      push_cast [one_div] at norm lt; linarith [rank_mul_le_left y' w]
  refine ⟨_, X.mk_mem (s := fun n => (a n).1) lim.fst, (Pi.isUnit_iff.2 fun n => (a n).1.isUnit).map _, ?_⟩
  convert X.mk_mem (s := fun n => (a n).2) lim.snd.fst using 1
  rw [UltraPower.map_mk, ← map_mul, ← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  exact tendsto_nhds_unique (UltraPower.tendsto_rank ..) (by simpa using lim.snd.snd.norm)

end FormsAsCovers.Powers
