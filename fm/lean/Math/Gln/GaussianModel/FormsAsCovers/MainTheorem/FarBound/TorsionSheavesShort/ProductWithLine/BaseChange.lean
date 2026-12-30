import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.EventualChartMaps

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Model
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Finset Tests.Sec Tests Tests.Tower

variable {P P' : Type} {d d' : ℕ} {pull : (P → ℝ) → P' → ℝ} {u : P → ℝ}

section
variable {K : Type} [OpField K] {T : Tower K d P} {T' : Tower K d' P'} {f : ∀ n, T.E n →+ T'.E n} (φ : T.Ring →+* T'.Ring)
  (maps : ∀ᶠ n in late, ∃ map : (T.X n).Hom (T'.X n).toPads (f n), ∀ s, φ s n = UltraPower.map late map.hom (s n))
  (near : ∀ {D Q}, T.Near D Q → T'.Near (pull D) fun n G => Q n (G.comp (f n)))
include maps near

theorem map_mem_section_pull (narrow : ∃ (h : ℕ → P → ℝ) (N : ℕ → T.Deg), Antitone N ∧ (∀ j, T.Near (h j) (N j) ∧ 0 ≤ N j ∧ 0 < T.vol (h j)) ∧
    ∀ D Q, T'.Near D Q → Tendsto (fun j => T'.vol (pull (h j) + D)) atTop (𝓝 (T'.vol D))) (mono : Monotone pull) {s} (m : s ∈ T.sec u) : φ s ∈ T'.sec (pull u) := by
  obtain rfl | ⟨U, Q, q, le, m⟩ := m
  · exact .inl (map_zero _)
  refine .inr ⟨_, _, near q, mono le, ?_⟩
  obtain ⟨H, N, anti, good, lim⟩ := narrow
  obtain ⟨J, top, frac⟩ := exists_slow (F := fun n j => ∃ (σ : (T'.X n).Limˣ) (c : UltraPower K late), σ.1 ∈ (T'.X n).𝒜 (fun G => N j n (G.comp (f n))) ∧ ‖c‖ ≤ (2 ^ j)⁻¹ ∧
      φ s n * (σ - emb _ _ c) ∈ (T'.X n).𝒜 fun G => (Q n + N j n) (G.comp (f n))) (fun n => ⟨1, 1, one_mem_𝒜 fun _ => (good 0).2.1 n _, by simp⟩) fun j => by
    filter_upwards [(ENNReal.Tendsto.const_mul (a := 2 ^ j) (m (good j).1).comap (by simp)).eventually_lt
      (ENNReal.tendsto_ofReal (T.tendsto (good j).1)) (by simpa using (good j).2.2), maps] with n k ⟨ψ, same⟩
    obtain ⟨σ, c, a, small, b⟩ : ∃ (σ : (T.X n).Limˣ) (c : UltraPower K late), σ.1 ∈ (T.X n).𝒜 (N j n) ∧ ‖c‖ ≤ (2 ^ j)⁻¹ ∧ s n * (σ - emb _ _ c) ∈ (T.X n).𝒜 (Q n + N j n) :=
      exists_const_fraction ((good j).2.1 n) (by rwa [Rk_Γ])
    replace b := ψ.mem b
    rw [map_mul, map_sub, map_emb_const] at b
    obtain ⟨τ, e⟩ := σ.isUnit.map (UltraPower.map late ψ.hom)
    exact ⟨τ, c, by rw [e, same]; exact ⟨ψ.mem a, small, b⟩⟩
  have thin : T'.IsNarrow fun n G => N (J n) n (G.comp (f n)) := fun U R r => ENNReal.tendsto_nhds_zero.2 fun ε p => by
    obtain ⟨j, l⟩ := ((ENNReal.tendsto_ofReal ((lim _ _ r).sub_const (T'.vol U))).eventually_lt_const (u := ε) (by simpa)).exists
    filter_upwards [top.eventually_ge_atTop j,
      (tendsto_Rk (T'.add (near (good j).1) r) r fun n _ => le_add_of_nonneg_left ((good j).2.1 n _)).eventually_le_const l] with n k l
    exact le_trans (Rk.mono_left ((T'.X n).Γ_mono fun G => (add_comm ..).trans_le (add_le_add (anti k n _) le_rfl))) l
  exact thin.maps_of_fraction (near q) top frac

theorem exists_sum_mul_eq_section {L} {x : ∀ n, Fin (d + 1) → Cen (T.X n)} (l : T.Near u L) (k : ∀ n, IsParams _ (L n) (x n)) {D Q} (q : T'.Near D Q) {s}
    (m : s ∈ T'.sec (D + (d + 1) • pull u)) : ∃ b : _ → T'.Ring, (∀ i, b i ∈ T'.sec (D + d • pull u)) ∧ ∑ i, φ (x · i) * b i = s := by
  replace near (j : ℕ) := T'.add q (near_nsmul (near l) j)
  refine (solve (β := Unit) (g := fun _ i => φ (x · i)) (a := fun _ => s) (fun V R r => ?_) (fun _ => near d) ?_).imp
    fun _ h => ⟨h.1, h.2 ()⟩
  · have key {M N N' : ∀ n, Submodule _ _} (h : T'.Almost M N) (l : ∀ᶠ n in late, N n ≤ N' n) : T'.Almost M N' :=
      Tendsto.congr' (l.mono fun n l => by simp only [sup_of_le_right l]) (h.right fun n => le_sup_left (b := N' n))
    refine key ((mem_sec (near _)).1 m r).comap (maps.mono fun n ⟨ψ, same⟩ ξ m => ?_)
    obtain ⟨b, o, z⟩ := (k n).pull ψ (T.polytope l n) (T'.polytope (T'.add q r) n) 0 le_rfl (fun T => if T = univ then s n • ξ else 0) (fun T => by
      split; exacts [(T'.X n).Γ_mono (le_of_eq (by simp only [*, card_fin, zero_add]; exact add_right_comm ..)) m, zero_mem _])
      fun T => sum_eq_zero fun i _ => by simp [show T.erase i ≠ univ from fun e => notMem_erase i T (e ▸ mem_univ i)]
    refine ⟨fun i => Koszul.sign i univ • b (univ.erase i), fun i => zsmul_mem ((T'.X n).Γ_mono (le_of_eq ?_) (o _)) _, fun _ => ?_⟩
    · simp only [card_erase_of_mem (mem_univ i), card_fin, zero_add]; exact add_right_comm ..
    · have := sub_eq_zero.1 (z univ)
      simp only [ite_true, same] at this ⊢
      exact .trans (sum_congr rfl fun i _ => smul_comm ..) (by first | exact this | exact this.symm)
  · choose b q using fun n => (k n).exists_one (T.polytope l n)
    refine ⟨fun i => φ (b · i) * s, fun _ => ?_⟩
    simp only [← mul_assoc, ← map_mul, ← sum_mul, ← map_sum]
    rw [show ∑ i, (fun n => (x n i).1) * (b · i) = (1 : T.Ring) from funext fun n => (Finset.sum_apply ..).trans (q n), map_one, one_mul]

end

namespace EventualHom
variable [Divisors P] [Divisors P'] {X : Model P d} {X' : Model P' d'} (f : X.EventualHom X' pull) {κ} (same : ∀ᶠ n in late, f.change n = κ) (Y : X'.Over)
include same

local notation "𝐘" => Over.mk (X := X) (Over.K Y) (Over.F Y) (Change.trans κ (Over.change Y))

theorem eventually_exists_ultraPower_map : ∀ᶠ n in late, ∃ map : (𝐘.variety n).Hom (Y.variety n).toPads (f.exp n), ∀ s : Y.Ring, s n = UltraPower.map late map.hom (s n) := same.mono fun n e => by
  subst e
  have eq (s : UltraPower Y.F late) : UltraPower.map late (.id Y.F) s = s := by
    obtain ⟨a, rfl⟩ := UltraPower.mk_surjective _ s
    rw [UltraPower.map_mk]; rfl
  exact ⟨⟨.id Y.F, fun _ => rfl, fun φ => congrArg Y.change.hom ((f.maps n).x φ), fun m => (congrArg (· ∈ _) (eq _)).mpr (((f.maps n).map Y.change).mem m)⟩, fun s => (eq _).symm⟩

theorem mem_sec_pull {s : Y.Ring} (m : s ∈ 𝐘.all.sec u) : s ∈ Y.all.sec (pull u) := by
  obtain ⟨N, near, pos⟩ : ∃ N, X.Near X.first N ∧ ∀ n G, 0 ≤ N n G :=
    let ⟨_, h⟩ := X.exists_near X.isConvex_first; ⟨_, sup_of_le_left X.first_nonneg ▸ h.sup .zero, fun _ _ => le_sup_right⟩
  obtain ⟨t, anti, z, lim⟩ := (0 : ℝ).exists_seq_rat_strictAnti_tendsto
  exact map_mem_section_pull (T := 𝐘.tower) (T' := Y.tower) (.id Y.Ring) (f.eventually_exists_ultraPower_map same Y) f.near_pull ⟨fun j => (t j : ℝ) • X.first, fun j n => (t j : ℝ) • N n,
    fun _ _ l n G => mul_le_mul_of_nonneg_right (Rat.cast_le.2 (anti.antitone l)) (pos n G),
    fun j => ⟨near.smul (t := fun _ => t j) (fun _ => mod_cast (z j).le) tendsto_const_nhds, fun n G => mul_nonneg (z j).le (pos n G), (X.isBig_first.smul (z j)).pos⟩,
    fun D _ r => ((X'.tendsto_vol (f.isPull.convex near.1) r.1).comp (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall z⟩)).congr
      fun j => congrArg (X'.vol <| · + D) (f.isPull.linear.map_smul (t j : ℝ) X.first).symm⟩ f.isPull.monotone m

theorem isProper_baseChange {H : (Summit.convex P).Convex} {H'} (dom : pull H.1 ∈ Deg H') :
    Tests.Filtration.Map.IsProper (⟨f.isPull.deg dom, .id Y.Ring, f.mem_sec_pull same Y⟩ : 𝐘.all.Map Y.all H H') := by
  obtain ⟨⟨_, ⟨L, x, near, k, rfl⟩, m, -⟩, n, l⟩ := And.intro (𝐘.all.params H.2) (Tests.Space.eventually_convex (-((d + 1) • ⟨_, dom⟩ : Deg H'))).exists
  have central (i) : (fun n => (x n i).1 : Y.Ring) ∈ Subring.center _ := Subring.mem_center_iff.2 fun s => funext fun n => Subring.mem_center_iff.1 (x n i).2 (s n)
  refine ⟨Subtype.prop, n, _, m, fun s i => (exists_sum_mul_eq_section (T := 𝐘.tower) (T' := Y.tower) (.id Y.Ring) (f.eventually_exists_ultraPower_map same Y) f.near_pull near k (X'.exists_near l).choose_spec
    (Y.sec_le (neg_add_cancel_right ..).ge i)).imp fun b ⟨o, q⟩ => ⟨fun i => Y.sec_le (le_of_eq ?_) (o i), .trans (sum_congr rfl fun i _ => Subring.mem_center_iff.1 (central i) _) q⟩⟩
  change n • H'.1 + -((d + 1) • pull H.1) + _ = n • H'.1 - pull H.1; module

end EventualHom
end FormsAsCovers.Summit.Model
