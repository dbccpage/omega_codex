import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.TranslationDirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundTransfer

noncomputable section

namespace FormsAsCovers.Summit.Model.EventualHom

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Finset Tests.Sec Tests Tests.Tower

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'} {pull : (P → ℝ) → P' → ℝ} {u : P → ℝ} {H : (Summit.convex P).Convex}
  {H' : (Summit.convex P').Convex} (f : X.EventualHom X' pull) {κ : Change X.k X.F X'.k X'.F} (same : ∀ᶠ n in late, f.change n = κ) (Y : X'.Over)

local notation "𝐘" => Far.Short.under (X := X) Y (Change.trans κ (Over.change Y))

variable (κ) in
def keep : 𝐘.Ring →+* Y.Ring := RingHom.pi fun n => (UltraPower.map late (.id Y.F)).toRingHom.comp (Pi.evalRingHom _ n)

def keepAt {n : ℕ} (e : f.change n = κ) : (𝐘.variety n).Hom (Y.variety n).toPads (f.exp n) :=
  have maps : (X.chart n).Maps (X'.chart n) κ.hom (f.exp n) := e ▸ f.maps n
  ⟨.id Y.F, fun _ => rfl, fun φ => congrArg Y.change.hom (maps.x φ), fun m => (maps.map Y.change).mem (by
    convert! m; exact (UltraPower.mk_surjective late).forall (p := fun s => UltraPower.map late (.id Y.F) s = s) |>.2 (fun _ => UltraPower.map_mk ..) _)⟩

theorem keep_eq (s) : keep κ Y s = s := funext fun n =>
  (UltraPower.mk_surjective late).forall (p := fun s => UltraPower.map late (.id Y.F) s = s) |>.2 (fun _ => UltraPower.map_mk ..) (s n)

include same

theorem keep_mem {s} (m : s ∈ 𝐘.all.sec u) : keep κ Y s ∈ Y.all.sec (pull u) := by
  let T := 𝐘.tower; let T' := Y.tower
  obtain ⟨N, near, pos⟩ : ∃ N, X.Near X.first N ∧ ∀ n G, 0 ≤ N n G :=
    let ⟨_, h⟩ := X.exists_near X.isConvex_first; ⟨_, sup_of_le_left X.first_nonneg ▸ h.sup .zero, fun _ _ => le_sup_right⟩
  obtain ⟨t, anti, z, lim⟩ := (0 : ℝ).exists_seq_rat_strictAnti_tendsto
  have narrow : ∃ (h : ℕ → P → ℝ) (N : ℕ → T.Deg), Antitone N ∧ (∀ j, T.Near (h j) (N j) ∧ 0 ≤ N j ∧ 0 < T.vol (h j)) ∧
      ∀ D Q, T'.Near D Q → Tendsto (fun j => T'.vol (pull (h j) + D)) atTop (𝓝 (T'.vol D)) := ⟨fun j => (t j : ℝ) • X.first, fun j n => (t j : ℝ) • N n,
    fun _ _ l n G => mul_le_mul_of_nonneg_right (Rat.cast_le.2 (anti.antitone l)) (pos n G),
    fun j => ⟨near.smul (t := fun _ => t j) (fun _ => mod_cast (z j).le) tendsto_const_nhds, fun n G => mul_nonneg (z j).le (pos n G), (X.isBig_first.smul (z j)).pos⟩,
    fun D _ r => ((X'.tendsto_vol (f.isPull.convex near.1) r.1).comp (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall z⟩)).congr
      fun j => congrArg (X'.vol <| · + D) (f.isPull.linear.map_smul (t j : ℝ) X.first).symm⟩
  have near {D Q} (q : T.Near D Q) : T'.Near (pull D) fun n G => Q n (G.comp (f.exp n)) := f.near_pull q
  obtain rfl | ⟨U, Q, q, le, m⟩ := m
  · exact .inl (map_zero _)
  refine .inr ⟨_, _, near q, f.isPull.monotone le, ?_⟩
  obtain ⟨H, N, anti, good, lim⟩ := narrow
  obtain ⟨J, top, frac⟩ := exists_slow (F := fun n j => (j = 0 ∨ f.change n = κ) ∧ ∃ (σ : (T.X n).Limˣ) (c : UltraPower Y.K late), σ.1 ∈ (T.X n).𝒜 (N j n) ∧ ‖c‖ ≤ (2 ^ j)⁻¹ ∧
      s n * (σ - emb _ _ c) ∈ (T.X n).𝒜 (Q n + N j n)) (fun n => ⟨.inl rfl, 1, 1, one_mem_𝒜 ((good 0).2.1 n), by simp⟩) fun j => by
    filter_upwards [(ENNReal.Tendsto.const_mul (a := 2 ^ j) (m (good j).1).comap (by simp)).eventually_lt
      (ENNReal.tendsto_ofReal (T.tendsto (good j).1)) (by simpa using (good j).2.2), same] with n k e
    exact ⟨.inr e, exists_const_fraction ((good j).2.1 n) (by rwa [Rk_Γ])⟩
  have thin : T'.IsNarrow fun n G => N (J n) n (G.comp (f.exp n)) := fun U R r => ENNReal.tendsto_nhds_zero.2 fun ε p => by
    obtain ⟨j, l⟩ := ((ENNReal.tendsto_ofReal ((lim _ _ r).sub_const (T'.vol U))).eventually_lt_const (u := ε) (by simpa)).exists
    filter_upwards [top.eventually_ge_atTop j,
      (tendsto_Rk (T'.add (near (good j).1) r) r fun n _ => le_add_of_nonneg_left ((good j).2.1 n _)).eventually_le_const l] with n k l
    exact le_trans (Rk.mono_left ((T'.X n).Γ_mono fun G => (add_comm ..).trans_le (add_le_add (anti k n _) le_rfl))) l
  refine thin.maps_of_fraction (near q) top fun n => ?_
  obtain ⟨zero | eq, σ, c, a, small, b⟩ := frac n
  · exact ⟨1, 1, one_mem_𝒜 fun _ => (good _).2.1 n _, by simp [zero]⟩
  replace b := (f.keepAt Y eq).mem b
  rw [map_mul, map_sub, map_emb_const] at b
  obtain ⟨τ, e⟩ := σ.isUnit.map (UltraPower.map late (f.keepAt Y eq).hom)
  refine ⟨τ, c, ?_⟩
  rw [e]; exact ⟨(f.keepAt Y eq).mem a, small, b⟩

theorem exists_sum {x} (h : 𝐘.all.IsChart u x) {D} (cv : IsConvex D) {s} (m : s ∈ Y.all.sec (D + (d + 1) • pull u)) :
    ∃ b : _ → Y.Ring, (∀ i, b i ∈ Y.all.sec (D + d • pull u)) ∧ ∑ i, keep κ Y (x i) * b i = s := by
  obtain ⟨⟨L, x, l, k, rfl⟩, Q, q⟩ := And.intro h (X'.exists_near cv)
  let T := 𝐘.tower; let T' := Y.tower
  have near {D Q} (q : T.Near D Q) : T'.Near (pull D) fun n G => Q n (G.comp (f.exp n)) := f.near_pull q
  replace near (j : ℕ) := T'.add q (near_nsmul (near l) j)
  refine (solve (T := T') (β := Unit) (g := fun _ i => keep κ Y (x · i)) (a := fun _ => s) (fun V R r => ?_) (fun _ => near d) ?_).imp
    fun _ h => ⟨h.1, h.2 ()⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((Tower.mem_sec (near _)).1 m r).comap (by simp) (same.mono fun n eq => Rk.anti_right fun ξ m => ?_)
    obtain ⟨b, o, z⟩ := (k n).pull (f.keepAt Y eq) (T.polytope l n) (T'.polytope (T'.add q r) n) 0 le_rfl (fun T => if T = univ then s n • ξ else 0) (fun T => by
      split; exacts [(T'.X n).Γ_mono (le_of_eq (by simp only [*, card_fin, zero_add]; exact add_right_comm ..)) m, zero_mem _])
      fun T => sum_eq_zero fun i _ => by simp [show T.erase i ≠ univ from fun e => notMem_erase i T (e ▸ mem_univ i)]
    refine ⟨fun i => Koszul.sign i univ • b (univ.erase i), fun i => zsmul_mem ((T'.X n).Γ_mono (le_of_eq ?_) (o _)) _, fun _ => ?_⟩
    · simp only [card_erase_of_mem (mem_univ i), card_fin, zero_add]; exact add_right_comm ..
    · have := sub_eq_zero.1 (z univ)
      simp only [ite_true] at this
      exact .trans (sum_congr rfl fun i _ => smul_comm ..) (by first | exact this | exact this.symm)
  · choose b q using fun n => (k n).exists_one (T.polytope l n)
    refine ⟨fun i => keep κ Y (b · i) * s, fun _ => ?_⟩
    simp only [← mul_assoc, ← map_mul, ← sum_mul, ← map_sum]
    rw [show ∑ i, (fun n => (x n i).1) * (b · i) = (1 : T.Ring) from funext fun n => (Finset.sum_apply ..).trans (q n), map_one, one_mul]

theorem isProper (dom : pull H.1 ∈ Deg H') : Tests.Filtration.Map.IsProper (⟨f.isPull.deg dom, keep κ Y, f.keep_mem same Y⟩ : 𝐘.all.Map Y.all H H') := by
  have central (x : Subring.center 𝐘.Ring) : keep κ Y x ∈ Subring.center _ := Set.mem_of_eq_of_mem (keep_eq Y _) x.2
  obtain ⟨⟨x, h, m, -⟩, n, l⟩ := And.intro (𝐘.all.params H.2) (Tests.Space.eventually_convex (-((d + 1) • ⟨_, dom⟩ : Deg H'))).exists
  refine ⟨central, n, x, m, fun s k => (f.exists_sum same Y h l (Y.sec_le (neg_add_cancel_right ..).ge k)).imp fun b ⟨o, q⟩ =>
    ⟨fun i => Y.sec_le (le_of_eq ?_) (o i), .trans (sum_congr rfl fun i _ => Subring.mem_center_iff.1 (central _) _) q⟩⟩
  change n • H'.1 + -((d + 1) • pull H.1) + _ = n • H'.1 - pull H.1; module

open Transport in
omit Y in
theorem deep [NeZero d] [NeZero d'] {I : Type} {l : Filter I} [l.IsCountablyGenerated] (dom : pull H.1 ∈ Deg H') {t : I → Transport.Test H} {t' : I → Transport.Test H'} {D D' a}
    {h : I → Deg H} {h' : I → Deg H'} (k : Transport.Deep X l t D h a) (a0 : 0 ≤ a) (good : ∀ᶠ i in l, IsAmple (X.self.all.rich H) (h i) ∧ IsConvex ((h' i).1 - pull (h i).1) ∧
      (∀ z ∈ D i, pull z ∈ D' i) ∧ ∀ ⦃Y : X'.Over⦄ ⦃E : Y.Cx H'⦄, IsThick E → value (t' i) E = t i (E.obj.chi ∘ f.isPull.deg dom)) :
    Transport.Deep X' l t' D' h' ((d + 1) * cost d' d * a) := by
  have c0 := cost_twist_constant_pos d' d
  refine Far.Short.deep_of_weight (good.mono fun i g => sub_add_cancel (h' i).1 _ ▸ Divisors.add_mem g.2.1 (f.isPull.convex g.1.nef)) (by positivity) fun ω lim ε z => ?_
  filter_upwards [good, Far.Short.le_of_deep k (Far.Short.tendsto_pushed lim d d') (show 0 < ε / ((d + 1) * cost d' d) by positivity)] with i ⟨am, le, sub, test⟩ k Y E m _ fine mod
  obtain ⟨F, chi, new, size, slow⟩ := Far.Short.exists_under fine mod lim f.isPull (keep κ Y) (fun _ => keep_eq ..) (f.keep_mem same Y) dom (f.isProper same Y dom) am le
  rw [test fine.thick, ← chi]
  exact (k (new le sub) slow).trans (by grw [size, mod.size]; apply le_of_eq; field_simp)

end FormsAsCovers.Summit.Model.EventualHom
