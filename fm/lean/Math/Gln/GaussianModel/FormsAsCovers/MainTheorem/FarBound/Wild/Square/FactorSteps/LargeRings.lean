import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.UnitStrip
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LinePushforward
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.PolytopeVolumeRatio

noncomputable section

namespace FormsAsCovers.Summit.Far.Long

open Filter Topology Set Main Joint Transport Layers Layers.Family
open Fibres (FactorWithLines polars polars_mem)
open _root_.FormsAsCovers.Summit.Boundary (Scale scales scales_base scales_deg scales_polars)
open Real (exp exp_pos)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open FormsAsCovers.Tests.Space (mem_div)

variable {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d}

theorem deep_smaller {H} {l : Filter I} {t : I → Test H} {D D' : I → Set (P → ℝ)} {h : I → Deg H} {a : ℝ} (big : X.IsBig H.1) (am : ∀ i, IsAmple (X.self.all.rich H) (h i))
    (k : Transport.Deep X l t D h a) (small : ∀ i, AreSmall X.self (D' i) (slight d • h i)) (le : ∀ i, ∀ u ∈ D i, ∃ z ∈ D' i, z ≤ u) :
    Transport.Deep X l t D' h a := fun _ w ε z =>
  let ⟨J, _, b, θ, x, y, k⟩ := k w ε z
  ⟨J, _, b, θ, x, y, k.mono fun i k _ _ f => k (Short.fine_larger f big (am i) (small i) (le i))⟩

omit [NeZero d] in
theorem deep_mono {H : I → _} {l : Filter I} {t D} {h : ∀ i, Deg (H i)} {a b : ℝ} (k : Transport.Deep X l t D h a) (le : a ≤ b) : Transport.Deep X l t D h b := fun _ w ε z =>
  let ⟨J, _, c, θ, x, y, k⟩ := k w ε z
  ⟨J, _, c, θ, x, y, k.mono fun i k _ E f => (k f).trans (by have := size_nonneg (h i) E; dsimp only; gcongr)⟩

variable (X) in
theorem isBig_of_le {U : (convex P).Convex} (le : majorant ≤ U.1) : X.IsBig U.1 :=
  have maj := Summit.Near.isBig_majorant X; ⟨U.2, maj.2.trans le, maj.3.trans_le (Summit.Free.vol_mono X maj.1 U.2 le)⟩

variable {G : Given} {C : Choices G} (X' : Summit.Model P d) (w : FactorWithLines C.pr C.total X)

def Ahead (s : ℝ) (k : List (((P → C.T.P × ℝ) × ℂ) × Bool)) (U W : P → ℝ) (a : ℝ) : Prop := ∃ B ∈ X'.lows (pencils w), ∃ᶠ H in polars P, majorant ≤ H.1 ∧
  ∀ S : Scale X', S.H = H → S.l.IsCountablyGenerated → majorant ≤ S.U.1 → IsConvex (S.U.1 - U) → (∀ u ∈ fixedFactorDivisors w s, IsConvex (exp (s ^ 2) • S.U.1 - u)) →
    (∃ κ > (0 : ℝ), S.B.1 = (Short.walls w s).sum + κ • B) →
      S.fits.family.HasDeepNormOnLayer (fun i => S.N i ^ ((spare w s).length + (raw s k).length) • Prime.exact d (placeClassProfile w s) (raw s k) (spare w s) S.H) (fun _ => ∅) W a

variable {X' w}

theorem walls_mem (sound : IsSound w) (s) : (Short.walls w s).sum ∈ X.lows (pencils w) := mem_lows_of_isLow (Short.low_walls sound s) (Short.convex_sum (Short.convex_walls sound s))
  (List.sum_nonneg (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ _ => C.classes.far.nonneg _, List.forall_mem_map.2 fun _ _ => posPart_nonneg _⟩))

theorem ahead (sound : IsSound w) (f : X.Hom X' id) {s k U W a} {p : (convex P).Convex → Prop} (often : ∃ᶠ H in polars P, majorant ≤ H.1 ∧ p H)
    (key : ∀ᶠ S in scales X (pencils w), p S.H → IsConvex (S.U.1 - U) → IsSaturatedBaseScale w s S →
      ∃ x > (0 : ℝ), Transport.Deep X' S.l (H := fun _ => S.H) (test w s (raw s k) (spare w s) S) (fun i => {S.N i • x • W⁺}) S.fits.family.h a) : Ahead X' w s k U W a := by
  obtain ⟨base, closed, B, low, sub, key⟩ := Boundary.exists_scales ((w.grid.segment w.i).1.trans (Basic.le_pencils w w.i)) key
  refine ⟨B, ⟨low.1, low.2.1, low.2.2.imp fun _ => .imp_right fun h => h.pull (show X.Hom X' (LinearMap.id (R := ℝ)) from f)⟩, (often.and_eventually key).mono ?_⟩
  refine fun H ⟨⟨large, good⟩, key⟩ => ⟨large, ?_⟩
  rintro S rfl count le fixed top ⟨κ, κ0, eq⟩
  let T : Scale X := { S with
    large := isBig_of_le X large, big := isBig_of_le X le, base, posPart := closed _
    sub m := let ⟨x, x0, k⟩ := sub _ m; ⟨x / κ, by positivity, k.mono (((walls_mem sound s).1.const_mul (div_pos x0 κ0).le).congr fun _ => by rw [eq]; at_place; field_simp; ring)⟩ }
  have all (u) (m : u ∈ Short.walls w s) : IsConvex (S.B.1 - u) :=
    eq ▸ ((Short.convex_rest (Short.convex_walls sound s) m).add (low.1.const_mul κ0.le)).congr fun p => sub_add_eq_add_sub ((Short.walls w s).sum p) (u p) (κ * B p)
  obtain ⟨x, x0, key⟩ := key T rfl rfl good fixed (isHeavy_of_isConvex top count (mem_of_eq_of_mem eq (add_mem (walls_mem sound s) ((X.lows _).smul_mem κ0.le low)))
    (fun _ m => all _ (List.mem_append_left _ (List.mem_map_of_mem m))) fun _ m => all _ (List.mem_append_right _ (List.mem_map_of_mem m)))
  exact ⟨x, x0, Family.mono (F := S.fits.family) key le_rfl fun _ => singleton_subset_iff.2 (.inl rfl)⟩

set_option maxHeartbeats 800000 in
theorem exists_up (sound : IsSound w) {U} (cU : IsConvex U) (U0 : 0 ≤ U) : ∃ A ≥ (1 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ ⦃k W a⦄, k.map Prod.fst = w.l → X.IsLow (pencils w) W → 0 ≤ a →
    Ahead X w s k (U + majorant) W a → ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - (U + majorant)) → IsSaturatedBaseScale w s S →
      S.fits.family.HasDeepNormOnLayer (test w s (raw s k) (spare w s) S) (fun _ => ∅) W (A * a) := by
  obtain ⟨K, K1, K2, K3⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (4 * w.l.length + 2 : ℝ)).and (eventually_ge_atTop (Short.count w + 1 : ℝ)))).exists
  obtain ⟨⟨q, frames⟩, _, -, rigs⟩ := And.intro (Transport.exists_frames (d := d) K) (Short.exists_rig sound)
  have q1 := frames.1; have c0 := cost_twist_constant_pos d d
  refine ⟨max (q * cost d K * ((d + 1) * cost d d)) 1, le_sup_right, (exists_fixed w cU U0).choose_spec.mono fun s smaller k W a e lW a0 ⟨B, low, often⟩ => ?_⟩
  obtain ⟨ρ, -⟩ := (rigs s).choose_spec 1 le_rfl 1 one_pos
  have norm := Short.isValid_and_hasSomeNorm_of_mem_raw sound s ⟨k, e⟩
  have same := Summit.Fibres.exact_pull (σ := id) (k := raw s k) (l := spare w s) (d := d) (e := d) (fun x m => ⟨(norm x m).1, (norm x m).2.1, by simpa using (norm x m).2.1⟩) (Short.band_mem_div w s)
    (List.forall_mem_append.2 ⟨List.forall_mem_map.2 (norm · · |>.2.2), fun υ m => Short.unit_of_mem (w := w) (s := s) υ (List.mem_append_right _ m)⟩) X X
  simp only [Exact.Class.pull_id, Function.comp_id, List.map_id'] at same
  have wall := walls_mem sound s
  have has {u : P → ℝ} (c : IsConvex u) := polars_mem (mem_div (Y := convex P) c)
  obtain ⟨H, ⟨big, key⟩, same, smaller, mB, mZ⟩ := (often.and_eventually (same.and (smaller.and ((has low.1).and (has wall.1))))).exists
  replace big := isBig_of_le X big
  filter_upwards [scales_polars (same.and (has H.2)), scales_base lW, scales_base (.of_mem low)] with S ⟨same, mH⟩ mW inside fixed heavy
  obtain ⟨⟨U', new, above, top, -, under⟩, κ, (κ0 : 0 < κ), -, tiny⟩ := And.intro (smaller big S heavy fixed mH)
    (eventually_mem_nhdsWithin.and (eventually_dominates (S.mem_deg inside) one_pos)).exists
  have lZ := add_mem wall ((X.lows _).smul_mem κ0.le low)
  let T : Scale X := ⟨S.l, S.N, S.pos, S.lim, H, U', ⟨_, lZ.1⟩, big, new.big, new.maj, new.deg, new.ample, add_mem mZ (Submodule.smul_mem _ κ mB), lZ.2.1, ⊥, by simp +contextual,
    fun {u} (e : u = 0) => ⟨1, one_pos, by rw [e]; constructor <;> simpa using! lZ.1⟩⟩
  obtain ⟨x, x0, key⟩ := key T rfl heavy.1 new.low above top ⟨κ, κ0, rfl⟩
  obtain ⟨y, ⟨y0, dom⟩, ⟨-, light⟩, -, le⟩ := ((eventually_dom (F := S.fits.family) (S.posPart mW) (by positivity : 0 < q⁻¹)).and
    ((eventually_dom (F := S.fits.family) (S.posPart mW) (mul_pos (slight_pos d) (one_pos.trans_le K1))).and (Ioc_mem_nhdsGT x0))).exists
  have pos (i) := smul_nonneg (S.pos i).le (smul_nonneg y0.le (posPart_nonneg W))
  have am (i) := (S.fits.family.ample i).smul (one_pos.trans_le K1)
  have := heavy.1
  refine ⟨y, y0, Family.mono (F := S.fits.family) (Short.deep_shorter (h := S.fits.family.h) (a := (d + 1) * cost d d * a) (D := fun i => {S.N i • y • W⁺})
    (deep_smaller (H := S.H) (D := T.fits.family.add (x • W⁺) fun _ => ∅) S.large am (Short.deep_of_weight (.of_forall (am · |>.nef)) (by positivity) fun ω lim ε z => ?_)
      (fun i => forall_mem_singleton.2 ⟨pos i, dom.deg i, rfl, smul_smul (slight d) K (S.fits.family.h i) ▸ light i⟩) fun i => forall_mem_insert.2
        ⟨⟨_, rfl, smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_right le (posPart_nonneg W)) (S.pos i).le⟩, nofun⟩)
    K1 frames S.fits.family.big S.fits.family.ample (fun i => forall_mem_singleton.2 ⟨pos i, dom.deg i, rfl, dom i⟩) (by positivity))
    (by grw [← le_max_left]; linarith only) fun _ => singleton_subset_iff.2 (.inl rfl)⟩
  filter_upwards [Short.le_of_deep key (Short.tendsto_pushed lim d d) (show 0 < ε / ((d + 1) * cost d d) by positivity)] with i key Y E m _ fine mod
  have le : IsConvex ((K • S.fits.family.h i).1 - (T.fits.family.h i).1) := ((under.add (IsConvex.const_mul S.U.2 (sub_nonneg.2 K2))).add
    ((((ρ.base ▸ ρ.under heavy).add tiny).add (IsConvex.const_mul S.B.2 (sub_nonneg.2 K3))).const_mul (S.pos i).le)).congr fun p => by
      change _ = K * (S.U.1 p + S.N i * S.B.1 p) - (U'.1 p + S.N i * ((Short.walls w s).sum p + κ * B p)); at_place; ring
  obtain ⟨F, chi, new, size, slow⟩ := Short.exists_image fine mod lim (.refl X) mH (T.fits.family.ample i) le
  replace new := new (D := T.fits.family.add (x • W⁺) (fun _ => ∅) i) le fun _ => id
  refine (congrArg (|S.N i ^ ((spare w s).length + (raw s k).length) * ·|) (same _ (fun _ => rfl) F E new.thick fine.thick chi)).ge.trans ((key new slow).trans ?_)
  grw [size, mod.size]; apply le_of_eq; field_simp

end FormsAsCovers.Summit.Far.Long
