import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.PullbackSlopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.HullBundle
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.KernelFlow

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Filter Topology Diagonal Pairing
open Grand.Variety hiding Term
open MulOpposite (op)
open Subquotient₃ (ScaledKernel)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {D H : P → ℝ}

local notation "𝕂" => UltraPower X.k tripleUltrafilter
local notation "𝚽" => UltraPower X.F tripleUltrafilter

theorem cube (B : Fibration X) (x) : B.cube ((X.val B.stage x).comp B.exp) = B.Z x := Finset.sum_apply _ Finset.univ fun i => Toric.seg (B.box i)

theorem convex_cube (B : Fibration X) : IsConvex B.Z := funext (cube B) ▸ X.isConvex (n := B.stage) ((Lower.isPolytope_cube B.box).comp B.exp)

theorem cube_nonneg (B : Fibration X) : 0 ≤ B.Z := fun _ => Finset.sum_nonneg fun _ _ => le_max_right ..

theorem cover_le_of_bases {B wide β F₀ t} {κ : Diagonal.Kernel (X := X) B wide β F₀} (f : ScaledKernel κ t) {A : MatrixSequenceModule X} {Y Y' : A.Sub} {K : Type} (c : K → κ.S.Φ) (w : K → ℝ≥0∞) {r}
    (corner : ∀ e, 𝔤 (Y'.map (A.y (f.ψ (c e)))) ⊥ ≤ w e * 𝔤 Y' ⊥) (h : ∀ s ⊆ κ.S.lat D, s.Finite → ∃ (n : ℕ) (u : Fin n → κ.S.U) (e : Fin n → K), ∑ j, w (e j) ≤ r ∧
      ∀ ξ ∈ s, ∃ x : Fin n → κ.S.Φ, (∀ j, Y ≤ Y'.comap (A.y (f.ψ (x j)))) ∧ ξ = ∑ j, op (c (e j) * x j) • u j) : 𝔤 (cover f A D Y) ⊥ ≤ r * 𝔤 Y' ⊥ := by
  change 𝔤 (⨆ u ∈ κ.S.lat D, Submodule.map ((f.scene A).T.mul u) Y) ⊥ ≤ _
  rw [iSup_subtype', iSup_eq_iSup_finset, Gauge.iSup_left]
  swap; · exact Monotone.directed_le fun _ _ l => biSup_mono fun _ => Finset.mem_of_subset l
  refine iSup_le fun s => ?_
  obtain ⟨n, u, e, sum, each⟩ := h _ (Subtype.coe_image_subset (κ.S.lat D) s) (s.finite_toSet.image _)
  refine le_trans (Gauge.mono_left _ (iSup₂_le fun ξ m => Submodule.map_le_iff_le_comap.2 fun v i => ?_))
    ((Gauge.iSup_le_sum 𝔤 (fun j => Submodule.map ((f.scene A).T.mul (u j)) (Y'.map (A.y (f.ψ (c (e j)))))) ⊥).trans ((Finset.sum_le_sum fun j _ =>
      (Gauge.map_bot ..).trans_le ((Gauge.anti_right _ bot_le).trans (corner (e j)))).trans ((Finset.sum_mul ..).ge.trans (mul_le_mul_left sum _))))
  obtain ⟨x, keeps, eq⟩ := each _ ⟨ξ, m, rfl⟩
  rw [Submodule.mem_comap, eq, map_sum, LinearMap.sum_apply]
  refine sum_mem fun j _ => Submodule.mem_iSup_of_mem j ⟨_, ⟨_, keeps j i, rfl⟩, ?_⟩
  rw [(f.scene A).T.mul_smul, mul_smul]; rfl

variable {L : Lin} [World L] [Arith L] {n d₀ o : ℕ} [HasField n] [NeZero n] {P₀ α ι : Type} [Limit.Divisors P₀] [Fintype α] [Fintype ι] {𝓖 : Grand.Setting L n} {X₀ : Summit.Model P₀ d₀}
  {turn : (α → FormsAsCovers.Cover.Model.Special n) → P → P} {c : P → Grand.Chain (Graph.base n)} {R : Seeded o ι 𝓖 X X₀ turn c} {V} (T : R.Thin V) {t : ℚ} (p : 0 < t)

theorem wide_slopes {b θ} (θ0 : 0 < θ) {x : _ → R.ready.B.Ω} (lim : Tendsto (fun q => ({x q} : Set R.ready.B.Ω)) tripleUltrafilter (R.ready.B.chart.variety.sections (slopes R.along b θ))) :
    wild X ((T.flowed p).ψ (UltraPower.mk tripleUltrafilter (emb _ X.F <| x ·))) ∈ X.self.wideSec ((b / t : ℝ) • R.B₀.Z ∘ R.along.fst + (6 * θ / t : ℝ) • R.ready.B.Z) := by
  have old : IsPolytope ((b : ℝ) • R.B₀.cube) := by simpa only [Rat.cast_natCast] using! (Lower.isPolytope_cube R.B₀.box).ratCast_smul b.cast_nonneg
  have q : IsPolytope (slopes R.along b θ) := ((Lower.isPolytope_cube R.ready.B.box).ratCast_smul (by positivity)).add (old.comp R.along.exp)
  have low := X.isConvex (n := R.ready.B.stage) (q.comp R.ready.B.exp)
  replace lim := (R.ready.Φ.systems (inv_pos.2 p) low).comp ((Halves.sections_systems (fun a => ⟨a, (R.ready.B.tower a).symm⟩) R.ready.B.maps q).comp lim)
  change wild X (UltraPower.map tripleUltrafilter (R.ready.Φ.hom t⁻¹) _) ∈ _
  simp only [UltraPower.map_mk, wild_mk]
  refine Model.Over.wideSec_mono (fun y => ?_) ((Model.Over.mem_wideSec (Limit.Divisors.smul_mem (Rat.cast_nonneg.2 (inv_pos.2 p).le) low)).2
    ⟨_, rfl, (Model.Over.hasBasis_nearby _).tendsto_right_iff.2 fun ε z => (Model.tendsto_systems.1 lim ε z).mono fun _ k => k.isNearly (by simp)⟩)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp]
  rw [show ((X.val R.ready.B.stage y).comp R.ready.B.exp).comp R.along.exp = (X₀.val R.B₀.stage (R.along.fst y)).comp R.B₀.exp from AddMonoidHom.ext (R.along.val_exp y), cube, cube]
  push_cast; exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
theorem hasSlopes [NeZero d] {A} (old : IsConvex A) (cv : IsConvex H) : HasSlopes (A ∘ R.along.fst) H (T.flowed p) (R.B₀.Z ∘ R.along.fst) := fun ε pos => by
  obtain ⟨A', k, above, le⟩ := R.along.exists_up cv
  have top := Limit.Divisors.add_mem old (Limit.Divisors.sup_mem above convex_zero)
  obtain ⟨b, sharp⟩ := exists_isSharp R.along R.seed₀ top (NNReal.coe_pos.2 pos)
  refine ⟨⌈(b / t : ℝ)⌉₊, fun U large => ?_⟩
  obtain ⟨r, under, r0⟩ := ((large.eventually_le (convex_cube R.ready.B.toFibration)).and (eventually_gt_atTop 0)).exists
  obtain ⟨θ, θ0, small⟩ := exists_pos_rat_lt (show 0 < min 1 (t / r / 6 : ℝ) by positivity)
  rw [lt_min_iff] at small
  filter_upwards [Ioo_mem_nhdsGT one_pos, nhdsWithin_le_nhds (((continuous_mul_const (k : ℝ)).tendsto 0).eventually_le_const ((zero_mul _).trans_lt (Rat.cast_pos.2 θ0)))] with δ ⟨δ0, one⟩ thin N M V y
  have deg := Limit.Divisors.add_mem (R.along.link.convex old) (Limit.Divisors.smul_mem δ0.le cv)
  replace sharp : IsSharp ε (A ∘ R.along.fst + δ • H) (slopes R.along b θ) R.seed := (sharp θ ⟨θ0, mod_cast small.1.le⟩).imp fun _ => .imp fun _ => .imp_right fun h η z =>
    (h η z).filter_mono <| Model.systems_mono <| (add_le_add_right (smul_le_smul_of_nonneg_left le δ0.le) _).trans <| le_of_eq_of_le (by ext; simp [Lined.up]; ring) <|
      R.along.up_mono (A := A + δ • A') (add_le_add_right ((smul_le_smul_of_nonneg_left le_sup_left δ0.le).trans (smul_le_of_le_one_left le_sup_right one.le)) _) thin
  generalize eq : y + ⌈(b / t : ℝ)⌉₊ • R.B₀.Z ∘ R.along.fst + U = z
  obtain fin | fin := eq_or_ne (𝔤 (M.hull V z) ⊥) ∞
  · rw [fin, ENNReal.mul_top (by simp [pos.ne'])]; exact le_top
  have full : IsFull 𝕂 (M.host.y.comp (UltraPower.map tripleUltrafilter (R.ready.Φ.hom t⁻¹)).toRingHom) ∅ (M.hull V z) := fun e _ =>
    (T.flowed p).full (A := M.host) (by simpa only [zero_add] using (isHull M V 0 convex_zero).full z) (emb 𝕂 𝚽 e) ⟨e, rfl⟩
  refine cover_le_of_bases (T.flowed p) (A := M.host) (emb 𝕂 𝚽) (.ofReal ‖·‖) (fun e => ((ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top fin
    ((Gauge.map_bot ..).trans_le (Gauge.anti_right _ bot_le))) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin)).1 ((full.rank_const fin e).trans (by simp [Gauge.real, mul_comm]))).le) fun s sub few => ?_
  obtain ⟨m, u, e, sum, each⟩ := sharp.exists_bases _ deg sub few
  refine ⟨m, u, e, (ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _).ge.trans (sum.trans
    (add_le_add (Gauge.mono_left _ (Submodule.span_le.2 (sub.trans lat_subset))) ENNReal.ofReal_coe_nnreal.le)), fun ξ i => ?_⟩
  obtain ⟨x, lim, sum⟩ := each ξ i
  refine ⟨_, fun j => LatticeTranslates.spanned_keeps (F := X.self.wide) (Model.Over.wideSec_mono ?_ (wide_slopes T p θ0 (lim j))), sum⟩
  rw [← eq, add_assoc, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ]
  refine add_le_add (smul_le_smul_of_nonneg_right (Nat.le_ceil _) fun _ => cube_nonneg R.B₀.toFibration _) (le_trans (smul_le_smul_of_nonneg_right ?_ (cube_nonneg R.ready.B.toFibration)) ((inv_smul_le_iff_of_pos r0).2 under))
  grw [small.2]; exact le_of_eq (by field_simp)

set_option maxHeartbeats 800000 in
theorem frequently_isOld [NeZero d] [NeZero d₀] [Nonempty P₀] [DecidableEq ι] {J : Type} [Finite J] {A : J → P₀ → ℝ} {τ : J → ℝ} {M} (cv : IsConvex H) (ray : IsConvex M) (large : IsLarge M)
    (each : ∀ j, IsConvex (A j) ∧ 0 ≤ A j ∧ 0 ≤ τ j ∧ R.along.up 0 (τ j) ∈ R.map.base.cone) : ∃ᶠ s : ℝ in atTop,
      ∀ j, IsOld H (R.B₀.Z ∘ R.along.fst) (T.flowed p) (R.along.up (A j + s • M) (τ j)) (((t : ℝ) • (A j + s • M)) ∘ R.along.fst) (R.along.up 0 (τ j)) := by
  have t0 : (0 : ℝ) < t := mod_cast p; have contactTransfer := R.seed.contactTransfer _ T.same; have low := R.along.lowering R.seed₀ (True.Fibred.square R.amalgam)
  obtain ⟨a, thick⟩ := eventually_atTop.1 ((tendsto_id.const_mul_atTop t0).eventually (Subquotient₃.eventually_thick R.along R.seed₀ _ contactTransfer low large))
  have few := (Set.countable_iUnion fun j => R.along.countable_not_full (R.along.agree R.seed₀ _) low contactTransfer T.kernel.free large ((t : ℝ) • A j)).preimage (mul_right_injective₀ t0.ne')
  refine frequently_atTop.2 fun b => ?_
  obtain ⟨s, good, late⟩ := (few.dense_compl ℝ).exists_ge (max b (max a 0))
  rw [max_le_iff, max_le_iff] at late
  refine ⟨s, late.1, fun j => ?_⟩
  obtain ⟨convex, pos, τ0, lines⟩ := each j
  have old := Boxes.isConvex_smul (Boxes.isConvex_add₂ convex (Boxes.isConvex_smul ray s late.2.2)) t t0.le
  have eq : (t : ℝ) • (A j + s • M) = (t : ℝ) • A j + (t * s) • M := by module
  have full : R.along.IsFull R.pairing ((t : ℝ) • (A j + s • M)) := not_not.1 fun no => good (Set.mem_iUnion.2 ⟨j, by rw [eq] at old no; exact ⟨old, no⟩⟩)
  have le := Gauge.mono_left Rk (Y := ⊥) (R.along.link.gen_le R.pairing ((t : ℝ) • (A j + s • M)))
  exact ⟨by ext; simp [Lined.up]; ring, R.along.link.convex old, lines,
    (rank_mono (le_of_eq (by ext; simp [Lined.up]; ring))).trans ((full (t * τ j) (by positivity)).trans_le le),
    ((thick s late.2.1).pos.trans_le ((rank_mono ((le_add_of_nonneg_left (smul_nonneg t0.le pos)).trans eq.ge)).trans le)).ne', hasSlopes T p old cv⟩

end FormsAsCovers.Summit.Far.Second
