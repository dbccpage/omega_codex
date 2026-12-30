import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.Volumes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.LayerAnnihilation
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.TorsionFree
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.Main
import Gln.GaussianModel.AllRanks.Volume.Hull

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open Grand hiding twist_eq twist_twist
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Set FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Diagonal.Square
open QuaternionForms hiding red ulim len
open Grand.Variety (late ev od tens Consts Serves)
open FormsAsCovers.Blur.True (Tower real)
open scoped ENNReal Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

structure Measured (S : Square L n) where
  K : Type
  [field : OpField K]
  [consts : Consts K S.F]
  [serves : Serves K S.F]
  [dim : NeZero S.d]
  X : Tower K S.F late (Fin 2) S.d
  models : S.Models X
  flows : Blur.Flows.HasFlows S X
  volumes : Blur.Long.HasVolumes X
  roots : S.HasRoots
  grows : S.Grows
  scalars : S.HasScalars
  swaps : S.HasSwaps
  fibre : Fibre (affine roots)
  agrees : fibre.Agrees

attribute [instance] Measured.field Measured.consts Measured.serves

namespace Measured

variable {S : Square L n} (W : Measured S) {Y Z : Set S.R} {f : S.R} {D : ℝ × ℝ} {E t T b r : ℝ} {k : ℕ}

local notation "S'" => affine (Measured.roots W)

theorem raise (m : f ∈ (S').sec D) {E} (l : D ≤ E) : f ∈ (S').sec E := by
  simpa [theta] using (S').mul_mem m (IsDenom.theta (S := S') (sub_nonneg.2 l)).mem

theorem root_poly (ne : k ≠ 0) (W : Measured S) : UltraPower.map late (S.root k) f ∈ S.poly ↔ f ∈ S.poly := by
  have := W.dim
  obtain ⟨ψ, e, -, l⟩ := W.flows.inv ne
  exact ⟨fun m => OpHom.injective _ (Blur.Flows.HasFlows.cancel e (UltraPower.map late (S.root k) f)) ▸ l.poly m, (S.lifts_root ne).poly⟩

theorem root_twist (W : Measured S) (ne : k ≠ 0) (f) : UltraPower.map late (S.root k) (S.twist ((k : ℝ) • D) f) = S.twist D (UltraPower.map late (S.root k) f) := by
  simp [twist_eq, W.roots ne, ne]

theorem root_sec (ne : k ≠ 0) : UltraPower.map late (S.root k) f ∈ (S').sec D ↔ f ∈ (S').sec ((k : ℝ) • D) := by
  have := W.dim
  refine (mem_affine W.roots).trans (.trans ?_ (mem_affine W.roots).symm)
  rw [← W.root_twist ne, W.flows.sec, W.flows.sec, W.root_poly ne, Blur.Flows.degrees.map_smul]
  exact and_congr_left' (W.flows.flow.mem ne)

theorem eventually_mul {g} (a : ∀ᶠ T in atTop, f ∈ (S').sec (E, T)) (b : ∀ᶠ T in atTop, g ∈ (S').sec (t, T)) : ∀ᶠ T in atTop, f * g ∈ (S').sec (E + t, T) :=
  let ⟨T, a, b⟩ := (a.and b).exists; (eventually_ge_atTop (T + T)).mono fun _ l => W.raise ((S').mul_mem a b) ⟨le_rfl, l⟩

def fractions : Subring S.R := .closure {f | ∃ D, ∃ σ : S.R, σ ∈ (S').sec D ∧ f ∈ S.poly ∧ (f = σ ∨ f * σ = 1)}

theorem fractions_le : W.fractions ≤ S.poly := Subring.closure_le.2 fun _ ⟨_, _, _, m, _⟩ => m

theorem mem_fractions (m : f ∈ (S').sec D) : f ∈ W.fractions := Subring.subset_closure ⟨D, f, m, (S').poly_mem m, .inl rfl⟩

theorem twist_mem (m : f ∈ S.sec D) : S.twist (-D) f ∈ (S').sec D := (mem_affine W.roots).2 (by rwa [twist_twist, add_neg_cancel, twist_zero])

theorem map_fractions (φ : S.R →+* S.R) (p : ∀ f ∈ S.poly, φ f ∈ S.poly) (s : ∀ D, ∀ f : S.R, f ∈ (S').sec D → ∃ D, φ f ∈ (S').sec D) : W.fractions ≤ W.fractions.comap φ :=
  Subring.closure_le.2 fun f ⟨D, σ, m, k, e⟩ => let ⟨D, m⟩ := s D σ m; Subring.subset_closure ⟨D, φ σ, m, p f k, e.imp (congrArg φ) (map_mul_eq_one φ)⟩

theorem root_fractions (ne : k ≠ 0) : UltraPower.map late (S.root k) f ∈ W.fractions ↔ f ∈ W.fractions := by
  have := W.dim
  obtain ⟨ψ, e, -, l⟩ := W.flows.inv ne
  have back (f : S.R) : UltraPower.map late (S.root k) (UltraPower.map late ψ f) = f := Blur.Flows.HasFlows.cancel e f
  refine ⟨fun m => OpHom.injective _ (back (UltraPower.map late (S.root k) f)) ▸ W.map_fractions (UltraPower.map late ψ).toRingHom (fun _ => l.poly) (fun D g m => ?_) m,
    fun m => W.map_fractions (UltraPower.map late (S.root k)).toRingHom (fun _ => (W.root_poly ne).2) (fun D g m => ⟨(k : ℝ)⁻¹ • D, (W.root_sec ne).2 ?_⟩) m⟩
  · exact ⟨_, (W.root_sec (D := D) ne).1 (Set.mem_of_eq_of_mem (back g) m)⟩
  · rwa [smul_inv_smul₀ (by positivity)]

abbrev room : Room S.R where
  root k := UltraPower.map late (S.root k)
  onto := have := W.dim; W.flows.flow.onto
  sec.of t := ⟨⟨⟨{f | ∀ᶠ T in atTop, f ∈ (S').sec (t, T)}, fun a b => (Eventually.and a b).mono fun _ h => add_mem h.1 h.2⟩, .of_forall fun _ => zero_mem _⟩,
    fun a => Eventually.mono a fun _ => neg_mem⟩
  sec.one p := (eventually_ge_atTop 0).mono fun _ q => W.raise (S').one_mem ⟨p, q⟩
  sec.mul a b := W.eventually_mul (Eventually.mono a fun _ m => move_mem (S := S') m _) (Eventually.mono b fun _ m => move_mem (S := S') m _)
  mul_sec := W.eventually_mul
  sec.copy γ _ _ m := Eventually.mono m fun _ => (S').copy_mem γ
  sec.flow {k t f} ne := (eventually_congr (.of_forall fun _ => W.root_sec ne)).trans
    (Filter.ext_iff.1 (OrderIso.mulLeft₀ (k : ℝ) (by positivity)).map_atTop {T | f ∈ (S').sec (k * t, T)})
  poly := W.fractions
  poly_mem m := (Eventually.exists m).elim fun _ => W.mem_fractions
  copy_poly γ _ m := W.map_fractions (MulSemiringAction.toRingHom 𝔖 _ γ) (fun _ => Pair.copy_poly γ) (fun D _ m => ⟨D, (S').copy_mem γ m⟩) m
  root_poly ne := W.root_fractions ne
  swaps γ Z := let ⟨c, a, c', b, h⟩ := W.swaps.affine W.roots γ Z
    ⟨c, (eventually_ge_atTop 0).mono fun _ q => W.raise a ⟨le_rfl, q⟩, c', (eventually_ge_atTop 0).mono fun _ q => W.raise b ⟨le_rfl, q⟩, h⟩
  Λ := W.fibre.Λ
  G := W.fibre.G
  Amb := W.fibre.Amb
  left := W.fibre.left
  comm := W.fibre.comm
  Γ := W.fibre.Γ
  smul_mem m := (Eventually.exists m).elim fun _ => W.fibre.smul_mem
  d := S.d
  dim := W.dim.out
  vol := S.vol
  vol_pos := S.vol_pos
  len_eq := W.fibre.len_eq

theorem isDen {τ} (m : f ∈ W.room.sec E) (p : τ ∈ S.poly) (e : τ * f = 1) : W.room.IsDen f :=
  let ⟨_, m⟩ := Eventually.exists m; ⟨τ, Subring.subset_closure ⟨_, f, m, p, .inr e⟩, e⟩

theorem eventually_subset (f : Z.Finite) (z : Z ⊆ W.room.sec E) : ∀ᶠ T in atTop, Z ⊆ (S').sec (E, T) := f.eventually_all.2 z

theorem subset_sec (z : Z ⊆ (S').sec D) : Z ⊆ W.room.sec D.1 := fun _ m => (eventually_ge_atTop D.2).mono fun _ l => W.raise (z m) ⟨le_rfl, l⟩

theorem tendsto_size (z : Z ⊆ (S').sec D) (t) : Tendsto (fun b => S.size Z (t, b) / b ^ S.d) atTop (𝓝 (W.room.size Z t)) :=
  (Fibre.Agrees.size W.agrees (Grows.affine W.roots W.grows) z t).congr fun _ => congrArg (· / _) (affine_size W.roots Z)

theorem size_mem (f : Z.Finite) (z : Z ⊆ (S').sec D) (p : 0 ≤ D.2) (q : 0 < b) : S.size Z (t, b) ∈ Icc (W.room.size Z t * b ^ S.d) (W.room.size Z t * (D.2 + b) ^ S.d) := by
  have := f.fintype
  have grow {b c} (x : 0 < b) (y : 0 < c) : S.size Z (t, -D.2 + b) / b ^ S.d ≤ S.size Z (t, c) / c ^ S.d := by
    have := Grows.affine W.roots W.grows (f := fun j : Z => j.1) (t + D.1) (z ·.2) (fun _ => le_rfl) x y
    rw [← affine_size W.roots, ← affine_size W.roots, Square.size, Square.size, iSup_subtype', iSup_subtype']
    convert this <;> simp [neg_add_eq_sub]
  exact ⟨(le_div_iff₀ (by positivity)).1 (le_of_tendsto (tendsto_shift (W.tendsto_size z t) _) ((eventually_gt_atTop 0).mono fun _ x => grow x q)),
    (div_le_iff₀ (by positivity)).1 (ge_of_tendsto (W.tendsto_size z t) ((eventually_gt_atTop 0).mono fun _ x => by simpa using grow (b := D.2 + b) (by positivity) x))⟩

theorem scale (ne : k ≠ 0) (z : Z ⊆ W.room.sec E) (t) : W.room.size Z (k * t) = k ^ S.d * W.room.size (W.room.root k '' Z) t := by
  have := W.dim
  have p : (0 : ℝ) < k := by positivity
  have one (Y) (l : Y ⊆ Z) (f : Y.Finite) : W.room.size Y (k * t) = k ^ S.d * W.room.size (W.room.root k '' Y) t := by
    obtain ⟨T, y⟩ := (W.eventually_subset f (l.trans z)).exists
    rw [← smul_inv_smul₀ p.ne' (E, T)] at y
    refine tendsto_nhds_unique ((W.tendsto_size y _).comp (tendsto_id.const_mul_atTop p))
      (((W.tendsto_size (image_subset_iff.2 fun _ m => (W.root_sec ne).2 (y m)) t).const_mul _).congr fun b => ?_)
    have := W.flows.flow.size (M := S.twist _ '' Y) ne ⟨_, image_subset_iff.2 fun _ m => (W.flows.sec.1 ((mem_affine W.roots).1 (y m))).1⟩ (Blur.Flows.degrees (t, b))
    rw [← Blur.Flows.degrees.map_smul, ← W.flows.size_eq, ← W.flows.size_eq, image_comm (f := W.flows.flow.root k) (W.root_twist ne), size_twist, size_twist] at this
    simp only [Function.comp, id, show S.size Y (k * t, k * b) = _ from this, Fintype.card_fin, pow_mul, mul_pow]; field_simp
  have z' := (W.room.sec.image (t := E / k) ne).2 (z.trans (W.room.sec.mono (mul_div_cancel₀ _ p.ne').ge))
  refine le_antisymm (W.room.size_le z fun Y l f => by grw [one Y l f, W.room.size_mono z' (image_mono l)]) ((le_div_iff₀' (by positivity)).1 (W.room.size_le z' fun Y l f => ?_))
  obtain ⟨Y, sub, fin, rfl⟩ := f.exists_subset_finite_image_eq l
  rw [le_div_iff₀' (by positivity), ← one Y sub fin]; exact W.room.size_mono z sub

theorem small (m : f ∈ W.room.sec E) (p : 0 ≤ E) (q : 0 < t) : W.room.size {f} t ≤ ‖f‖ * W.room.len (E + t) := by
  have := W.dim; have := S.vol_pos
  obtain ⟨T, m, pT⟩ := (Eventually.and m (eventually_ge_atTop 0)).exists
  obtain ⟨g, ker, rank⟩ := Volume.exists_cokernel f
  refine le_of_tendsto_of_tendsto (W.tendsto_size (singleton_subset_iff.2 m) t) (tendsto_shift (d := S.d) (f := fun b => ‖f‖ * W.room.len (E + t) * b ^ S.d)
    (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun _ z => by simp [z])) T) ((eventually_gt_atTop 0).mono fun b z =>
      div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_) (by positivity))
  have sum := (S.G.map_add_ker (S.act g) (S.Γ (E + t, T + b))).trans (S.len_eq (by positivity) (by positivity))
  rw [iSup_singleton, ← len_theta (E, T), Submodule.map_bot, ← im_twist]
  refine (S.G.mono_left (le_inf (im_le ((mem_affine W.roots).1 m) _) ?_)).trans ((ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top
    (sum.le.trans' (add_le_add_left (W.models.solves.rank g (by positivity) (by positivity)) _))).trans_eq ?_)
  · rintro _ ⟨_, -, rfl⟩; simp [← mul_smul, (ker f).2 dvd_rfl]
  · rw [← ENNReal.ofReal_sub _ (by positivity), rank, mul_pow]; congr 1; dsimp only [Room.len]; ring

theorem tendsto_gap (m : f ∈ W.room.sec E) {E'} (fin : Z.Finite) (z : Z ⊆ W.room.sec E') (t T) : Tendsto
    (fun b => (S.G ((S').im f (t, b)) (⨆ j : Z, (S').im j.1 (T, b))).toReal / b ^ S.d) atTop (𝓝 (W.room.G (W.room.mul {f} t) (W.room.mul Z T)).toReal) := by
  classical
  obtain ⟨w, m, z⟩ := (Eventually.and m (W.eventually_subset fin z)).exists
  obtain ⟨U, x, y⟩ := exists_ge_ge (E + t) (E' + T)
  have lim := tendsto_shift (Fibre.Agrees.tendsto W.agrees (X := {((U - t, w), f)}) (Y := fin.toFinset.image ((U - T, w), ·)) U
    (fun _ k => Finset.mem_singleton.1 k ▸ W.raise m ⟨le_sub_iff_add_le.2 x, le_rfl⟩) (Finset.forall_mem_image.2 fun _ m => W.raise (z (by simpa using m)) ⟨le_sub_iff_add_le.2 y, le_rfl⟩)) w
  simp only [Finset.iSup_singleton, Finset.iSup_finset_image, Prod.mk_sub_mk, sub_sub_cancel, add_sub_cancel_left, Finite.mem_toFinset] at lim
  rw [iSup_subtype'] at lim
  rw [Room.mul_single, Room.mul, iSup_subtype']
  exact lim.congr fun _ => by rw [iSup_subtype']

theorem eventually_le (m : f ∈ W.room.sec E) {E'} (fin : Z.Finite) (z : Z ⊆ W.room.sec E') (l : W.room.G (W.room.mul {f} t) (W.room.mul Z T) < .ofReal r) :
    ∀ᶠ b in atTop, S.G ((S').im f (t, b)) (⨆ j : Z, (S').im j.1 (T, b)) ≤ .ofReal (r * b ^ S.d) := by
  obtain ⟨w, k⟩ := Eventually.exists m
  filter_upwards [(W.tendsto_gap m fin z t T).eventually_le_const (ENNReal.toReal_lt_of_lt_ofReal l), eventually_gt_atTop 0] with b le p
  have top : S.G ((S').im f (t, b)) (⨆ j : Z, (S').im j.1 (T, b)) ≠ ∞ := ne_top (S := S') (im_le (S := S') k (t, b))
  exact (ENNReal.ofReal_toReal top).ge.trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pow_pos p _)).1 le))

theorem solve (fin : Z.Finite) (z : Z ⊆ W.room.sec E) (p : 0 < t) (l : W.room.G (W.room.Γ t) (W.room.mul Z T) < .ofReal (r * W.room.len t)) :
    ∃ τ ∈ W.room.sec t, τ ∈ W.room.span Z ∧ 1 - r < ‖τ‖ := by
  have := W.dim; have := fin.fintype; have := S.vol_pos
  obtain ⟨x, q, l, k⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  rw [← W.room.mul_one] at l
  obtain ⟨b, l, pos⟩ := ((W.eventually_le (W.room.sec.one le_rfl) fin z l).and (eventually_gt_atTop 0)).exists
  obtain ⟨τ, m, big, c, mc, e⟩ := (W.models.solves.affine W.roots).solve (x := 1) (g := fun j : Z => j.1) (D := fun _ => (T, b)) (r := x / W.room.len t) p pos (by positivity)
    (l.trans_eq (congrArg _ (by dsimp only [Room.len]; rw [mul_pow]; field_simp)))
  rw [one_mul] at e
  exact ⟨τ, W.subset_sec (D := (t, b)) le_rfl m, e ▸ sum_mem fun j _ => W.room.mul_mem (Submodule.subset_span j.2) (W.mem_fractions (mc j)),
    big.trans_lt' (sub_lt_sub_left ((div_lt_iff₀ (by positivity)).2 (ENNReal.ofReal_lt_ofReal_iff'.1 k).1) _)⟩

theorem real_pair (a b : ℚ) : ![(a : ℝ), b] = real ![a, b] := by ext j; fin_cases j <;> rfl

set_option maxHeartbeats 400000 in
theorem flat {E' s} (m : f ∈ W.room.sec E) (fin : Z.Finite) (z : Z ⊆ W.room.sec E') (p : 0 < t) (q : 0 < s) (l : W.room.G (W.room.mul {f} t) (W.room.mul Z T) < .ofReal r) :
    W.room.len t - r ≤ W.room.size {z | z ∈ W.room.sec t ∧ f * z ∈ W.room.span Z} s := le_of_forall_lt_imp_le_of_dense fun c lt => by
  have := W.dim; have := fin.fintype
  obtain ⟨u, lu, near⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 <| nhdsWithin_le_nhds <|
    (eventually_gt_nhds p).and ((Continuous.tendsto (f := fun t => S.vol * t ^ S.d - r) (by fun_prop) t).eventually_const_lt lt)
  obtain ⟨a, ma⟩ := exists_rat_btwn (mem_Iio.1 lu)
  obtain ⟨pa, lt⟩ := near ma
  obtain ⟨b, le, pb⟩ := ((tendsto_ratCast_atTop_iff.2 tendsto_id).eventually ((W.eventually_le m fin z (l.trans_le'
    (W.room.G.mono_left (W.room.mul_mono le_rfl ma.2.le)))).and (eventually_gt_atTop 0))).exists
  obtain ⟨ε, pos, thin, small⟩ := ((eventually_le_nhds q).and ((Continuous.tendsto (f := fun ε => c * (b + ε) ^ S.d) (by fun_prop) 0).eventually_lt
    (Continuous.tendsto (f := fun ε => (1 - ε) * (S.vol * (a * b) ^ S.d) - r * b ^ S.d) (by fun_prop) 0)
      (by simpa [mul_pow, sub_mul, mul_assoc] using mul_lt_mul_of_pos_right lt (pow_pos pb S.d)))).exists_gt
  simp only [affine_im, id] at le pb
  rw [W.models.len_one, real_pair] at le
  obtain ⟨k, δ, τ, pδ, lδ, sol, big⟩ := exists_flat W.X (a := ![a, b]) (Fin.forall_fin_two.2 ⟨Rat.cast_pos.1 pa, Rat.cast_pos.1 pb⟩)
    (mul_nonneg (ENNReal.ofReal_pos.1 l.pos).le (by positivity)) le pos
  have sec (j) : τ j ∈ S.sec (a, b) := W.models.mem (real_pair a b ▸ (sol j).1)
  have sub : S.twist (-((a : ℝ), (b : ℝ))) '' range τ ⊆ (S').sec (a, b) := image_subset_iff.2 (range_subset_iff.2 fun j =>
    (mem_affine W.roots).2 (by rw [twist_twist, add_neg_cancel, twist_zero]; exact sec j))
  have finite := (finite_range τ).image (S.twist (-((a : ℝ), (b : ℝ))))
  have size := (W.size_mem (t := δ) finite sub pb.le (Rat.cast_pos.2 pδ)).2
  rw [size_twist, W.flows.size_eq, Blur.Flows.size_range, show Blur.Flows.degrees (δ, δ) = real (Function.const _ δ) by ext j; fin_cases j <;> rfl] at size
  rw [← real_pair, W.models.len' pa pb, ENNReal.ofReal_le_iff_le_toReal (Rk_ne_top (W.X.fg_image ..) _)] at big
  obtain ⟨γ, e⟩ := Variety.exists_move_on TestsBoundedBy.even (fin.insert f).countable
  refine (le_of_mul_le_mul_right (small.le.trans (big.trans (size.trans (mul_le_mul_of_nonneg_left (by dsimp; gcongr) W.room.size_nonneg)))) (by positivity)).trans ?_
  rw [← W.room.size_move (γ⁻¹ : 𝔖) finite]
  refine ENNReal.toReal_mono (W.room.ne_top (W.room.mul_le (fun _ => And.left) _)) (W.room.G.mono_left (W.room.mul_mono ?_ (lδ.trans thin)))
  rintro _ ⟨_, m, rfl⟩
  refine ⟨W.room.sec.moved _ (W.room.sec.mono ma.2.le (W.subset_sec sub m)), ?_⟩
  obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := m
  obtain ⟨c, mc, eq⟩ := (sol j).2
  replace e {x} (m : x ∈ insert f Z) (D) : γ⁻¹ • ev (S.twist D x) = S.twist D x := by
    rw [inv_smul_eq_iff, smul_twist, ← e x m, twist_eq, map_mul]; exact congrArg (· * _) (smul_theta _)
  replace eq := congrArg (γ⁻¹ • ·) eq
  simp only [smul_mul', Finset.smul_sum, e (.inl rfl), fun j : Z => e (.inr j.2), twist_mul] at eq
  rw [move_perm, smul_twist, mul_twist, eq]
  exact sum_mem fun j _ => mul_twist (f := j.1) ▸ W.room.mul_mem (Submodule.subset_span j.2) (W.mem_fractions (W.twist_mem (S.copy_mem γ⁻¹ (W.models.mem (mc j)))))

theorem twist_tens (D E Y Z) : tens (S.twist D '' Y) (S.twist E '' Z) = S.twist (E + D) '' tens Y Z := by
  have e (J D) (f : S.R) : moveHom J (S.twist D f) = S.twist D (moveHom J f) := (map_mul ..).trans (congrArg (· * _) (smul_theta _))
  rw [tens, image_comm (f := ev) (g' := S.twist D) (f' := ev) (e _ D), image_comm (f := od) (g' := S.twist E) (f' := od) (e _ E), twist_image_mul, tens]

theorem twist_pow (D Z) (k : ℕ) : pow (S.twist D '' Z) k = S.twist ((k : ℝ) • D) '' pow Z k := by
  induction k <;> simp [pow, twist_tens, add_smul, singleton_one, *]

theorem tens_subset {a b : ℕ} (y : Y ⊆ (S').sec ((a : ℝ) • D)) (z : Z ⊆ (S').sec ((b : ℝ) • D)) : tens Y Z ⊆ (S').sec ((↑(b + a) : ℝ) • D) := by
  rw [Nat.cast_add, add_comm, add_smul]
  exact Variety.tens_subset.2 fun f i g j => (S').mul_mem (s := ev f) (s' := od g) (move_mem (S := S') (y i) _) (move_mem (S := S') (z j) _)

theorem pow_subset (z : Z ⊆ (S').sec D) : ∀ k : ℕ, pow Z k ⊆ (S').sec ((k : ℝ) • D)
  | 0 => by rw [Nat.cast_zero, zero_smul]; rintro _ rfl; exact (S').one_mem
  | k + 1 => W.tens_subset (by rwa [Nat.cast_one, one_smul]) (pow_subset z k)

theorem exists_limit : ∃ C > 0, ∀ ⦃N : Set S.R⦄ ⦃D⦄ ⦃s b : ℚ⦄, N.Finite → N ⊆ (S').sec D → (∃ u ∈ N, IsUnit u) → 0 ≤ D → 0 < s → 0 < b →
    ∃ v, Limit (fun Z c => S.size Z (c * s, c * b) / c ^ (S.d * 2) / b ^ S.d) C (S.vol * ((D.1 + s) * (D.2 + b)) ^ S.d / b ^ S.d) (fun m => (S').sec ((m : ℝ) • D)) N v := by
  have := W.dim
  refine (Layers.exists_limit W.volumes).imp fun C h => ⟨h.1, fun N D s b f sub ⟨u, m, unit⟩ pD ps pb => ?_⟩
  have sec {Z : Set S.R} {D} (z : Z ⊆ (S').sec D) : S.twist D '' Z ⊆ W.X.𝒜 (Blur.Flows.degrees D) := image_subset_iff.2 fun _ m => (W.flows.sec.1 ((mem_affine W.roots).1 (z m))).1
  obtain ⟨v, h⟩ := h.2 (N := S.twist D '' N) (D := Blur.Flows.degrees D) (t := ![s, b]) ⟨f.image _, ⟨_, mem_image_of_mem _ m,
    (IsUnit.of_mul_eq_one (S.theta (-D)) (by simp [theta_mul])).mul unit⟩, _, sec sub⟩ (Fin.forall_fin_two.2 ⟨ps, pb⟩)
  have size (D Z c) : scaled W.X ![s, b] (S.twist D '' Z) c = S.size Z (c * s, c * b) / c ^ (S.d * 2) := by
    rw [← size_twist (D := D) Z, W.flows.size_eq, scaled, ← real_pair]; simp [Blur.Flows.degrees]
  have z : (0 : ℝ) < b ^ S.d := by positivity
  rw [← real_pair, show Blur.Flows.degrees D + ![(s : ℝ), b] = ![D.1 + s, D.2 + b] by simp [Blur.Flows.degrees],
    W.models.len' (add_pos_of_nonneg_of_pos pD.1 (mod_cast ps)) (add_pos_of_nonneg_of_pos pD.2 (mod_cast pb))] at h
  refine ⟨v / b ^ S.d, fun ne => .div_const (by simpa only [twist_pow, size] using h.1 ne) _, fun a w lt => (h.2 a ((div_lt_iff₀ z).1 lt)).mono fun m h Y y f l up => ?_⟩
  replace h := h _ (Blur.Flows.degrees.map_smul .. ▸ sec y) (f.image _) (twist_pow (S := S) .. ▸ image_mono l) (up.mono fun k l => by rwa [twist_pow, size, ← div_le_iff₀ z])
  rw [twist_pow, twist_pow, twist_tens, size] at h
  grw [h, div_div_div_cancel_right₀ z.ne']; exact le_of_eq (by field_simp)

set_option maxHeartbeats 400000 in
theorem exists_generic : ∃ C > 0, ∀ ⦃N : Set S.R⦄ ⦃D⦄ ⦃s : ℚ⦄, N.Finite → N ⊆ (S').sec D → (∃ u ∈ N, IsUnit u) → 0 ≤ D → 0 < s →
    ∃ v, Limit (fun Z c => W.room.size Z (c * s) / c ^ S.d) C (W.room.len (D.1 + s)) (fun m => (S').sec ((m : ℝ) • D)) N v := by
  obtain ⟨C, pos, h⟩ := W.exists_limit
  refine ⟨C + 1, by positivity, fun N D s f sub unit ⟨(p : 0 ≤ D.1), (q : 0 ≤ D.2)⟩ ps => ?_⟩
  have := S.vol_pos
  choose v h using fun b : ℕ => h (b := b + 1) f sub unit ⟨p, q⟩ ps (by positivity)
  have lim : Tendsto (fun b : ℕ => W.room.len (D.1 + s) * (D.2 * (1 / (b + 1)) + 1) ^ S.d) atTop (𝓝 (W.room.len (D.1 + s))) := by
    simpa using (((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D.2).add_const 1).pow S.d).const_mul (W.room.len (D.1 + s))
  have top {c : ℕ} {Z : Set S.R} (ne : c ≠ 0) (z : Z ⊆ W.room.sec (c * D.1)) : W.room.size Z (c * s) / c ^ S.d ≤ W.room.len (D.1 + s) := by
    grw [Room.size_le_len z (by positivity), ← mul_add, Room.len, mul_pow]; exact le_of_eq (by dsimp only [Room.len]; field_simp)
  refine Limit.exists (l := W.room.len s) (u := W.room.len (D.1 + s)) h (lim.congr fun b => ?_) (fun η z => ?_) f (by simpa only [Nat.cast_one, one_smul])
    (W.pow_subset sub 0) W.tens_subset (fun m ne => ?_) (by positivity) (by positivity)
  · rw [mul_div_assoc, ← div_pow, Room.len, mul_assoc, ← mul_pow]; congr 2; push_cast; field_simp
  · filter_upwards [lim.eventually_le_const (lt_add_of_pos_right _ z)] with b l c ne Z z f
    obtain ⟨lo, hi⟩ := W.size_mem (t := c * s) (b := c * (b + 1)) f z (by dsimp; positivity) (by positivity)
    have e (x : ℝ) : W.room.size Z (c * s) * (c * (b + 1) * x) ^ S.d / c ^ (S.d * 2) / (b + 1) ^ S.d = W.room.size Z (c * s) / c ^ S.d * x ^ S.d := by
      simp only [mul_pow, pow_mul]; field_simp
    push_cast
    rw [abs_of_nonneg (by grw [← lo, ← mul_one (c * (b + 1) : ℝ), e]; simp)]
    grw [hi, show ((c : ℝ) • D).2 + c * (b + 1) = c * (b + 1) * (D.2 * (1 / (b + 1)) + 1) by dsimp; field_simp, e]
    nlinarith [top ne (W.subset_sec (D := (c : ℝ) • D) z), show 1 ≤ (D.2 * (1 / (b + 1)) + 1) ^ S.d from one_le_pow₀ (le_add_of_nonneg_left (by positivity))]
  · have z : pow (pow N m) 1 ⊆ W.room.sec (m * D.1) := by simpa only [Nat.cast_one, one_mul] using W.room.sec.pow (W.room.sec.pow (W.subset_sec sub) m) 1
    rw [one_mul]
    refine ⟨?_, top ne z⟩
    grw [← W.room.len_le_size z (by positivity) (pow_unit (pow_unit unit m) 1)]; exact le_of_eq (by simp only [Room.len, mul_pow]; field_simp)

theorem exists_volume : ∃ C > 0, ∀ ⦃X : Set S.R⦄ ⦃D : ℝ⦄ ⦃s : ℚ⦄, X.Finite → X ⊆ W.room.sec D → (∃ u ∈ X, IsUnit u) → 0 ≤ D → 0 < s → ∃ v, W.room.HasVolume C D s X v := by
  obtain ⟨C, pos, h⟩ := W.exists_generic
  refine ⟨C, pos, fun X D s f x u p q => W.room.exists_hasVolume f x W.scale fun B fin b => ?_⟩
  obtain ⟨T, sub, sub', z⟩ := ((W.eventually_subset f x).and ((W.eventually_subset fin b).and (eventually_ge_atTop 0))).exists
  obtain ⟨v, lim⟩ := h f sub u ⟨p, z⟩ q
  exact ⟨_, v, lim, fun m ne => union_subset (W.pow_subset sub m) fun g k => (W.root_sec (D := (D, T)) (f := g) ne).1 (sub' k)⟩

theorem rules : W.room.Rules where
  generate {a t} p q := by
    have := W.dim
    have flat : W.fibre.IsFlat := Fibre.Agrees.isFlat W.agrees (Grows.affine W.roots W.grows) (W.scalars.affine W.roots) (W.models.solves.affine W.roots)
    exact W.fibre.G.zero_trans (flat.generate (D := (a, 0)) ⟨p, le_rfl⟩ q) (W.fibre.G.eq_zero (W.fibre.mul_mono (fun _ m => W.subset_sec (D := (a, 0)) le_rfl m.1) le_rfl))
  scale t ne z := W.scale ne z t
  small := W.small
  flat := W.flat
  solve := W.solve
  volumes := W.exists_volume

end Measured

end FormsAsCovers.Summit.Diagonal.Layers
