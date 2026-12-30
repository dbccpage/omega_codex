import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.TrimmedRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.NarrowAnnihilator

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open Toric (points)
open scoped Pointwise

section
variable {K F : Type} [OpField K] [OpField F] [Consts K F] {A : Set F} {δ r : ℝ}

theorem emb_injective : Function.Injective (emb K F) :=
  (injective_iff_map_eq_zero _).2 fun a e => norm_eq_zero.1 ((norm_hom (emb K F).toRingHom a).symm.trans (norm_eq_zero.2 e))

variable {K' F' : Type} [OpField K'] [OpField F'] [Consts K' F']

theorem exists_restrict (φ : F →ₒ F') (h : ∀ a, φ (emb K F a) ∈ range (emb K' F')) : ∃ ψ : K →+* K', ∀ a, emb K' F' (ψ a) = φ (emb K F a) := by
  choose ψ e using h
  have inj := emb_injective (K := K') (F := F')
  exact ⟨.mk' ⟨⟨ψ, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩ fun _ _ => inj (by simp [e]), e⟩

theorem few_image_of_few (φ : F →ₒ F') (h : ∀ a, φ (emb K F a) ∈ range (emb K' F')) (k : HasFewFunctions K δ r A) : HasFewFunctions K' δ r (φ '' A) :=
  let ⟨ψ, e⟩ := exists_restrict φ h; k.map ψ φ.toRingHom (e · |>.symm)

theorem under_left_comm (A B C : Set F) : Under K 0 (tens A (tens B C)) (tens B (tens A C)) := let ⟨π, e⟩ := exists_left_comm F
  .of 1 π <| tens_subset.2 fun a i => tens_subset.2 fun b j c k => ⟨_, Submodule.subset_span (mul_mem_tens j (mul_mem_tens i k)), by simp [smul_mul', e, ev_left_comm]⟩

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (B : Fibration X) {D : P → ℝ} {γ ε : ℝ}

structure Flows where
  hom : ℚ → X.F →ₒ X.F
  inv {t} : 0 < t → ∀ a, hom t⁻¹ (hom t a) = a
  const {t} : 0 < t → ∀ a, hom t (emb X.k _ a) ∈ range (emb X.k X.F)
  small {t} : 0 < t → ∀ a, hom t (emb B.Ω _ a) ∈ range (emb B.Ω X.F)
  x {t} : 0 < t → ∀ m φ, hom t ((X.chart m).x φ) = (X.chart m).x (t • φ)
  systems {t : ℚ} : 0 < t → ∀ {D}, IsConvex D → Tendsto (hom t '' ·) (X.systems D) (X.systems ((t : ℝ) • D))

theorem eventually_one_sub_le_excess₂ {n} (z : 0 < n) (p : 0 < ε) : ∀ᶠ i in late, 1 - ε ≤ excess X.k (B.count n i) (B.pad n i) ∅ :=
  (eventually_one_sub_le_excess_pad B z p).mono fun i h => h.trans ((Change.same _ B.tower).excess _ (B.chart.variety.finite_pad ..) _ (B.count_pos z i)).ge

def monos (t : ℝ) (m : ℕ) : Set X.F := (X.chart B.stage).x '' {φ ∈ (X.chart B.stage).grid m | φ ∈ points (t • (X.chart B.stage).H)}

theorem finite_monos (t m) : (monos B t m).Finite := ((X.chart B.stage).finite_grid m _).image _

theorem tendsto_monos {t : ℚ} (p : 0 ≤ t) : Tendsto (monos B t) late (X.systems ((t : ℝ) • polar B)) := tendsto_systems.2 fun _ z => .of_forall fun m =>
  isSystem_scalars (n := B.stage) (Q := (t : ℝ) • (X.chart B.stage).H) ((X.chart B.stage).polytope.ratCast_smul p)
    ((X.chart B.stage).finite_grid m ((t : ℝ) • (X.chart B.stage).H)) (fun _ m => m.2) z

structure Germ (γ : ℝ) where
  A : ℕ → Set X.F
  κ : ℕ → ℕ
  pos : ∀ m, 0 < κ m
  finite (m) : (A m).Finite
  narrow : Tendsto A late (X.systems 0)
  rich : ∃ μ > 0, ∀ᶠ m in late, ¬HasFewFunctions B.Ω (1 - γ) (μ * κ m) (tens (monos B 1 m) (A m))
  row : (terms B pos).IsFinite X.k fun q => tens (tens (monos B 1 q.1) (A q.1)) (B.pad 1 q.2)

variable {B}

theorem Ray.exists_term (R : Ray B γ) (Φ : Flows B) (p : 0 < γ) (l : γ < 1) (cv : IsConvex D) : ∃ C : ℝ, ∃ μ > (0 : ℝ), ∀ ε > 0, ∃ S ⊆ points (X.chart B.stage).H, S.Finite ∧
    ∀ᶠ V in X.systems D, ∃ (A : _) (κ : ℕ), 0 < κ ∧ X.IsSystem ε 0 A ∧ ¬HasFewFunctions B.Ω (1 - 6 * γ) (μ * κ) (tens ((X.chart B.stage).x '' S) A) ∧
      ∀ᶠ i in late, HasFewFunctions X.k ε (C * (κ * B.chart.κ i)) (tens (tens V A) (B.pad 1 i)) := by
  have cZ : IsConvex B.Z := by simpa using B.isConvex_Z 1
  obtain ⟨⟨C₁, p₁, row⟩, C₂, p₂, absorbs⟩ := And.intro R.row (R.absorbs l cZ)
  obtain ⟨⟨⟨C₃, p₃, crude⟩, μ, μ0, net⟩, E, cE, shape⟩ := And.intro (And.intro (exists_few_tensor_of_not_few X) (R.exists_net p)) R.shapes
  have w0 : 0 < B.chart.variety.vol B.cube := B.vol_box
  refine ⟨8 * C₁ * C₂ * C₃ * X.vol (D + B.Z + X.first) / B.chart.variety.vol B.cube, μ, μ0, fun ε ε0 => ?_⟩
  obtain ⟨⟨η, η0, crude⟩, δ, δ0, narrow⟩ := And.intro (crude ε ε0) (exists_narrow X ε0)
  obtain ⟨T, T0, thin⟩ := ((eventually_gt_atTop 0).and (tendsto_inv_nat.eventually (eventually_narrow (X := X) cE δ0))).exists
  have z : (0 : ℚ) < T := mod_cast T0
  have z' := inv_pos.2 z
  have back (A) : Φ.hom T '' (Φ.hom (T : ℚ)⁻¹ '' A) = A := Function.LeftInverse.image_image (fun a => by simpa using Φ.inv z' a) A
  obtain ⟨β, β0, thin⟩ := (hasBasis_systems E).eventually_iff.1 ((Φ.systems z' cE).eventually (p := X.IsSystem δ 0) (by simpa using thin))
  obtain ⟨⟨S, sub, f, net⟩, W, w, tiles⟩ := And.intro (net T T0) (base_tiles B zero_le_one T0)
  simp only [Rat.cast_one, mul_one] at w tiles
  refine ⟨((T : ℚ)⁻¹ • ·) '' S, image_subset_iff.2 fun φ m G => ?_, f.image _, ?_⟩
  · simpa [Val.map_rat, inv_mul_le_iff₀ (Nat.cast_pos.2 T0 : (0 : ℝ) < T)] using sub m G
  have cT := Divisors.add_mem (Divisors.smul_mem T.cast_nonneg cv) (B.isConvex_Z T); have all := Divisors.add_mem (Divisors.add_mem cv cZ) X.isConvex_first
  replace row := (row cT η η0).weaken le_rfl <| mul_le_mul_of_nonneg_left ((Free.vol_mono X (Divisors.add_mem cT X.isConvex_first) (Divisors.smul_mem T.cast_nonneg all)
    (by rw [smul_add, smul_add]; exact add_le_add_right (le_smul_of_one_le_left X.first_nonneg (mod_cast T0)) _)).trans (Free.vol_smul X all T.cast_nonneg).le) p₁.le
  filter_upwards [(systems_tens (Φ.systems z cv) (tendsto_systems.2 fun ε p => .of_forall fun _ => w ε p)).eventually row, systems_finite D] with V row fV
  obtain ⟨m, row, net, shape⟩ := ((eventually_pair_iff_eventually_eventually.1 row).and (net.and (shape β β0))).exists
  obtain ⟨A, system, up, down⟩ := narrow (A := Φ.hom (T : ℚ)⁻¹ '' R.A m) <| let ⟨N, q, g, ann, a, b, e⟩ := shape
    ⟨_, _, _, ann.map (Φ.hom (T : ℚ)⁻¹).toRingHom, thin a, by simpa using thin b, by simp [← e, image_image]⟩
  have κ0 := R.pos m
  refine ⟨A, T ^ (d - B.e) * R.κ m, by positivity, system, fun h => net ?_, ?_⟩
  · have := few_image_of_few _ (Φ.small z) (h.of ((up.tens_left _).up (range_subset_iff.2 fun c => ⟨_, B.tower c⟩)))
    rw [image_tens, back] at this
    simpa only [image_image, Φ.x z, smul_inv_smul₀ z.ne', Nat.cast_mul, Nat.cast_pow] using this
  have lim := (Φ.systems z' (B.isConvex_Z T)).comp (B.tendsto_pad T)
  rw [Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (by positivity)] at lim
  obtain ⟨j, row, tiles, rich, absorbs⟩ := (row.and (tiles.and ((eventually_one_sub_le_excess₂ B T0 (ε := 8⁻¹) (by simp)).and (lim.eventually (absorbs η η0))))).exists
  have c0 := B.count_pos T0 j; have := B.chart.κ_pos j
  replace tiles : Under X.k 0 (B.pad T j) (tens W (B.pad 1 j)) := by simpa [basePad, Fibration.pad] using tiles
  replace row := few_image_of_few _ (Φ.const z') (row.of ((under_left_comm ..).left (((((tiles.tens_right _).left (.assoc' ..)).left
    ((Under.comm (B.finite_pad 1 j) shape.finite).tens_left W)).tens_left _).left (.assoc ..))))
  rw [image_tens, image_tens, Function.LeftInverse.image_image (Φ.inv z)] at row
  refine (absorbs (image_subset_iff.2 (image_subset_iff.2 fun a _ => Φ.small z' a))).mono fun i h => ?_
  have := B.chart.κ_pos i; have fin := finite_tens fV system.1
  refine ((crude (r := B.count T j / 4) (τ := 8 * C₂ * B.chart.κ i / B.count T j) ((B.finite_pad T j).image _) (B.finite_pad 1 i) fin (by positivity) (fun h => ?_)
    (row.of ((down.tens_left V).tens_left _)) h (by field_simp; norm_num)).of (.comm fin (B.finite_pad 1 i))).weaken le_rfl (le_of_eq ?_)
  · have := rich.trans ((back _ ▸ few_image_of_few _ (Φ.const z) h).excess_le c0)
    rw [div_right_comm, div_self c0.ne'] at this; norm_num at this
  rw [Fibration.count, ← pow_sub_mul_pow (T : ℝ) (exists_volume B).1]; push_cast; field_simp

theorem nonempty_germ {Q} (G : B.Grows Q) (Φ : Flows B) (p : 0 < γ) (l : γ ≤ 1) : Nonempty (Germ B γ) := by
  obtain ⟨⟨R⟩, D, N, c, -, lim, univ⟩ := And.intro (nonempty_ray (γ := γ / 6) G (by positivity) (by linarith)) (exists_universal X)
  have one : Tendsto (monos B 1) late (X.systems (polar B)) := by simpa using tendsto_monos B zero_le_one
  obtain ⟨C, μ, μ0, h⟩ := R.exists_term Φ (by positivity) (by linarith) (Divisors.add_mem c (isBig_chart X B.stage).1)
  have : Nonempty {A : Set X.F // A.Finite} := ⟨∅, finite_empty⟩
  obtain ⟨x, h⟩ := exists_saturate (p := fun k m (x : {A : Set X.F // A.Finite} × ℕ+) => X.IsSystem (1 / (k + 1)) 0 x.1 ∧
      ¬HasFewFunctions B.Ω (1 - γ) (μ * (x.2 : ℕ)) (tens (monos B 1 m) x.1) ∧
      ∀ᶠ i in late, HasFewFunctions X.k (1 / (k + 1)) (C * ((x.2 : ℕ) * B.chart.κ i)) (tens (tens (tens (N m) (monos B 1 m)) x.1) (B.pad 1 i))) fun n => by
    obtain ⟨S, sub, f, h⟩ := h _ (Nat.one_div_pos_of_nat (n := n))
    filter_upwards [(systems_tens lim one).eventually h, f.eventually_all.2 fun φ _ => (X.chart B.stage).mem_grid φ] with m ⟨A, κ, z, s, rich, few⟩ grid
    exact ⟨(⟨A, s.1⟩, ⟨κ, z⟩), fun k l => ⟨s.mono (by gcongr), fun h => rich ((h.of (.of_subset (tens_mono (image_mono fun φ m => ⟨grid φ m, by simpa using sub m⟩)
      le_rfl))).weaken (by linarith) le_rfl), few.mono fun _ h => h.weaken (by gcongr) le_rfl⟩⟩
  obtain ⟨_, -, dom⟩ := Terms.exists_dom (T := terms B (x · |>.2.pos)) (r := C)
    (.of_forall fun q => finite_tens (finite_tens (finite_monos B 1 q.1) (x q.1).1.2) (B.finite_pad 1 q.2)) fun δ z =>
      let ⟨k, l⟩ := exists_nat_one_div_lt (half_pos z)
      (univ _ (half_pos z)).mono fun V u => eventually_pair_iff_eventually_eventually.2 <| (u.and (h k)).mono fun m h => h.2.2.2.mono fun i few =>
        (few.under ((Under.assoc ..).left (((h.1.tens_right _).right (.assoc ..)).tens_right _))).weaken (by linarith) le_rfl
  exact ⟨(x · |>.1), _, (x · |>.2.pos), (x · |>.1.2), tendsto_systems.2 fun ε z => let ⟨k, l⟩ := exists_nat_one_div_lt z; (h k).mono fun _ h => h.1.mono l.le,
    ⟨μ, μ0, (h 0).mono fun _ h => h.2.1⟩, fun _ c => ⟨_, dom c⟩⟩

end FormsAsCovers.Summit.Far.Regular
