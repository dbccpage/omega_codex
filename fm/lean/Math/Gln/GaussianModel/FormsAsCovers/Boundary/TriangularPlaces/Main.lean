import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.InductionStep
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.FramesOverField
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.AdelicInvariance
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Halves

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology
open scoped Matrix
open GaussianFoundations.Ideles (Adele)
open RamanujanBound.Cusp (GA)
open Grand.Limit (Divisors)
variable {n k j : ℕ} {P : Type} {O O' Q : Set (Fin n → 𝔸)} {l : Multiset (P → ℝ)} {S : Support P n} {w : ℝ} {c : P → Chain n}

section Move
variable {c₀ c' : P → Chain n} {g : GL (Fin n) 𝔸} {pos : 0 < w} (e : ∀ p, (c' p).fwd.1 = (c₀ p).fwd.1.move g pos) (whole : ∀ p, Whole (c' p)) (π : Probe c) {b u : P → ℝ}
include e whole

theorem Probe.clean (o : IsOpen O) (m : 0 ∈ O) (tiny : ∀ {u}, Tiny c₀ u → Small c u)
    (h : ∀ φ : Test (Fin n) ℝ, tsupport φ ⊆ O \ {0} → Small c fun p => (c₀ p).upto (b p) φ) : (π.run whole).Clean b ((g⁻¹.1 *ᵥ ·) ⁻¹' O) where
  isOpen := o.preimage (continuous_mulVec _)
  zero := by simpa
  anomaly {N} z := π.not_big <| ((tiny (u := fun p => (c₀ p).anomaly N) ⟨N, z, 1 + Real.log N, fun p => by
      have := (c₀ p).z_nonneg; have := (c₀ p).fibreWeight_nonneg N; have := Real.log_natCast_nonneg N
      simp only [anomaly_nat _ z, fibre, abs_le]; constructor <;> nlinarith⟩).smul w).abs.congr fun p => congrArg abs <| by
    have q : (N : ℚ) ≠ 0 := mod_cast z
    have a := upto_move (φ := shrink N (standardBump n) - standardBump n) (e p) (by simp [shrink_apply q]) 0
    have d {s t} (l : s ≤ t) := Radii.integral_move (S := (c₀ p).fwd.1) g pos (standardBump n) s t
    have s : (c' p).fwd.scale = (c₀ p).fwd.scale := by rw [e]; rfl
    rw [smul_sub, show g⁻¹ • shrink N (standardBump n) = shrink N (g⁻¹ • standardBump n) by ext; simp only [Test.act_apply, shrink_apply q, Matrix.mulVec_smul]] at a
    simp only [map_sub, upto_shrink _ q, Test.act_apply, Matrix.mulVec_zero, isPositiveDefiniteBump_box_one.zero, s] at a
    obtain l | l := le_total 0 ((c₀ p).fwd.scale N 0) <;> have d := d l <;> rw [← e, ← upto_sub _ l, ← upto_sub _ l] at d <;> simp <;> linarith
  small {φ} s := π.not_big <| ((h (g⁻¹ • φ) fun x m => by
      have := s (tsupport_comp_subset_preimage φ (continuous_mulVec g⁻¹⁻¹.1) m)
      exact ⟨by simpa using this.1, fun z => this.2 (by rw [mem_singleton_iff.1 z]; simp)⟩).smul w).congr fun p =>
    (upto_move (e p) (image_eq_zero_of_notMem_tsupport fun m => (s m).2 rfl) _).symm

theorem Probe.big {φ : Test (Fin n) ℝ} {a : GL (Fin n) 𝔸} (s : Small c fun p => (c₀ p).upto (b p) (a • φ) - u p) (z : φ 0 = 0) (h : π.Big u) :
    π.Big fun p => (c' p).upto (b p) ((g * a) • φ) :=
  ((Run.Big.sub (R := π.run whole) h (π.not_big s.neg)).const_mul pos).of_le fun p => by rw [upto_move (e p) (by simpa), mul_smul, inv_smul_smul]; simp

end Move

variable [HasField n]

local instance instNontrivialAdeleFld : Nontrivial (Adele (Fld n)) := (adeleCoordEquiv n).surjective.nontrivial

structure Cuts (c : P → Chain n) (w : ℝ) (O O' Q : Set (Fin n → 𝔸)) : Prop where
  isOpen : IsOpen O ∧ IsOpen O'
  zero : 0 ∈ O ∧ 0 ∈ O' ∧ 0 ∉ Q
  compact : IsCompact Q
  subset : Q ⊆ box (2 * w) 6⁻¹
  first (φ : Test (Fin n) ℝ) : tsupport φ ⊆ O \ {0} → Small c (halves c w φ)
  late (φ : Test (Fin n) ℝ) : tsupport φ ⊆ O' \ {0} → Small c (mirrorHalf c w φ)
  dirty : ∃ U ∈ 𝓝 (0 : Fin n → 𝔸), IsCompact U ∧ ∃ C Z, Small c Z ∧ ∀ p b,
    ((c p).fieldMirror.fwd.green (cutRadius (c p).fieldMirror w) b).real U ≤ C * ((c p).fieldMirror.fwd.green (cutRadius (c p).fieldMirror w) b).real Q + Z p
  first_mult (a) (φ : Test (Fin n) ℝ) : Small c (halves c w (multGL n a • φ) - halves c w φ)
  mirrorHalf_mult (a) (φ : Test (Fin n) ℝ) : Small c (mirrorHalf c w (multGL n a • φ) - mirrorHalf c w φ)
  early_mult (a) (φ : Test (Fin n) ℝ) : Small c (earlyHalf c w (multGL n a • φ) - earlyHalf c w φ)

theorem exists_cuts [Divisors P] (h : HasUnits c) (f : ∀ p, (c p).IsFixed) (hw : 0 < w) : ∃ O O' Q, Cuts c w O O' Q := by
  obtain ⟨O, o, a⟩ := tiny_half_of_subset h f hw
  obtain ⟨O', o', b⟩ := tiny_half_of_subset (hasUnits_fmirror h) (f · |>.isFixed_fieldMirror) hw
  obtain ⟨Q, s, k, z, U, u, cU, C, Z, t, d⟩ := exists_dirty_compact (hasUnits_fmirror h) hw
  have late (a φ) := small_of_tiny_fmirror (tiny_half_mult (hasUnits_fmirror h) (f · |>.isFixed_fieldMirror) hw a φ)
  refine ⟨interior O, interior O', Q, by simp, by simp [mem_interior_iff_mem_nhds, o, o', z], k, s,
    fun φ s => small_of_tiny (a φ (s.trans (sdiff_subset_sdiff_left interior_subset))),
    fun φ s => small_of_tiny_fmirror (b φ (s.trans (sdiff_subset_sdiff_left interior_subset))), ⟨U, u, cU, C, Z, small_of_tiny_fmirror t, d⟩,
    fun a φ => small_of_tiny (tiny_half_mult h f hw a φ), late, fun a φ => ?_⟩
  refine ((((small_of_tiny (Half.tiny_fieldAnomaly f a⁻¹)).smul (φ 0)).sub ((small_of_tiny_fmirror (Half.tiny_fieldAnomaly (f · |>.isFixed_fieldMirror) a⁻¹)).smul (∫ x, φ x))).sub
    (late a⁻¹ (Test.realPartFourierTransform φ))).congr fun p => ?_
  have e := (f p).G_mult a⁻¹ φ
  rw [map_inv, inv_inv, ← congrFun (earlyHalf_add_mirrorHalf (w := w) _) p, ← congrFun (earlyHalf_add_mirrorHalf (w := w) _) p, Test.fmirror_multGL] at e
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, halves_apply] at e ⊢; linarith

theorem Cuts.comp {P' : Type} (h : Cuts c w O O' Q) (ι : P' → P) : Cuts (c ∘ ι) w O O' Q :=
  have s {u} : Small c u → Small (c ∘ ι) (u ∘ ι) := fun ⟨N, z, C, p, h⟩ => ⟨N, z, C, p, fun _ => h _⟩
  have ⟨U, u, cU, C, _, t, d⟩ := h.dirty
  ⟨h.isOpen, h.zero, h.compact, h.subset, fun φ k => s (h.first φ k), fun φ k => s (h.late φ k), ⟨U, u, cU, C, _, s t, fun _ => d _⟩,
    fun a φ => s (h.first_mult a φ), fun a φ => s (h.mirrorHalf_mult a φ), fun a φ => s (h.early_mult a φ)⟩

theorem mirror_eq_move (c : Chain n) (h : GL (Fin n) 𝔸) : (h • c).mirror.fwd.1 = c.fieldMirror.fwd.1.move (dualGL (h * twist n)) (absDet_pos (h * twist n)⁻¹) := by
  rw [show h • c = (h * twist n) • twist n • c by rw [mul_smul, twist_twist], fmirror_eq']; rfl

theorem Peak.isBump {φ : Test (Fin n) ℝ} {v} (h : Peak φ (adelicCoordinates n v)) : Boundary.IsBump φ v := ⟨h.nonneg, h.zero, h.pos⟩

namespace Scene
variable {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {m : GL (Fin n) ℚ} {B : Split m} {h : GL (Fin n) 𝔸} {C : Setup O O'} {τ : P → ℝ} {Λ Λ' : Frame n j}
  {X : Scene S early late O O' (B.vecs h) (B.covectorFrame h) (fdeg n)}

theorem ne_zero (close : C.Close (k * fdeg n) (B.list h k Λ)) (e : k + j = frank n) (s : SameFlag Λ Λ') (b) : Λ' b ≠ 0 := fun z =>
  have eq : block (restrictionIndexEquiv n (⟨k + b, by omega⟩, 0)) = k + b := by simp [block]
  have le := le_block.1 ((k.le_add_right b).trans eq.ge)
  one_ne_zero (close.indep (a := 1) le ((one_smul 𝔸 (B.list h k Λ _)).symm ▸ B.rel h e s _ le) (by rw [Split.list_eq, rowAt_eq _ eq, z]; simp))

theorem NoCommonZeroNearFlag.near (d : X.NoCommonZeroNearFlag τ (k * fdeg n) (B.list h k Λ) l) (τ0 : 0 ≤ τ) (close : C.Close (k * fdeg n) (B.list h k Λ)) (e : k + j = frank n) (s : SameFlag Λ Λ') :
    Near late (fun l => ∃ a ∈ S.cells, ∃ (R : ℝ) (Z : P → ℝ), Small S.chain Z ∧ Apart a (R • τ + Z) l) l Λ' := by
  obtain ⟨a, ma, d⟩ := d
  obtain ⟨I, U, o, sub⟩ := mem_pi'.1 (nhds_pi (a := B.list h k Λ') ▸ (B.rel h e s).eventually d)
  choose K o inside compact using fun i => local_compact_nhds (o i)
  choose g peak out using fun b : Fin j => exists_peak (x := adelicCoordinates n (Λ' b)) (by simpa using ne_zero close e s b) (B.covectorFrame h) (K := K)
    fun i (eq : block i = k + b) => rowAt_eq Λ' eq ▸ o i
  refine ⟨g, (peak · |>.isBump), a, ma, exists_small_apart_of_forall_not_big τ0 fun π small big all => ?_⟩
  let R := (π.run X.whole).mirror
  have key (I : Finset (Fin n)) : ∃ s, R.Far s (-X.cut) ∧ ∀ i ∈ I, ∃ x ∈ K i, k * fdeg n ≤ i → x ∈ R.ball s := by
    induction I using Finset.induction with
    | empty =>
      choose s eq using fun p => surjective_reparam (R.c p) (bumpMass (R.c p) (-X.cut p) - π.ρ p)
      exact ⟨s, ⟨1, one_pos, by simp [eq, R]⟩, by simp⟩
    | insert i I _ ih =>
    obtain ⟨s, far, ih⟩ := ih
    simp only [Finset.forall_mem_insert]
    by_cases le : k * fdeg n ≤ i
    swap
    · exact ⟨s, far, ⟨_, mem_of_mem_nhds (o i), (absurd · le)⟩, ih⟩
    obtain ⟨b, eq⟩ := exists_row e le
    obtain ⟨s', far', big⟩ := Run.Big.exists_far (R := R) (b := -X.cut) (X.big_mirror π i (peak b) (all _ (by simp)))
    obtain ⟨x, mx, kx⟩ := ((X.clean' π).negligiblePeriods_of_clean far'.le).meets_of_upto (compact i) (by simp [(peak b).zero]) (out b i eq) big
    obtain l | l := R.le_total s s'
    exacts [⟨s', far', ⟨x, kx, fun _ => mx⟩, fun i m => (ih i m).imp fun _ h => ⟨h.1, fun k => Run.ball_mono l (h.2 k)⟩⟩, ⟨s, far, ⟨x, kx, fun _ => Run.ball_mono l mx⟩, ih⟩]
  obtain ⟨s, far, ex⟩ := key .univ
  choose x kx mx using fun i => ex i (by simp)
  obtain ⟨L, dead, rel⟩ := sub (a := x) fun i _ => inside i (kx i)
  exact dead π small big (fun u m => all u (by simp [m])) ⟨-s, by simpa only [neg_neg] using! far.mirror, fun i le => ⟨x i, (neg_neg s).symm ▸ mx i le, rel i le⟩⟩

theorem NoCommonZeroNearFlag.null (d : X.NoCommonZeroNearFlag 0 (k * fdeg n) (B.list h k Λ) l) (close : C.Close (k * fdeg n) (B.list h k Λ)) (e : k + j = frank n) (s : SameFlag Λ Λ') :
    Near late S.Null l Λ' := by simpa using! d.near le_rfl close e s

variable [Divisors P]

theorem good_of_null (close : C.Close (k * fdeg n) (B.list h k Λ)) (e : k + j = frank n) (null : S.Null l) : Good early late S j l Λ := by
  induction j generalizing k l with
  | zero => exact null
  | succ j ih =>
  filter_upwards [(C.isOpen_close.preimage (B.continuous_list h k)).mem_nhds close] with Λ (close : C.Close _ _)
  have near {l} (null : S.Null l) (Λ') (s : SameFlag Λ Λ') : Near late S.Null l Λ' := by
    choose g b using fun i => exists_isBump (ne_zero close e s i)
    exact ⟨g, b, Support.isLower_null null (.of_subset (Multiset.subset_add_left))⟩
  refine ⟨fun Λ' s => (near null Λ' s).vertical, fun v hv => ?_⟩
  obtain ⟨φ, b⟩ := exists_isBump (x := v) fun z => by simpa [z] using congrFun hv 0
  exact ⟨φ, 0, b, .zero, le_rfl, near (Support.null_of_small .zero (by simp)), ih (k := k + 1)
    (fun i le => B.list_tail h e Λ le ▸ close i (le_trans (by gcongr; simp) le)) (by omega) <| Support.isLower_null null fun u m =>
      ⟨_, Multiset.mem_map_of_mem _ (Multiset.mem_cons_of_mem m), 1, fun p => by simp [abs_of_nonneg, le_abs_self]⟩⟩

theorem good {K} (low : X.Lower C) (div : ∀ φ, S.IsDiv (early φ)) (cells : Cells C (fdeg n) (k * fdeg n) K (B.list h k Λ))
    (shows : Shows early (B.vecs h) (fdeg n) (k * fdeg n) K l) (pos : 0 < k) (e : k + j = frank n) : Good early late S j l Λ := by
  induction j generalizing k l K with
  | zero => rw [show k * fdeg n = n from (congrArg (· * fdeg n) e).trans (fieldRank_mul_finrank n)] at cells shows; exact X.null cells shows
  | succ j ih =>
  filter_upwards [((B.continuous_list h k).tendsto Λ).eventually cells.eventually] with Λ cells
  have le : k * fdeg n ≤ (k + 1) * fdeg n := by gcongr; simp
  refine ⟨fun _ => (X.vertical cells shows low (le_trans (by gcongr; omega) (fieldRank_mul_finrank n).le)).near S.band_nonneg cells.close e, fun v hv => ?_⟩
  have z : v ≠ 0 := fun z => by simpa [z] using congrFun hv 0
  obtain dead | ⟨φ, ψ, K', b, nonneg, dead, cells', shows⟩ := X.step cells shows (Nat.le_mul_of_pos_left _ pos) le (by simpa) (B.list_dot h e hv)
  · obtain ⟨φ, b⟩ := exists_isBump z
    exact ⟨φ, early φ, b, div φ, X.nonneg b.nonneg b.zero, fun _ s => (dead.null cells.close e s).mono Support.isLower_null (.of_subset (by simp)),
      good_of_null (C := C) (B := B) (h := h) (k := k + 1) (fun i l => B.list_tail h e Λ l ▸ cells.close i (le.trans l)) (by omega)
        (Support.null_of_small .zero (by simp))⟩
  exact ⟨φ, early ψ, b.isBump, div ψ, nonneg, fun _ => dead.null cells.close e, ih (cells'.congr fun _ => B.list_tail h e Λ) shows k.succ_pos (by omega)⟩

end Scene

def OnHorocycle (S : Support P n) (w : ℝ) (t : AdelicVector n) : Prop :=
  ∀ φ, Boundary.IsBump φ t → ∃ a ∈ S.cells, a ≤ halves S.chain w φ ∧ a ≤ earlyHalf S.chain w φ

def BarsLE (S : Support P n) (h : GL (Fin n) 𝔸) (ε : ℝ) (N : ℕ) : Prop :=
  ∃ (R : ℝ) (Z : P → ℝ), Small S.chain Z ∧ ∀ p ρ, Long (h • S.chain p) ε N ρ → ρ ≤ R * S.band p + Z p

theorem Cuts.exists_scene (cuts : Cuts S.chain w O O' Q) (whole : ∀ p, Whole (S.chain p)) {m} (B : Split m) {h : GL (Fin n) 𝔸} {t} (on : OnHorocycle S w t) (z : t ≠ 0)
    (first : ∀ i : Fin n, i < fdeg n → (B.vecs h i).1 *ᵥ adelicCoordinates n t = Pi.single i 1)
    (narrow : ∀ ξ ∈ box (2 * w) 6⁻¹, ∀ x ∈ cube n 2, ∀ q, algebraMap ℚ 𝔸 q = ξ ⬝ᵥ (h * twist n)⁻¹.1 *ᵥ x → q = 0) :
    ∃ X : Scene S (earlyHalf S.chain w) (mirrorHalf S.chain w) ((h⁻¹.1 *ᵥ ·) ⁻¹' O) (((dualGL (h * twist n))⁻¹.1 *ᵥ ·) ⁻¹' O') (B.vecs h) (B.covectorFrame h) (fdeg n),
      X.c = fun p => h • S.chain p := by
  replace whole (p) := (whole p).smul h
  have e (p) : (h • S.chain p).fwd.1 = (S.chain p).fwd.1.move h one_pos := rfl
  have e' (p) := mirror_eq_move (S.chain p) h
  refine ⟨{
    c := fun p => h • S.chain p, whole, stop := fun p => cutRadius (S.chain p) w, cut := -fun p => cutRadius (S.chain p).fieldMirror w
    clean π := π.clean e whole cuts.isOpen.1 cuts.zero.1 small_of_tiny cuts.first
    clean' π := by rw [neg_neg]; exact π.clean e' (whole · |>.mirror) cuts.isOpen.2 cuts.zero.2.1 small_of_tiny_fmirror cuts.late
    Q := ((dualGL (h * twist n)).1 *ᵥ ·) '' Q
    compact := cuts.compact.image (continuous_mulVec _)
    narrow := by
      rintro _ ⟨ξ, m, rfl⟩
      exact ⟨fun z => cuts.zero.2.2 (by rwa [← inv_mulVec_mulVec (dualGL (h * twist n)) ξ, show _ *ᵥ ξ = _ from z, Matrix.mulVec_zero] at m),
        by simpa only [dual_dot] using narrow ξ (cuts.subset m)⟩
    dirty π b far := ?_
    nonneg p z _ := upto_nonneg _ p z _
    big_early π i φ := π.big e whole (cuts.early_mult _ φ)
    big_mirror π i φ x b big := by
      simp only [Pi.neg_apply, neg_neg]
      exact π.big e' (whole · |>.mirror) (cuts.mirrorHalf_mult _ φ) b.zero (abs_of_nonneg (a := mirrorHalf S.chain w φ) (fun _ => upto_nonneg _ b.nonneg b.zero _) ▸ big)
    t := adelicCoordinates n t, ne := by simpa, pos := fieldDegree_pos n, first := first _
    cell {φ} b := (on φ b.isBump).imp fun a m => ⟨m.1, fun π big => ⟨Run.Big.of_le (R := π.run whole) big m.2.2, fun i =>
      π.big e whole (cuts.first_mult _ φ) b.zero (Run.Big.of_le (R := π.run whole) big m.2.1)⟩⟩ }, rfl⟩
  obtain ⟨U, o, cU, C, Z, s, le⟩ := cuts.dirty
  obtain ⟨D, D0, low⟩ := exists_le_measure o
  obtain ⟨L, L0, lip⟩ := exists_lipschitz ((dualGL (h * twist n))⁻¹ • standardBump n)
  have a := absDet_pos (h * twist n)⁻¹
  rw [neg_neg] at far
  have big : (π.run whole).Big fun p => ((S.chain p).fieldMirror.fwd.green (cutRadius (S.chain p).fieldMirror w) (b p)).real U :=
    Run.Big.of_le_mul (R := π.run whole) (C := absDet (h * twist n)⁻¹ * (L * D⁻¹)) far (by positivity) <| far.le.mono fun p l => by
      have lip := (le_abs_self _).trans (lip (S.chain p).fieldMirror (cutRadius (S.chain p).fieldMirror w) (b p))
      rw [upto_sub _ l, abs_of_nonneg (sub_nonneg.2 (bumpMass_mono _ l))] at lip
      dsimp only
      grw [bumpMass_sub _ l, e', Radii.integral_move, lip, (le_inv_mul_iff₀ D0).2 ((ENNReal.ofReal_le_iff_le_toReal cU.measure_ne_top).1 (low _ l))]
      simp only [mul_assoc, Measure.real, le_rfl]
  refine ((big.sub (π.not_big s)).const_mul a).of_le_mul (C := max C 1) (by positivity) (.of_forall fun p => ?_)
  have eq (s t) : ((h • S.chain p).mirror.fwd.green s t).real (((dualGL (h * twist n)).1 *ᵥ ·) '' Q) =
      absDet (h * twist n)⁻¹ * ((S.chain p).fieldMirror.fwd.green s t).real Q := by
    simp only [e', Radii.move, Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal a.le]
    rw [Measure.map_apply (continuous_mulVec _).measurable (cuts.compact.image (continuous_mulVec _)).measurableSet,
      preimage_image_eq _ (Matrix.mulVec_injective_of_isUnit (Units.isUnit _))]
  grw [Pi.neg_apply, neg_neg, eq, le, add_sub_cancel_right, mul_left_comm, ← le_max_left]

omit [HasField n] in
theorem eventually_narrow {K : Set (Fin n → 𝔸)} (k : IsCompact K) : ∀ᶠ w in 𝓝 0, ∀ ξ ∈ box (2 * w) 6⁻¹, ∀ x ∈ K, ∀ q, algebraMap ℚ 𝔸 q = ξ ⬝ᵥ x → q = 0 := by
  obtain ⟨N, z, int⟩ := (divisible_ne_zero.and (eventually_subset_lattice (k.image continuous_finite))).exists
  obtain ⟨R, R0, le⟩ := (k.image continuous_real).isBounded.exists_pos_norm_le
  filter_upwards [gt_mem_nhds (show 0 < 6⁻¹ * (N : ℝ)⁻¹ / (2 * R) by positivity)] with w lt ξ m x mx q e
  rw [𝔸.dotProduct_eq] at e
  obtain ⟨a, rfl⟩ := algebraMap_mem_multiples.1 ((show algebraMap ℚ 𝔸f q = finite ξ ⬝ᵥ finite x from congrArg Prod.snd e) ▸ dotProduct_mem m.2 (int _ ⟨x, mx, rfl⟩))
  have b := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg m.1 (le _ ⟨x, mx, rfl⟩) (norm_nonneg _) R0.le)
  rw [← show ((6⁻¹ * (N : ℚ)⁻¹ * a : ℚ) : ℝ) = inner ℝ (real ξ) (real x) from congrArg Prod.fst e] at b
  push_cast at b
  rw [abs_mul, abs_of_pos (by positivity)] at b
  rw [lt_div_iff₀ (by positivity)] at lt
  have : |(a : ℝ)| < 1 := lt_of_mul_lt_mul_left (a := 6⁻¹ * (N : ℝ)⁻¹) (by linarith) (by positivity)
  simp [Int.abs_lt_one_iff.1 (show |a| < 1 from mod_cast this)]

theorem eventually_good [Divisors P] (units : HasUnits c) (fixed : ∀ p, (c p).IsFixed) {m : GL (Fin n) ℚ} (diag : ∀ i j, block i ≠ block j → m i j = 0)
    {K : Set (GA (frank n) (Fld n))} (compact : IsCompact K) (e : j + 1 = frank n) :
    ∀ᶠ w in 𝓝[>] 0, ∀ g ∈ K, ∀ t, (g.1 *ᵥ t = fun i => if i.1 = 0 then 1 else 0) → ∀ ε > 0, ∀ N ≠ 0,
      ∀ᶠ Λ : Frame n j in 𝓝 fun i => g.1 (i.succ.cast e), ∀ {P' : Type} [Divisors P'] (ι : P' → P) (S : Support P' n), S.chain = c ∘ ι →
        (∀ p, Whole (S.chain p)) → (∀ φ, S.IsDiv (earlyHalf S.chain w φ)) → OnHorocycle S w t → BarsLE S (ratGL m * resGL n g) ε N →
        Good (earlyHalf S.chain w) (mirrorHalf S.chain w) S j 0 Λ := by
  obtain ⟨B⟩ := nonempty_split diag
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds <| eventually_narrow <| (compact.prod (isCompact_cube (n := n) 2)).image
    ((Units.continuous_coe_inv.comp (by fun_prop : Continuous fun g => ratGL m * resGL n g * twist n)).fst'.matrix_mulVec continuous_snd)]
    with w hw narrow g mg t first ε ε0 N N0
  obtain ⟨O, O', Q, cuts⟩ := exists_cuts units fixed hw
  obtain ⟨C, le, dvd⟩ := exists_setup ε0 N0 (cuts.isOpen.1.preimage (continuous_mulVec (ratGL m * resGL n g)⁻¹.1)) (by simpa using cuts.zero.1)
    ((cuts.isOpen.2.preimage (continuous_mulVec (dualGL (ratGL m * resGL n g * twist n))⁻¹.1)).mem_nhds (by simpa using cuts.zero.2.1))
  obtain ⟨K, cells⟩ := exists_cells C (fdeg n)
  replace cells : Cells C (fdeg n) (1 * fdeg n) K (B.list (ratGL m * resGL n g) 1 fun i : Fin j => g.1 (i.succ.cast e)) :=
    ((one_mul (fdeg n)).symm ▸ cells : Cells C (fdeg n) (1 * fdeg n) K _).congr fun i le =>
      have ⟨b, eq⟩ := exists_row (j := j) (by omega) le
      (B.list_rows ((rowAt_eq _ eq).trans (congrArg g.1 (Fin.ext ((add_comm ..).trans eq.symm))))).symm
  filter_upwards [((B.continuous_list _ 1).tendsto _).eventually cells.eventually] with Λ cells P' _ ι S eq whole div on ⟨R, Z, s, low⟩
  obtain ⟨X, eq⟩ := (eq ▸ cuts.comp ι).exists_scene whole B on (fun z => by simpa [z] using congrFun first ⟨0, fieldRank_pos n⟩) (fun _ => B.vecs_first first)
    fun ξ m x mx => narrow ξ m _ ⟨(g, x), ⟨mg, mx⟩, rfl⟩
  exact Scene.good (X := X) ⟨R, Z, s, eq ▸ fun p ρ ⟨t, y, d, h, l⟩ => low p ρ ⟨t, y, d, { h with std := fun i => (h.std i).mono le dvd }, l⟩⟩ div cells
    (fun i _ _ => by omega) one_pos (by omega)

theorem apart [Divisors P] (units : HasUnits S.chain) (fixed : ∀ p, (S.chain p).IsFixed) (whole : ∀ p, Whole (S.chain p)) (hw : 0 < w) {x v : AdelicVector n}
    (no : x ⬝ᵥ v ∉ range (algebraMap (Fld n) _)) :
    ∃ φ g, Boundary.IsBump φ v ∧ Boundary.IsBump g x ∧ S.Null {earlyHalf S.chain w φ, mirrorHalf S.chain w g} := by
  obtain ⟨O, O', Q, cuts⟩ := exists_cuts units fixed hw
  obtain ⟨a, ne⟩ := exists_psi_ne no
  obtain ⟨X, ox, V, ov, sub⟩ := mem_nhds_prod_iff.1 <| (isOpen_ne_fun (by fun_prop) continuous_const :
    IsOpen {z : (Fin n → 𝔸) × (Fin n → 𝔸) | psi (z.1 ⬝ᵥ z.2) ≠ 1}).mem_nhds (x := ((dualGL (1 * twist n) * multGL n a).1 *ᵥ adelicCoordinates n x, (1 : GL (Fin n) 𝔸).1 *ᵥ adelicCoordinates n v)) <| by
      rwa [← smul_eq_mul, ← smul_dotProduct, ← covec_dot 1, covec, AddMonoidHom.mk'_apply, ← multGL_acoord, Matrix.mulVec_mulVec] at ne
  obtain ⟨K, ox, sK, cK⟩ := local_compact_nhds ox
  obtain ⟨L, ov, sL, cL⟩ := local_compact_nhds ov
  obtain ⟨g, bg, og⟩ := exists_peak (x := adelicCoordinates n x) (fun z => no ⟨0, by simp [show x = 0 by simpa using z]⟩) _ fun _ (_ : True) => ox
  obtain ⟨φ, bφ, oφ⟩ := exists_peak (x := adelicCoordinates n v) (fun z => no ⟨0, by simp [show v = 0 by simpa using z]⟩) _ fun _ (_ : True) => ov
  obtain ⟨b, mb⟩ := S.nonempty
  refine ⟨φ, g, bφ.isBump, bg.isBump, b, mb, ?_⟩
  suffices ∃ (R : ℝ) (Z : P → ℝ), Small S.chain Z ∧ Apart b (R • 0 + Z) {earlyHalf S.chain w φ, mirrorHalf S.chain w g} by simpa using this
  refine exists_small_apart_of_forall_not_big le_rfl fun π _ _ all => ?_
  have e (p) := one_smul (GL (Fin n) 𝔸) (S.chain p) ▸ mirror_eq_move (S.chain p) 1
  have i := restrictionIndexEquiv n (⟨0, fieldRank_pos n⟩, 0)
  have clean := π.clean e (whole · |>.mirror) cuts.isOpen.2 cuts.zero.2.1 small_of_tiny_fmirror cuts.late
  have calm : (π.run whole).NegligiblePeriods (-fun p => cutRadius (S.chain p).fieldMirror w) := (clean.negligiblePeriods_of_clean .rfl).mirror
  obtain ⟨u, mu, lu⟩ := calm.meets_of_upto cL bφ.zero (by simpa using oφ i trivial)
    (abs_of_nonneg (a := earlyHalf S.chain w φ) (fun _ => upto_nonneg _ bφ.nonneg bφ.zero _) ▸ all _ (by simp) : π.Big (earlyHalf S.chain w φ))
  obtain ⟨s, far, big⟩ := Run.Big.exists_far (R := (π.run whole).mirror) <| π.big e (whole · |>.mirror) (cuts.mirrorHalf_mult a g) bg.zero
    (abs_of_nonneg (a := mirrorHalf S.chain w g) (fun _ => upto_nonneg _ bg.nonneg bg.zero _) ▸ all _ (by simp) : π.Big (mirrorHalf S.chain w g))
  obtain ⟨ξ, mξ, kξ⟩ := (clean.negligiblePeriods_of_clean far.le).meets_of_upto cK (by simp [bg.zero]) (og i trivial) big
  exact sub (mk_mem_prod (sK kξ) (sL lu)) (calm.psi_eq far.mirror mu ((neg_neg s).symm ▸ mξ))

end FormsAsCovers.Boundary.Bars
