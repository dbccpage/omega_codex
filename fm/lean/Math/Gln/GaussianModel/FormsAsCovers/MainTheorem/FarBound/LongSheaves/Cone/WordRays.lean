import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.LevelIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.GradedCodes

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open RamanujanBound QuaternionForms GaussianFoundations Transport Finset _root_.FormsAsCovers.Summit.Far.Line Subquotient₃
open Submodule (map_le_iff_le_comap comap_mono)
open Robustness.Ranks (koszulHomologyLength₃)
open Grand.Limit (Divisors)
open Grand.Variety (Consts emb ev)
open FormsAsCovers.Bound.Flat (Values)
open GaussianFoundations.Laurent (OpField)
open Words (Pair length)
open scoped NNReal ENNReal Pointwise

variable {K Φ 𝔽 V N : Type} [OpField K] [OpField Φ] [OpField 𝔽] [Consts K Φ] [Fintype V] {Λ Λ' : Degrees K Φ} {𝒱 : Values} [AddCommGroup N] [Module 𝒱.R N] {φ : Φ →+* Module.End 𝒱.R N}
  {W : Pair N 𝒱} {ε : ℝ≥0} {y : Bool → Module.End 𝒱.R N}

section
variable {A B : Subring Φ} {G G' hi lo : Submodule 𝒱.R N}

theorem word_keeps {x} (m : x ∈ A) (Z) : word (length 𝒱) φ A Z ≤ (word (length 𝒱) φ A Z).comap (φ x) := by
  rw [word, ← Gauge.closure_comap]; exact Gauge.closure_mono _ fun v => times_le.1 (times_times fun _ a _ => A.mul_mem a) _ m v

theorem word_le_word (l : B ≤ A) (k : lo ≤ hi) : word (length 𝒱) φ B lo ≤ word (length 𝒱) φ A hi := Gauge.closure_mono _ (times_le.2 fun _ m _ i => mem_times (l m) (k i))

theorem self_le_word : G ≤ word (length 𝒱) φ A G := (le_times A.one_mem).trans (Gauge.le_closure ..)

theorem word_null (h : length 𝒱 hi (G ⊔ lo) = 0) : length 𝒱 (word (length 𝒱) φ A hi) (times φ A G ⊔ word (length 𝒱) φ A lo) = 0 := by
  rw [word, Gauge.closure_left, times]; simp only [Gauge.iSup_eq_zero, Gauge.map_left]
  exact fun x m => nonpos_iff_eq_zero.1 ((Gauge.anti_right _ (sup_le (fun _ k => Submodule.mem_sup_left (mem_times m k))
    (self_le_word.trans ((word_keeps m lo).trans (comap_mono le_sup_right))))).trans h.le)

local notation "𝐰" => word (length 𝒱) φ

variable (φ A G hi lo ε) in
def IsSpanned : Prop := ∃ Z, length 𝒱 hi (Z ⊔ lo) = 0 ∧ length 𝒱 (times φ A Z) ⊥ ≠ ∞ ∧ length 𝒱 (times φ A Z) (G ⊔ 𝐰 A lo) ≤ ε

abbrev IsSpanned.pair (s : IsSpanned φ ε A G hi lo) : Pair N 𝒱 := ⟨𝐰 A hi, 𝐰 A lo, let ⟨_, null, fin, _⟩ := s
  ne_top_of_le_ne_top fin ((Gauge.triangle ..).trans (add_le_of_nonpos_of_le (word_null null).le ((Gauge.sup_self ..).trans_le (Gauge.anti_right _ bot_le))))⟩

theorem IsSpanned.fills : IsSpanned φ ε A G hi lo → length 𝒱 (𝐰 A hi) (G ⊔ 𝐰 A lo) ≤ ε
  | ⟨_, null, _, near⟩ => (Gauge.triangle ..).trans (add_le_of_nonpos_of_le (word_null null).le (sup_right_idem G _ ▸ (length_sup _).trans near))

theorem IsSpanned.isWord (s : IsSpanned φ ε A G hi lo) {sec : V → V → AddSubgroup 𝔽} {F : Λ.Frame sec} {j : Φ →+* Φ} (mem : ∀ x ∈ F.ring, j x ∈ A) : IsWord F (φ.comp j) s.pair :=
  ⟨fun m => ⟨word_keeps (mem _ m) _, word_keeps (mem _ m) _⟩, let ⟨_, null, fin, _⟩ := id s
    ⟨_, ne_top_of_le_ne_top fin (Gauge.mono_left _ (times_le.2 fun x m => times_le.1 (times_times fun _ a _ => A.mul_mem a) _ (mem x m))), word_null null⟩⟩

variable {R : Subring Φ} {T : Set Φ}

variable (A R T) in
structure IsGraded : Prop where
  central : T ⊆ Submonoid.center Φ
  le : (A : Set Φ) ⊆ AddSubgroup.closure (((A ⊓ R : Subring Φ) : Set Φ) * T)

theorem isGraded {sec : V → V → AddSubgroup 𝔽} {F : Λ.Frame sec} {ht : V → ℕ} {U U' : Widths Φ} {k} (top : ∀ v, ht v ≤ k) (le : U.of ≤ U'.of) : IsGraded (ring F ht U) F.ring (U'.of k) := by
  refine ⟨fun _ => U'.central, fun _ m => AddSubgroup.closure_mono ?_ (mem_ring.1 m)⟩
  rintro _ ⟨j, x, a, b, y, c, rfl⟩
  obtain l | l := le_or_gt j k
  · exact ⟨x, ⟨mem_of_rises a fun v w _ => b v w (by omega), a⟩, y, le k (U.mono l c), rfl⟩
  have zero : (∑ w, F.act w w 1) * x * ∑ v, F.act v v 1 = 0 := by
    simp only [sum_mul, mul_sum]; exact sum_eq_zero fun v _ => sum_eq_zero fun w _ => b v w (by have := top w; omega)
  rw [F.sum_one, one_mul, mul_one] at zero
  exact ⟨0, zero_mem _, 1, U'.one k, by simp [zero]⟩

theorem IsGraded.times_le (h : IsGraded A R T) : times φ A G ≤ times φ (A ⊓ R : Subring Φ) (times φ T G) :=
  (Far.times_le.2 fun _ m _ k => mem_times (h.le m) k).trans ((times_closure _ G).trans (Far.times_le.2 fun _ ⟨_, a, _, b, e⟩ _ k => by rw [← e, φ.map_mul]; exact mem_times a (mem_times b k)))

theorem IsGraded.word_le (h : IsGraded A R T) : 𝐰 A G ≤ 𝐰 R (times φ T G) := Gauge.closure_mono _ (h.times_le.trans (Far.times_le.2 fun _ m _ k => mem_times m.2 k))

variable (φ A B G hi lo ε) in
structure Steady : Prop where
  le : B ≤ A ∧ G ≤ hi
  wide : IsSpanned φ ε A G hi lo
  top : IsSpanned φ ε B G hi lo
  pure : length 𝒱 (G ⊓ 𝐰 A lo) lo ≤ ε

theorem Steady.close (s : Steady φ ε A B G hi lo) : Close (ε + ε + ε) s.top.pair s.wide.pair .id := by
  have low : 𝐰 B lo ≤ 𝐰 A lo := word_le_word s.le.1 le_rfl
  refine ⟨sends_id (word_le_word s.le.1 le_rfl) low, ?_⟩
  rw [Submodule.map_id, Submodule.comap_id, ENNReal.coe_add, ENNReal.coe_add]
  refine add_le_add ((length_via _).trans (add_le_add ((Gauge.mono_left _ inf_le_left).trans s.top.fills) ?_))
    ((Gauge.anti_right _ (sup_le_sup_right (s.le.2.trans self_le_word) _)).trans s.wide.fills)
  refine le_trans (Gauge.mono _ ?_ (sup_le self_le_word le_rfl)) ((length_sup (𝐰 B lo)).trans s.pure)
  rw [inf_comm G, inf_sup_assoc_of_le _ low]; exact inf_le_inf_right _ inf_le_right

end

variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {H : (Summit.convex P).Convex} {deg : V → Deg H} {g : Deg H} (F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v))

def sources : Set Φ := .range (ev <| emb K Φ ·) ∪ {x | ∃ v w, ∃ s ∈ sectionsOfDegree X H (deg w - deg v), F.act v w s = x}

theorem sources_le : Subring.closure (sources F) ≤ F.ring := Subring.closure_le.2 (by rintro _ (⟨a, rfl⟩ | ⟨_, _, _, m, rfl⟩); exacts [F.const a, F.mem m])

abbrev core : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v) := { F with
  ring := .closure (sources F)
  const a := Subring.subset_closure (.inl ⟨a, rfl⟩)
  mem m := Subring.subset_closure (.inr ⟨_, _, _, m, rfl⟩)
  isRing := ⟨F.isRing.1, F.isRing.2, fun _ m => F.isRing.lies (sources_le F m), fun γ => Subring.closure_le (t := (Subring.closure (sources F)).comap (MulSemiringAction.toRingHom _ Φ (onEven γ))).2 (by
      rintro _ (⟨a, rfl⟩ | ⟨v, w, s, m, rfl⟩)
      exacts [Subring.subset_closure (.inl ⟨γ • a, (congrArg ev (map_smul (emb K Φ) γ a)).trans (move_smul _ (fun s => (onEven_even γ s).symm) _)⟩), Subring.subset_closure (.inr ⟨v, w, γ • s, Diagonal.smul_mem_sections₃ γ m, F.copy γ m⟩)]),
    fun e l => (F.isRing.tame e l).imp fun _ h _ _ _ _ _ G φ Z => (G.mono_left (times_le.2 fun _ m _ => mem_times (sources_le F m))).trans (h G φ Z)⟩ }

variable {F} (ρ : Ray n deg g F)

theorem isWord_core (w : IsWord F φ W) : IsWord (core F) φ W := ⟨fun m => w.keeps (sources_le F m),
  w.finite.imp fun _ => .imp_left (ne_top_of_le_ne_top · (Gauge.mono_left _ (times_le.2 fun _ m _ => mem_times (sources_le F m))))⟩

theorem isFormula_core (w : IsWord F φ W) (sends : ∀ b, Sends W W (y b)) (comm : ∀ b, ∀ x ∈ sources F, Commute (y b) (φ x)) : IsFormula W y (core F) φ :=
  ⟨isWord_core w, sends, fun b _ m => Subring.closure_le (t := (Subring.centralizer {y b}).comap φ).2 (fun x k _ e => e ▸ comm b x k) m _ rfl⟩

abbrev coreRay {g'} (e : g = g') : Ray n deg g' (core F) := { ρ with nonneg := e ▸ ρ.nonneg, deg_row := e ▸ ρ.deg_row, high := e ▸ ρ.high, mem := e ▸ ρ.mem }

abbrev moved (F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)) (c : Deg H) : Λ.Frame fun v w => sectionsOfDegree X H (deg w - c - (deg v - c)) := { F with
  mem m := F.mem (by rwa [sub_sub_sub_cancel_right] at m)
  mul w t m := F.mul w t (by rwa [sub_sub_sub_cancel_right] at m)
  copy γ _ _ _ m := F.copy γ (by rwa [sub_sub_sub_cancel_right] at m) }

abbrev shifted (o : ℤ) (k : ℕ) (le : o.natAbs + k ≤ n) : Ray k (deg · - o • g) g (moved F (o • g)) :=
  have eq {j : ℤ} (l : |j| ≤ k) : deg (ρ.row (o + j)) - o • g = j • g := by rw [ρ.deg_row (by grind), add_smul, add_sub_cancel_left]
  { ρ with
    row j := ρ.row (o + j), top := ρ.row (o + k), deg_row := eq, high := eq (by simp)
    left m := ρ.left (by rwa [sub_sub_sub_cancel_right] at m)
    lies _ _ s m := ρ.lies s (by rwa [sub_sub_sub_cancel_right] at m)
    exact {j} l := by have := ρ.exact (j := o + j) (by grind); rwa [add_sub_assoc, add_assoc] at this
    le v := by
      have low : (deg (ρ.row (o + k))).1 ≤ (deg ρ.top).1 := by rw [ρ.deg_row (by grind), ρ.high]; exact zsmul_le_zsmul_left ρ.nonneg (by omega)
      simp only [sub_sub_sub_cancel_right]
      exact fun _ m => Diagonal.sections_mono₂ (sub_le_sub_left low _) (ρ.le v (Diagonal.sections_mono₂ (sub_le_sub_right low _) m)) }

variable {P' ι M : Type} [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d' n' k r : ℕ} [NeZero d'] {X' : Summit.Model P' d'} {f : Product ι X X'} {H' : (Summit.convex P').Convex}
  {L : Levels f.lines H H'} [AddCommGroup M] [Module 𝒱.R M] {deg' : V → Deg H} {G : Λ'.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)} {h : Deg H'} {m η e : ℝ≥0}

omit [Nonempty P] in
theorem coords_axes (am) : coords (ρ.axes am) = (⟨_, Diagonal.PartialClassEmbedding.fn_central <| ρ.x ·⟩) :=
  funext fun i => Subtype.ext (congrArg X.self.fn (Tests.Filtration.value_of (g := g) (ρ.mem i)))

theorem IsUnder.sound {σ : Ray n deg (L.fits.mid L.h) F} {ρ : Ray n' deg' (L.fits.mid h) G} (under : IsUnder 0 W W y σ φ k ρ (-(r + 2))) (long : 2 * r + d + 4 ≤ k) (same : σ.x = ρ.x)
    {S : Sheet M X H 𝒱} {𝒰 ξ} (c : Codes ρ φ W 𝒰 ξ k e (W.hi.map (y false)) (W.hi.map (y true) ⊔ W.hi.map (y false)) S) (am)
    (fair : ∀ j ∈ Icc 2 (2 * r + 2 : ℤ), koszulHomologyLength₃ (ρ.axes am) S.mod.ground (j • L.fits.mid h) ≤ η ∧ len (S.mod.obj (j • L.fits.mid h)) ≤ m)
    (dead : ∀ x ∈ L.kill, ActsByAnnihilator L.fits F (actingElements φ W y) {x | W.hi ≤ W.lo.comap (φ x)} x) :
    IsSound L (L.fits.mid L.h - L.fits.mid h) σ φ W y r (m + 4 * e) (η + rayRowConstant d * (4 * e)) := by
  have wide : IsAmple (X.self.all.rich H) _ := L.fits.ample (Y := X.self) L.ample
  refine ⟨under.big, sub_nonneg.2 under.le, dead, σ.axes wide, rfl, fun i => ?_, fun j l => ?_⟩
  · rw [coords_axes, show (σ.axes wide).h - (L.fits.mid L.h - L.fits.mid h) = L.fits.mid h from sub_sub_cancel .., same]; exact Diagonal.PartialClassEmbedding.fn_mem (ρ.mem i)
  have key := under.formulaModule_koszulDefect_le_and_len_le (j := r + 2 + j) (𝔸 := ρ.axes am) (𝔹 := σ.axes wide) c rfl rfl (by simp only [coords_axes, same]) (by omega)
  rw [neg_add_cancel_left, NNReal.coe_zero, mul_zero, add_zero] at key
  specialize fair (r + 2 + j) (mem_Icc.2 (by omega))
  exact ⟨key.1.trans (add_le_add_left fair.1 _), key.2.trans (add_le_add_left fair.2 _)⟩

end FormsAsCovers.Summit.Far.Wide
