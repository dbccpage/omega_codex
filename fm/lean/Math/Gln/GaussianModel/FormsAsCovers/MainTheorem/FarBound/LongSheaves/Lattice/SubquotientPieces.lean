import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Lattice.RowInjection

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule Boxes
open Filter (atTop)
open Tiles.Space (gc)

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {B : Bundle S r D₀} {u v q A R U V D : P → ℝ} {j Λ k t : ℕ} {x ξ : Fˣ} {𝓐 : Set F} {ε : ℝ}

theorem gauge_directed {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {X : ℕ → Submodule R N} {Y Z e} (dir : Directed (· ≤ ·) X) (each : ∀ n, G (X n ⊓ Y) Z ≤ e) :
    G ((⨆ n, X n) ⊓ Y) Z ≤ e := G.le_of_fg fun W le fg => by
  obtain ⟨_, ⟨n, rfl⟩, m⟩ := (fg_iff_compact W).1 fg _ _ (Set.range_nonempty X) (directedOn_range.2 dir) isLUB_iSup (le.trans inf_le_left)
  exact (G.mono_left (le_inf m (le.trans inf_le_right))).trans (each n)

variable (B) in
structure Twisted where
  row : (P → ℝ) → B.Sub
  mono : Monotone row
  keeps {E : P → ℝ} {a : F} (D : P → ℝ) : E ∈ S.cone → a ∈ S.sec E → (row D).map (B.φ a) ≤ row (D + E)
  skoda {D U V : P → ℝ} : D ∈ S.cone → U ∈ S.cone → V ∈ S.cone → letI E := D + r • (U ⊔ V); row (E + U ⊔ V) ≤ row (E + U) ⊔ row (E + V)

namespace Twisted
variable (Z : Twisted B)

theorem congr (e : D = U := by module) : Z.row D ≤ Z.row U := e ▸ le_rfl

theorem iter (mR : R ∈ S.cone) : ∀ (a b : ℕ) {D}, D ∈ S.cone → Z.row (D + (a + b + r) • R⁺) ≤ Z.row (D + (b + r) • R⁺ + a • R) ⊔ Z.row (D + (a + r) • R⁺)
  | 0, _, _, _ => le_sup_of_le_left Z.congr
  | _ + 1, 0, _, _ => le_sup_of_le_right Z.congr
  | a + 1, b + 1, _, m => (Z.congr (by rw [posPart_def]; module)).trans <| (Z.skoda (add_mem m (nsmul_mem (S.sup_mem mR (zero_mem _)) (a + b + 1))) mR (zero_mem _)).trans <| sup_le
    ((Z.congr (by rw [posPart_def]; module)).trans <| (iter mR a (b + 1) (add_mem m mR)).trans <| sup_le_sup Z.congr <|
      Z.mono <| sub_nonneg.1 <| (sub_nonneg.2 (le_posPart R)).trans_eq (by module))
    ((Z.congr (by rw [posPart_def]; module)).trans <| (iter mR (a + 1) b m).trans <| sup_le_sup_right (Z.mono <| sub_nonneg.1 <| (posPart_nonneg R).trans_eq (by module)) _)

def piece (R D : P → ℝ) : B.Sub := ⨆ n : ℕ, Z.row (D + n • R⁺)

theorem le_piece (n : ℕ) (l : U ≤ D + n • R⁺ := by exact le_of_eq (by module)) : Z.row U ≤ Z.piece R D := le_iSup_of_le n (Z.mono l)

theorem piece_mono : Monotone (Z.piece R) := fun _ _ l => iSup_mono fun _ => Z.mono (add_le_add l le_rfl)

theorem directed : Directed (· ≤ ·) fun n : ℕ => Z.row (D + n • R⁺) := Monotone.directed_le fun _ _ l => Z.mono (add_le_add le_rfl (nsmul_le_nsmul_left (posPart_nonneg R) l))

theorem map_piece {a} {n : ℕ} (mR : R ∈ S.cone) (mU : U ∈ S.cone) (m : a ∈ S.sec (U + n • R⁺)) : (Z.piece R D).map (B.φ a) ≤ Z.piece R (D + U) :=
  (Submodule.map_iSup ..).trans_le <| iSup_le fun i => (Z.keeps _ (add_mem mU (nsmul_mem (show R⁺ ∈ _ from S.sup_mem mR (zero_mem _)) n)) m).trans (Z.le_piece (i + n))

theorem piece_le (mR : R ∈ S.cone) (mD : D ∈ S.cone) (k : ℕ) {W} (l : ∀ n : ℕ, Z.row (D + n • R⁺ + k • R) ≤ W) : Z.piece R D ≤ Z.row (D + (k + r) • R⁺) ⊔ W := iSup_le fun n =>
  (Z.mono (add_le_add le_rfl (nsmul_le_nsmul_left (posPart_nonneg R) (by omega)))).trans ((Z.iter mR k n mD).trans (sup_le (le_sup_of_le_right (l _)) le_sup_left))

end Twisted

variable (B A R k) in
structure TwistedSubquotient where
  (Y N : Twisted B)
  le (D : P → ℝ) : N.row D ≤ Y.row D
  top {D : P → ℝ} : D ∈ S.cone → Y.row D ≤ B.row (D + k • A)
  kill {D : P → ℝ} : D ∈ S.cone → Y.row (D + k • R) ≤ N.piece R D
  free {D : P → ℝ} : D ∈ S.cone → B.row (D + k • R) ≤ N.row (D + k • A)

theorem TwistedSubquotient.spans (β : TwistedSubquotient B A R k) (mR : R ∈ S.cone) (mD : D ∈ S.cone) : β.Y.piece R D ≤ β.Y.row (D + (k + r) • R⁺) ⊔ β.N.piece R D :=
  β.Y.piece_le mR mD k fun n => (β.kill (add_mem mD (nsmul_mem (show R⁺ ∈ _ from S.sup_mem mR (zero_mem _)) n))).trans (iSup_le fun i => β.N.le_piece (n + i))

namespace Crosses
variable [Limit.Divisors P] (r D₀) (h : Crosses S u v q x ξ) (l : j < Λ) (ge : (u + j • v⁺) ⊔ q ≤ u + j • v⁺ + 2 • ((u + j • v⁺) ⊔ q)⁺)

local notation "𝐑" => (u + j • v⁺) ⊔ q
set_option quotPrecheck false in
local notation "𝐗" => h.cross Λ

omit [Limit.Divisors P] in
include l in
theorem poles_le (t n : ℕ) : t • Λ • v⁺ + n • 𝐑⁺ ≤ t • (𝐗).A + n • 𝐑⁺ ∧ t • (𝐗).A + n • 𝐑⁺ ≤ (t + n) • (𝐗).A ∧ t • (𝐗).A + n • 𝐑⁺ ≤ t • Λ • v⁺ + (3 * t + n) • 𝐑⁺ :=
  ⟨by grw [(𝐗).fast.2.2.2], by grw [add_nsmul, (le_add_of_nonneg_right (posPart_nonneg v)).trans (h.bounds l).1], by grw [(h.bounds l).2.1]; exact le_of_eq (by module)⟩

theorem poles_mem (m : D ∈ S.cone) (h : Crosses S u v q x ξ) (t n : ℕ) : t • D + n • 𝐑⁺ ∈ S.cone := add_mem (nsmul_mem m t) (nsmul_mem (S.sup_mem h.mem_branch (zero_mem _)) n)

include l ge

theorem eventually_inside (M : ℕ) (ε0 : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ ⦃B : Bundle S r D₀⦄ (β : TwistedSubquotient B (𝐗).A (𝐑) k) ⦃t a : ℕ⦄, t + 4 * k ≤ a → a ≤ M * k →
    B.G (β.Y.piece (𝐑) (t • (𝐗).A) ⊓ (𝐗).lo B a a 0) (β.N.piece (𝐑) ((t + 2 * k) • (𝐗).A)) ≤ .ofReal (ε * (k ^ 2 * B.u)) := by
  have one : 1 ∈ (𝐗).degrees.sec 0 := S.mono (zero_smul ..).ge S.one
  filter_upwards [h.eventually_pure r D₀ (𝓐 := (𝐗).degrees.sec 0) l ge (fun _ l => ⟨0, fun _ _ _ _ _ _ _ _ => le_mul_of_one_le_left' l.le⟩) one M ε0] with k pure B β t a low high
  refine gauge_directed B.G β.Y.directed fun n => ?_
  specialize pure B (t := t + k) (b := a) (3 * (t + k) + n) (by omega) (by omega) high
  refine le_trans (B.G.mono (inf_le_inf ?_ ?_) ?_) pure
  · refine (β.top (h.poles_mem (𝐗).mem t n)).trans (B.mono (le_of_eq_of_le ?_ (h.poles_le l (t + k) n).2.2)); module
  · exact le_trans (sup_le_sup_right ((𝐗).hi_mono B (sub_le_sub_left (nsmul_le_nsmul_left (𝐗).U_nonneg (by omega : 2 * k ≤ a)) 0)) _) (le_times one)
  refine (β.free (h.poles_mem (𝐗).fast.1 ..)).trans (β.N.le_piece (3 * (t + k) + n + 3 * (polesPerDepth r + 1) * k) ((add_le_add (h.poles_le l ..).1 le_rfl).trans_eq ?_)); module

theorem eventually_word (tame : (𝐗).degrees.IsTame 𝓐) (one : 1 ∈ 𝓐) (M : ℕ) (ε0 : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ ⦃B : Bundle S r D₀⦄ (β : TwistedSubquotient B (𝐗).A (𝐑) k) ⦃t : ℕ⦄, t ≤ M * k →
    B.G (B.mul 𝓐 (β.Y.row (t • (𝐗).A))) (β.Y.row ((t + k) • (𝐗).A)) ≤ .ofReal (ε * (k ^ 2 * B.u)) ∧
    B.G (β.Y.row (t • (𝐗).A) ⊓ B.G.closure (B.mul 𝓐 (β.N.piece (𝐑) (t • (𝐗).A)))) (β.N.row ((4 * t + 3 * (polesPerDepth r + 8) * k) • (𝐗).A)) ≤ 2 * .ofReal (ε * (k ^ 2 * B.u)) := by
  filter_upwards [h.eventually_pure r D₀ l ge tame one (M + 8) ε0, eventually_narrow r D₀ tame one (M + 5) ε0, Filter.eventually_ge_atTop r] with k pure narrow late B β t le
  have up {a b : ℕ} (l : a ≤ b) : a • (𝐗).A ≤ b • (𝐗).A := nsmul_le_nsmul_left (𝐗).nonneg l
  have top {a} (l : a ≤ t + 4 * k) : β.Y.row (a • (𝐗).A) ≤ B.row ((t + 5 * k) • (𝐗).A) := (β.top (nsmul_mem (𝐗).mem a)).trans (B.mono ((add_nsmul ..).ge.trans (up (by omega))))
  replace narrow (Z : Twisted B) (sub : ∀ D, Z.row D ≤ β.Y.row D) {a} (l : a ≤ t + 3 * k) := narrow B (Z := fun i => Z.row ((a + i) • (𝐗).A)) (fun _ _ _ => Z.mono (up (by omega)))
    (fun _ c => times_le.2 fun _ m _ i => Z.mono (by rw [← add_assoc]; exact (add_nsmul ..).ge) (Z.keeps _ (nsmul_mem (𝐗).mem c) m (mem_map_of_mem i)))
    ((sub _).trans ((top (by omega)).trans (B.mono (up (by linarith only [le])))))
  refine ⟨narrow β.Y (fun _ => le_rfl) (t.le_add_right _), ?_⟩
  have split : β.N.piece (𝐑) (t • (𝐗).A) ≤ β.N.row ((t + 3 * k) • (𝐗).A) ⊔ (𝐗).lo B (2 * k) (t + 8 * k) 0 :=
    (β.N.piece_le h.mem_branch (nsmul_mem (𝐗).mem t) (2 * k) fun n => (β.le _).trans <| (β.top (add_mem (h.poles_mem (𝐗).mem t n) (nsmul_mem h.mem_branch _))).trans <|
      le_sup_of_le_left (b := (𝐗).hi B (0 - (t + 8 * k) • (𝐗).z)) <| le_of_le_of_eq (B.row_le_loc (𝐗).toChart (t + k + (n + 2 * k * (j + 2))) <| sub_nonneg.1 <|
        (add_nonneg (add_nonneg (nsmul_nonneg (sub_nonneg.2 ge) (2 * k)) (nsmul_nonneg (sub_nonneg.2 (h.bounds l).1) (n + 2 * k * (j + 2))))
          (add_nonneg (nsmul_nonneg (posPart_nonneg (𝐑)) (2 * k * j)) (nsmul_nonneg (posPart_nonneg v) (n + 4 * k)))).trans_eq (by module))
        ((h.hi_unit B l 0 (2 * k)).trans (h.map_hi ..)).symm).trans (sup_le_sup_right (β.N.mono ((h.poles_le l ..).2.1.trans (up (by omega)))) _)
  have contractedBandRow {a} (p : a ≤ t + 4 * k) := (top p).trans (B.mono (le_of_eq_of_le (by module) (h.poles_le l (t + 5 * k) 0).2.2))
  specialize pure B (t := t + 5 * k) (b := t + 8 * k) (3 * (t + 5 * k) + 0) (by omega) (by omega) (by linarith only [le])
  replace split := ((gc 𝓐).monotone_l split).trans (gc _).l_sup.le
  generalize B.mul 𝓐 ((𝐗).lo B (2 * k) (t + 8 * k) 0) = Z at split pure
  rw [two_mul]
  refine (B.G.triangle _ (β.Y.row (t • (𝐗).A) ⊓ (β.N.row ((t + 3 * k + k) • (𝐗).A) ⊔ Z)) _).trans (add_le_add ?_ ?_)
  · refine (B.G.anti_right (inf_le_inf_right _ inf_le_left)).trans ((B.G.self_inf ..).trans_le ((B.G.mono_left inf_le_right).trans ?_))
    rw [B.G.closure_left]
    exact (gauge_trans B.G (split.trans (sup_le_sup_left le_sup_right _))).trans ((B.G.anti_right le_sup_left).trans (narrow β.N β.le le_rfl))
  refine (gauge_trans B.G ((inf_le_inf_right _ (contractedBandRow (t.le_add_right _))).trans ?_)).trans ((B.G.anti_right ((β.free (h.poles_mem (𝐗).fast.1 ..)).trans
    (β.N.mono ((add_le_add ((h.poles_le l ..).1.trans (h.poles_le l ..).2.1) le_rfl).trans_eq (by module))))).trans pure)
  rw [sup_comm _ Z, ← inf_sup_assoc_of_le _ ((β.le _).trans (contractedBandRow (by omega)))]
  exact sup_le_sup_left (β.N.mono (up (by linarith only [t.zero_le, k.zero_le, (polesPerDepth r * k).zero_le]))) _

end FormsAsCovers.Summit.Far.Long.Crosses
