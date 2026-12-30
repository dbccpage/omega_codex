import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.BlockHullFiltration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.WideRayFrames
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.CornerBoundFromExcess

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open CategoryTheory RamanujanBound Transport QuaternionForms GaussianFoundations GaussianFoundations.Laurent Finset _root_.FormsAsCovers.Summit.Far.Line Subquotient₃
open GaussianFoundations.TestsBoundedBy (even)
open _root_.FormsAsCovers.Summit.Diagonal.Pairing
open Submodule (comap_mono map_le_iff_le_comap)
open Grand.Limit (Divisors)
open Grand.Variety (Consts Serves emb ev)
open FormsAsCovers.Bound.Flat (Values)
open Words (length)
open Lift (huge lean)
open scoped NNReal ENNReal

variable {K Ψ : Type} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {ε e : ℝ≥0}

section
variable {N : Type} {𝒱 : Values} [AddCommGroup N] [Module 𝒱.R N] {φ : Ψ →+* Module.End 𝒱.R N} {W W' : Words.Pair N 𝒱} {b lo Y Z : Submodule 𝒱.R N} {x : Ψ}

theorem word_takes (A : Subring Ψ) (central : x ∈ Submonoid.center Ψ) (le : Y ≤ Z.comap (φ x)) : word (length 𝒱) φ A Y ≤ (word (length 𝒱) φ A Z).comap (φ x) := by
  rw [word, word, ← Gauge.closure_comap]
  exact Gauge.closure_mono _ (Far.times_le.2 fun a m v i => Set.mem_of_eq_of_mem (s := (Far.times φ A Z).carrier)
    (LinearMap.congr_fun (Commute.map (Submonoid.mem_center_iff.1 central a).symm φ).eq v) (Far.mem_times m (le i)))

theorem gauge_part {J : Type} [Fintype J] {U V : J → Submodule 𝒱.R N} (j) : length 𝒱 (U j) (V j) ≤ length 𝒱 (.pi .univ U) (.pi .univ V) :=
  (single_le_sum (f := fun k => length 𝒱 (U k) (V k)) (fun _ _ => bot_le) (mem_univ j)).trans (Gauge.pi ..).ge

theorem IsGraded.moved {A R : Subring Ψ} {T J} (h : IsGraded A R T) (mem : ∀ x ∈ R, move J x ∈ R) : Far.times (φ.comp (moveHom J)) A Y ≤ word (length 𝒱) φ R (Far.times φ T Y) :=
  h.times_le.trans (Far.times_le.2 fun a m _ i => mem_word (φ := φ) (mem a m.2) <| le_word <|
    (Far.times_le (Z' := Far.times φ T Y)).2 (fun a m _ k => by rw [RingHom.comp_apply, moveHom_apply, move_central (h.central m)]; exact Far.mem_times m k) i)

theorem isGeneric_of (top : Far.IsFull K φ ∅ b) (bot : Far.IsFull K φ ∅ lo) (le : b ≤ Y ⊓ W.hi) (low : lo ≤ W.lo) (fin : length 𝒱 Y ⊥ ≠ ∞) (keeps : Y ≤ Y.comap (φ x)) (sends : Sends W W (φ x))
    (near : length 𝒱 Y b ≤ ε) (fills : length 𝒱 W.hi (b ⊔ W.lo) ≤ ε) (pure : length 𝒱 (b ⊓ W.lo) lo ≤ ε) : Line.IsGeneric φ W ((length 𝒱).real b (b ⊓ lo)) (4 * ε) x := by
  have size {U V} (l : U ≤ Y) : length 𝒱 U V ≠ ∞ := ne_top_of_le_ne_top fin (Gauge.mono _ l bot_le)
  replace near := (Gauge.mono_left _ (inf_le_left (b := W.hi))).trans near
  have key := abs_le.1 <| (top.abs_rank_le (G := length 𝒱) (Z' := b ⊓ lo) (Y' := Y ⊓ W.hi ⊓ W.lo) (x := x) (size (le.trans inf_le_left)) (fun a l _ m => ⟨top a l _ m.1, bot a l _ m.2⟩) inf_le_left le (inf_le_inf le low) inf_le_left
    (size inf_le_left) (inf_le_inf keeps sends.hi) (inf_le_inf (inf_le_inf keeps sends.hi) sends.lo)).trans
      (add_le_add (ENNReal.toReal_le_coe_of_le_coe near) (ENNReal.toReal_le_coe_of_le_coe (gauge_inf_le_add (lo := fun _ : Unit => W.lo) (j := ()) near pure le_rfl)))
  have into : (Y ⊓ W.hi).map (φ x) ≤ Y ⊓ W.hi := map_le_iff_le_comap.2 (inf_le_inf keeps sends.hi)
  rw [Gauge.real, Gauge.inf_right, Gauge.eq_zero _ into, inf_eq_left.2 into, zero_add] at key
  have up : length 𝒱 (W.hi.map (φ x)) W.lo ≤ ε + length 𝒱 ((Y ⊓ W.hi).map (φ x)) W.lo := by
    simp only [Gauge.map_left]
    exact (Gauge.triangle ..).trans (add_le_add fills ((Gauge.sup_le_add ..).trans (add_le_of_le_of_nonpos (Gauge.mono_left _ le) (Gauge.eq_zero _ sends.lo).le)))
  have small := size (V := W.lo) (into.trans inf_le_left)
  have a := ENNReal.toReal_le_add up ENNReal.coe_ne_top small
  have c := ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, small⟩) up) (Gauge.mono_left _ (Submodule.map_mono (inf_le_right (a := Y))))
  rw [Line.IsGeneric, sends.rank_eq, Gauge.real, abs_le]; rw [ENNReal.coe_toReal] at a; push_cast at key
  constructor <;> linarith only [key, a, c, ε.coe_nonneg]

end

theorem moves_of_letters {A I E Q} {Λ : Degrees K Ψ} (L : Words.Letters A I E Λ Q) ⦃R⦄ (h : Λ.IsRing L.S R) (x) (i : x ∈ R) : move L.J x ∈ R :=
  let ⟨y, m, e⟩ := h.exists_eq i (J' := .refl _) L.fix L.keeps fun _ => rfl; e ▸ (move_eq_self (.refl _) (Nominal.lies y) fun _ _ => rfl).symm ▸ m

variable {P P' α ι : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {H : (Summit.convex P).Convex} [Fintype α] [DecidableEq α] {Λ₀ Λ Λ' : Degrees K Ψ} {g : Deg H} {S : Diagonal.Pairing X'} {list : Option α → Terms X X'} {U : P' → ℝ} {t : ℝ} {π : Lined ι X X'}
  {δ₀ : π.link.Lowering S Λ₀} (s : Script list δ₀ n (t • g) U) (fl : Subquotient₃.Flow X Λ t) {γ : X.k →ₒ K} (u : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d)
  (u' : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ Λ'.sec d) {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : S.Scene c} [Algebra ℚ 𝓢.R] [BigLength 𝓢.R]
  (φ : Ψ →+* Module.End 𝓢.R 𝓢.N) (χ : Ψ →+* Module.End (valuesOf 𝓢).R (Block α → 𝓢.N)) (V V₁ V₂ : Widths Ψ) (Y : Block α → Submodule 𝓢.R 𝓢.N) (Y' Z' : Submodule 𝓢.R 𝓢.N)

local notation "𝐅" => Script.frame s u fl u'
local notation "𝐲" => Subquotient₃.formula (𝒱 := valuesOf 𝓢) (Script.onRows s 𝓢 0 none) fun a => Script.onRows s 𝓢 1 (some a)
local notation "𝐣" => moveHom (evenMap even)
local notation "𝐆" => length (valuesOf 𝓢)

theorem plain_eq (acts : ∀ x, φ (fl.back x) = s.b.base 𝓢 x) (same : 𝓢.G = 𝐆) (Z) : s.plain 𝓢 Z = word 𝐆 φ (𝐅).ring Z := by
  rw [Script.plain, same, show s.b.base 𝓢 = φ.comp fl.back.toRingHom from (RingHom.ext acts).symm]
  exact congrArg (𝐆).closure (iSup_image (f := fl.back) (t := s.b.frame.ring) (g := fun x => Z.map (φ x))).symm

variable (ε) in
structure Piece where
  acts (x : Ψ) : φ (fl.back x) = s.b.base 𝓢 x
  each (x : Ψ) : χ x = (φ x).compLeft _
  moves ⦃R : Subring Ψ⦄ : Λ'.IsRing (𝐅).S R → ∀ x ∈ R, move (evenMap even) x ∈ R
  (b hi : Submodule 𝓢.R (Block α → 𝓢.N))
  (lo r : Block α → Submodule 𝓢.R 𝓢.N)
  T : Submodule 𝓢.R 𝓢.N
  widths : V₁.of ≤ V.of ∧ V₂.of ≤ V.of
  le : (𝐆) (.pi .univ Y) b = 0 ∧ .pi .univ lo ≤ hi
  full : Far.IsFull K χ ∅ b ∧ Far.IsFull K χ ∅ (.pi .univ lo)
  steady : Steady (𝒱 := valuesOf 𝓢) χ ε (ring 𝐅 Fin.val V) (ring 𝐅 Fin.val V₂) b hi (.pi .univ lo)
  sends (j : Bool) : Sends steady.wide.pair steady.wide.pair (𝐲 j)
  plain : (𝐆) (word 𝐆 χ (𝐅).ring b) (.pi .univ Y) ≤ ε ∧ (𝐆) b ⊥ ≠ ∞
  twist : Far.times φ (V₁.of (4 * n)) (Y .main) ≤ T ∧ (𝐆) (s.plain 𝓢 T) T ≤ ε ∧ (𝐆) T ⊥ ≠ ∞
  dead : (𝐆) (.pi .univ (Function.update Y .main T) ⊓ steady.wide.pair.lo) (.pi .univ r) ≤ ε
  under : Y .top ⊓ r .top ≤ Y' ∧ T ⊓ r .main ≤ Z'

namespace Piece
variable {s fl u u' φ χ V V₁ V₂ Y Y' Z'} (x : Piece ε s fl u u' φ χ V V₁ V₂ Y Y' Z') {ρ : Ray n (centred n g) g (s.frame u fl u')} {A A₁ A₂ : Deg H}

abbrev wide := x.steady.wide.pair
abbrev top := x.steady.top.pair

theorem low_eq : x.wide.lo = .pi .univ fun j => word 𝐆 φ (ring 𝐅 Fin.val V) (x.lo j) := word_pi (𝒱 := valuesOf 𝓢) x.each _

theorem word_le (R : Subring Ψ) : word 𝐆 χ R (.pi .univ Y) ≤ word 𝐆 χ R x.b := (Gauge.le_closure_iff _).2 <| by
  rw [word, Gauge.closure_left, Far.times]; simp only [Gauge.iSup_eq_zero, Gauge.map_left]
  exact fun _ m => nonpos_iff_eq_zero.1 (((𝐆).anti_right fun _ k => Far.mem_times m k).trans x.le.1.le)

theorem le_hi : .pi .univ Y ≤ x.wide.hi := le_word.trans ((x.word_le _).trans (word_mono le_rfl x.steady.le.2))

theorem fills : (𝐆) x.wide.hi (.pi .univ Y ⊔ x.wide.lo) ≤ ↑(ε + ε) := via x.steady.wide.fills ((length_sup _).trans ((Gauge.mono_left _ le_word).trans x.plain.1))

theorem gauge_update_inf_word_le (j) : (𝐆) (Function.update Y .main x.T j ⊓ word 𝐆 φ (ring 𝐅 Fin.val V) (x.lo j)) (x.r j) ≤ ε := by
  refine (gauge_part (𝒱 := valuesOf 𝓢) (N := 𝓢.N) (J := Block α) (U := fun j => Function.update Y .main x.T j ⊓ word 𝐆 φ (ring 𝐅 Fin.val V) (x.lo j)) (V := x.r) j).trans (le_trans (Gauge.mono_left _ ?_) x.dead)
  exact le_inf (Submodule.pi_mono fun _ _ => inf_le_left) ((Submodule.pi_mono fun _ _ => inf_le_right).trans x.low_eq.ge)

include x in
theorem plain_eq (same : 𝓢.G = 𝐆) (Z) : s.plain 𝓢 Z = word 𝐆 φ (𝐅).ring Z := Wide.plain_eq s fl u u' φ x.acts same Z

theorem twist_le (same : 𝓢.G = 𝐆) : (𝐆) (Far.times (φ.comp 𝐣) (ring 𝐅 Fin.val V₁) (Y .main)) x.T ≤ ε := by
  refine le_trans (Gauge.mono_left _ ?_) x.twist.2.1
  rw [x.plain_eq same]; exact (IsGraded.moved (𝒱 := valuesOf 𝓢) (isGraded (U' := V₁) Fin.is_le le_rfl) (x.moves (𝐅).isRing)).trans (word_mono le_rfl x.twist.1)

set_option maxHeartbeats 400000 in
theorem isNear (h : Widens A V ρ) (same : 𝓢.G = 𝐆) : Wide.IsNear (ε + ε) s Y Y' Z' x.wide (Far.times (φ.comp 𝐣) (ring 𝐅 Fin.val V₁) (Y .main)) := by
  have fills := x.fills; have dead := x.gauge_update_inf_word_le; have near := x.twist_le same
  have top : (𝐆) (s.plain 𝓢 (Y .top)) (Y .top) ≤ ε := by
    rw [x.plain_eq same]
    exact (gauge_part (𝒱 := valuesOf 𝓢) (N := 𝓢.N) (J := Block α) (U := fun j => word 𝐆 φ (𝐅).ring (Y j)) (V := Y) Block.top).trans ((Gauge.mono_left _ ((word_pi (𝒱 := valuesOf 𝓢) x.each Y).ge.trans (x.word_le _))).trans x.plain.1)
  refine ⟨x.sends, x.le_hi, fills, ?_,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, x.twist.2.2⟩) ((Gauge.triangle ..).trans (add_le_add_left near _)), ?_, ?_⟩ <;> rw [x.low_eq]
  · exact (gauge_proj (G := 𝐆) (ι := Block α)).trans (gauge_inf_le_add (lo := fun j => word 𝐆 φ (ring 𝐅 Fin.val V) (x.lo j)) (j := Block.top) top (by simpa using dead .top) x.under.1)
  · rw [comap_single]
    refine le_trans (Gauge.mono _ (Far.times_le.2 fun a m v i => ?_) fun v m => ?_)
      (((Gauge.map_left ..).ge.trans (Gauge.mono_left _ (Submodule.map_comap_le (.single 𝓢.R (fun _ => 𝓢.N) Block.main) _))).trans fills)
    · exact Set.mem_of_eq_of_mem (s := x.wide.hi.carrier) (by rw [x.each]; exact Pi.single_op (fun _ => φ (𝐣 a)) (fun _ => map_zero _) _ v)
        (mem_word (x.moves h.frame.isRing a (ring_mono x.widths.1 m)) (x.le_hi (Submodule.le_comap_single_pi (i := .main) _ i)))
    obtain ⟨_, a, _, b, e⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 m)
    exact Submodule.mem_sup.2 ⟨_, a .main trivial, _, x.low_eq.le b .main trivial, by simpa using congrFun e .main⟩
  rw [comap_single]; exact gauge_inf_le_add (lo := fun j => word 𝐆 φ (ring 𝐅 Fin.val V) (x.lo j)) (j := Block.main) near (by simpa using dead .main) x.under.2

theorem isGeneric (h : Widens A₂ V₂ ρ) {a} (m : a ∈ (𝐅).ring ⊓ ring 𝐅 Fin.val V₂) : Line.IsGeneric (χ.comp 𝐣) x.top ((𝐆).real x.b (x.b ⊓ .pi .univ x.lo)) (4 * ε) a := by
  have mem := x.moves h.frame.isRing a m.2; have near := (Gauge.triangle ..).trans (add_le_of_le_of_nonpos x.plain.1 x.le.1.le)
  have := isGeneric_of (W := x.top) (x := move (evenMap even) a) x.full.1 x.full.2 (le_inf le_word (x.steady.le.2.trans le_word)) le_word
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, x.plain.2⟩) ((Gauge.triangle ..).trans (add_le_add_left near _))) (fun _ => mem_word (x.moves (𝐅).isRing a m.1))
    ⟨fun _ => mem_word mem, fun _ => mem_word mem⟩ near x.steady.top.fills ((Gauge.mono_left _ (inf_le_inf_left _ (word_mono x.steady.le.1 le_rfl))).trans x.steady.pure)
  obtain ⟨γ, e⟩ := exists_move_eq (evenMap even) a
  rwa [Line.IsGeneric, show ‖move (evenMap even) a‖ = ‖a‖ by rw [e]; simp] at this

theorem mem_actingElements {a z} (scalar : IsScalar s fl u u' φ z a) (hi : x.hi ≤ x.hi.comap (χ a)) (lo : .pi .univ x.lo ≤ (Submodule.pi .univ x.lo).comap (χ a)) : a ∈ actingElements (χ.comp 𝐣) x.wide 𝐲 := by
  have e : χ.comp 𝐣 a = χ a := congrArg χ (move_central scalar.central _)
  refine ⟨e ▸ ⟨word_takes _ scalar.central hi, word_takes _ scalar.central lo⟩, ?_⟩
  rw [e, x.each]; rintro (_ | _)
  exacts [(Block.sub.commute (scalar.comm 0 _)).add_left (.sum_left univ _ _ fun g _ => (Block.rel g).commute (scalar.comm 1 _)), Block.main.commute (scalar.comm 0 _)]

def preservingScalars : Set Ψ := {a | (∃ z, IsScalar s fl u u' φ z a) ∧ x.hi ≤ x.hi.comap (χ a) ∧ .pi .univ x.lo ≤ (Submodule.pi .univ x.lo).comap (χ a)}
def annihilatingScalars : Set Ψ := {a | a ∈ Submonoid.center Ψ ∧ x.hi ≤ (Submodule.pi .univ x.lo).comap (χ a)}

theorem kills {a} (m : a ∈ x.annihilatingScalars) (R) : word 𝐆 χ R x.hi ≤ (word 𝐆 χ R (.pi .univ x.lo)).comap (χ.comp 𝐣 a) := by
  rw [RingHom.comp_apply, moveHom_apply, move_central m.1]; exact word_takes _ m.1 m.2

end Piece
end FormsAsCovers.Summit.Far.Wide
