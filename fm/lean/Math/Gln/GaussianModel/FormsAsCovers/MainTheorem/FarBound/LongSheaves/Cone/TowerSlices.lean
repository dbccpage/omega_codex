import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.CodedWords
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.BlockTower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.WideWordApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology
open GaussianFoundations.TestsBoundedBy (even)
open _root_.FormsAsCovers.Summit.Far.Line (evenMap)
open Submodule (map_le_iff_le_comap comap_mono)
open Grand.Limit (Divisors IsConvex)
open Words (length)
open scoped NNReal ENNReal

theorem Wide.settled_hull {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {l : Filter I} {A : I → Diagonal.Native X} (L : ∀ i, (A i).Limit) {V : ∀ i, (A i).Sub}
    {D : I → P → ℝ} {m : ℝ≥0} (cv : ∀ i, IsConvex (D i)) (deep : ∀ E ∈ B.cone, 0 ≤ E ∧ ∀ x > (0 : ℝ), ∀ᶠ i in l, E ≤ x • D i)
    (size : ∀ᶠ i in l, Grand.ParametrisedFamilies.gauge _ ((L i).hull (V i) (D i + D i)) ⊥ ≤ m) : Double.Settled B l L fun i => (L i).hull (V i) (D i) := by
  have small {E} (k : E ∈ B.cone) : ∀ᶠ i in l, Grand.ParametrisedFamilies.gauge _ ((L i).hull (V i) (D i + E)) ⊥ ≤ m := (size.and ((deep E k).2 1 one_pos)).mono fun _ h =>
    (Gauge.mono_left _ (Diagonal.LatticeTranslates.spanned_mono (add_le_add le_rfl (h.2.trans_eq (one_smul ..))))).trans h.1
  refine ⟨fun i c => Diagonal.LatticeTranslates.spanned_keeps (by rw [sub_self]; exact Diagonal.wild_const c), ⟨m, by simpa using small (zero_mem _)⟩, fun {E} k =>
    ⟨fun i => (L i).hull (V i) (D i + E), ENNReal.tendsto_nhds_zero.2 fun ε pos => ?_, fun _ _ m => Diagonal.LatticeTranslates.spanned_keeps (by rwa [add_sub_cancel_left])⟩⟩
  have lim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 * d : ℝ))) (.inr (ENNReal.coe_ne_top (r := m)))
  obtain ⟨x, x0, le⟩ := (lim.eventually_le_const (by simpa using pos)).exists_gt
  filter_upwards [small k, (deep E k).2 x x0] with i a b using (Slow.spanned_gap (L i) (cv i) x0 ⟨le_add_of_nonneg_right (deep E k).1, add_le_add le_rfl b⟩ a).trans le

namespace End.Stairs
open Wild.Base (surface Fn ConstantUltraPower)
variable {P Ω₀ J α V 𝔽 : Type} [Graph.Meets 1 P] [AddCommGroup Ω₀] [Module ℚ Ω₀] {Ω : Submodule ℚ Ω₀} {X : Summit.Model P 2} {T : Far.Steady.Strip Ω} {τ : Far.Torus Ω₀ X} {Y : X.Over}
  [Algebra ℚ (Fn Y)] {r N : ℕ} {s : Stairs T τ Y r} [Fintype V] [OpField 𝔽] {sec : V → V → AddSubgroup 𝔽} {Λ : Degrees (ConstantUltraPower Y) (Fn Y)} {F : Λ.Frame sec} {ht : V → ℕ} {m η : ℝ≥0}

theorem IsScaleLevelFamily.dead {D₀ Q} {l : Filter α} {n w : α → ℕ} {x : ∀ i, s.StableSubquotientData J (n i) (w i) D₀ Q} (h : IsScaleLevelFamily l x m) (top : ∀ v, ht v ≤ N) (tame : ∀ n, (s.stage D₀ n).ρ.cross.degrees.IsTame F.ring)
    (pos : 0 < η) : ∀ᶠ i in l, ∀ ⦃U e⦄, s.IsFast (n i) e U → 2 * (N * e) ≤ s.G (n i) * (x i).k * s.Λ (n i) → ∀ a < Cone.steps (n i) ^ 6, letI k := (x i).k; letI A := (s.cross (n i)).A
      length (x i).B.V ((x i).β.Y.row ((s.G (n i) * k) • A) ⊓ word (length (x i).B.V) (x i).B.φ (Wide.ring F ht U) ((x i).lo a))
        ((x i).β.N.row ((4 * (s.G (n i) * k) + 3 * (Long.polesPerDepth r + 8) * k) • A)) ≤ η := by
  have each n := eventually_atTop.1 <| (s.foot.crosses Y).eventually_word r D₀ (s.allows n).long (s.foot.R_le (s.allows n).deep) (𝓐 := F.ring) (fun e l => (tame n e l).elim fun c k =>
    ⟨2 * c, fun _ _ _ _ _ G φ Z => (k G φ Z).trans (mul_le_mul' le_rfl (G.mono_left (times_mono (fun _ => ((surface Y ⊤).mono
      ((nsmul_le_nsmul_right (add_le_add le_rfl (s.foot.le.trans (s.foot.le_poles Y (s.allows n).le))) c).trans_eq (by module)) ·)) le_rfl)))⟩) F.ring.one_mem (s.G n)
      (ε := (η / 2 : ℝ≥0) / s.M n) (div_pos (by positivity) (one_pos.trans_le (s.stage D₀ n).one_le))
  choose least each using each
  filter_upwards [eventually_of_tendsto_curry h.late (.of_forall fun n => eventually_ge_atTop (s.G n * least n)),
    (h.long.2.comp (tendsto_fst.comp (h.late.mono_right curry_le_prod))).eventually_ge_atTop 5] with i late (wide : 5 ≤ s.G (n i)) U e fast short a lt
  have size : ENNReal.ofReal ((η / 2 : ℝ≥0) / s.M (n i) * ((x i).k ^ 2 * (x i).B.rows.u)) ≤ (η / 2 : ℝ≥0) := by
    have := (x i).B.rows.pos; have M1 : (1 : ℝ) ≤ s.M (n i) := (s.stage D₀ (n i)).one_le
    grw [← ENNReal.ofReal_coe_nnreal, show ((x i).k : ℝ) ≤ Cone.steps (n i) ^ 6 * (w i + 1) by norm_cast; nlinarith only [(x i).side.2, wide], (x i).size, div_mul_cancel₀ _ (by positivity)]
  replace each := (each (n i) (x i).k (by nlinarith only [(x i).side.1, late, NeZero.pos (Cone.steps (n i) ^ 6)]) (x i).β le_rfl).2
  have le := (x i).word_le (F := F) fast top short lt
  rw [show (x i).B.φ.comp (moveHom (.refl _)) = (x i).B.φ from RingHom.ext fun _ => by simp] at le
  rw [(s.foot.crosses Y).piece_eq (s.allows (n i)).long] at each
  exact ((length (x i).B.V).mono_left (inf_le_inf_left _ le)).trans (each.trans (by grw [size]; norm_cast; exact le_of_eq (by ring)))

end End.Stairs

namespace Long
variable {K F P₀ : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {S : Boxes.Surface K F P₀} {r : ℕ} {A R v D : P₀ → ℝ} (C : Boxes.Chart S)

section
variable {D₀} {B : Boxes.Bundle S r D₀} (Z : Twisted B)
include C

omit [Serves K F] in
theorem Twisted.isFull (D) : IsFull K B.φ ∅ (Z.row D) := fun a _ _ m => Z.mono (add_zero D).le (Z.keeps D (zero_mem _) (S.mono (zero_nsmul _).le (C.degrees.const 0 a)) ⟨_, m, rfl⟩)

omit [Serves K F] in
theorem Twisted.isFull_piece : IsFull K B.φ ∅ (Z.piece R D) := fun a l _ m =>
  (iSup_le fun n _ i => Z.le_piece n le_rfl (Z.isFull C _ a l _ i) : Z.piece R D ≤ (Z.piece R D).comap (B.φ (emb K F a))) m

theorem Twisted.word_keeps {O O' 𝓐 x} (ring : C.degrees.IsRing O' 𝓐) (count : Set.Countable O) (apart : Disjoint O' O) (comm : ∀ y, Lies Oᶜ y → Commute x (B.φ y))
    (cone : R ∈ S.cone ∧ D ∈ S.cone ∧ A ∈ S.cone) (top : ∀ D ∈ S.cone, Z.row D ≤ B.row (D + A)) (keeps : ∀ D, Z.row D ≤ (Z.row D).comap x) :
    word B.G B.φ 𝓐 (Z.piece R D) ≤ (word B.G B.φ 𝓐 (Z.piece R D)).comap x := by
  obtain ⟨c, tame⟩ := ring.tame 2 ENNReal.one_lt_two
  suffices key : times B.φ 𝓐 (Z.piece R D) ≤ (word B.G B.φ 𝓐 (Z.piece R D)).comap x by
    rw [word, ← Gauge.closure_comap, Gauge.le_closure_iff] at key ⊢; rwa [Gauge.closure_left]
  refine iSup₂_le fun a m => map_le_iff_le_comap.2 (iSup_le fun n u i => ?_)
  have mem := add_mem cone.2.1 (nsmul_mem (S.sup_mem cone.1 (zero_mem _)) n)
  have more := add_mem mem (nsmul_mem C.mem c)
  have le : times B.φ (C.degrees.sec c) (Z.row (D + n • R⁺)) ≤ B.row (D + n • R⁺ + c • C.A + A) := iSup₂_le fun _ k => (Z.keeps _ (nsmul_mem C.mem c) k).trans (top _ more)
  have fin : B.G (word B.G B.φ 𝓐 (Z.row (D + n • R⁺))) ⊥ ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    ((B.G.closure_left ..).trans_le ((tame B.G B.φ _).trans (mul_le_mul_right ((B.G.mono_left le).trans (B.small (add_mem more cone.2.2))) _)))
  exact ring.natural (φ := B.φ) (φ' := B.φ) x count apart (fun y _ l => LinearMap.congr_fun (comm y l)) Set.countable_empty bot_le (Z.isFull C _) fin (Y := Z.piece R D)
    (fun _ m => Z.le_piece n le_rfl (keeps _ m)) (mem_word m (le_word i))

end

theorem gauge_update {R N J : Type} [Ring R] [AddCommGroup N] [Module R N] [Fintype J] [DecidableEq J] (G : Gauge R) (Y V : J → Submodule R N) (j) {M Z} :
    G (.pi .univ (Function.update Y j M) ⊓ .pi .univ V) (.pi .univ (Function.update V j Z)) ≤ G (M ⊓ V j) Z := by
  refine (G.mono_left ?_).trans ((G.pi (fun k => Function.update Y j M k ⊓ V k) _).trans ((Fintype.sum_eq_single j fun k ne => G.eq_zero (by simp [ne])).trans (by simp))).le
  exact fun _ m k t => ⟨m.1 k t, m.2 k t⟩

open Subquotient₃ (Script Block valuesOf)
open Tower (sheet)
variable {P P' α ι : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d n : ℕ} [NeZero r] {X : Summit.Model P d} {X' : Summit.Model P' r} {H : (Summit.convex P).Convex}
  [Fintype α] [DecidableEq α] {Λ₀ Λ : Degrees K F} {g : Deg H} {Θ : Diagonal.Pairing X'} {list : Option α → Subquotient₃.Terms X X'} {U : P' → ℝ} {t : ℝ} {ℓ : Lined ι X X'} {δ₀ : ℓ.link.Lowering Θ Λ₀}
  {s : Script list δ₀ n (t • g) U} {fl : Subquotient₃.Flow X Λ t} {u : ∀ c, ∃ (d : ℕ) (s : Fˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d} {C} {u' : ∀ c, ∃ (d : ℕ) (s : Fˣ), ∀ x ∈ Λ.sec c, s * x ∈ C.degrees.sec d}
  {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : Θ.Scene c} [Algebra ℚ 𝓢.R] [RamanujanBound.BigLength 𝓢.R] {π : Boxes.Link S X'} {w : X'.self.flat.Fn →+* Module.End (valuesOf 𝓢).R 𝓢.N} {D₀}
  {B : Block α → Boxes.Rows S r D₀ (Boxes.space (valuesOf 𝓢) (w.comp π.j))} {T : Tower A R v B} {k₁ : ℕ} {γ : Site ↪ Site}

local notation "𝐅" => Script.frame s u fl u'
local notation "𝐆" => length (valuesOf 𝓢)

set_option maxHeartbeats 800000 in
theorem Tower.HasSmallDefect.exists_piece {a a' e δ ε κ G V V₁ V₂ Y' Z' M} {Y : Block α → Submodule 𝓢.R 𝓢.N} {ρ : Line.Ray n (Line.centred n g) g 𝐅} (h : T.HasSmallDefect k₁ a a' δ) (cone : D ∈ S.cone)
    (j : F →ₒ X'.self.flat.Fn) (eq : ∀ x, j x = π.j x) (acts : ∀ x, w (π.j (move γ (fl.back x))) = s.b.base 𝓢 x) (contracts : Contracts 𝓢)
    (wild : ∀ e, T.IsWild k₁ γ (even '' s.Q) (s.wild 𝓢 κ e)) (apart : Disjoint (𝐅).S (even '' s.Q)) (moves : ∀ ⦃R⦄, C.degrees.IsRing (𝐅).S R → ∀ x ∈ R, move (evenMap even) x ∈ R)
    (wide : Wide.Widens G V ρ) (widths : V₁.of ≤ V.of ∧ V₂.of ≤ V.of) (le : ∀ k, (𝐆) (Y k) (T.hull k (T.gen k 0) 0) = 0) : letI β := T.whole k₁ γ; letI φ := (w.comp π.j).comp (moveHom γ); letI χ := (sheet B γ).φ
    Wide.Steady (𝒱 := valuesOf 𝓢) χ ε (Wide.ring 𝐅 Fin.val V) (Wide.ring 𝐅 Fin.val V₂) (T.blocks 0) (β.Y.piece R D) (β.N.piece R D) →
    (𝐆) (β.Y.row ((e : ℕ) • A) ⊓ word 𝐆 χ (Wide.ring 𝐅 Fin.val V) (β.N.piece R D)) (β.N.row (a' • A)) + (𝐆) (M ⊓ T.hull .main (T.rel (T.m + T.m)) 0) Z' ≤ ε →
    (𝐆) (word 𝐆 χ (𝐅).ring (T.blocks 0)) (.pi .univ Y) ≤ ε ∧ (𝐆) (T.blocks 0) ⊥ ≠ ∞ →
    times φ (V₁.of (4 * n)) (Y .main) ≤ M ∧ (𝐆) (s.plain 𝓢 M) M ≤ ε ∧ (𝐆) M ⊥ ≠ ∞ → (𝐆) M (T.hull .main (T.gen .main 0) (e • A)) = 0 →
    Y .top ⊓ T.hull .top (T.rel (T.m + T.m)) 0 ≤ Y' →
      ∃ x : Wide.Piece ε s fl u u' φ χ V V₁ V₂ Y Y' Z', x.b = T.blocks 0 ∧ x.hi = β.Y.piece R D ∧ .pi .univ x.lo = β.N.piece R D := by
  intro steady dead plain twist inside under
  have low : (T.whole k₁ γ).N.piece R D = _ := Twisted.piece_pi (ψ := (Tower.diagonal _ _ _).comp (w.comp π.j)) (fun _ => rfl) (T.blockSubquotient k₁ · |>.N) R D
  have comm e y (l : Lies (even '' s.Q)ᶜ y) : Commute (s.wild 𝓢 κ e) ((sheet B γ).φ y) := by
    obtain ⟨M, x, lies, comm, e⟩ := (wild e).form
    rw [← e, show (sheet B γ).φ y = _ from congrArg ((Tower.diagonal _ _ _).comp w) (Tower.move_link γ j eq y).symm]
    exact (comm _).mul_left (((j.lies_iff.2 l).apart lies disjoint_compl_left).commute.symm.map (((Tower.diagonal _ _ _).comp w).comp (moveHom γ)))
  have keeps (y : FreeRing _) : FreeRing.lift (Sum.elim (s.wild 𝓢 κ) fun e => (s.b.base 𝓢 (s.letter e)).compLeft _) y ∈ steady.wide.pair.ring := by
    induction y with
    | neg_one => simp
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | mul _ _ a b => rw [map_mul]; exact mul_mem a b
    | of e =>
      rw [FreeRing.lift_of]; obtain e | e := e
      · have key (Z : Twisted (sheet B γ).rows.bundle) := Z.word_keeps C wide.frame.isRing (s.countable.image even) apart (comm e) ⟨T.mem.2.1, cone, nsmul_mem T.mem.1 (T.g + T.k + r + k₁ + r)⟩
        exact ⟨fun _ m => key _ (fun _ => (T.whole k₁ γ).top) ((wild e).keeps · |>.1) m, fun _ m => key _ (fun D m => ((T.whole k₁ γ).le D).trans ((T.whole k₁ γ).top m)) ((wild e).keeps · |>.2) m⟩
      have m := (Wide.mem_of_flat (V := V) ρ (Wide.letter_mem_flat e)).2
      rw [Sum.elim_inr, ← acts]; exact ⟨fun _ => mem_word (φ := (sheet B γ).φ) m, fun _ => mem_word (φ := (sheet B γ).φ) m⟩
  have sends b := Set.mem_of_eq_of_mem (s := steady.wide.pair.ring.carrier) (s.lift_poly 𝓢 contracts κ b).symm (keeps _)
  have full := (T.whole k₁ γ).N.isFull_piece (R := R) (D := D) C
  have sub : (T.whole k₁ γ).N.piece R D ≤ (T.whole k₁ γ).Y.piece R D := iSup_mono fun _ => (T.whole k₁ γ).le _
  have null {U V : Block α → Submodule 𝓢.R 𝓢.N} (h : ∀ k, (𝐆) (U k) (V k) = 0) : (𝐆) (.pi .univ U) (.pi .univ V) = 0 := (Gauge.pi ..).trans (Finset.sum_eq_zero fun k _ => h k)
  generalize (T.whole k₁ γ).N.piece R D = lo at *
  subst low
  refine ⟨⟨acts, fun _ => rfl, moves, _, _, _, Function.update (fun k => T.hull k (T.rel (T.m + T.m)) 0) .main Z', M, widths, ⟨null le, sub⟩, ⟨fun a _ _ m k t =>
    Diagonal.LatticeTranslates.spanned_keeps (by rw [sub_self, ← π.pull.map_zero]; exact π.sec (zero_mem _) (S.copy _ (S.mono (zero_nsmul _).le (C.degrees.const 0 a)))) (m k t), full⟩,
    steady, fun b => ⟨(sends b).1, (sends b).2⟩, plain, twist, le_trans ?_ dead, by simpa using under⟩, rfl, rfl, rfl⟩
  refine (Subquotient₃.length_via (.pi .univ fun k => T.hull k (T.rel (T.m + T.m)) 0)).trans (add_le_add ((Gauge.triangle _ _ ((T.whole k₁ γ).Y.row (e • A) ⊓ steady.wide.pair.lo) _).trans
    (add_le_of_nonpos_of_le ((Gauge.inf_inf ..).trans (add_nonpos (null (V := (T.blockSubquotient k₁ · |>.Y.row (e • A))) fun k => ?_).le (Gauge.self ..).le)) (Gauge.anti_right _ ?_))) ?_)
  · refine nonpos_iff_eq_zero.1 (((𝐆).anti_right (T.hull_le_blockSubquotient_row k _)).trans ?_)
    obtain rfl | ne := eq_or_ne k .main
    · rw [Function.update_self]; exact inside.le
    rw [Function.update_of_ne ne]; exact ((𝐆).anti_right (T.hull_mono k le_rfl (zero_nsmul A ▸ T.le e.zero_le))).trans (le k).le
  · exact fun _ m k t => T.blockSubquotient_row_le_hull k h.far (h.deep k) (m k t)
  exact (Gauge.mono_left _ (inf_le_inf_right _ inf_le_left)).trans (gauge_update _ Y _ _)

end Long
end FormsAsCovers.Summit.Far
