import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.CoverData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ApproximateAnnihilation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.EmbeddingHypotheses

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Covers

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open GaussianFoundations.Galois
open Robustness.Middle (Legs)
open scoped Grand.Volume
open scoped ENNReal
open Robustness.Whole (Net levels IsOdd parts)

local notation "𝐐" => Robustness.Whole.Level

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n} {P₀ P : Type} [Divisors P₀] [Divisors P] {d₀ d : ℕ}
  [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {half : Far.Halves.Half X₀ X π} {Q : ℕ → P₀ → ℝ} {H : (convex P).Convex}
  {N K l : ℕ} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ} {α : Type}

set_option maxHeartbeats 1600000

theorem Setting.near_nil [Consts (Legs 𝔠) X.self.Fn] {far} {E : Middle.Scene 𝔠 X N far} (A : Setting E H c T l 𝓣 ε) (γ) (z : Fin l) (row : α → E.β) (b t) (a : Option α)
    {𝒯 : ∀ q : E.I × ℕ, Set (E.S q.1).Φ} (wide : ∀ i, ∀ θ > (0 : ℝ), ∀ᶠ m in late, ∀ φ ∈ 𝒯 (i, m), ∃ U, IsConvex U ∧ U ≤ ↑(θ • (A.r (i, m)).Z + a.elim 0 fun a =>
      (A.level b - A.level (row a)) • (A.r (i, m)).Z + A.extra b (i, m) - A.extra (row a) (i, m) - A.z z (i, m)) ∧ A.coeff.hom i φ ∈ limits A.𝓐 U) :
    (A.input γ).Sends 𝒯 (a.elim ((A.input γ).nil t b) ((A.input γ).row t <| row ·)) ((A.input γ).nil t b) := by
  let U (j y q) : A.Sub q := ⨆ i, E.clock.fst.row E.Q ((A.pieceAt j i b).lat y) (t - (A.piece j i).s) q
  have based (j) : A.Based (Robustness.Bridge.placed ∅) (U j) := Based.iSup fun i => (A.pieceAt j i b).based (t - (A.piece j i).s)
  have key (U₀ : ∀ q, A.Sub q) (h : ∀ q : E.I × ℕ, ∀ θ > (0 : ℝ), ∀ ⦃D φ⦄, IsConvex D → D ≤ ↑(θ • (A.r q).Z + a.elim 0 fun a =>
      (A.level b - A.level (row a)) • (A.r q).Z + A.extra b q - A.extra (row a) q - A.z z q) → φ ∈ limits A.𝓐 D → ∀ j,
        U₀ q ≤ (U j (A.level b + θ) q).comap ((A.S q).ρ (up _ φ))) :=
    ((based true).inf (based false)).near_span γ (b := b) (𝒯 := 𝒯) (U₀ := U₀) fun i => eventually_nhdsWithin_of_forall fun θ (p : 0 < θ) =>
      (wide i θ p).mono fun m k φ mem _ ξ x => let ⟨_, cv, le, mem⟩ := k φ mem; ⟨h (i, m) θ p cv le mem true x, h (i, m) θ p cv le mem false x⟩
  obtain _ | a := a
  · have := key (fun q => A.subAt true t b q ⊓ A.subAt false t b q) fun q θ p D φ _ le mem j => le_trans (b := A.subAt j t b q) (by cases j; exacts [inf_le_right, inf_le_left])
      (iSup_le fun i => ((A.pieceAt j i b).takes (W := ∅) (A.le_level b) (le_add_of_nonneg_right p.le) _ q φ
      (limits_mono _ (le.trans_eq (by simp)) mem) ((OpField.lies _).mono (by simp))).trans (Submodule.comap_mono (le_iSup_of_le i le_rfl)))
    exact this
  have := key (A.rowAt t (row a)) fun q θ p D φ cv le mem j => by
    have := (A.pieceAt j (some z) b).takes_piece (B := (A.wholeAt (row a)).B) (low := (A.wholeAt (row a)).low) (high := (A.wholeAt (row a)).high) (q := q) (A.le_level (row a))
      ((A.le_level b).trans (le_add_of_nonneg_right p.le)) cv (le.trans_eq (by simp only [Option.elim, Setting.piece, Setting.whole]; push_cast; module)) mem t
    exact le_trans this (Submodule.comap_mono (le_iSup_of_le (some z) (by rw [show t - (A.piece j (some z)).s = t from sub_zero t])))
  exact this

variable {R : Net half Q H} {B : half.AveragingModelData 𝔠.M.X Q true} {F : Robustness.Whole.Level → Type} [∀ q, OpField (F q)] [∀ q, Algebra ℚ (F q)] {U : Set (X.self.all.Alg H)}
  {Z : Robustness.Whole.Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H))} {own : ∀ j, ∃ D, IsConvex D ∧ B.Z.W j = π D}

def isOdd_net {𝓑 : R.Rows N} : letI := B.consts; ∀ (A : Setting (R.scene B F U Z own 𝓑) H c T l 𝓣 ε), (∀ i φ, A.coeff.hom i φ = φ) → ∀ t q,
    IsOdd (Diagonal.flatGroundFieldEmbedding (A.Y' q)) (B.nearlyExactPairing q.1.1) (parts (A.input freeCoverPerm) t q) := fun A same t q =>
  letI := B.consts
  let j : UltraPower X.F tripleUltrafilter →ₒ (A.Y' q).flat.Fn := ⟨up _, fun g => (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun f => by
    rw [UltraPower.smul_mk, up_mk, up_mk]; exact (congrArg mk₃ (funext fun x => map_smul (Transport.ground (A.Y' q)) g (f x))).trans (smul_mk₃ ..).symm, norm_hom _⟩
  { j := j
    ρ := A.all freeCoverPerm q
    eq φ ξ := congrArg (fun φ => A.all freeCoverPerm q (up _ φ) ξ) (same q.1 φ).symm
    same := up_raise _
    closed := A.closed _ q
    injects _ _ _ _ _ _ _ _ _ := (B.weaves q.1.1).pure.isInjects (j := j) (up_mk _)
    spans b := A.odd freeCoverPerm q freeCoverPerm_smul b t }

theorem Plane.absorbs (𝔭 : Plane (2 * frank n - 2) R) {N0 : 0 < N} {𝓑} {allows : 𝔭.Allows 𝓑} {mem} {k : ℝ} (k0 : 0 < k) {j : ℕ} (le : j ∈ Finset.Icc 1 K) (lt : K < N) :
    letI := B.consts; ∀ (A : Setting (R.scene B F U Z own (𝔭.rows N0 allows mem)) H c T l 𝓣 ε) (γ t z), (∀ i φ, A.coeff.hom i φ = φ) →
      A.𝓐 = .range (emb half.B.L (Far.Halves.moved X₀ X half.change).F) → (∀ q, (A.r q).Z = k • R.ray q) →
      (∀ (a b : 𝓑) q, (A.level b - A.level a) • (A.r q).Z + A.extra b q - A.extra a q = 𝔭.row b q - 𝔭.row a q) → (∀ᶠ q in levels, (R.ray q - A.z z q).1 ∈ half.cone) →
      (A.input γ).Absorbs t K j fun q => j • (R.h q.1 + R.ray q) + A.z z q := by
  classical
  letI := B.consts
  intro A γ t z same base ray step small
  obtain ⟨one, le⟩ := Finset.mem_Icc.1 le
  let E := R.scene B F U Z own (𝔭.rows N0 allows mem)
  have low : j ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨one, le.trans lt.le⟩
  let ψ (q : 𝐐) : Deg H := (R.exists_regraded_reading q).choose (j • (R.h q.1 + R.ray q) : Deg H)
  have read (q : 𝐐) : ψ q = (j : ℝ) • (R.ω q.1 + R.ray q) := by
    simp only [ψ, ← Nat.cast_smul_eq_nsmul ℝ]; exact (R.exists_regraded_reading q).choose_spec.2.1 j j.cast_nonneg
  have top : (E.index (K + 1)).1.1 = ((K : ℝ) + 1, (K : ℝ) + 1) := by simp [E, show max 1 (min (K + 1) N) = K + 1 by omega, -Nat.cast_max]
  let gap (a : Option {a : 𝓑 // a.1 ≤ ((j : ℝ), (j : ℝ))}) (q) : Deg H := a.elim 0 fun a => 𝔭.row (K + 1, K + 1) q - 𝔭.row a.1 q - A.z z q
  refine (A.input γ).absorbs Subtype.val (𝒯 := fun a q => R.between B (gap a q) q) (fun a no s => Robustness.Whole.eventually_levels.2 (.of_forall fun i => ?_))
    (fun s => R.bounds B _ (fun a q => ?_) fun a => .inl (small.mono fun q m => ?_)) fun a => A.near_nil γ z _ _ t a fun i θ p =>
      (𝔭.between_subset B i (mul_pos p k0)).mono fun m h φ i => (h i).imp fun _ => .imp_right (.imp (·.trans_eq ?_) (by rw [same, base]; exact id))
  · obtain ⟨D, cv, e⟩ := R.own i
    filter_upwards [𝔭.empty allows (a := a) (b := ⟨_, mem j low⟩) (fun l => no ⟨⟨a, l⟩, rfl⟩) (Divisors.smul_mem (abs_nonneg (j - s : ℝ)) cv) i] with m zero
    refine bot_unique (le_trans (IsCleared.sections_le_of_le (show (ψ (i, m) - (s : ℝ) • R.ω i - 𝔭.row a (i, m) : Deg H).1 ≤ _ from ?_)) zero.le)
    rw [read (i, m), map_smul, ← e, 𝔭.eq]
    exact le_of_eq_of_le (by push_cast; module) (add_le_add (smul_le_smul_of_nonneg_right (le_abs_self _) (R.le i).1) le_rfl)
  · obtain _ | a := a
    · exact (add_zero _).ge
    change ((K + 1) • (R.h q.1 + R.ray q) - (j • (R.h q.1 + R.ray q) + A.z z q) + (ψ q - (s : ℝ) • R.ω q.1 - 𝔭.row a.1 q) : Deg H).1 ≤ _
    rw [read]
    refine (le_add_of_nonneg_right (smul_nonneg (show (0 : ℝ) ≤ K + 1 - j by rify at le; linarith) (sub_nonneg.2 (R.le q.1).2.2))).trans_eq ?_
    simp only [gap, Option.elim, 𝔭.eq]; push_cast; module
  · obtain _ | a := a
    · exact half.cone.zero_mem
    exact Set.mem_of_eq_of_mem (by simp only [gap, Option.elim, 𝔭.eq]; push_cast; module) (add_mem m (𝔭.gap_mem (b := (K, K)) (a.2.trans (by simpa using le)) q))
  simp only [step, gap]
  rw [ray, ← top, mul_smul]; rfl

theorem _root_.FormsAsCovers.Summit.Robustness.Whole.Net.isBedded [Finite α] {N' m} {η : ℝ} {𝓑 : R.Rows N'} {𝕋 : 𝐐 → Summit.Near.EvenSiteBaseChange X.self} {g : α → 𝐐 → Deg H} (late : N + d ≤ K)
    (wide : 2 * K + d + 3 ≤ N') (pη : 0 < η) (nonneg : ∀ᶠ q in levels, 0 ≤ (R.h q.1 + R.ray q).1)
    (small : ∀ᶠ q in levels, Transport.AreSmall X.self (.range (g · q |>.1)) ((N : ℝ)⁻¹ • (R.h q.1 + R.ray q))) :
    letI := B.consts; letI E := R.scene B (𝕋 · |>.base.C) U Z own 𝓑; letI h q := R.h q.1 + R.ray q
    ∀ (D : Middle.Input E T m) (S : D.Sheet) (M), S.IsBuilt → E.terms.Good (Formal.gen M) → (∀ x ∈ M.gen, x.src = none) →
      (∀ q, Nonempty (IsOdd (𝕋 q) (B.nearlyExactPairing q.1.1) (parts D S.ω q))) → (∀ i, ∀ k ∈ Finset.Icc 1 N, D.Absorbs S.ω K k fun q => k • h q + g i q) →
      (∀ n ∈ Finset.Icc 1 (2 * (K + 1)), ∀ᶠ q in levels, Ranks.koszulHomologyLength₃ (R.ample q).axes (Robustness.Whole.read S M q) (n • h q) ≤ η) →
      Robustness.Whole.IsAdmissibleSetting N (Robustness.Whole.coverApproxConstantCost d (K + 1) * η) levels (𝕋 := 𝕋) R.ample (⟨U, Z ·, ∅⟩) (fun q => .range (g · q |>.1)) (Robustness.Whole.read S M) := by
  letI := B.consts
  intro D S M built good src odd clears reg
  obtain ⟨F, blocks⟩ := Robustness.Whole.exists_frame_of_absorbs built good src (by omega) fun p : α × Finset.Icc 1 N => clears p.1 _ p.2.2
  refine Robustness.Whole.Frame.isBedded (𝕋 := 𝕋) (am := R.ample) (κ := (⟨U, Z ·, ∅⟩)) F
    (fun q => (odd q).some.isBed R.big.nonneg (Robustness.Whole.full_parts D S.ω q) (blocks q).some) (by omega) (by omega) pη (fun _ _ => Robustness.Whole.val_one) (fun q => ?_) nonneg small reg
  rintro _ ⟨n, k, a, ⟨i, e⟩, rfl⟩
  obtain rfl := Subtype.ext e
  exact ⟨(i, ⟨n, k⟩), rfl⟩

end FormsAsCovers.Summit.Robustness.Covers
