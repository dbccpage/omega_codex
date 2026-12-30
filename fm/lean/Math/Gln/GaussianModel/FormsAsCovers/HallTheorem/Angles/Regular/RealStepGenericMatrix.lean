import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.ConeCentralCharge
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.WongNarrowSections

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing

variable {r : ℕ} {s : Setting r} {σ τ : Stability s.D} {η : ℚ} {a b : ℕ} {θ ε : ℝ} {X N Q : s.D}

structure RealStep (σ τ : Stability s.D) (η : ℚ) (a b : ℕ) : Prop where
  pos : 0 < η ∧ 0 < a
  speed : ∃ S ≥ 0, Speed σ S
  turns : σ.Turns σ.toSlicing (s.T η).obj (1 / 2)
  mass (Y : s.D) : σ.mass ((s.T η).obj Y) ≤ 2 * σ.mass Y
  proj (t : ℝ) (Y : s.D) : η * b * τ.proj t Y = b * σ.proj t ((s.T η).obj Y) - a * σ.proj t Y
  lower : σ.Raises τ.toSlicing id 0
  upper : τ.Raises σ.toSlicing id π

theorem rk_pow (σ : Stability s.D) (θ X n) : σ.rk θ (pow X n) = n * σ.rk θ X := by simpa using dim_pow (σ.rankFn θ) X n

namespace RealStep

variable (h : RealStep σ τ η a b)

include h

theorem comap (c : ℚ) : RealStep (σ.comap (s.T c)) (τ.comap (s.T c)) η a b := by
  have e (d X) : (s.T d).obj ((s.T c).obj X) ≅ (s.T c).obj ((s.T d).obj X) := s.sum (c + d) X ≪≫ (s.sum (c + d) X).symm
  have t {d ε} (t : σ.Turns σ.toSlicing (s.T d).obj ε) : (σ.comap (s.T c)).Turns (σ.comap (s.T c)).toSlicing (s.T d).obj ε :=
    ⟨fun _ X b => (t.below (E := (s.T c).obj X) b).of_iso (e d X), fun _ X b => (t.above (E := (s.T c).obj X) b).of_iso (e d X)⟩
  exact ⟨h.pos, h.speed.imp fun _ k => ⟨k.1, fun d => t (k.2 d)⟩, t h.turns, fun Y => by simpa [σ.mass_iso (e η Y)] using h.mass ((s.T c).obj Y),
    fun θ Y => (h.proj θ ((s.T c).obj Y)).trans (by rw [(σ.proj_additive θ).iso (e η Y)]; rfl), fun _ X => h.lower (E := (s.T c).obj X),
    fun _ X => h.upper (E := (s.T c).obj X)⟩

theorem up (l : σ.below θ X) : σ.below θ ((s.T η).obj X) := let ⟨_, p, k⟩ := h.speed; k.up p h.pos.1.le l

theorem down (u : σ.above θ ((s.T η).obj X)) : σ.above θ X := let ⟨_, p, k⟩ := h.speed; (k.above p u h.pos.1.le).of_iso (s.nil X)

theorem back (l : σ.below θ ((s.T η).obj X)) : σ.below (θ + 1 / 2) X := σ.below_iff.2 fun _ u => (Perp.map_iff (s.T η)).1 (l.perp (h.turns.above u))

theorem above (u : τ.above θ X) : σ.above θ X := (raises_id_iff.1 h.lower u).mono

theorem of_sub (u : τ.above (θ - π / 2) X) (t : IsExt N X Q) (l : σ.below (θ + π / 2) N) (v : σ.above (θ - π / 2) Q) :
    a * σ.proj θ N ≤ b * σ.proj θ ((s.T η).obj N) :=
  sub_nonneg.1 <| h.proj θ N ▸ mul_nonneg (by have := h.pos.1; positivity) (τ.proj_nonneg ⟨t.above₁ u (raises_id_iff.1 h.upper v), (h.lower l).mono⟩)

theorem above_twist (u : τ.above (θ - π / 2) X) : σ.above (θ - π / 2) ((s.T η).obj X) := by
  have := two_le_pi
  obtain ⟨A, Q, t, c⟩ := exists_cut_twist σ η (θ - π / 2) X
  have w : σ.Between _ _ A := ⟨t.above₁ (h.above u) (h.down c.3), h.back c.2⟩
  refine c.1.above₂ (.zero (Functor.map_isZero _ (by_contra fun n => ?_))) c.3
  have p := σ.proj_nonneg (θ := θ - π) (Between.mono ⟨h.turns.above w.1, c.2⟩)
  rw [σ.proj_sub_pi] at p
  linarith [h.of_sub u t w.2.mono (h.down c.3), mul_pos (Nat.cast_pos.2 h.pos.2) (σ.proj_pos w n), mul_nonneg b.cast_nonneg p]

theorem sub (u : τ.above (θ - π / 2) X) (g : N ⟶ X) : a * (σ.rankFn θ).r g ≤ b * (σ.rankFn θ).r ((s.T η).map g) := by
  have := two_le_pi
  obtain ⟨C, _, t⟩ := IsTri.cone (σ.loι (θ + π / 2) N ≫ g)
  obtain ⟨I, p, i, e, w, t₁, _, t₂⟩ := exists_image (σ := σ.toSlicing.comap (s.T η)) (θ := θ - π / 2) t
    (show σ.below _ _ from (h.up (σ.below_lo ..)).mono) (h.above_twist u)
  replace w : σ.Between (θ - π / 2) (θ + π / 2) ((s.T η).obj I) := Between.mono (b := θ - π / 2 + π) ⟨w.1, w.2⟩
  have hi : σ.above (θ - π / 2) ((s.T η).obj _) := (σ.toSlicing.comap (s.T η)).above_hi _ C
  have lo : σ.below (θ - π / 2) ((s.T η).obj _) := (σ.toSlicing.comap (s.T η)).below_lo _ C
  obtain ⟨_, _, t₃⟩ := IsTri.cone (σ.loι (θ + π / 2) I ≫ i)
  obtain ⟨_, _, o, -⟩ := (σ.isTri _ I).exists_octahedron t₁ t₃
  have T := (σ.isExt (θ + π / 2) I).map (s.T η)
  refine le_trans ?_ ((h.of_sub u t₃.isExt (σ.below_lo ..) (o.isExt.above₂ (σ.above_hi ..).mono (h.down hi))).trans ?_) <;> gcongr
  · rw [← rank_lo_comp (a := θ + π / 2) g, ← e, ← σ.rk_eq_proj ((h.down w.1).between_lo _), σ.rk_lo _, ← dim_rankFn]
    exact (RankFn.left ..).trans (RankFn.le_tgt ..)
  · refine le_trans ?_ ((σ.rankFn θ).right ((s.T η).map (σ.loι (θ + π / 2) N)) _)
    rw [← Functor.map_comp, ← e, Functor.map_comp, RankFn.onto_comp _ (rank_of_below (t₂.map _) lo), rank_of_above (t₁.map _) hi, dim_rankFn,
      ← σ.rk_eq_proj ⟨T.above₁ w.1 (h.turns.above (σ.above_hi ..)), h.up (σ.below_lo ..)⟩]
    simpa [σ.rk_of_above (θ := θ - π) (h.turns.above (σ.above_hi (θ + π / 2) I))] using σ.rk_le₁ T θ

theorem quot (l : τ.below (θ - π / 2) X) (q : X ⟶ Q) : b * (σ.rankFn θ).r ((s.T η).map q) ≤ a * (σ.rankFn θ).r q := by
  have := two_le_pi
  obtain ⟨C, _, t⟩ := IsTri.cone (q ≫ σ.hiπ (θ - π / 2) Q)
  obtain ⟨I, p, i, e, w, t₁, _, t₂⟩ := exists_image t (h.upper l) (σ.above_hi ..)
  obtain ⟨A, P, T, c⟩ := exists_cut_twist σ η (θ - π / 2) I
  have wP : σ.Between _ _ P := ⟨h.down c.3, T.below₃ (h.back c.2) w.2⟩
  have k := τ.proj_nonneg (θ := θ - π) (E := P) (Between.mono ⟨raises_id_iff.1 h.upper wP.1,
    T.below₃ (h.lower (h.back c.2)) (t₂.isExt.below₂ l (h.lower (σ.below_lo ..)).mono)⟩)
  rw [τ.proj_sub_pi, neg_nonneg] at k
  refine le_trans ?_ ((sub_nonpos.1 (h.proj θ P ▸ mul_nonpos_of_nonneg_of_nonpos (by have := h.pos.1; positivity) k)).trans ?_) <;> gcongr
  · rw [← RankFn.comp_inj _ _ (RankFn.inj _ ((σ.isTri (θ - π / 2) Q).map (s.T η)) (by rw [dim_rankFn]; exact σ.rk_of_below (h.up (σ.below_lo ..)))),
      ← Functor.map_comp, ← e, Functor.map_comp, ← σ.rk_eq_proj ⟨c.3, (h.up wP.2).mono⟩]
    exact (RankFn.left ..).trans ((RankFn.le_tgt ..).trans (by rw [dim_rankFn, σ.rk_cuts c, σ.rk_of_below c.2, zero_add]))
  · rw [← rank_comp_hi (a := θ - π / 2) q, ← e, RankFn.onto_comp _ (rank_of_below t₂ (σ.below_lo ..)), rank_of_above t₁ (σ.above_hi ..), dim_rankFn,
      ← σ.rk_eq_proj wP.mono]
    simpa [σ.rk_of_below (θ := θ + π) (h.back c.2)] using σ.rk_le₃ T θ

theorem grows {μ : s.D → ℝ} (le : ∀ X, σ.mass X ≤ μ X) (θ) : Grows (σ.rankFn θ) μ (s.T η) := fun δ pos => by
  obtain ⟨S, S0, speed⟩ := h.speed
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt pos S
  obtain ⟨d, d0, d1⟩ := exists_pos_rat_lt e0
  obtain ⟨k, x, span⟩ := s.span η h.pos.1 d d0
  refine ⟨k, fun N X g => ⟨fun i => (x i).app X, _, σ.loι (θ + π / 2 - δ) N ≫ g, ?_, ?_⟩⟩
  · have := rk_le_of_above σ (θ := θ) (σ.above_hi (θ + π / 2 - δ) N) pos.le
    grw [σ.mass_hi_le, le, ← dim_rankFn] at this
    linarith [(σ.rankFn θ).sylvester (σ.loι (θ + π / 2 - δ) N) g, (σ.rankFn θ).exact (σ.isTri (θ + π / 2 - δ) N), (σ.rankFn θ).le_tgt (σ.hiπ (θ + π / 2 - δ) N)]
  obtain ⟨Q, q, t⟩ := IsTri.cone (biproduct.desc fun i => g ≫ (x i).app X)
  have := (σ.rankFn θ).add_le_dim <| span ((s.T η).map (σ.loι (θ + π / 2 - δ) N ≫ g) ≫ q ≫ σ.hiπ (θ - π / 2) Q)
    (fun i => by rw [← (x i).naturality_assoc]; simpa using σ.loι _ N ≫= biproduct.ι _ i ≫= t.zero =≫ σ.hiπ _ Q) fun b m j p =>
      ((speed.below S0 ((speed (-d)).below (σ.below_lo ..)) m.1).shift (θ := θ - π / 2) j (by
        have : (1 : ℝ) ≤ j := mod_cast p
        rw [Rat.cast_neg, abs_neg, abs_of_pos (mod_cast d0)]; grw [d1, small, ← this]; angles)).perp (σ.above_hi ..)
  rw [rank_comp_hi q] at this
  linarith [(σ.rankFn θ).exact t]

theorem low (g : N ⟶ X) : a * (σ.rankFn θ).r g ≤ b * (σ.rankFn θ).r ((s.T η).map g) + a * σ.mass (τ.lo (θ - π / 2) X) := by
  have h₁ := h.sub (τ.above_hi (θ - π / 2) X) (g ≫ τ.hiπ _ X)
  rw [Functor.map_comp] at h₁; grw [(σ.rankFn θ).left ((s.T η).map g)] at h₁
  have h₂ : (σ.rankFn θ).r g ≤ (σ.rankFn θ).r (g ≫ τ.hiπ (θ - π / 2) X) + σ.mass (τ.lo (θ - π / 2) X) := by
    grw [← σ.rk_le_mass θ, ← dim_rankFn]
    linarith [(σ.rankFn θ).sylvester g (τ.hiπ (θ - π / 2) X), (σ.rankFn θ).exact (τ.isTri (θ - π / 2) X), (σ.rankFn θ).le_src (τ.loι (θ - π / 2) X)]
  linarith [mul_le_mul_of_nonneg_left h₂ a.cast_nonneg]

theorem high (g : N ⟶ X) : a * (σ.rankFn θ).r g ≤ b * (σ.rankFn θ).r ((s.T η).map g) +
    (a * σ.rk θ X - b * σ.rk θ ((s.T η).obj X) + 2 * b * σ.mass (τ.hi (θ - π / 2) X)) := by
  obtain ⟨_, q, T⟩ := IsTri.cone g
  have h₁ := h.quot (τ.below_lo (θ - π / 2) X) (τ.loι _ X ≫ q)
  rw [Functor.map_comp] at h₁; grw [(σ.rankFn θ).right _ q] at h₁
  have h₂ : (σ.rankFn θ).r ((s.T η).map q) ≤ (σ.rankFn θ).r ((s.T η).map (τ.loι (θ - π / 2) X) ≫ (s.T η).map q) + 2 * σ.mass (τ.hi (θ - π / 2) X) := by
    grw [← h.mass, ← σ.rk_le_mass θ, ← dim_rankFn]
    linarith [(σ.rankFn θ).sylvester ((s.T η).map (τ.loι (θ - π / 2) X)) ((s.T η).map q), (σ.rankFn θ).exact ((τ.isTri (θ - π / 2) X).map (s.T η)),
      (σ.rankFn θ).le_tgt ((s.T η).map (τ.hiπ (θ - π / 2) X))]
  rw [← dim_rankFn, ← dim_rankFn, ← RankFn.exact _ T, ← RankFn.exact _ (T.map (s.T η))]
  linarith [mul_le_mul_of_nonneg_left h₂ b.cast_nonneg]

variable {x : pow X a ⟶ pow ((s.T η).obj X) b} {q : pow ((s.T η).obj X) b ⟶ Q} (t : IsTri x q)

include t

theorem rk_low : σ.rk (θ - π) Q ≤ a * σ.rk θ X - (σ.rankFn θ).r x + 2 * b * σ.mass (τ.lo (θ - π / 2) X) := by
  obtain ⟨e, t₁⟩ := t.inv
  obtain ⟨d, t₂⟩ := t₁.inv
  have h₁ := (σ.rankFn θ).exact t₁; have h₂ := (σ.rankFn θ).exact t₂; have h₃ := (σ.rankFn θ).le_src d
  simp only [dim_rankFn, σ.rk_shift, rk_pow, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h₁ h₂ h₃
  grw [σ.rk_le₂ ((τ.isExt (θ - π / 2) X).map (s.T η)), σ.rk_of_above (θ := θ - π) (h.above_twist (τ.above_hi ..)), σ.rk_le_mass, h.mass] at h₃
  linarith

theorem rk_high : σ.rk θ Q ≤ b * σ.rk θ ((s.T η).obj X) - (σ.rankFn θ).r x + a * σ.mass (τ.hi (θ - π / 2) X) := by
  obtain ⟨d, t₁⟩ := t.rot
  have h₁ := (σ.rankFn θ).exact t₁; have h₂ := (σ.rankFn θ).exact t; have h₃ := (σ.rankFn θ).le_tgt d
  simp only [dim_rankFn, σ.rk_shift, rk_pow, Int.cast_one, one_mul] at h₁ h₂ h₃
  grw [σ.rk_le₂ (τ.isExt (θ - π / 2) X), σ.rk_of_below (θ := θ + π) (E := τ.lo (θ - π / 2) X) (h.upper (τ.below_lo ..)), σ.rk_le_mass] at h₃
  linarith

theorem cone
    (generic : ∀ v, (∀ ⦃N⦄ (g : N ⟶ X), a * (σ.rankFn θ).r g ≤ b * (σ.rankFn θ).r ((s.T η).map g) + v) → a * (σ.rankFn θ).dim X - (σ.rankFn θ).r x ≤ v + ε) :
    σ.rk (θ - π) Q ≤ (a + 2 * b) * σ.mass (τ.lo (θ - π / 2) X) + ε ∧ σ.rk θ Q ≤ (a + 2 * b) * σ.mass (τ.hi (θ - π / 2) X) + ε := by
  have rk (θ X n) : σ.rk θ (pow X n) = n * σ.rk θ X := by simpa using dim_pow (σ.rankFn θ) X n
  rw [dim_rankFn] at generic
  exact ⟨by linarith [h.rk_low (θ := θ) t, generic _ fun _ => h.low], by linarith [h.rk_high (θ := θ) t, generic _ fun _ => h.high]⟩

end RealStep

end FormsAsCovers.Hall.Angles.Regular
