import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SpecialFibreAngles

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Real FormsAsCovers.Tests Mods Sheaves Cox

variable {P : Type} {Z V D : P → ℝ} {a : ℝ}

theorem le_of_splits {T : Sheaves P} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
    [Pretriangulated 𝒟] [IsTriangulated 𝒟] {σ : Stability 𝒟} {𝒜 : Angles T Z σ} (s : 𝒜.Splits V D) (f : T.Flat Z V) (p : 0 ≤ V) {t} (test : T.IsTest (T.LiesOn Z) a t)
    (zero : ∀ M, T.LiesOn Z M → T.Kills D M → t M = 0) {M} (m : T.LiesOn Z M) (k : T.Kills (V + D) M) : |t M| ≤ 8 * 𝒜.c ^ 2 * a * T.mass (T.cone V M) := by
  have := 𝒜.pos; have := test.nonneg
  obtain ⟨X, rfl⟩ := 𝒜.range.1 m
  obtain ⟨θ, ab⟩ := σ.exists_above X
  refine (𝒜.slices f p (a := a * 𝒜.c) (Q := fun X => T.Kills (V + D) (𝒜.q X)) (g := fun X => |t (𝒜.q X)|) (θ := θ) (by positivity) s.cuts
    (fun t => 𝒜.additive test.1 t ▸ abs_add_le ..) (fun θ X w k => ?_) k ab.mono fun _ _ => le_rfl).trans (by grw [𝒜.le_mass, 𝒜.q_cn_eq_cone ⟨f.div, p⟩]; linarith)
  obtain ⟨φ, I, Q, K, -, C, -, e, x, -, c, -, k⟩ := s.image w k
  grw [𝒜.additive test.1 x, zero _ (𝒜.liesOn I) k, zero_add, test.le (𝒜.liesOn Q), 𝒜.mass_le, mul_assoc, σ.isNorm.iso (𝒜.iso ((𝒜.q_cn_eq_cone ⟨f.div, p⟩).trans e.symm)), σ.mass_cuts c]
  gcongr; exact le_add_of_nonneg_left (σ.mass_nonneg _)

section
variable {T : Sheaves P} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒟] [IsTriangulated 𝒟] {σ : Stability 𝒟} (𝒜 : Angles T Z σ)

variable (σ) in
def sliced (g : 𝒟 → ℝ) : ℕ → ℝ → 𝒟 → ℝ
  | 0, _, _ => 0
  | n + 1, θ, B => g (σ.lo θ B) + sliced g n (θ + π / 2) (σ.hi θ B)

theorem sliced_le (f : T.Flat Z V) (p : 0 ≤ V) {B C θ} (ab : σ.above (θ - π / 2) B) (le : ∀ φ ≥ θ - π, σ.rk φ (𝒜.cn V B) ≤ σ.rk φ C) (n) :
    sliced σ (σ.mass <| 𝒜.cn V ·) n θ B ≤ 8 * σ.mass C := by
  let G (θ) := σ.mass (σ.hi θ C)
  have rk (φ) : σ.rk φ C ≤ G (φ - π / 2) - G (φ + π / 2) := by
    grw [σ.rk_eq_slice, σ.proj_le, σ.norm_Z_le]
    linarith [σ.mass_cuts (σ.cuts_hi (a := φ - π / 2) (b := φ + π / 2) (by angles) C)]
  let Φ (θ) := G (θ - 3 * π / 2) + 2 * G (θ - π) + G (θ - π / 2)
  refine le_trans (b := 2 * Φ θ) ?_ (by simp only [Φ, G]; grw [σ.mass_hi_le, σ.mass_hi_le, σ.mass_hi_le]; linarith)
  induction n generalizing B θ with
  | zero => simp only [Φ, G, sliced]; grw [← σ.mass_nonneg, ← σ.mass_nonneg, ← σ.mass_nonneg]; simp
  | succ n ih =>
    have t := 𝒜.isExt_cn ⟨f.div, p⟩ (σ.isExt θ B)
    have s := ab.between_lo θ
    have lo := 𝒜.below_cone₂ f p s.2
    have this (φ) (l : θ - π ≤ φ) (l' : φ ≤ θ - π / 2) : σ.rk φ (𝒜.cn V (σ.lo θ B)) ≤ G (φ - π / 2) - G (φ + π / 2) := by
      linarith [σ.rk_le₁ t φ, σ.rk_of_above (θ := φ - π) (𝒜.above_cone₂ f p (σ.above_hi θ B)), le φ l, rk φ]
    grw [sliced, ih (σ.above_hi θ B).mono fun φ l => by linarith [σ.rk_le₃ t φ, σ.rk_of_below (θ := φ + π) lo, le φ (by angles)],
      Angles.mass_le_rk σ (𝒜.above_cone₂ f p s.1).mono lo, ← 𝒜.rk_ker f p s.1 s.2.mono, 𝒜.rk_ker (θ := θ - π / 2) f p s.1.mono s.2.mono,
      this (θ - π) le_rfl (by angles), this (θ - π / 2) (by angles) le_rfl]
    exact le_of_eq (by simp only [Φ]; ring_nf)

theorem le_of_nsmul [𝒜.HasImages] {W t} {c : ℝ} (w : T.Flat Z W ∧ 0 ≤ W) (d : T.Flat Z D ∧ 0 ≤ D) (test : T.IsTest (T.LiesOn Z) a t) (c0 : 0 ≤ c) {n : ℕ}
    (hi : ∀ X θ, T.Kills (n • D) (𝒜.q X) → T.Kills (n • D) (𝒜.q (σ.hi θ X))) (le : ∀ ⦃M⦄, T.LiesOn Z M → T.Kills D M → |t M| ≤ c * T.mass (T.cone W M))
    ⦃M⦄ (m : T.LiesOn Z M) (k : T.Kills (n • D) M) : |t M| ≤ 64 * 𝒜.c ^ 2 * c * n * T.mass (T.cone W M) := by
  have := 𝒜.pos
  have e : T.Eff W := ⟨w.1.div, w.2⟩
  obtain ⟨X, rfl⟩ := 𝒜.range.1 m
  obtain ⟨θ, ab⟩ := σ.exists_above X
  refine (𝒜.slices w.1 w.2 (a := 8 * 𝒜.c * c * n) (Q := fun X => T.Kills (n • D) (𝒜.q X)) (g := fun X => |t (𝒜.q X)|) (θ := θ) (by positivity)
    (fun k θ => ⟨𝒜.kills_lo (d.1.nsmul n) (nsmul_nonneg d.2 n) k θ, hi _ θ k⟩) (fun t => 𝒜.additive test.1 t ▸ abs_add_le ..) ?_ k ab.mono fun _ _ => le_rfl).trans
    (by grw [𝒜.le_mass, 𝒜.q_cn_eq_cone e]; linarith)
  clear! X θ hi
  intro θ X s k
  let ρ X := σ.rk θ (𝒜.cn W X) + σ.rk (θ - π / 2 - π) (𝒜.cn W X)
  have mass {X} (s : σ.Between (θ - π / 2) θ X) : σ.mass (𝒜.cn W X) ≤ 2 * ρ X := by
    linarith [Angles.mass_le_rk σ (𝒜.above_cone₂ w.1 w.2 s.1).mono (𝒜.below_cone₂ w.1 w.2 s.2), 𝒜.rk_ker w.1 w.2 s.1 s.2.mono, 𝒜.rk_ker (θ := θ - π / 2) w.1 w.2 s.1.mono s.2.mono]
  have rk φ Y : σ.rk φ Y ≤ σ.mass Y := by grw [σ.rk_eq_slice, σ.proj_le, σ.norm_Z_le]; exact (σ.mass_hi_le ..).trans (σ.mass_lo_le ..)
  refine le_trans (b := 4 * 𝒜.c * c * n * ρ X) ?_ (by simp only [ρ]; grw [rk, rk]; linarith)
  induction n generalizing X with
  | zero => simpa [T.kills_zero.1 (zero_nsmul D ▸ k)] using test.le (𝒜.liesOn X)
  | succ n ih =>
    obtain ⟨I, Q, K, X', _, eq, -, x, y, cut, kQ, kI⟩ := Angles.HasImages.image (𝒜 := 𝒜) (θ := θ - 3 * π / 4) d.1 (d.1.nsmul n) d.2 (nsmul_nonneg d.2 n) s.mono
      (succ_nsmul' D n ▸ k)
    have i : σ.Between (θ - π / 2) θ I := ⟨x.above₁ s.1 cut.3, y.below₂ ((𝒜.turn d.1.neg eq θ).1 s.2) cut.2.mono⟩
    have l : ρ I ≤ ρ X := by
      linarith [σ.rk_le₂ (𝒜.isExt_cn e y) θ, σ.rk_of_below (θ := θ) (𝒜.below_cone₂ w.1 w.2 cut.2), σ.rk_le₁ (𝒜.isExt_cn e x) (θ - π / 2 - π),
        σ.rk_of_above (θ := θ - π / 2 - π - π) (𝒜.above_cone₂ w.1 w.2 cut.3), 𝒜.rk_tw (θ := θ) (X := 𝒜.cn W X) d.1.neg,
        σ.rk_iso (θ := θ) (𝒜.iso (X := 𝒜.cn W X') (X' := 𝒜.tw (-D) (𝒜.cn W X)) (by rw [𝒜.q_tw, 𝒜.q_cn_eq_cone e, 𝒜.q_cn_eq_cone e, eq, T.cone_twist e d.1.neg.1]))]
    grw [𝒜.additive test.1 x, abs_add_le, ih I i kI, le (𝒜.liesOn Q) kQ, ← 𝒜.q_cn_eq_cone e, 𝒜.mass_le, σ.isNorm.le₃ (𝒜.isExt_cn e x), mass i, mass s, l]
    push_cast; linarith

theorem le_of_flat [𝒜.HasImages] {W t} {c : ℝ} (v : T.Flat Z V ∧ 0 ≤ V) (w : T.Flat Z W ∧ 0 ≤ W) (d : T.Flat Z D ∧ 0 ≤ D) (test : T.IsTest (T.LiesOn Z) a t) (c0 : 0 ≤ c)
    (hi : ∀ X θ, T.Kills (V + D) (𝒜.q X) → T.Kills (V + D) (𝒜.q (σ.hi θ X)))
    (le : ∀ ⦃M⦄, T.LiesOn Z M → T.Kills D M → |t M| ≤ c * T.mass (T.cone W M)) {M} (m : T.LiesOn Z M) (k : T.Kills (V + D) M) :
    |t M| ≤ 8 * 𝒜.c ^ 2 * (a * T.mass (T.cone V M) + c * (1 + 8 * 𝒜.c ^ 2 * (T.cost 1 + 1)) * T.mass (T.cone W M)) := by
  have := 𝒜.pos; have := test.nonneg; have := cost_cut_constant_pos (T := T) le_rfl
  have eV : T.Eff V := ⟨v.1.div, v.2⟩; have eW : T.Eff W := ⟨w.1.div, w.2⟩
  obtain ⟨X, rfl⟩ := 𝒜.range.1 m
  obtain ⟨θ, ab⟩ : ∃ θ, σ.above (θ - π / 2) X := (σ.exists_above X).imp fun _ h => h.mono
  obtain ⟨n, b⟩ : ∃ n : ℕ, σ.below (θ - π / 2 + n * (π / 2)) X := by
    obtain ⟨φ, b⟩ := σ.exists_below X
    obtain ⟨n, l⟩ := Archimedean.arch (φ - θ + π) pi_div_two_pos
    exact ⟨n, b.mono (by rw [nsmul_eq_mul] at l; angles)⟩
  suffices |t (𝒜.q X)| ≤ 𝒜.c * (a * sliced σ (σ.mass <| 𝒜.cn V ·) n θ X + c * (1 + 8 * 𝒜.c ^ 2 * (T.cost 1 + 1)) * sliced σ (σ.mass <| 𝒜.cn W ·) n θ X) by
    grw [this, sliced_le 𝒜 v.1 v.2 ab fun _ _ => le_rfl, sliced_le 𝒜 w.1 w.2 ab fun _ _ => le_rfl, 𝒜.le_mass, 𝒜.le_mass, 𝒜.q_cn_eq_cone eV, 𝒜.q_cn_eq_cone eW]; linarith
  clear m
  induction n generalizing X θ with
  | zero =>
    grw [test.le (𝒜.liesOn X), 𝒜.mass_le, σ.mass_zero (Slicing.Between.isZero ⟨ab, b⟩ (by simp))]; simp [sliced]
  | succ n ih =>
    have f := v.1.add d.1; have p := add_nonneg v.2 d.2
    obtain ⟨I, Q, K, -, C, -, e, x, -, cut, -, kill⟩ := Angles.HasImages.image (𝒜 := 𝒜) (θ := θ - π / 2) v.1 d.1 v.2 d.2 (ab.between_lo θ).mono (𝒜.kills_lo f p k θ)
    have q : σ.mass Q ≤ σ.mass (𝒜.cn V (σ.lo θ X)) := by
      rw [σ.isNorm.iso (𝒜.iso ((𝒜.q_cn_eq_cone eV).trans e.symm)), σ.mass_cuts cut]; exact le_add_of_nonneg_left (σ.mass_nonneg _)
    have l : σ.mass (𝒜.cn W Q) ≤ 8 * 𝒜.c ^ 2 * (T.cost 1 + 1) * σ.mass (𝒜.cn W (σ.lo θ X)) := by
      grw [𝒜.mass_cn_le_of_cuts w.1 w.2 cut, 𝒜.le_mass (𝒜.cn W C), 𝒜.q_cn_eq_cone eW, e, T.cone_comm eW eV, ← 𝒜.q_cn_eq_cone eW, mass_third (T.ext_cone eV _),
        v.1.neg.mass_le (𝒜.liesOn _), 𝒜.mass_le]; linarith
    grw [𝒜.additive test.1 (σ.isExt θ X), 𝒜.additive test.1 x, abs_add_three, le (𝒜.liesOn I) kill, test.le (𝒜.liesOn Q), ← 𝒜.q_cn_eq_cone eW, 𝒜.mass_le, 𝒜.mass_le,
      σ.isNorm.le₁ (𝒜.isExt_cn eW x), l, q, ih (σ.hi θ X) (hi X θ k) (θ + π / 2) (σ.above_hi θ X).mono ((b.between_hi θ).2.mono (by push_cast; angles)), sliced, sliced]
    linarith

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r n₀ : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {K : Cox 𝔸 P} (reg : RegularFrom 𝔸 n₀) {u u' : P → ℝ} {g g' : G}

theorem liesOn_lo {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {σ : Stability (𝔸.Mod R)} (leg : K.IsLeg u) (leg' : K.IsLeg u') (eq : (u ⊔ 0) ⊓ (u' ⊔ 0) = Z)
    (d : Z ∈ (K.sheaves reg R).Div) (m : IsMild σ) (θ M) (on : (K.sheaves reg R).LiesOn Z (ob M)) : (K.sheaves reg R).LiesOn Z (ob (σ.lo θ M)) := by
  have e {u} (h : K.IsLeg u) : (K.sheaves reg R).Eff (u ⊔ 0) :=
    ⟨by simpa [sup_add, sup_comm] using Sheaves.mem_div (T := K.sheaves reg R) (add_mem h.2.1 h.2.2), le_sup_right⟩
  subst eq
  exact (leg.liesOn_lo m (on.mono fun _ _ => inf_le_left) θ).inf (leg'.liesOn_lo m (on.mono fun _ _ => inf_le_right) θ) (e leg) (e leg') d

theorem exists_slight (leg : K.IsLeg u) (leg' : K.IsLeg u') (eq : (u ⊔ 0) ⊓ (u' ⊔ 0) = Z) (p : 0 ≤ K.ord g) (p' : 0 ≤ K.ord g') :
    ∃ c ≥ 0, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], letI T := K.sheaves reg R; Z ∈ T.Div → T.Flat Z (K.ord g) → ∀ ⦃a t⦄, T.IsTest (T.LiesOn Z) a t →
      (∀ M, T.LiesOn Z M → T.Kills (K.ord g') M → t M = 0) → ∀ ⦃M⦄, T.LiesOn Z M → T.Kills (K.ord g + K.ord g') M → |t M| ≤ c * a * T.mass (T.cone (K.ord g) M) := by
  obtain ⟨v, h⟩ := Grand.GradedComplexes.exists_standard r n₀
  choose w t using 𝔸.eventually_turns
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v + w (-𝔸.h) + w g + w g' + w (-g) + w (g + g')⟩
  refine ⟨8 * s.C ^ 2, by positivity, fun R _ _ _ d flat a _ test zero _ => ?_⟩
  obtain ⟨σ, h⟩ := h s (by simp only [s]; omega) _ reg R
  have t (a) (l : w a ≤ v + w (-𝔸.h) + w g + w g' + w (-g) + w (g + g')) : σ.Turns σ.toSlicing (tw a).obj (1 / 10) := t a s l R σ h
  have := two_le_pi
  have m : IsMild σ := (t _ (by omega)).below.mono
  have lo := liesOn_lo reg leg leg' eq d m
  have on (a l) : K.TurnsOn σ reg Z a (1 / 10) := fun _ _ _ => ⟨((t a l).below ·), ((t a l).above ·)⟩
  refine le_of_splits (𝒜 := angles lo m (one_pos.trans_le s.one_le_C) fun M => ⟨h.mass_le M, h.norm_le M⟩) ⟨fun {X} k θ => ?_,
    fun {X θ} b k => ⟨θ - 3 * π / 4, hasImage lo p p' (on _ (by omega)) (on _ (by omega)) (on _ (by omega)) (by simp) (by linarith) b.mono k⟩⟩ flat p test zero
  have c := (stabilityOn lo).cuts θ X
  have q {M : 𝔸.Mod R} := K.killed_ord (M := M) (g := g + g') (by simpa using add_nonneg p p')
  rw [← map_add] at k ⊢
  exact (Kills.cuts (σ := σ) (y := K.form _) (t (g + g') (by omega)).above (by linarith) ⟨c.1.map (K.on R reg _).part.ι, c.2, c.3⟩ (q.1 k)).imp q.2 q.2

theorem exists_cones (leg : K.IsLeg u) (leg' : K.IsLeg u') (eq : (u ⊔ 0) ⊓ (u' ⊔ 0) = Z) : ∃ b ≥ 0, ∀ ⦃g g'⦄, 0 ≤ K.ord g → 0 ≤ K.ord g' →
    ∃ c ≥ 0, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], letI T := K.sheaves reg R; Z ∈ T.Div → T.Flat Z (K.ord g) → ∀ ⦃a t⦄, T.IsTest (T.LiesOn Z) a t →
      (∀ M, T.LiesOn Z M → T.Kills (K.ord g') M → t M = 0) → ∀ ⦃V D M⦄ ⦃n : ℕ⦄, T.Flat Z V ∧ 0 ≤ V → T.Flat Z D ∧ 0 ≤ D → D ≤ K.ord g + K.ord g' → T.LiesOn Z M →
        T.Kills (V + n • D) M → |t M| ≤ a * (b * T.mass (T.cone V M) + c * n * T.mass (T.cone (K.ord g) M)) := by
  obtain ⟨v, h⟩ := Grand.GradedComplexes.exists_standard r n₀
  obtain ⟨w, t⟩ := 𝔸.eventually_turns (-𝔸.h)
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v + w⟩
  refine ⟨8 * s.C ^ 2, by positivity, fun g g' p p' => ?_⟩
  obtain ⟨c, c0, le⟩ := exists_slight reg leg leg' eq p p'
  refine ⟨8 * s.C ^ 2 * (64 * s.C ^ 2 * c) * (1 + 8 * s.C ^ 2 * ((2 * 1) ^ Cox.const r n₀ + 1)), by positivity, fun R _ _ _ d flat a _ test zero V D M n f k l on kills => ?_⟩
  obtain ⟨σ, h⟩ := h s le_self_add _ reg R
  have := two_le_pi
  have m : IsMild σ := (t s le_add_self R σ h).below.mono
  have lo := liesOn_lo reg leg leg' eq d m
  let 𝒜 := angles lo m (one_pos.trans_le s.one_le_C) fun M => ⟨h.mass_le M, h.norm_le M⟩
  have hi {D} (f : (K.sheaves reg R).Flat Z D) (p : 0 ≤ D) X θ (k : (K.sheaves reg R).Kills D (𝒜.q X)) : (K.sheaves reg R).Kills D (𝒜.q ((stabilityOn lo).hi θ X)) := by
    obtain ⟨g, q, rfl⟩ := K.of_eff ⟨f.div, p⟩
    have cut := (stabilityOn lo).cuts θ X
    obtain ⟨_, _, t⟩ := cut.1.map (K.on R reg _).part.ι
    exact (K.killed_ord q).2 (Mods.kills_quot (σ := σ) t cut.2 ((turns_of_flat m f _ ((stabilityOn lo).hi θ X).2 θ).2 cut.3) ((K.killed_ord q).1 k).src)
  have a0 := test.2; have q := nsmul_nonneg k.2 n
  refine (le_of_flat 𝒜 f ⟨flat, p⟩ ⟨k.1.nsmul n, q⟩ test (by positivity) (hi (f.1.add (k.1.nsmul n)) (add_nonneg f.2 q)) (le_of_nsmul 𝒜 ⟨flat, p⟩ k test (mul_nonneg c0 a0)
    (hi (k.1.nsmul n) q) fun M on k => le R d flat test zero on ((K.sheaves reg R).kills_mono k fun q _ => l q)) on kills).trans_eq ?_
  change 8 * s.C ^ 2 * (_ + 64 * s.C ^ 2 * _ * _ * (1 + 8 * s.C ^ 2 * ((2 * 1) ^ Cox.const r n₀ + 1)) * _) = _; ring

end FormsAsCovers.Summit.Far.Wild
