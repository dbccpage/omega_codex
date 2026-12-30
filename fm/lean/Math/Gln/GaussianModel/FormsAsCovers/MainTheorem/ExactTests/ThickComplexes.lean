import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ThickSubtheory

namespace FormsAsCovers.Infinity.True.Layers
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real ExcessMassBand Filter Cox
open RamanujanBound.Descent (toCone tri_cone)
open Thickness (Kept)
open Near (Dominated ThickOn thickSheaves thickObject mass_thickObject exists_thickObject IsImage imageCostMassFactor imageCostMassFactor_pos mass_le_proj cos_wide)
open FormsAsCovers.Summit.Exact (HasBoundedSlopeImage TheoryConstantsCost)
open scoped ZeroObject

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y : Form 𝒜} {X : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {θ ε β m : ℝ} {Q : 𝔸.Mod R → Prop}

theorem Tiny.exists_mass_res_le (tiny : Tiny y σ ε) (kept : Kept σ Q) {k : ℕ} (s : ∀ j ≤ k, Slight σ 1 (j • y.g) ∧ σ.above θ ((tw (j • y.g)).obj X)) (q : Q X)
    (b : σ.Between θ (θ + π / 4) X) (lt : 2 * σ.proj (θ + π / 4) X < k * β) (le : 2 * σ.proj (θ + π / 4) X ≤ m) :
    ∃ L I, IsImage σ θ L X I ∧ Q I ∧ Kills (y ^ k) (𝟙 L.obj) ∧ σ.mass (res y I) ≤ β + (ε * m + β) / cos (7 * π / 16) := by
  induction k generalizing X with
  | zero => have := Near.mass_le_proj (θ := θ) b.mono; simp only [Nat.cast_zero] at lt; linarith [σ.mass_nonneg X]
  | succ k ih =>
    obtain ⟨sy, a⟩ := one_nsmul y.g ▸ s 1 (by simp)
    have t : IsTri (mulBy y X) (ObjectProperty.homMk (toCone (X.obj.times y.cen y.g)) : _ ⟶ res y X) := FinPart.isTri_iff.2 (tri_cone _)
    obtain ⟨I, p, i, e, _, ti, _, tp⟩ := Slicing.exists_image (θ := θ - π / 2) t b.below.mono a.mono
    obtain ⟨j, tk⟩ := tp.inv
    have lo := (σ.below_lo (θ - π / 2) (res y X)).shift (θ := θ + π / 2) (-1)
    have hi := σ.above_hi (θ - π / 2) (res y X)
    have ai : σ.above θ I := ti.isExt.above₁ a hi
    obtain ⟨L, image, ql, kl, sum⟩ : ∃ L, IsImage σ θ L X I ∧ Q L ∧ Kills y (𝟙 L.obj) ∧ σ.mass (res y X) = σ.mass L + σ.mass (σ.hi (θ - π / 2) (res y X)) :=
      ⟨_, ⟨tk.isExt, ⟨tk.isExt.above₁ b.above ai, lo⟩, ai, tp.isExt.below₂ b.below (σ.below_lo ..).mono⟩, kept_kernel kept tk ti e lo hi.mono q,
        kills_sub tk lo (sy (avoids_one _) ai) (by
          rw [Kills, ← show p.hom ≫ i.hom = X.obj.times y.cen y.g from congr(($e).hom), (FinPart.isTri_iff.1 tk).zero_assoc, zero_comp]),
        by simpa using σ.mass_cuts (σ.cuts (θ - π / 2) (res y X))⟩
    have split := σ.proj_additive (θ + π / 4) image.ext
    have mL := mass_le_proj image.sub
    obtain big | small := le_total β (σ.mass L)
    · obtain ⟨Λ, J, i, qj, n, quiet⟩ := ih (X := I) (fun j _ => ⟨(s j (by omega)).1, (ti.isExt.map (tw _)).above₁
        ((succ_nsmul' y.g j ▸ (s _ (by omega)).2).of_iso (twAdd X rfl).symm) ((s j (by omega)).1 (avoids_one _) hi)⟩) (kept.ext₃ image.ext ql q) image.quot
        (by push_cast at lt; linarith) (by linarith [σ.mass_nonneg L])
      obtain ⟨V, x, i⟩ := image.trans i
      exact ⟨V, J, i, qj, pow_succ' y k ▸ Mods.kills_ext (FinPart.isExt_iff.1 x) kl n, quiet⟩
    refine ⟨0, X, .refl b, q, (FinPart.isZero_iff.1 (isZero_zero _)).eq_of_src .., sum.trans_le (add_le_add small ((le_div_iff₀ cos_wide).2 ?_))⟩
    have lo : σ.below (θ + 3 * π / 8) _ := ti.isExt.rot.below₂ (tiny.raises b.below).mono (image.quot.below.shift 1)
    have x := σ.mass_mul_cos_le' (θ := θ - π / 16) (w := 7 * π / 16) ⟨hi.mono, lo.mono⟩ (by angles) (by angles)
    linarith [σ.proj_additive (θ - π / 16) image.ext, σ.proj_additive (θ - π / 16) ti.isExt, σ.proj_additive (θ - π / 16) (ext_res y X), tiny.proj (θ - π / 16) X,
      σ.proj_le (θ - π / 16) L, σ.norm_Z_le L, mul_le_mul_of_nonneg_left ((mass_le_proj b.mono).trans le) tiny.nonneg]

end

theorem eventually_thick_theory_rules (r n₀ : ℕ) [NeZero r] : ∀ᶠ L in atTop, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S}
    [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n₀) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (γ : G),
    letI T := thickSheaves R K reg γ;
    ∀ {Φ}, (Φ = fun _ => True) ∨ (∃ E, (-E ∈ T.Nef ∧ -E ⊔ 0 ∈ T.Nef) ∧ Φ = T.LiesOn E) → Summit.Exact.HasBoundedSlopeImageOn T L Φ := by
  obtain ⟨κ, one, usual⟩ := exists_usual r n₀
  obtain ⟨A, pA, lip⟩ := Near.exists_proj_res_le r n₀ (zero_le_one.trans one)
  have := imageCostMassFactor_pos; have := cos_wide
  filter_upwards [eventually_ge_atTop (κ ^ 4 * (5 + (2 * A + 3) / cos (7 * π / 16))), eventually_ge_atTop (80 * κ ^ 2 * imageCostMassFactor * (2 * imageCostMassFactor + 1) * (κ + A))]
    with L l₁ l₂ G B S _ _ _ _ _ 𝒜 _ 𝔸 _ P K reg R _ _ _ γ Φ concavity Z t M a b k n p d pk pn pb test off on
  obtain ⟨M, h, rfl⟩ := exists_thickObject M
  obtain ⟨σ, U⟩ := usual K.toAmple reg R
  obtain ⟨Q, kept, iff⟩ : ∃ Q : 𝔸.Mod R → Prop, Kept σ (fun X => ThickOn K γ X ∧ Q X) ∧ ∀ {X} (x : ThickOn K γ X), Φ (thickObject reg x) ↔ Q X := by
    have kept := U.kept (ξ := fun δ => K.form (δ • γ)) fun _ => rfl
    obtain rfl | ⟨E, concavity, rfl⟩ := concavity
    · exact ⟨fun _ => True, by simpa only [and_true] using kept, by simp⟩
    obtain ⟨v, ev, cv⟩ := exists_concave (K := K) concavity
    exact ⟨_, cv.kept U.mild kept, liesOn_iff ev⟩
  obtain ⟨s, add, e⟩ := U.exists_adds test.additive fun N => Q N
  obtain ⟨g, p, rfl⟩ := K.of_eff (R := R) (C := const r n₀) ⟨d.div, p⟩
  replace d : Dominated R K reg 1 g := d
  have pa := test.nonneg; have pm := Nat.mul_pos pn pk
  have small {j : ℕ} (p : 0 < j) : Small K.toAmple 1 ((j : ℝ)⁻¹ • g) := small_of_dom (R := R) (reg := reg) (γ := γ) (d.inv p)
  have tiny {j : ℕ} (p : 0 < j) : Tiny (K.form ((j : ℝ)⁻¹ • g)) σ (A / j) := ⟨by positivity, (U.gentle (small p)).raises, (U.gentle (small p)).lowers, lip U.comp d p⟩
  have cone (c : ℝ) {N} (x : ThickOn K γ N) :
      (thickSheaves R K reg γ).mass ((thickSheaves R K reg γ).cone (c • K.ord g) (thickObject reg x)) = ‖(tw (-(c • g))).obj (res (K.form (c • g)) N)‖ := by
    change ((ob N).cone (K.form (K.deg _))).mass = _
    rw [map_smul, deg_ord, cone_isoClass, twist_isoClass, mass_isoClass]; rfl
  let F (_ c : ℝ) (X : 𝔸.Mod R) := (ThickOn K γ X ∧ Q X) ∧ |s X| ≤ c
  have sum : IsSum F := ⟨fun z _ p => ⟨kept.zero z, by rwa [add.zero kept z, abs_zero]⟩, fun t x y _ l => ⟨kept.ext₂ t x.1 y.1, by grw [add t x.1 y.1, abs_add_le, x.2, y.2, l]⟩⟩
  have nef : 𝔸.h - (k : ℝ)⁻¹ • g ∈ K.nef ∧ 𝔸.h - -((k : ℝ)⁻¹ • g) ∈ K.nef := ⟨(d.inv pk).nef, (d.inv pk).neg.nef⟩
  have slices : OnSlices (K.form ((k : ℝ)⁻¹ • g)) σ (A / k) (b * κ ^ 3 * (5 + (2 * A + 3) / cos (7 * π / 16))) (π / 4 / 2 ^ 1) (a * κ * imageCostMassFactor) F
      fun X => ThickOn K γ X ∧ Q X := fun θ X narrow q => ⟨q, by
    obtain z | pos := (σ.mass_nonneg X).eq_or_lt
    · have := σ.mass_nonneg (res (K.form ((k : ℝ)⁻¹ • g)) X)
      rw [add.zero kept (σ.mass_eq_zero.1 z.symm), abs_zero, ← z]; positivity
    have le := (σ.proj_le (θ - π / 8 + π / 4) X).trans (σ.norm_Z_le X)
    have slight j (l : j ≤ n) := (d.part (l.trans (Nat.le_mul_of_pos_right n pk))).slight U.mild
    obtain ⟨L, I, i, qi, dead, quiet⟩ := (tiny pm).exists_mass_res_le (θ := θ - π / 8) (β := 3 * σ.mass X / n) (m := 2 * σ.mass X) kept
      (fun j l => ⟨slight j l, slight j l (avoids_one _) narrow.above⟩) q ⟨narrow.above.mono, narrow.below.mono⟩ (by rw [mul_div_cancel₀ _ (by positivity)]; linarith) (by linarith)
    have ql := kept.ext₁ i.ext q qi
    rw [← K.form_smul (by rw [map_smul]; exact smul_nonneg (by positivity) p), Nat.cast_mul, mul_inv, mul_smul, smul_inv_smul₀ (by positivity)] at dead
    grw [← Nat.le_mul_of_pos_right n pk] at quiet
    grw [add i.ext ql qi, abs_add_le, add_comm]
    refine add_le_add ?_ ?_
    · have := σ.mass_nonneg I
      grw [← e qi.1, off _ ((iff qi.1).2 qi.2), cone, mass_thickObject, (U.comp I).2, (U.comp _).2,
        (U.gentle (small_of_dom (R := R) (reg := reg) (γ := γ) (d.inv pm).neg)).mass, quiet, (le_add_of_nonneg_left (σ.mass_nonneg L)).trans i.mass_le]
      refine le_of_eq_of_le (b := b * (κ ^ 1 * 2 + κ ^ 2 * (3 + (2 * A + 3) / cos (7 * π / 16))) * σ.mass X) (by field_simp) ?_
      grw [pow_le_pow_right₀ one (show 1 ≤ 3 by simp), pow_le_pow_right₀ one (show 2 ≤ 3 by simp)]; apply le_of_eq; ring
    grw [← e ql.1, test.le trivial, mass_thickObject, (U.comp L).2, Near.mass_le_res dead, (i.res_le K.toAmple U.mild nef (tiny pk).nonneg (tiny pk).proj).1]
    simp only [mul_assoc, le_rfl]⟩
  have back : σ.mass (res (K.form ((k : ℝ)⁻¹ • g)) M) ≤ κ * (κ * ‖(tw (-((k : ℝ)⁻¹ • g))).obj (res (K.form ((k : ℝ)⁻¹ • g)) M)‖) := by
    grw [← (U.comp _).1, ← (U.gentle (small pk)).mass]; exact (σ.mass_iso (twAdd _ rfl ≪≫ twZero _ (neg_add_cancel _))).ge
  have := FinPart.norm_nonneg M; have := FinPart.norm_nonneg ((tw (-((k : ℝ)⁻¹ • g))).obj (res (K.form ((k : ℝ)⁻¹ • g)) M))
  grw [e, ((slices.double K.toAmple 1 sum (tiny pk) kept U.mild nef (by positivity) (by positivity) le_rfl).all sum (tiny pk) kept (by positivity) ⟨h, (iff h).1 on⟩).2,
    cone, mass_thickObject, back, (U.comp M).1, mul_add L]
  refine add_le_add (by grw [← l₁]; apply le_of_eq; ring) ?_
  grw [← l₂]; rw [← sub_nonneg]; ring_nf; positivity

open Thickness in
theorem subtheory_sub {P} {T : Sheaves P} {Q S : T.Ob → Prop} (q : Subtheory T Q) (s : Subtheory T fun M => Q M ∧ S M) : Subtheory q.sheaves (S ·.1) := by
  have built {Φ : T.Ob → Prop} {c} {M : Subtype Q} (h : T.Built (fun N => (Q N ∧ S N) ∧ Φ N) c M) : q.sheaves.Built (fun N => S N.1 ∧ Φ N.1) c M :=
    (q.built (Q' := fun N => S N ∧ Φ N) (h.mono fun _ => and_assoc.1)).2
  refine ⟨⟨fun z => (s.zero z).2, fun u h => (s.twist u ⟨Subtype.prop _, h⟩).2, fun e a b => (s.1.3 e ⟨Subtype.prop _, a⟩ ⟨Subtype.prop _, b⟩).2,
    fun e a b => (s.1.4 e ⟨Subtype.prop _, a⟩ ⟨Subtype.prop _, b⟩).2⟩, fun D M h => (s.cone D ⟨M.2, h⟩).2, fun h a b c d k => built (s.cut ⟨Subtype.prop _, h⟩ a b c d k),
    fun h a b k => built (s.layers ⟨Subtype.prop _, h⟩ a b k), fun {D D' t t'} e e' a a' same => ?_⟩
  obtain ⟨t, rfl⟩ := (Subtype.val_injective (p := Q)).surjective_comp_right t
  obtain ⟨t', rfl⟩ := (Subtype.val_injective (p := Q)).surjective_comp_right t'
  obtain ⟨u, add, x, y⟩ := s.glue (t := t) (t' := t') e e' (fun A B C e x y z => @a ⟨A, x.1.1⟩ ⟨B, y.1.1⟩ ⟨C, z.1.1⟩ e ⟨x.1.2, x.2⟩ ⟨y.1.2, y.2⟩ ⟨z.1.2, z.2⟩)
    (fun A B C e x y z => @a' ⟨A, x.1.1⟩ ⟨B, y.1.1⟩ ⟨C, z.1.1⟩ e ⟨x.1.2, x.2⟩ ⟨y.1.2, y.2⟩ ⟨z.1.2, z.2⟩) fun M h => same ⟨M, h.1⟩ h.2
  exact ⟨(u ·.1), fun A B C e a b c => add e ⟨⟨A.2, a.1⟩, a.2⟩ ⟨⟨B.2, b.1⟩, b.2⟩ ⟨⟨C.2, c.1⟩, c.2⟩, fun M h => x _ ⟨M.2, h⟩, fun M h => y _ ⟨M.2, h⟩⟩

theorem subtheory_concave {r n₀ : ℕ} [NeZero r] {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
    {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n₀) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (γ : G) {C k : P → ℝ} :
    letI T := thickSheaves R K reg γ;
    -C ∈ T.Nef ∧ -C ⊔ 0 ∈ T.Nef → 0 ≤ k → k ∈ T.Nef → T.H - k ∈ T.Nef → Thickness.Subtheory T fun M => T.LiesOn C M ∧ T.mass (T.cone k M) = 0 := by
  rintro concavity - ⟨v, nef, (rfl : K.ord v = k)⟩ (small : K.ord 𝔸.h - _ ∈ K.nef.map K.ord)
  obtain ⟨w, ew, cw⟩ := exists_concave (K := K) concavity
  refine subtheory_sub (S := fun M => (K.sheaves reg R).LiesOn C M ∧ (K.sheaves reg R).mass ((K.sheaves reg R).cone (K.ord v) M) = 0) _ ?_
  convert Thickness.Sub.subtheory (R := R) (v := K.form v) (w := K.form w) reg K ⟨nef, by simpa using K.deg_mem small, cw⟩ γ using 2 with M
  rw [Thickness.Sub.IsThickAndNilpotentOn, and_assoc, and_comm (b := Nil _ _), Thickness.Sub.thick_const, ← K.liesOn_ord (C := const r n₀) (ew ▸ le_sup_right), show ob (IsomorphismClass.out M) = M from isoClass_out M, ew,
    ← Sheaves.liesOn_sup_zero]
  refine and_congr_right' (and_congr_right' ?_)
  change (IsomorphismClass.cone M (y := K.form (K.deg _))).mass = 0 ↔ _
  conv_lhs => rw [← isoClass_out M, deg_ord, cone_isoClass, twist_isoClass, mass_isoClass, FinPart.isNorm.eq_zero]
  exact ⟨fun z => ((tw v).map_isZero z).of_iso (twAdd _ rfl ≪≫ twZero _ (neg_add_cancel v)).symm, (tw _).map_isZero⟩

theorem _root_.FormsAsCovers.Summit.Exact.exists_fit_thickSheaves (r n₀ : ℕ) [NeZero r] : ∃ κ : TheoryConstantsCost, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n₀) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (γ : G),
    0 ≤ K.ord γ → (∀ g, ∃ c : ℝ, K.ord g ≤ c • K.ord γ) → Summit.Exact.Fit κ (thickSheaves R K reg γ) := by
  obtain ⟨⟨L₀, h⟩, C, one, layered⟩ := And.intro (Near.exists_thick r n₀) (exists_layered r n₀)
  obtain ⟨L, layered, quiet, l₀, l₁⟩ := (layered.and ((eventually_thick_theory_rules r n₀).and (((eventually_ge_atTop L₀).and (eventually_ge_atTop 1)).and (Near.eventually_rules r n₀)))).exists
  refine ⟨⟨_, L, C, l₀.2, (one_pos.trans_le <| one ·)⟩, fun K reg R _ _ _ γ pos big => ⟨l₁ K reg R γ, fun {E} e => ?_, layered ..,
    fun G Z t M a b k n concavity => quiet K reg R γ (.inr ⟨G, concavity, rfl⟩) (Z := Z) (t := t) (M := M) (a := a) (b := b) (k := k) (n := n), subtheory_concave K reg R γ, quiet K reg R γ (.inl rfl)⟩⟩
  obtain ⟨g, rfl⟩ : E ∈ LinearMap.range K.ord := Submodule.span_le.2 (by rintro _ ⟨g, -, e⟩; exact ⟨g, e⟩) e.1
  obtain ⟨c, le⟩ := big g
  obtain ⟨n, lt⟩ := exists_nat_gt (max c 0)
  obtain ⟨lt, p⟩ := max_lt_iff.1 lt
  replace le := le.trans (smul_le_smul_of_nonneg_right lt.le pos)
  obtain ⟨thick, shallow⟩ := (h K reg R γ pos).2 _ le_rfl
  refine ⟨fun M on x ε q => ?_, fun A M t c a x y on test pa cover => shallow.mono le_rfl l₀.1 x y on test pa fun l => ?_⟩
  · obtain ⟨δ, q, k⟩ := thick M (on.of_le n fun _ _ => le _) x ε q
    exact ⟨δ / n, div_pos q p, fun D a b l => k D a b (l.trans ((smul_le_smul_of_nonneg_left le (div_pos q p).le).trans_eq (by rw [smul_smul, div_mul_cancel₀ _ p.ne'])))⟩
  obtain ⟨ι, _, D, x, y, z, k⟩ := cover (n * l)
  exact ⟨ι, ‹_›, D, x, y, le_of_smul_le_smul_left (by simpa only [Nat.cast_mul, mul_smul] using z.trans le) p, k⟩

end FormsAsCovers.Infinity.True.Layers
