import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Cuts.Defs
import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Cuts.ConeSlices

noncomputable section

namespace FormsAsCovers.Boundary.Long.Cuts

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Cox FormsAsCovers.Boundary.Flat Filter
open RamanujanBound.Descent (cone ext_cone)

theorem test_twist {P : Type} {T : Sheaves P} {Q u c χ M} (q : T.IsThick Q) (t : T.IsTest Q c χ) (a : u ∈ T.Nef) (b : -u ∈ T.Nef) (m : Q M) : χ (T.twist u M) = χ M := by
  have d := Sheaves.mem_div a
  let f (j k : ℕ) := T.act ((1 - T.shift u) ^ j) χ (T.twist (k • u) M)
  have step (j k) : f (j + 1) k = f j k - f j (k + 1) := by
    simp only [f]
    rw [pow_succ', map_mul, succ_nsmul', T.twist_add d (nsmul_mem d k), Module.End.mul_apply, map_sub, map_one]
    exact congrArg (_ - ·) (Sheaves.act_shift d)
  have down (j) (z : ∀ k, f (j + 1) k = 0) : f 1 0 = 0 := by
    induction j with
    | zero => exact z 0
    | succ j ih =>
      have lin (k : ℕ) : f (j + 1) k = f (j + 1) 0 ∧ k * f (j + 1) 0 = f j 0 - f j k := by
        induction k with
        | zero => simp
        | succ k h => push_cast; constructor <;> linarith [z k, step (j + 1) k, step j k, h.1, h.2]
      obtain ⟨c, t⟩ := q.exists_act t ((1 - T.shift u) ^ j)
      refine ih fun k => (lin k).1.trans (eq_zero_of_bounded (b := |f j 0| + c * (T.cost 1 * T.mass M)) fun k => ?_)
      exact (lin k).2 ▸ (abs_sub ..).trans (add_le_add_right ((t.le (q.twist _ m)).trans (mul_le_mul_of_nonneg_left (T.mass_twist le_rfl
        (by simpa only [one_smul] using add_mem T.nef (nsmul_mem a k)) (by simpa only [one_smul, smul_neg, sub_eq_add_neg] using add_mem T.nef (nsmul_mem b k)) rfl) t.nonneg)) _)
  simpa [f, T.twist_zero] using (sub_eq_zero.1 ((step 0 0).symm.trans (down (2 * T.C) fun k =>
    q.act_triv (Ideal.pow_mem_of_pow_mem _ (Sheaves.pow_mem_triv _) (Nat.le_succ _)) t.1 (q.twist _ m)))).symm

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} {R : Type} [Ring R] [BigLength R]

structure IsFine (K : Cox 𝔸 P) (s : Scale r) (m : ℕ) (σ : Stability (𝔸.Mod R)) : Prop where
  standard : Standard s σ
  mild : IsMild σ
  narrow {g : G} : (m : ℝ) • 𝔸.h - g ∈ K.nef → σ.Lowers σ.toSlicing (tw g).obj (1 / 200)
  flat {y : Form 𝒜} : Level K y → IsFlat σ y.g

theorem exists_fine (r n₀ m : ℕ) [NeZero r] : ∃ s : Scale r, ∀ {G B S P : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} (K : Cox 𝔸 P), RegularFrom 𝔸 n₀ → ∀ v : Vals, ∃ σ : Stability (𝔸.Mod v.R), IsFine K s m σ := by
  obtain ⟨v, h⟩ := Grand.GradedComplexes.exists_standard r n₀
  let s : Scale r := ⟨1 / 200, by simp, by norm_num, 0, v + m + 1⟩
  refine ⟨s, fun {G B S P} _ _ _ _ _ _ 𝒜 _ 𝔸 K reg V => ?_⟩
  obtain ⟨σ, h⟩ := h s (show v ≤ v + m + 1 by omega) _ reg V.R
  have mild : IsMild σ := by
    have := (h.turns_twist (n := -1) (by simp [s] <;> omega)).below.mono (show 1 / 200 ≤ π / 8 by linarith [two_le_pi])
    rwa [neg_one_zsmul] at this
  have turn := (h.turns_twist (n := -m) (by simp [s] <;> omega)).below
  refine ⟨σ, h, mild, fun nef => lowers_of_raises fun _ X b => (K.toAmple.below mild nef (turn b)).of_iso (twAdd X (by simp [Nat.cast_smul_eq_nsmul, sub_eq_add_neg])),
    fun {y} f => ⟨K.toAmple.below mild f.1, fun a => (lowers_of_raises (ε := 0) (fun _ _ b => (K.toAmple.below mild f.2 b).mono) a).mono, fun θ X => ?_⟩⟩
  have e (X) := (σ.proj_additive θ).iso (Cox.outIso X)
  rw [← e, ← e X, ← Cox.twist_isoClass, ← K.deg_ord y.g]
  exact Flat.test_twist (T := K.sheaves reg V.R) (u := K.ord y.g) (χ := fun M => σ.proj θ (Cox.IsomorphismClass.out M))
    ⟨fun _ _ _ t _ _ _ => σ.proj_additive θ t, zero_le_one.trans s.one_le_C, fun _ => ((σ.abs_proj_le ..).trans (σ.norm_Z_le _)).trans (h.mass_le _)⟩
    ⟨_, f.1, rfl⟩ ⟨_, f.2, map_neg ..⟩ _

variable {K : Cox 𝔸 P} {D : P → ℝ} {X : 𝔸.Mod R} {W : Ground P}

theorem level (h : D ∈ K.nef.map K.ord ∧ -D ∈ K.nef.map K.ord) : Level K (Flat.eqn K D) := ⟨K.deg_mem h.1, by simpa [Flat.eqn] using K.deg_mem h.2⟩

theorem acts : D ∈ K.nef.map K.ord → 0 ≤ D → Acts K D | ⟨g, _, e⟩, p => ⟨g, p.trans e.ge, e⟩

theorem stable (h : D ∈ K.nef.map K.ord) (p : 0 ≤ D) : Stable 𝔸 (Flat.eqn K D) := by
  obtain ⟨g, n, rfl : K.ord g = D⟩ := h
  exact eqn_ord (K := K) g ▸ stable_form K n p

variable (K) in
include K in
theorem eventually_norm (g : G) : ∀ᶠ c : ℝ in atTop, ∀ {R : Type} [Ring R] [BigLength R] (X : 𝔸.Mod R), ‖(tw g).obj X‖ ≤ c * ‖X‖ := by
  obtain ⟨⟨a, x⟩, b, y⟩ := And.intro (K.absorbs g) (K.absorbs (-g))
  obtain ⟨n, l⟩ := exists_nat_ge (max a b)
  refine (eventually_ge_atTop ((2 * (n + 1 : ℕ) : ℝ) ^ twistCostConstant r)).mono fun c le R _ _ X => (norm_tw_le K.toAmple n.succ_pos ?_
    (by simpa only [Nat.cast_smul_eq_nsmul] using K.toAmple.mono (c' := (n.succ : ℕ)) x (by push_cast; grind)) (.refl _)).trans (mul_le_mul_of_nonneg_right le (FinPart.norm_nonneg X))
  simpa only [sub_neg_eq_add, Nat.cast_smul_eq_nsmul] using K.toAmple.mono (c' := (n.succ : ℕ)) y (by push_cast; grind)

variable (K) in
include K in
theorem eventually_twist (s : Scale r) (g : G) : ∀ᶠ c : ℝ in atTop, ∀ {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)}, Standard s σ →
    ∀ y X, σ.mass (res y ((tw g).obj X)) ≤ c * σ.mass (res y X) := by
  obtain ⟨a, p, h⟩ := ((eventually_ge_atTop 0).and (eventually_norm K g)).exists
  have := s.one_le_C
  refine (eventually_ge_atTop (s.C * a * s.C)).mono fun c le R _ _ σ st y X => ?_
  have := σ.mass_nonneg (res y X)
  grw [σ.mass_iso (A := res y ((tw g).obj X)) (B := (tw g).obj (res y X)) (ObjectProperty.isoMk _ (coneTwist ..)), st.mass_le, h, st.norm_le, ← le]
  linarith

variable [Algebra ℚ R] {n₀ : ℕ} {reg : RegularFrom 𝔸 n₀}

theorem mass_cone : (K.sheaves reg R).mass ((K.sheaves reg R).cone D (ob X)) = ‖(tw (-K.deg D)).obj (res (Flat.eqn K D) X)‖ := by
  change ((ob X).cone (Flat.eqn K D)).mass = _
  rw [cone_isoClass, twist_isoClass, mass_isoClass]; rfl

theorem mass_cone_eq_zero : (K.sheaves reg R).mass ((K.sheaves reg R).cone D (ob X)) = 0 ↔ Avoids (Flat.eqn K D) X.obj := by
  rw [mass_cone, FinPart.isNorm.eq_zero, avoids_iff]
  exact ⟨fun z => FinPart.isZero_iff.1 (((tw (K.deg D)).map_isZero z).of_iso (twAdd _ rfl ≪≫ twZero _ (neg_add_cancel _)).symm),
    fun z => Functor.map_isZero _ (FinPart.isZero_iff.2 z)⟩

theorem IsFine.mass_res {s m} {σ : Stability (𝔸.Mod R)} (h : IsFine K s m σ) (f : Level K (Flat.eqn K D)) :
    σ.mass (res (Flat.eqn K D) X) ≤ s.C * (K.sheaves reg R).mass ((K.sheaves reg R).cone D (ob X)) := by
  rw [mass_cone, ← (h.flat (y := K.form (-K.deg D)) ⟨f.2, by simpa [Flat.eqn] using f.1⟩).mass]
  exact h.standard.mass_le _

theorem IsFine.mass_cone {s m} {σ : Stability (𝔸.Mod R)} (h : IsFine K s m σ) (f : Level K (Flat.eqn K D)) :
    (K.sheaves reg R).mass ((K.sheaves reg R).cone D (ob X)) ≤ s.C * σ.mass (res (Flat.eqn K D) X) := by
  rw [Cuts.mass_cone, ← (h.flat (y := K.form (-K.deg D)) ⟨f.2, by simpa [Flat.eqn] using f.1⟩).mass]
  exact h.standard.norm_le _

theorem kills_iff : Acts K D → ((K.sheaves reg R).Kills D (ob X) ↔ Kills (Flat.eqn K D) (𝟙 X.obj)) := by
  rintro ⟨g, p, rfl⟩; rw [eqn_ord]; exact K.killed_ord p

theorem liesOn_iff : Acts K D → ((K.sheaves reg R).LiesOn D (ob X) ↔ Nil (Flat.eqn K D) X.obj) := by
  rintro ⟨g, p, rfl⟩; rw [eqn_ord]; exact K.liesOn_ord p

def Gen (y : Form 𝒜) (z : ℕ → Form 𝒜) (X : 𝔸.Mod R) : Prop := Nil y X.obj ∧ ∀ m, Avoids (z m) X.obj

theorem generic_iff (a : Acts K W.τ) : W.Generic (K.sheaves reg R) (ob X) ↔ Gen (Flat.eqn K W.τ) (Flat.eqn K <| W.z ·) X :=
  ⟨fun h => ⟨(liesOn_iff a).1 h.1, fun m => mass_cone_eq_zero.1 (h.2 m)⟩, fun h => ⟨(liesOn_iff a).2 h.1, fun m => mass_cone_eq_zero.2 (h.2 m)⟩⟩

variable {β κ : P → ℝ}

theorem dvd_strict (h : W.IsStrict (K.sheaves reg R) β κ) : Flat.eqn K W.τ ∣ Flat.eqn K β ^ 2 * Flat.eqn K κ := by
  have b : Acts K β := K.of_eff h.eff
  have k := acts h.nef h.nonneg
  rw [← b.eqn_nsmul, ← (b.nsmul 2).eqn_add k]
  exact (acts h.band.1 W.band_nonneg).dvd ((b.nsmul 2).add k) h.le

end FormsAsCovers.Boundary.Long.Cuts
