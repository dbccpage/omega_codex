import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.FormalLimit

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Boundary.Tower
open RamanujanBound.Descent (cone ext_cone tri_cone)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {y z u b Y v : Form 𝒜}

section
variable {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {A A' X C W : 𝔸.Mod R} {i j : ℕ} {θ : ℝ}

theorem exists_pushout : IsExt A X C → IsExt A A' W → ∃ X', IsExt A' X' C ∧ IsExt X X' W := fun ⟨_, _, t⟩ ⟨f, _, s⟩ =>
  have ⟨e, t⟩ := t.inv
  have ⟨_, _, o, _⟩ := t.exists_octahedron s (tri_cone _)
  ⟨_, (ext_cone (e ≫ f)).of_inv, o.isExt⟩

theorem exists_swap (k : Kills y (𝟙 C.obj)) : IsExt A X C → ∃ W, IsExt X ((tw y.g).obj A) W ∧ IsExt C (res y A) W := by
  intro ⟨f, _, t⟩
  obtain ⟨e, t'⟩ := t.inv
  obtain ⟨g, eq⟩ := t'.desc (mulBy y A) (ObjectProperty.hom_ext _ (Kills.src (kills_iso (FinPart.shiftIso C (-1)).symm ((kills_shift _).2 k))))
  obtain ⟨_, _, o, -⟩ := t.exists_octahedron (tri_cone g) (eq ▸ tri_res y A)
  exact ⟨_, ext_cone g, o.isExt⟩

theorem kills_shifted (k : Kills y (𝟙 X.obj)) (n : ℤ) : Kills y (𝟙 (X⟦n⟧).obj) := kills_iso (FinPart.shiftIso X n).symm ((kills_shift n).2 k)

theorem kills₂ (t : IsExt A X C) (a : Kills (y ^ i) (𝟙 A.obj)) (c : Kills (y ^ j) (𝟙 C.obj)) : Kills (y ^ (i + j)) (𝟙 X.obj) :=
  pow_add y i j ▸ Mods.kills_ext (FinPart.isExt_iff.1 t) a c

theorem kills₃ (t : IsExt A X C) (x : Kills (y ^ i) (𝟙 X.obj)) (a : Kills (y ^ j) (𝟙 A.obj)) : Kills (y ^ (i + j)) (𝟙 C.obj) := kills₂ t.rot x (kills_shifted a 1)

theorem kills_res (k : Kills (y ^ i) (𝟙 X.obj)) : Kills (y ^ (i + i)) (𝟙 (res z X).obj) := kills₃ (ext_res ..) (kills_twist_obj.2 k) k

theorem kills_res_self : Kills (y ^ (i + i)) (𝟙 (res (y ^ i) X).obj) := pow_add y i i ▸ Mods.kills_cone ..

theorem IsFlat.slight (f : IsFlat σ y.g) : Slight σ 1 y.g := fun _ _ _ a => (f.above a).mono

theorem kills_cuts (c : σ.Cuts θ A X C) (s : Slight σ 1 y.g) (k : Kills y (𝟙 X.obj)) : Kills y (𝟙 A.obj) ∧ Kills y (𝟙 C.obj) :=
  Respects.kills (Z := ∅) ⟨fun _ _ => ⟨avoids_one _, avoids_one _⟩, nofun⟩ c s (avoids_one _) k

theorem IsFlat.pow (f : IsFlat σ y.g) (n : ℕ) : IsFlat σ (y ^ n).g := by
  induction n with
  | zero => have e (X : 𝔸.Mod R) := twZero X (a := (y ^ 0).g) (by rw [pow_zero]; rfl); exact ⟨(·.of_iso (e _).symm), (·.of_iso (e _).symm), fun _ X => (σ.proj_additive _).iso (e X)⟩
  | succ n h =>
    have e (X : 𝔸.Mod R) := twAdd X (a := (y ^ n).g) (b := y.g) (c := (y ^ (n + 1)).g) (by simp [add_smul])
    exact ⟨fun b => (f.below (h.below b)).of_iso (e _), fun a => (f.above (h.above a)).of_iso (e _), fun _ X => by rw [← (σ.proj_additive _).iso (e X), f.proj, h.proj]⟩

theorem IsFlat.mass_mul (f : IsFlat σ y.g) (z X) : σ.mass (res (y * z) X) ≤ σ.mass (res y X) + σ.mass (res z X) :=
  f.mass (res z X) ▸ σ.isNorm.le_add (ext_res_mul ..)

theorem IsFlat.mass_pow (f : IsFlat σ y.g) (n : ℕ) (X) : σ.mass (res (y ^ n) X) ≤ n * σ.mass (res y X) := by
  induction n with
  | zero => rw [pow_zero, σ.mass_zero (FinPart.isZero_iff.2 (avoids_iff.1 (avoids_one _)))]; simp
  | succ n ih => rw [pow_succ']; grw [f.mass_mul, ih]; push_cast; linarith

end

variable (𝔸) in
theorem exists_strict (k : ℕ) : ∃ a c : ℕ, ∀ {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {y b : Form 𝒜} {θ X}, IsFlat σ y.g → Slight σ 1 b.g →
    σ.Between θ (θ + k * (π / 4)) X → Kills (y * b) (𝟙 X.obj) → ∃ X' W, IsExt X X' W ∧ Kills (b ^ k) (𝟙 X'.obj) ∧ σ.mass W ≤ c * σ.mass (res y X) ∧
      (∀ v, Respects σ v ∅ → Avoids v X.obj → Avoids v X'.obj) ∧
      ∀ u : Form 𝒜, IsFlat σ u.g → σ.mass (res u W) ≤ c * σ.mass (res u X) ∧ (u = y ∨ Kills u (𝟙 X.obj) → Kills (u ^ a) (𝟙 W.obj)) := by
  induction k with
  | zero =>
    refine ⟨0, 1, fun {R _ _ σ y b θ X} _ _ x _ => ?_⟩
    have z : IsZero X := (IsZero.iff_id_eq_zero _).2 (x.2.perp x.1 (by simp) _)
    have k {u} : Kills u (𝟙 X.obj) := (FinPart.isZero_iff.1 z).eq_of_src ..
    exact ⟨X, X, .id_zero X z, k, by simp [σ.mass_zero z], fun _ _ => id, fun _ _ => ⟨by simp, fun _ => k⟩⟩
  | succ k ih =>
    obtain ⟨a, c, ih⟩ := ih
    refine ⟨2 + (2 * a + 6 + a), 224 + 9 * c + 72 * a, fun {R _ _ σ y b θ X} f s x kill => ?_⟩
    obtain ⟨A, C, cut, ba, bc⟩ : ∃ A C, σ.Cuts (θ + π / 4) A X C ∧ σ.above θ A ∧ σ.below (θ + π / 4 + k * (π / 4)) C :=
      ⟨_, _, σ.cuts .., x.1.lo _, (x.2.hi _).mono (by push_cast; linarith)⟩
    replace kill := kills_cuts cut (y := y * b) (fun _ _ _ a => (s (avoids_one _) (f.above a)).of_iso (twAdd _ rfl)) kill
    obtain ⟨A', ⟨h⟩⟩ := exists_image f ⟨ba, cut.2⟩
    have eA := h.ker.choose_spec.isExt
    obtain ⟨C', V, eC, kC, small, avoids, all⟩ := ih f s ⟨cut.3, bc⟩ kill.2
    obtain ⟨X₁, ⟨_, p, t₁⟩, e₁⟩ := exists_pushout cut.1 eA
    obtain ⟨_, q, t₂⟩ := eC.inv
    obtain ⟨_, _, tM, -⟩ := t₁.octahedral_cocone t₂ (tri_fib _)
    obtain ⟨V', eM, eV⟩ := exists_swap (kills_shifted ((all y f).2 (.inl rfl)) (-1)) tM.isExt
    obtain ⟨X', e', _, _, t₄⟩ := exists_pushout (tri_fib (p ≫ q)).isExt eM
    obtain ⟨_, _, t₃⟩ := e₁
    obtain ⟨_, _, tW, -⟩ := t₃.exists_octahedron t₄ (tri_cone _)
    have parts {u} (f : IsFlat σ (Form.g u)) : σ.mass (res u A) ≤ 8 * σ.mass (res u X) ∧ σ.mass (res u C) ≤ 9 * σ.mass (res u X) := by
      have := f.isCone.mass_le (by positivity) (by angles) ba cut
      grw [σ.rk_le_mass, σ.rk_le_mass, sin_pi_div_four] at this
      constructor <;> nlinarith [one_lt_sqrt_two, σ.mass_nonneg (res u A), σ.isNorm.le₃ (f.isCone.ext cut.1)]
    refine ⟨X', _, ext_cone _, add_comm 1 k ▸ kills₂ e' (kills_twist_obj.2 (by rw [pow_one]; exact h.kills s kill.1)) kC, (σ.isNorm.le_add tW.isExt).trans ?_,
      fun v r a => (avoidsClass v).ext₂ (FinPart.isExt_iff.1 e') ((h.within r ⟨(r.1 cut a).1, nofun⟩).1.twist _) (avoids v r (r.1 cut a).2), fun u fu => ⟨?_, fun o => ?_⟩⟩
    · grw [σ.isNorm.le₃ eV, σ.isNorm.shift, small, f.mass_pow, h.mass_res f, ← σ.isNorm.shift _ (-1), σ.mass_iso h.kerIso, h.mass_layer, (parts f).1, (parts f).2]
      push_cast; linarith [σ.mass_nonneg (res y X)]
    · grw [σ.isNorm.le_add (fu.isCone.ext tW.isExt), σ.isNorm.le_add (fu.isCone.ext eV.of_inv), σ.isNorm.le₃ (fu.isCone.ext eA), (f.pow a).mass_res, h.mass_res fu,
        (all u fu).1, (parts fu).1, (parts fu).2]
      push_cast; linarith [mul_nonneg a.cast_nonneg (σ.mass_nonneg (res u X))]
    have o := o.imp_right (kills_cuts cut fu.slight)
    have lo : Kills (u ^ 2) (𝟙 (σ.lo (θ - π / 2) (res y A)).obj) := And.left <| kills_cuts (σ.cuts ..) (fu.pow 2).slight <|
      o.elim (fun e => by rw [e, sq]; exact Mods.kills_cone ..) fun k => kills_res (i := 1) (by rw [pow_one]; exact k.1)
    refine kills₂ tW.isExt lo (kills₂ eV.of_inv ?_ ((all u fu).2 (o.imp_right And.right)))
    obtain rfl | k := o
    exacts [kills_res_self.of_dvd (pow_dvd_pow _ (by omega)), (kills_res (kills₂ (i := 1) eA (by rw [pow_one]; exact k.1) lo)).of_dvd (pow_dvd_pow _ (by omega))]

variable [NeZero r] [Module ℝ G] {P : Type} {K : Cox 𝔸 P} {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) {t : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], 𝔸.Mod R → ℝ} {N ε : ℝ}

theorem Nearly.mono {Q Q' : ∀ {R : Type} [Ring R] [BigLength R], 𝔸.Large R → Prop} (h : Nearly y t z ε Q)
    (le : ∀ {R : Type} [Ring R] [BigLength R] {X : 𝔸.Large R}, Q' X → Q X) : Nearly y t z ε Q' :=
  h.imp fun _ => .imp_right fun h n => (h n).imp fun _ => .imp_right fun h R _ _ _ X k q => h R X k (le q)

include reg in
theorem exists_nearly_mul (good : IsGood y Y v t N) (fy : Level K y) (stable : Stable 𝔸 v) (g : G) : ∃ L > 0, ∀ {z b u : Form 𝒜} {ε : ℝ} {j : ℕ}, Level K z → 0 ≤ ε →
    g - u.g ∈ K.nef → u ∣ (y * z) ^ j * b → (Nearly y t z ε fun X => Kills (b ^ (8 * (r + 3))) (𝟙 X) ∧ Avoids v X) →
    Nearly y t z (L * ε) fun X => Kills u (𝟙 X) ∧ Avoids v X := by
  obtain ⟨s, ex⟩ := exists_scale K reg g
  have := s.one_le_C
  refine ⟨s.C * s.C, by positivity, fun {z b u ε j} fz pos narrow dvd ⟨C, pC, h⟩ => ?_⟩
  obtain ⟨s', ex'⟩ := exists_scale K reg b.g
  obtain ⟨a, c, strict⟩ := exists_strict 𝔸 (8 * (r + 3))
  have := s'.one_le_C; have := good.nonneg
  obtain ⟨d, pd, ed⟩ : ∃ d ≥ 0, d = s'.C * c * s'.C := ⟨_, by positivity, rfl⟩
  refine ⟨16 * (((ε + N) * d * j + C * (1 + d)) * s.C) * s.C, by positivity, fun n => ?_⟩
  obtain ⟨C', pC', h⟩ := h (n * (1 + a))
  refine ⟨16 * (((ε + N) * d * j + C' * (1 + d)) * s.C) * s.C, by positivity, fun R _ _ _ X k q => ?_⟩
  obtain ⟨σ, st, mild, thin, flat⟩ := ex R
  obtain ⟨σ', st', mild', slight, flat'⟩ := ex' R
  have nil {n} {X : 𝔸.Large R} (k : Kills (y ^ n) (𝟙 X)) (a) := nil_of_pow (nil_of_kills (good.kills a k))
  refine (abs_le_of_slices (Q := fun X => Kills (y ^ n) (𝟙 X.obj) ∧ Kills u (𝟙 X.obj) ∧ Avoids v X.obj) (ε := ε * s.C) (a := ((ε + N) * d * j + C * (1 + d)) * s.C)
    (b := ((ε + N) * d * j + C' * (1 + d)) * s.C) (flat fy).isCone (flat fz).isCone pi_div_two_pos le_rfl (by positivity) (by positivity) (fun c q => ?_)
    (fun _ => Adds.zero (good.add R)) (fun θ X x q => ?_) ⟨k, q⟩).trans ?_
  · have a := kills_cuts c (flat (fy.pow n)).slight q.1
    have b := kills_cuts c (thin narrow) q.2.1
    have d := (stable R σ mild).1 c q.2.2
    exact ⟨⟨a.1, b.1, d.1⟩, ⟨a.2, b.2, d.2⟩, good.add R c.1 (nil a.1 d.1) (nil a.2 d.2)⟩
  swap
  · rw [sin_pi_div_two, show 8 * π / (π / 2 * 1) = 16 by field]
    grw [st.mass_le, st.mass_le, st.mass_le]; linarith
  obtain ⟨i, ⟨lo, hi⟩, -⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos θ 0
  rw [zsmul_eq_mul] at lo hi
  have w := (banded (w := 2) st (x.shift i (by push_cast; linarith) (by push_cast; linarith))).between st'
  obtain ⟨X', W, e, kill, small, avoids, all⟩ := strict (θ := (i - (r + 3)) * π) (flat' ((fy.mul fz).pow j)) (slight (b := b.g) (by simp))
    ⟨w.1.of_shift (by push_cast; linarith), w.2.of_shift (by push_cast; linarith)⟩ (q.2.1.of_dvd dvd)
  have aX := avoids v (stable R σ' mild') q.2.2
  have aW := (avoidsClass v).ext₃ (FinPart.isExt_iff.1 e) q.2.2 aX
  have kW := (all _ (flat' (fy.pow n))).2 (.inr q.1)
  have kX := kills₂ (i := 1) e (by rw [pow_one]; exact q.1) kW
  rw [← pow_mul] at kW kX
  have cn {v} (f : Level K v) : ‖res v X'‖ ≤ (1 + d) * ‖res v X‖ := by
    grw [FinPart.isNorm.le_add ((flat f).isCone.ext e), st'.norm_le (res v W), (all v (flat' f)).1, st'.mass_le, ed]; linarith
  have size : ‖W‖ ≤ d * j * (‖res y X‖ + ‖res z X‖) := by
    grw [st'.norm_le W, small, (flat' (fy.mul fz)).mass_pow, (flat' fy).mass_mul, st'.mass_le, st'.mass_le, ed]; linarith
  grw [eq_sub_of_add_eq (good.add R e (nil q.1 q.2.2) (nil kW aW)).symm, abs_sub, h R X' kX ⟨kill, aX⟩, good.le (nil kW aW), cn fy, cn fz, FinPart.isNorm.le_add e, size]
  simp only [mul_assoc _ s.C]
  grw [← st.norm_le, ← st.norm_le, ← st.norm_le]; linarith

end FormsAsCovers.Boundary.Flat
