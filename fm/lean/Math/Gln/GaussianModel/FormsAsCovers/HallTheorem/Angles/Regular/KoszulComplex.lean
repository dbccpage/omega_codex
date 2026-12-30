import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.FractionalTwist
import Gln.GaussianModel.Ramanujan.Module.Large.Size

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits Set RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {g : G} {x : Fin (r + 1) → Subring.center B}

variable (𝔸) in
structure Divisible where
  deg : ℚ →+ G
  one : deg 1 = 𝔸.h
  sections : ∀ a > 0, ∃ x : Fin (r + 1) → Subring.center B, (∀ i, (x i).1 ∈ 𝒜 (deg a)) ∧ 𝔸.NoZero (range fun i => (x i).1)

section

variable (mem : ∀ i, (x i).1 ∈ 𝒜 g) (no : 𝔸.NoZero (range fun i => (x i).1))

include mem no

theorem koszul_induction {P : ℕ → 𝔸.Large R → Prop} (zero : ∀ E, IsZero E → P 0 E)
    (step : ∀ (i : Fin (r + 1)) E C (p : _ ⟶ C), IsTri (E.times (x i) g) p → P i C → P (i + 1) E) (E) : P (r + 1) E := by
  suffices ∀ n ≤ r + 1, ∀ E, (∀ i : Fin (r + 1), n ≤ i → Nil (.of _ (mem i)) E) → P n E from this _ le_rfl E fun _ _ => by omega
  intro n; induction n with
  | zero => exact fun _ E h => zero E (isZero_of_nil no fun _ ⟨i, e⟩ => ⟨_, e, h i (by simp)⟩)
  | succ n ih =>
    intro l E h
    obtain ⟨C, p, t⟩ := IsTri.cone (E.times (x ⟨n, l⟩) g)
    refine step ⟨n, l⟩ E C p t (ih (by omega) C fun i le => ?_)
    obtain rfl | lt := le.eq_or_lt
    exacts [.cone t (pow_one _) (one_smul ..), .ext t.isExt.rot (h i lt).twist (h i lt).shift]

theorem iterate_difference_eq_zero {t : 𝔸.Mod R → ℝ} (add : TriAdditive t) : (fun t X => t ((FinPart.map (𝔸.twist R g)).obj X) - t X)^[r + 1] t = 0 := by
  have h (n) : TriAdditive ((fun t X => t ((FinPart.map (𝔸.twist R g)).obj X) - t X)^[n] t) :=
    Function.Iterate.rec TriAdditive add (fun _ h => (h.comp _).sub h) n
  refine funext fun X => koszul_induction mem no (P := fun n E => ∀ f, (fun t X => t ((FinPart.map (𝔸.twist R g)).obj X) - t X)^[n] t ⟨E, f⟩ = 0)
    (fun _ z _ => add.zero (FinPart.isZero_iff.2 z)) (fun i E C p T k f => ?_) _ X.2
  rw [Function.iterate_succ_apply', h i (A := ⟨E, f⟩) (B := (FinPart.map (𝔸.twist R g)).obj ⟨E, f⟩) (C := ⟨C, T.isExt.fin₃ f (KeepsFin.fin f)⟩)
    (FinPart.isExt_iff.2 T.isExt), k]; ring

theorem eq_zero_of_times {E Q : 𝔸.Large R} (q : E ⟶ Q) (z : ∀ i, q ≫ Q.times (x i) g = 0)
    (far : ∀ i < r + 1, ∀ j ≥ (1 : ℤ), Perp (E⟦j⟧) ((𝔸.twist R g).obj^[i + 1] Q)) : q = 0 := by
  refine koszul_induction mem no (P := fun n E => ∀ Q (q : E ⟶ Q), (∀ i : Fin (r + 1), i < n → q ≫ Q.times (x i) g = 0) →
    (∀ i < n, ∀ j ≥ (1 : ℤ), Perp (E⟦j⟧) ((𝔸.twist R g).obj^[i + 1] Q)) → q = 0) (fun _ z _ _ _ _ => z.eq_of_src ..) ?_ E Q q (fun i _ => z i) far
  intro n E C p t ih Q q z far
  obtain ⟨u, e⟩ := t.desc ((𝔸.twist R g).map q) ((comp_times q).symm.trans (z n (by simp)))
  refine (𝔸.twist R g).map_injective ?_
  rw [← e, ih _ u (fun i l => ?_) fun i l j pos => ?_]; simp
  · obtain ⟨d, s⟩ := t.rot
    obtain ⟨v, k⟩ := s.desc (u ≫ times _ (x i) g) ((cancel_mono ((𝔸.twistAdd R g g _ rfl).hom.app Q)).1 (by
      rw [reassoc_of% e, Category.assoc, toTwist_twist, ← 𝔸.twist_map_toTwist R (x i) Q (a := g) (g := g) rfl, ← Functor.map_comp_assoc, z i (by omega), Functor.map_zero]))
    exact k.symm.trans ((d ≫= far 1 (by omega) 1 le_rfl v).trans comp_zero)
  · exact (t.isExt.rot.shift j).perp_left
      (((Perp.map_iff (𝔸.twist R g)).2 (far i (by omega) j pos)).of_iso (((𝔸.twist R g).commShiftIso j).app E) (eqToIso (Function.iterate_succ_apply' ..).symm))
      ((far (i + 1) (by omega) (1 + j) (by omega)).of_iso (shiftAdd E 1 j) (.refl _))

end

theorem eq_zero_of_sections (d : ℚ →+ G) {a : ℚ} (mem : ∀ i, (x i).1 ∈ 𝒜 (d a)) (no : 𝔸.NoZero (range fun i => (x i).1)) {X Q}
    (q : (𝔸.twist R (d a)).obj X ⟶ Q) (z : ∀ i, X.times (x i) (d a) ≫ q = 0)
    (far : ∀ i < r + 1, ∀ j ≥ (1 : ℤ), Perp (((𝔸.twist R (d (-(i * a)))).obj X)⟦j⟧) Q) : q = 0 := by
  have add (a b c) (e : a + b = c) := 𝔸.twistAdd R (d a) (d b) (d c) (by rw [← e, map_add])
  refine eq_zero_of_times mem no q (fun i => ?_) fun i lt j j1 => ?_
  · rw [comp_times, show times ((𝔸.twist R (d a)).obj X) (x i) (d a) = (𝔸.twist R (d a)).map (X.times (x i) (d a)) from
      (cancel_mono ((𝔸.twistAdd R _ _ _ rfl).hom.app X)).1 (by rw [toTwist_twist, twist_map_toTwist]), ← Functor.map_comp, z i, Functor.map_zero]
  · have e (i : ℕ) (b) (h : Perp (((𝔸.twist R (d b)).obj X)⟦j⟧) Q) : Perp (((𝔸.twist R (d (b + i * a))).obj X)⟦j⟧) ((𝔸.twist R (d a)).obj^[i] Q) := by
      induction i with
      | zero => simpa
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact ((Perp.map_iff (𝔸.twist R (d a))).2 ih).of_iso (((𝔸.twist R _).commShiftIso j).app _ ≪≫
          Functor.mapIso _ ((add _ _ _ (by push_cast; ring)).app X)) (.refl _)
    simpa [add_mul, -map_add] using e (i + 1) _ (far i lt j j1)

theorem exists_sections (d : ℚ →+ G) (h : ∀ a > 0, ∃ x : Fin (r + 1) → Subring.center B, (∀ i, (x i).1 ∈ 𝒜 (d a)) ∧ 𝔸.NoZero (range fun i => (x i).1))
    {δ : ℚ} (pos : 0 < δ) : ∀ a > 0, ∃ (ι : Type) (_ : Fintype ι) (x : ι → (𝟭 _ ⟶ 𝔸.twist R (d a))), ∀ ⦃X Q⦄ (q : (𝔸.twist R (d a)).obj X ⟶ Q),
      (∀ i, (x i).app X ≫ q = 0) → (∀ b ∈ Icc (-δ) a, ∀ j ≥ (1 : ℤ), Perp (((𝔸.twist R (d b)).obj X)⟦j⟧) Q) → q = 0 := by
  have add (a b c) (e : a + b = c) := 𝔸.twistAdd R (d a) (d b) (d c) (by rw [← e, map_add])
  refine small_induction (ε := (δ / (r + 1) : ℚ)) (by positivity) (fun a p l => ?_) fun a p ⟨ι, _, x, k⟩ => ?_
  · obtain ⟨x, mem, no⟩ := h a p
    replace l := (le_div_iff₀ (by positivity)).1 (Rat.cast_le.1 l)
    refine ⟨_, inferInstance, fun i => 𝔸.toTwist R (x i) _, fun X Q q z far => eq_zero_of_sections d mem no q z fun i lt => ?_⟩
    have : (i : ℚ) ≤ r + 1 := mod_cast lt.le
    exact far _ ⟨by nlinarith, (neg_nonpos.2 (by positivity)).trans p.le⟩
  · have e := add a a (2 * a) (by ring)
    exact ⟨ι × ι, inferInstance, fun i => x i.1 ≫ (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft _ (x i.2) ≫ e.hom, fun X Q q z far =>
      zero_of_epi_comp (e.hom.app X) (k (X := (𝔸.twist R (d a)).obj X) _ (fun j => k _ (fun i => by simpa using z (i, j)) fun b m => far b ⟨m.1, by linarith [m.2]⟩)
        fun b ⟨_, _⟩ j l => (far (a + b) ⟨by linarith, by linarith⟩ j l).of_iso (Functor.mapIso _ ((add a b _ rfl).app X).symm) (.refl _))⟩

end FormsAsCovers.Hall.Angles.Regular
