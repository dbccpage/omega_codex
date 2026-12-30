import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Fibres Summit.Boundary Layers Joint
open Real (exp exp_pos)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X}

variable (w) in
def HasFive : Prop := ∃ U, IsConvex U ∧ ∀ s : ℚ, ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - U) → IsSaturatedBaseScale w s S →
  ∀ c : Pick w, S.fits.family.HasDeepNormOnLayer (test w s (raw s c.k) (spare w s) S) (fun _ => {majorant}) (core w s (spare w s) j) ε

open Five in
set_option maxHeartbeats 800000 in
theorem HasTorsion.hasFive (torsion : HasTorsion w) (sound : IsSound w) (ne : w.spare ≠ []) (near : HasPencils w) : HasFive w := by
  obtain ⟨c, c0, δ, δ0, main⟩ := exists_boundary d
  obtain ⟨B, main, factor⟩ := (main.and sound.eventually_factor).exists
  obtain ⟨M, near⟩ := near
  have maj : (majorant : P → ℝ) ∈ (convex P).Convex := Divisors.majorant_mem
  have lz : X.IsLow (pencils w) (C.fast ∘ w.σ) := (isLow_leg sound.unit).1
  have z0 : 0 ≤ C.fast ∘ w.σ := w.grid.first.1
  have each (s : ℚ) (n : ℕ) {a : ℝ} (a0 : 0 ≤ a) (k) (e : k ∈ {k : List (_ × Bool) | k.map Prod.fst = w.l}) : ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - δ⁻¹ • majorant) → IsSaturatedBaseScale w s S →
      letI l := spare w s; S.fits.family.HasDeepNormOnLayer (test w s (raw s k) l S) (fun _ => {majorant}) (core w s l n ⊓ fibres w M) a →
      (∀ ⦃b⦄ (f : S.Fits b), ∀ ε > 0, ∃ᶠ j : ℕ in atTop,
        f.family.HasDeepNormOnLayer (test w s (raw s k) l.tail S) (fun _ => {majorant}) (core w s l.tail j ⊓ fibres w M) (ε / (j + 1) ^ 3)) →
      S.fits.family.HasDeepNormOnLayer (test w s (raw s k) l S) (fun _ => {majorant}) (core w s l n) (c * a) := by
    obtain ⟨E, lE, E0, near⟩ := near s
    obtain ⟨f, ef, each⟩ := factor s k e
    have line := sound.line s
    have unit : ∀ υ ∈ spare w s, υ ∈ Grand.Limit.units P := List.forall_mem_map.2 fun υ m => Submodule.smul_mem _ _ (w.factors.unit υ m)
    obtain ⟨υ, l, el⟩ := List.exists_cons_of_ne_nil (l := spare w s) (by simpa [spare])
    have same (l) : units w s l = lines f l := congrArg (· ++ l) (by simpa [raw, ← e.out, Function.comp_def] using (congrArg (List.map Prod.snd) ef).symm)
    simp only [el, List.tail_cons, core, same, ← ef] at near line unit ⊢
    have lV : X.IsLow (pencils w) (placeClassProfile w s) := neg_neg (placeClassProfile w s) ▸ (sound.base s C.classes.outer.base C.classes.outer.concave).neg
    have sum {l'} (sub : l' ⊆ υ :: l) : X.IsLow (pencils w) (ends (lines f l')) := List.sum_induction _ (fun _ _ => .add) (.of_mem (zero_mem _))
      (List.forall_mem_map.2 fun u m => (line u (List.mem_append.2 ((List.mem_append.1 m).imp_right (sub ·)))).posPart)
    obtain ⟨H, main, long⟩ := ((main f unit).and (eventually_isLong (each · · |>.1) unit (w.factors.pulls (Exact.pulls_place _ C.classes.outer.concave))
      w.grid.first.convex z0)).exists
    have wall (y) (m : y ∈ f) (δ : ℝ) : ∀ᶠ S in scales X (pencils w), y.Z ∘ y.map δ ∈ Deg S.B := by
      obtain ⟨x, m, e⟩ := (each y m).2
      rw [(e δ).2]; exact (scales_base (.of_mem ((sound.wall s x m).2 δ))).mono fun S => S.mem_deg
    filter_upwards [near, scales_deg (Tests.Space.mem_div (Y := convex P) H.2), scales_deg (Tests.Space.mem_div (Y := convex P) maj), scales_base lz, scales_base lV,
      scales_base (isLow_fibres sound M), scales_base lE, scales_base (sum (.refl _)), (lines f (υ :: l)).finite_toSet.eventually_all.2 fun u m => scales_base (line u m),
      scales_walls (line υ (by simp)).posPart (lV.sub (sum (List.subset_cons_self ..))) lz,
      f.finite_toSet.eventually_all.2 fun y m => (scales_deg (Tests.Space.mem_div (Y := convex P) (y.pulls 1 y.convex.1))).and (wall y m 1),
      f.finite_toSet.eventually_all.2 fun y m => eventually_countable_forall.2 fun j : ℕ => wall y m (j : ℝ)⁻¹]
      with S near mH mm mz mV mW mE mL ml ⟨x, x0, walls⟩ holds thin fixed heavy first second
    have zW : C.fast ∘ w.σ ∈ Set.Icc 0 (fibres w M) := ⟨z0, fun p => (le_fibres w M p).1⟩
    have small : (convex P).Dominates (δ • S.U.1) majorant := Tests.Space.Dominates.mono (H := majorant) ⟨add_mem maj maj, sub_self (majorant (P := P)) ▸ zero_mem _⟩ (by
      simpa only [smul_sub, smul_inv_smul₀ δ0.ne'] using (convex P).Convex.smul_mem δ0.le fixed)
    rw [← exact_eq_test S.fits] at first ⊢
    refine main (x := fun j => x * (j + 1) ^ 3) mH w.isSpare ⟨holds, ml⟩ (long mH ⟨holds, ml⟩ (fun y m j _ => thin y m j) mz mV) ?_
      (Set.insert_subset mz (Set.insert_subset mV (Set.pair_subset mW mE))) E0 zW zW (near heavy.low) (fun j => ⟨by positivity, walls j⟩) (fun b g ε ε0 => ?_) _
      (sub_mem (sub_mem mV mL) (nsmul_mem mz _)) (fun p _ => sub_le_self _ (nsmul_nonneg (z0 p) _)) _ a0 first
    · rintro i _ rfl
      exact ⟨fun p => (Grand.Limit.majorant_pos p).le, ⟨_, mm⟩, rfl, small.1, small.2⟩
    rw [exact_eq_test g]
    simpa only [div_div] using second g _ (div_pos ε0 x0)
  obtain ⟨U, cU, j, K, one, A, pos, torsion⟩ := torsion
  have more : IsConvex (δ⁻¹ • majorant (P := P)) := Divisors.smul_mem (inv_pos.2 δ0).le maj
  refine ⟨_, Divisors.add_mem cU more, fun s ε ε0 => (eventually_deeper w (normAt G K s) (c * A) ε0 j 0).mono ?_⟩
  rintro _ ⟨l, rfl, late, le⟩
  have := error_pos_of_one_le w (one_le_normAt G one s) l
  filter_upwards [(torsion s M).1, (torsion s M).2, eventually_countable_forall.2 fun k : Pick w => each s (l + j) (a := A * (0 + depthError w (normAt G K s) l)) (by positivity) k.k k.eq]
    with S first second all fixed heavy k
  have large : IsConvex (S.U.1 - U) := (fixed.add more).congr fun _ => by dsimp; ring
  exact (all k ((fixed.add cU).congr fun _ => by dsimp; ring) heavy (first large heavy k l late) fun _ f ε p => (second large heavy k f ε p).frequently).mono
    (by simpa [mul_assoc] using le)

theorem eventuallyOnAllWings_hasFive : EventuallyOnAllWings G fun _ _ _ _ _ _ w => HasTorsion w → HasFive w := by
  filter_upwards [eventuallyOnAllWings_isSound (G := G), Five.eventually_charts] with C sound ⟨first, second⟩ _
  obtain ⟨one, two⟩ := Five.isAxial first
  exact ⟨fun a h => h.hasFive (sound.1 a) (one a).spare (Five.hasPencils (sound.1 a) (one a) second),
    fun a h => h.hasFive (sound.2 a) (two a).spare (Five.hasPencils (sound.2 a) (two a) second)⟩

end FormsAsCovers.Summit.Far.Short
