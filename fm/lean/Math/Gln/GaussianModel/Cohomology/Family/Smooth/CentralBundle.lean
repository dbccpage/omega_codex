import Gln.GaussianModel.Cohomology.Family.Smooth.TwoDegreeRanks
import Gln.GaussianModel.Cohomology.GenericBundles.RationalBundles
import Gln.GaussianModel.Cohomology.GenericBundles.Sheaf.Main
import Gln.GaussianModel.Cohomology.Classes.Product.SiteIndependence

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace GaussianCohomology.Family.Smooth
open Filter Function CategoryTheory Limits RamanujanBound RamanujanBound.Axes GaussianCohomology.Angles GaussianCohomology.Angles.Sheaf FormsAsCovers.Hall.Angles.Free FormsAsCovers.Hall.Angles.OnLines Real
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField Lies lying)
variable {R : Type} [OpField R] {r : ℕ} [NeZero r] {s : Scale r}

variable (R s) in
abbrev central := ((s.lines R).rankFn 0).comap (FinPart.map (up r R))

theorem generic_central (start : s.b₀ = 0) : Generic ((s.lines R).rankFn 0) :=
  generic_stab R (by linarith [point_right s (by simp [start]), pi_gt_three]) (by positivity)

theorem fits_central (start : s.b₀ = 0) : Fits (central R s) := fits_up (generic_central start).fits

theorem exists_further {S T : Set Site} (c : T.Countable) (l : S ⊆ T) : ∃ e : Site ↪ Site, (∀ x : R, Lies S x → copyAlong e x = x) ∧
    (lying R Sᶜ).map (copyAlong e) = lying R Tᶜ := by
  obtain ⟨u, a⟩ := Exact.exists_onto_compl (c.mono l)
  obtain ⟨v, b⟩ := Exact.exists_onto_compl c
  have fix x (m : x ∈ S) : extend u v id x = x := extend_apply' _ _ _ fun h => a.le h m
  have move := u.injective.extend_apply v id
  have split x : x ∈ S ∨ x ∈ Set.range u := a ▸ em _
  have off x : v x ∉ S := fun m => b.le ⟨x, rfl⟩ (l m)
  refine ⟨⟨extend u v id, fun x y e => ?_⟩, fun x h => (copyAlong_eq (g := 1) h fun x m => by exact (fix x m).symm).trans (one_smul ..), ?_⟩
  · have := v.injective; rcases split x with p | ⟨x, rfl⟩ <;> rcases split y with q | ⟨y, rfl⟩ <;> grind
  rw [← a, ← b, ← Exact.range_copy, ← Exact.range_copy, RingHom.map_range]
  exact congrArg _ (RingHom.ext fun x => (ClassSpace.copyAlong_twice ..).trans (congrArg (copyAlong · x) (Embedding.ext move)))

variable [IsHard (GaussianFoundations.Laurent.lin R)]

variable (R) in
theorem exists_starts (start : s.b₀ = 0) : ∃ (c : ℝ) (S : Set Site) (j : R →+* R) (v : _ → R), 0 < c ∧ S.Countable ∧ j.range = lying R Sᶜ ∧
    (∀ a ∈ Subring.center R, j a = a) ∧ (∀ m, Lies S (v m)) ∧ (∀ m, v m * v 0 = v m) ∧ Starts (central R s) c 2 j v := by
  obtain ⟨_, b, span⟩ := exists_spanning (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) (level r 1 r)
  obtain ⟨c, S, j, κ, x, pos, small', range, centre, lies, -, -, one, real⟩ := exists_realises (small r 1 R) span fun _ : Unit =>
    (generic_central (R := R) start).explicit (deg := level r 1 r) (a := 0) (a' := 1) (fun _ => by simp [level]) (fun _ _ => by simp [level]) (by ext; simp [level]) span
  have ex (m : Fin (r + 1) →₀ ℕ) : ∃ o : Ends r 1 r, (∃ a y, o.1 = .single a 1 y) ∧
      ∀ a : Fin 2, wt m = 1 - a.1 → o.1 = .single a 1 (Symmetric.psi r (MvPolynomial.monomial m 1)) := by
    by_cases! h : ∀ a : Fin 2, wt m ≠ 1 - a.1
    · exact ⟨0, ⟨0, 0, by simp⟩, fun a e => (h a e).elim⟩
    obtain ⟨a, h⟩ := h
    refine ⟨Ord.single _ a 1 (Symmetric.psi r (MvPolynomial.monomial m 1)) ?_, ⟨_, _, rfl⟩, fun b e => by rw [show b = a by omega]; rfl⟩
    rw [show level r 1 r 1 - level r 1 r a = (Symmetric.sumMap r).deg (1 - a.1) by ext; simp [level, Symmetric.sumMap]]
    exact (Symmetric.sumMap r).mem (1 - a.1) _ (MvPolynomial.isWeightedHomogeneous_monomial _ m 1 h)
  choose o col val using ex
  refine ⟨c, S, j, (κ <| o ·), pos, small', range, centre, fun _ => lies _, fun m => ?_, fun {ι μ} _ _ {α A} g two => ?_⟩
  · obtain ⟨a, y, e⟩ := col m
    exact (κ.map_mul ..).symm.trans (congrArg κ (Subtype.ext (by simp [e, val 0 1 (by simp)])))
  obtain ⟨t, rfl⟩ : ∃ t : ι → Fin 2, α = fun i => ((t i).1 + 1 : ℤ) := ⟨fun i => if α i = 2 then 1 else 0, funext fun i => by rcases two i with e | e <;> simp [e]⟩
  have retracts (d : Fin 2 → ℤ) (e : d = fun t => (-1 - t.1 : ℤ)) : ∃ ρ : ∀ t, Retract ((FinPart.map (up r R)).obj ((O (space r) R (d t)).obj (unit R))) ((small r 1 R).G.obj (unit R)),
      ∀ (a : Fin 2) m (y : R), wt m = 1 - a.1 → (small r 1 R).words.act (.of (.inl y) * .of (.inr (o m))) =
        (ρ a).r ≫ (FinPart.map (up r R)).map ((O (space r) R _).map (scalar y) ≫ (timesO _ R (MvPolynomial.monomial m 1) _ _).app _) ≫ (ρ 1).i := by
    subst e
    obtain ⟨ρ, -, h⟩ := exists_retracts R r 1
    exact ⟨ρ, fun a m y w => by rw [h a 1 _ y _ (MvPolynomial.isWeightedHomogeneous_monomial _ m 1 (w.trans (by simp; ring))) (val m a w), lifted_pure, Functor.map_comp]⟩
  obtain ⟨ρ, h⟩ := retracts (fun t => -(t.1 + 1)) (by ext; ring)
  have words (a : Fin 2) p (f : IsForm (2 - (a.1 + 1)) p) : ∃ w, (small r 1 R).words.act w = (ρ a).r ≫ (FinPart.map (up r R)).map (act _ 2 p) ≫ (ρ 1).i ∧
      FreeRing.lift (Sum.elim j κ) w * x () = ev j (κ <| o ·) p := by
    induction f with
    | zero => exact ⟨0, by simp only [map_zero, Functor.map_zero, zero_comp, comp_zero], by simp⟩
    | add _ _ p q =>
      obtain ⟨u, a, b⟩ := p; obtain ⟨v, c, d⟩ := q
      exact ⟨u + v, by simp only [map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, a, c], by simp only [map_add, add_mul, b, d]⟩
    | @single m y w => exact ⟨_, (h a m y (by omega)).trans (by rw [act_single]; rfl), by simp [show x () = κ 1 by simp [one], mul_assoc, ← map_mul κ]⟩
  choose w a e using fun i l => words (t i) _ (g i l)
  refine (rank_map_matrix _ (FinPart.map (up r R)) (fun _ => .refl _) (fun _ => .refl _) (fun i l => act _ 2 (A i l)) _ fun _ _ => ?_).trans
    ((rank_eq (fun i => ρ (t i)) (fun _ => ρ 1) (w := w) a (real ())).trans congr(c * mrank $(Matrix.ext e)))
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (R) in
theorem exists_agrees (k : Type) [Field k] [Algebra k R] (start : s.b₀ = 0) : ∃ (K : (Variety.space k (Fin (r + 1))).Rep R) (c : ℝ), (∃ e ξ g, Presented K 2 e ξ g) ∧
    ∀ᶠ S in Site.large, ∃ j : R →+* Far R S, Surjective j ∧ (∀ a, j (algebraMap k R a) = algebraMap k R a) ∧ Agrees (central R s) K j c 2 := by
  obtain ⟨c, S, j, v, pos, small, range, centre, lies, fix, starts⟩ := exists_starts R start
  obtain ⟨K, g, p⟩ := exists_presented k 2 (fix 0) fun i => fix (.single i 1)
  have := p.tame
  refine ⟨K, c, ⟨_, _, _, p⟩, ?_⟩
  filter_upwards [Site.eventually_subset small, eventually_countable, eventually_lives K, (Tame.countableDualBasis K).vector g] with T l n lives far
  obtain ⟨e, same, onto⟩ := exists_further (R := R) n l
  rw [← range, RingHom.map_range] at onto
  refine ⟨((copyAlong e).comp j).codRestrict _ fun x => onto.le ⟨x, rfl⟩, fun y => (onto.ge y.2).imp fun _ => Subtype.ext, fun a =>
    (congrArg (copyAlong e) (centre _ (Set.algebraMap_mem_center a))).trans (copyAlong_algebraMap a), Starts.agrees (fun g h => ?_) (fits_central start) one_le_two pos p lives far fix⟩
  rw [starts g h, ← mrank_map _ (copyAlong e), Matrix.map_map]
  congr 3; exact funext fun f => f.induction_linear (by simp) (by simp +contextual) (by simp [same _ (lies _)])

end GaussianCohomology.Family.Smooth
