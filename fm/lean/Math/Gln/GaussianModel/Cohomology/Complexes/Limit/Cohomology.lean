import Gln.GaussianModel.Cohomology.Complexes.Limit.Family
import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.Main
import Gln.GaussianModel.Cohomology.Complexes.StandardConditions.Main

noncomputable section
namespace GaussianCohomology.Cut.Limit
open CategoryTheory Filter Topology Function RamanujanBound RamanujanBound.Variety RamanujanBound.Variety.Rep
open scoped ENNReal

variable {k ι L : Type} [Field k] {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]
  [Ring L] [Algebra k L] [Norm L] [Neumann L] (U : Ultrafilter ι) (π : (∀ i, R i) →ₐ[k] L) {X : Variety k} [X.Projective]
  {E F G : ∀ i, Cx X (R i)} {f : ∀ i, E i ⟶ F i} {g : ∀ i, F i ⟶ G i} {a : X.G} {b c : ℕ} {j l : ℤ}

structure Solid (P : (ι → ℝ≥0∞) → Prop) : Prop where
  zero : P fun _ => 0
  add {x y z : ι → ℝ≥0∞} : P x → P y → (∀ i, z i ≤ x i + y i) → P z

namespace Solid
variable {P : (ι → ℝ≥0∞) → Prop} (s : Solid P) {x y : ι → ℝ≥0∞}

theorem bounded : Solid fun x : ι → _ => ∃ c : ℕ, ∀ i, x i ≤ c :=
  ⟨⟨0, by simp⟩, fun ⟨c, a⟩ ⟨d, b⟩ l => ⟨c + d, fun i => by grw [l, a, b, Nat.cast_add]⟩⟩

theorem small : Solid fun x : ι → _ => Tendsto x U (𝓝 0) := ⟨tendsto_const_nhds, fun a b => tendsto_nhds_bot_mono' (by simpa using a.add b)⟩

theorem null : Solid fun x : ι → _ => ∀ i, x i = 0 := ⟨by simp, fun a b l i => by simpa [a, b] using l i⟩

include s

theorem mono (h : P x) (l : ∀ i, y i ≤ x i) : P y := s.add h s.zero (by simpa)

theorem sum {α : Type} (t : Finset α) {x : α → ι → ℝ≥0∞} (h : ∀ a ∈ t, P (x a)) : P fun i => ∑ a ∈ t, x a i :=
  Finset.sum_fn t x ▸ Finset.sum_induction x P (fun _ _ a b => s.add a b fun _ => le_rfl) s.zero h

theorem mul (h : P x) (c : ℕ) (l : ∀ i, y i ≤ c * x i) : P y := s.mono (s.sum (.range c) fun _ _ => h) (by simpa)

end Solid

variable (X) in
def spread : ℕ := (polar X).exists_cohomologyLength_le_sum_twists.choose

theorem Solid.control {P} (s : Solid P) (h : ∀ n ≤ X.width + 1, ∀ l, |l - j| ≤ spread X → P fun i => (E i).hl ((b + n) • X.pol) l) (a) : P fun i => (E i).hl a j := by
  obtain ⟨C, l⟩ := (polar X).exists_cohomologyLength_le_sum_twists.choose_spec a (b • X.pol)
  refine s.mul (s.sum _ fun n m => s.sum _ fun l t => ?_) C fun i => l (R i) (E i) j
  simpa only [add_smul, polar_deg] using h n (by grind) (j + l) (by simpa [abs_le, spread] using t)

structure Bdd (E : ∀ i, Cx X (R i)) : Prop where
  le (a : X.G) (j : ℤ) : ∃ c : ℕ, ∀ i, (E i).hl a j ≤ c
  deg : ∃ N : ℕ, ∀ j : ℤ, N < |j| → ∀ a i, (E i).hl a j = 0

namespace Bdd

theorem shift (h : Bdd E) (n : ℤ) : Bdd fun i => (E i)⟦n⟧ :=
  have ⟨N, z⟩ := h.deg; ⟨fun a j => by simpa using h.le a (j + n), N + n.natAbs, fun j l a i => (Cx.cohomologyLength_shift ..).trans (z _ (by grind) a i)⟩

theorem ext (t : ∀ i, IsExt (E i) (F i) (G i)) (h : Bdd E) (h' : Bdd G) : Bdd F :=
  have ⟨N, z⟩ := h.deg; have ⟨M, w⟩ := h'.deg
  ⟨fun a j => Solid.bounded.add (h.le a j) (h'.le a j) fun i => Cx.cohomologyLength_middle_le_add (t i) a j, N + M, fun j l a i => by
    simpa [z j (by omega), w j (by omega)] using Cx.cohomologyLength_middle_le_add (t i) a j⟩

theorem cone (t : ∀ i, IsExt (E i) (F i) (G i)) (h : Bdd E) (h' : Bdd F) : Bdd G := h'.ext (t · |>.rot) (h.shift 1)

theorem cocone (t : ∀ i, IsExt (E i) (F i) (G i)) (h : Bdd F) (h' : Bdd G) : Bdd E := (h'.shift (-1)).ext (t · |>.inv) h

theorem of_ray (d : ∀ i, (E i).Degrees b {0}) (h : ∀ n ≥ b, ∃ c : ℕ, ∀ i, (E i).hl (n • X.pol) 0 ≤ c) : Bdd E :=
  ⟨fun a _ => Solid.bounded.control (b := b) (fun n _ l _ => (eq_or_ne l 0).elim (· ▸ h _ le_self_add) fun e => ⟨0, fun i => by simp [d i _ le_self_add l e]⟩) a,
    spread X, fun _ e => Solid.null.control (b := b) fun n _ l m i => d i _ le_self_add l (by grind)⟩

theorem esize_twist (h : Bdd E) (b : ℕ) : ∃ N : ℕ, ∀ i, esize ((Cx.twist X _ (b • X.pol)).obj (E i)) =
    ∑ n ∈ .range (X.width + 2), ∑ j ∈ .Icc (-N : ℤ) N, (E i).hl ((n + b) • X.pol) j := h.deg.imp fun N z i => by
  refine (Axes.Large.esize_eq (E := ((polar X).toLarge _).obj _) N fun j l n _ => by simp [z j l]).trans (Finset.sum_congr rfl fun n _ => ?_)
  simp only [Polar.cohomologyDim_toLarge, Cx.cohomologyLength_twist, add_smul]
  exact tsum_eq_sum fun j m => z j (by grind) _ i

theorem ne_top (h : Bdd E) (i a j) : (E i).hl a j ≠ ∞ := ne_top_of_le_ne_top (by simp) ((h.le a j).choose_spec i)

theorem fin (h : Bdd E) (i) : isFin _ (E i) :=
  have ⟨N, z⟩ := h.deg; Cx.isFin_of_cohomologyLength X.polarises_pol 0 N (.of_forall fun _ j => ⟨h.ne_top _ _ _, (z j · _ i)⟩)

end Bdd

abbrev ultralimitCohomology (j : ℤ) (E : ∀ i, Cx X (R i)) : X.Rep L := ulim π fun i => (Cx.H X (R i) j).obj (E i)

abbrev hmap (j : ℤ) (f : ∀ i, E i ⟶ F i) : ultralimitCohomology π j E ⟶ ultralimitCohomology π j F := limMap π fun i => (Cx.H X (R i) j).map (f i)

theorem limitCohomologyMap_comp₂ (f : ∀ i, E i ⟶ F i) (g : ∀ i, F i ⟶ G i) : (hmap π j fun i => f i ≫ g i).part a = (hmap π j g).part a ∘ₗ (hmap π j f).part a :=
  (induced_mk ..).hom_ext fun x => by simp only [LinearMap.comp_apply, limMap_mk, Functor.map_comp]; rfl

def Van (b : ℕ) (j : ℤ) (E : ∀ i, Cx X (R i)) : Prop := ∀ n ≥ b, Subsingleton ((ultralimitCohomology π j E).Part (n • X.pol))

structure Pure (b : ℕ) (E : ∀ i, Cx X (R i)) : Prop where
  bdd : Bdd E
  van : ∀ j ≠ 0, Van π b j E
  reg : Reg b (ultralimitCohomology π 0 E)

theorem Bdd.space (h : Bdd E) (a j) : Space (∀ i, R i) (∀ i, ((Cx.H X (R i) j).obj (E i)).Part a) :=
  have ⟨c, l⟩ := h.le a j
  space_pi (n := c) (fun i => have s := Cx.space_H (h.ne_top i a j); ⟨s.1, s.2⟩) fun i => (ENNReal.toReal_mono (by simp) (l i)).trans (by simp)

theorem Bdd.tendsto [IsUltra U π] (h : Bdd E) (a j) : Tendsto (fun i => ((E i).hl a j).toReal) U (𝓝 (rdim L ((ultralimitCohomology π j E).Part a))) :=
  tendsto_realModuleDim U π (h.space a j) induces_eval (induced_mk ..).induces

theorem Bdd.small_iff [IsUltra U π] (h : Bdd E) : Tendsto (fun i => (E i).hl a j) U (𝓝 0) ↔ Subsingleton ((ultralimitCohomology π j E).Part a) := by
  obtain ⟨_, _⟩ := h.space a j
  have := (induced_mk π (fun i => (Cx.H X (R i) j).obj (E i)) a).finite
  have := (induced_mk π (fun i => (Cx.H X (R i) j).obj (E i)) a).projective
  rw [← realDim_eq_zero_iff (R := L), ← ENNReal.tendsto_toReal_zero_iff (h.ne_top · a j)]
  exact ⟨tendsto_nhds_unique (h.tendsto U π a j), (· ▸ h.tendsto U π a j)⟩

theorem van_of_degrees {J} (d : ∀ i, (E i).Degrees b J) (e : j ∉ J) : Van π b j E := fun n l =>
  have _i i := Cx.cohomologyDim_eq_zero_iff.1 (d i n l j e)
  subsingleton_of_forall_eq 0 fun z => (induced_mk ..).induction z (fun _ x => by simp [Subsingleton.elim x 0]) (by simp +contextual)

theorem sheaves {M : ∀ i, X.Rep (R i)} (r : ∀ i, Reg b (M i)) (c : ∀ n ≥ b, ∃ c : ℕ, ∀ i, rdim (R i) ((M i).Part (n • X.pol)) ≤ c) (j : ℤ) :
    (Bdd fun i => ((Cx.of X _).obj (M i))⟦-j⟧) ∧ (∀ i, Derived.Degrees (((Cx.of X _).obj (M i))⟦-j⟧) b {j}) ∧
      Same b (ulim π M) (ultralimitCohomology π j fun i => ((Cx.of X _).obj (M i))⟦-j⟧) := by
  have d i := Cx.degrees_of (r i).regularFrom
  refine ⟨.shift (.of_ray d fun n l => (c n l).imp fun _ h i => ?_) _, fun i => (d i).shift _, .of (limMap π fun i => (Cx.unit X _ j).app (M i)) fun n l =>
    limMap_bijective π fun i => ?_⟩ <;> obtain ⟨g, _, _⟩ := r i n l
  exacts [by simpa [Cx.cohomologyLength_of_good g, moduleDim_eq_realDim] using h i, Cx.unit_part g]

variable {π}

theorem Van.mono (h : Van π b j E) (l : b ≤ c := by omega) : Van π c j E := fun n e => h n (l.trans e)

theorem Pure.mono (h : Pure π b E) (l : b ≤ c := by omega) : Pure π c E := ⟨h.1, fun j e => (h.2 j e).mono, h.3.mono⟩

variable (π)

theorem exact_limitCohomologyMap (t : ∀ i, IsTri (f i) (g i)) (j a) : Exact ((hmap π j f).part a) ((hmap π j g).part a) := limMap_exact π (fun i => Cx.H_exact (t i) j) a

theorem exists_connecting (t : ∀ i, IsTri (f i) (g i)) (j l : ℤ) (e : j + 1 = l := by omega) :
    ∃ δ : ultralimitCohomology π j G ⟶ ultralimitCohomology π l E, ∀ a, Exact ((hmap π j g).part a) (δ.part a) ∧ Exact (δ.part a) ((hmap π l f).part a) := by
  choose δ p q using fun i => Cx.exists_δ (t i) e
  exact ⟨limMap π δ, fun a => ⟨limMap_exact π p a, limMap_exact π q a⟩⟩

section
variable {A B C Λ : Type} [Ring Λ] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C] {u : A →ₗ[Λ] B} {v : B →ₗ[Λ] C}

theorem injective_of (e : Exact u v) (_ : Subsingleton A) : Injective v := (injective_iff_map_eq_zero _).2 fun x z => by
  obtain ⟨y, rfl⟩ := (e x).1 z; rw [Subsingleton.elim y 0, map_zero]

theorem surjective_of (e : Exact u v) (_ : Subsingleton C) : Surjective u := fun x => (e x).1 (Subsingleton.elim ..)

theorem subsingleton_of {D W : Type} [AddCommGroup D] [Module Λ D] [AddCommGroup W] [Module Λ W] {p : C →ₗ[Λ] D} {q : D →ₗ[Λ] W} (a : Exact u v) (b : Exact v p)
    (c : Exact p q) (s : Surjective u) (i : Injective q) : Subsingleton C := subsingleton_of_forall_eq 0 fun x => by
  obtain ⟨x, rfl⟩ := (b x).1 ((map_eq_zero_iff _ i).1 (c.apply_apply_eq_zero x))
  exact (a x).2 (s x)

end

variable (X) in
def cutCostBound : ℕ := (exists_cut (X.width + 1) (polar X).exists_regular.choose).choose

variable (X) in
def depth : ℕ := 3 * cutCostBound X + 3 * spread X + 1

theorem Bdd.exists_top [IsUltra U π] (h : Bdd E) (z : ∀ l : ℤ, -(2 * depth X) ≤ l → l < 0 → Van π b l E) :
    ∃ (G : ∀ i, Cx X (R i)) (g : ∀ i, E i ⟶ G i), Bdd G ∧
    (∀ l < (0 : ℤ), Van π b l G) ∧ ∀ l ≥ (0 : ℤ), ∀ a : X.G, Bijective ((hmap π l g).part a) ∧ ∀ i, (G i).hl a l ≤ (E i).hl a l := by
  have ex i : ∃ A B, IsExt A (E i) B ∧ isFin _ A ∧ isFin _ B ∧ (∀ j > (-depth X + cutCostBound X : ℤ), A.ExactAt j ∧ ∀ a, A.hl a j = 0) ∧
      (∀ j < (-depth X - cutCostBound X : ℤ), B.ExactAt j ∧ ∀ a, B.hl a j = 0) ∧
      ∀ j, (polar X).row A j + (polar X).row B j ≤ cutCostBound X * ∑ l ∈ .Icc (-cutCostBound X : ℤ) (cutCostBound X), (polar X).row (E i) (j + l) :=
    (exists_cut (X.width + 1) (polar X).exists_regular.choose).choose_spec (polar X) (polar X).exists_regular.choose_spec (h.fin i) (-depth X)
  have hd : depth X = 3 * cutCostBound X + 3 * spread X + 1 := rfl
  choose A G t _ _ lo hi le using ex
  choose f g t using t
  have key {P} (s : Solid P) (j : ℤ) (p : ∀ l : ℤ, |l - j| ≤ cutCostBound X + spread X → ∀ a, P fun i => (E i).hl a l) : ∀ a, P fun i => (G i).hl a j :=
    s.control (b := 0) fun n m l e => by
      refine s.mul (x := fun i => ∑ d ∈ .Icc (-cutCostBound X : ℤ) (cutCostBound X), (polar X).row (E i) (l + d)) (s.sum _ fun d m => ?_) (cutCostBound X)
        fun i => .trans (le_add_left ?_) (le i l)
      · have := p (l + d) (by grind)
        exact s.sum (.range (X.width + 2)) fun n _ => this (n • X.pol)
      · rw [zero_add]; exact Finset.single_le_sum (f := fun n : ℕ => (G i).hl (n • X.pol) l) (by simp) (Finset.mem_range_succ_iff.2 m)
  have bij (l : ℤ) (e : -depth X + cutCostBound X < l) a : Bijective ((hmap π l g).part a) := limMap_bijective π fun i =>
    ⟨injective_of (part_exact (Cx.H_exact (t i) l) a) (Cx.cohomologyDim_eq_zero_iff.1 ((lo i l e).2 a)),
      surjective_of (part_exact (Cx.exists_δ (t i) (rfl : l + 1 = l + 1)).choose_spec.1 a) (Cx.cohomologyDim_eq_zero_iff.1 ((lo i (l + 1) (by omega)).2 a))⟩
  obtain ⟨N, w⟩ := h.deg
  have B : Bdd G :=
    ⟨fun a j => key .bounded j (fun l _ a => h.le a l) a, N + cutCostBound X + spread X, fun j e => key .null j fun l _ => w l (by grind)⟩
  refine ⟨G, g, B, fun l e n m => ?_, fun l e a => ⟨bij l (by omega) a, fun i => by simpa [(lo i (l + 1) (by omega)).2] using Cx.cohomologyLength_right_le_add (t i).isExt a l⟩⟩
  by_cases d : l < -depth X - cutCostBound X
  · exact (B.small_iff U π).1 (by simp [fun i => (hi i l d).2])
  by_cases c : -depth X + cutCostBound X < l
  · have := z l (by omega) e n m
    exact (bij l c _).2.subsingleton
  · exact (B.small_iff U π).1 (key (.small U) l (fun j _ => (Solid.small U).control (b := b) fun n _ p _ =>
      (h.small_iff U π).2 (z p (by grind) (by grind) _ le_self_add)) _)

end GaussianCohomology.Cut.Limit
