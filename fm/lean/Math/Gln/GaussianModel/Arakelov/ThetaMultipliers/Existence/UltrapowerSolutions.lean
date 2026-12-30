import Gln.GaussianModel.Arakelov.ThetaMultipliers.Existence.Solvable
import Gln.GaussianModel.Varieties.Pascal.Field
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Limit.Swaps

set_option backward.isDefEq.respectTransparency false
namespace Arakelov.Theta.Exist
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub
open GaussianFoundations.Integers (constants)

variable {L L' : Lin} [World L] [World L'] (Λ : Limit.Power L L') (c : Copy L' L) {ι κ : Type} [Finite ι] [Finite κ]

def Copies (X : ℕ → (constants L).lin.Sub ι) (Z : (constants L).lin.Sub ι) : Prop :=
  ∃ Y, Λ.To (fun n => (constants L).incl (X n)) Y ∧ c.dom Y ∧ c Y = (constants L).incl Z

theorem eventually_copies (X : ℕ → (constants L).lin.Sub ι) : ∀ᶠ c in Λ.emb.copies, ∃ Z, Copies Λ c X Z := by
  have n (i) : Neutral ((constants L).incl (X i)) := (constants L).incl_mem _
  choose S count o using fun i => exists_on ((constants L).incl (X i))
  obtain ⟨Y, t⟩ := Λ.exists_lim_of_on (Set.countable_iUnion count) (fun i => On.mono (o i) (Set.subset_iUnion S i))
    (.of_ht_le (C := 0) (.of_forall fun i => ⟨(n i).1, by simp [(n i).2]⟩))
  exact (Λ.emb.eventually_dom Y).mono fun c d => ((constants L).exists_incl (c.neutral d (t.neutral n))).imp fun _ e => ⟨Y, t, d, e.symm⟩

theorem copies_const (X : (constants L).lin.Sub ι) : ∀ᶠ c in Λ.emb.copies, Copies Λ c (fun _ => X) X :=
  ((Λ.emb.eventually_dom _).and (Λ.emb.eventually_fix _)).mono fun _ h => ⟨_, Λ.to_emb _, h⟩

namespace Copies
variable {Λ c} {X X' : ℕ → (constants L).lin.Sub ι} {Z Z' : (constants L).lin.Sub ι}

theorem inf : Copies Λ c X Z → Copies Λ c X' Z' → Copies Λ c (fun n => X n ⊓ X' n) (Z ⊓ Z') := fun ⟨_, t, d, e⟩ ⟨_, t', d', e'⟩ =>
  ⟨_, by simpa using Λ.to_inf t t', c.dom.inf d d', (c.emb.map_inf d d').trans ((congrArg₂ _ e e').trans (by simp))⟩

theorem map (f : Mat ι κ) : Copies Λ c X Z → Copies Λ c (fun n => (X n).map f) (Z.map f) := fun ⟨_, t, d, e⟩ =>
  ⟨_, by simpa using Λ.to_map f t, c.dom.map d, (c.emb.map_map f d).trans ((congrArg _ e).trans (by simp))⟩

theorem comap (f : Mat κ ι) : Copies Λ c X Z → Copies Λ c (fun n => (X n).comap f) (Z.comap f) := fun ⟨_, t, d, e⟩ =>
  ⟨_, by simpa using Λ.to_comap f t, c.dom.comap d, (c.emb.map_comap f d).trans ((congrArg _ e).trans (by simp))⟩

theorem unique (h : Copies Λ c X Z) (k : Copies Λ c X' Z') (t : Tendsto (fun n => dist (X' n) (X n)) atTop (𝓝 0)) : Z = Z' := by
  obtain ⟨Y, p, -, e⟩ := h
  obtain ⟨Y', q, -, e'⟩ := k
  exact (constants L).incl.eq_iff.1 (by rw [← e, ← e', (Λ.to_congr p (by simpa using t.mono_left Nat.hyperfilter_le_atTop)).unique q])

variable {x y : ℕ → Op (constants L).lin} {a b : Op (constants L).lin}

theorem mul (h : Copies Λ c (x · |>.graph) a.graph) (k : Copies Λ c (y · |>.graph) b.graph) : Copies Λ c (fun n => (x n * y n).graph) (a * b).graph := by
  simp only [Op.graph_mul, relComp, relSymm, Lin.Sub.reindex]
  with_reducible repeat' first | assumption | apply map | apply comap | apply inf

theorem add (h : Copies Λ c (x · |>.graph) a.graph) (k : Copies Λ c (y · |>.graph) b.graph) : Copies Λ c (fun n => (x n + y n).graph) (a + b).graph := by
  have top {ι : Type} [Finite ι] : Copies Λ c (ι := ι) (fun _ => ⊤) ⊤ := ⟨⊤, by simpa using Λ.to_top, c.dom.top, by simp⟩
  have bot {ι : Type} [Finite ι] : Copies Λ c (ι := ι) (fun _ => ⊥) ⊥ := by simpa using top.map (0 : Mat ι ι)
  simp only [Op.graph_add, relComp, relProd, relOfMat, Lin.Sub.ker, relSymm, Lin.Sub.prod, Lin.Sub.reindex]
  with_reducible repeat' first | assumption | apply map | apply comap | apply inf | apply top | apply bot

end Copies

theorem exists_solution [HasCopies L] {J : Type} [Fintype ι] [Countable J] (a b : J → ι → Op (constants L).lin) (c : J → Op (constants L).lin)
    (h : ∀ s : Finset J, ∀ ε > 0, ∃ x : ι → _, ∀ j ∈ s, ‖-c j + ∑ i, a j i * x i * b j i‖ ≤ ε) : ∃ x : ι → _, ∀ j, ∑ i, a j i * x i * b j i = c j := by
  classical
  obtain ⟨s, t⟩ := exists_seq_tendsto (atTop : Filter (Finset J))
  choose x l using fun n : ℕ => h (s n) (1 / (n + 1)) (by positivity)
  obtain ⟨L', _, ⟨Λ⟩⟩ := Limit.exists_power L
  have := Λ.emb.neBot_copies Λ.keeps (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
  have k (a : Op (constants L).lin) := copies_const Λ a.graph
  obtain ⟨e, lim, top, bot, zero, fix⟩ := ((eventually_all.2 fun i => eventually_copies Λ (x · i |>.graph)).and ((copies_const Λ (ι := Unit) ⊤).and
    ((copies_const Λ (ι := Unit) ⊥).and ((k 0).and (eventually_countable_forall.2 fun j => (k (c j)).and (eventually_all.2 fun i => (k (a j i)).and (k (b j i)))))))).exists
  have this (i) : ∃ y : Op _, Copies Λ e (x · i |>.graph) y.graph := by
    obtain ⟨Z, h⟩ := lim i
    have p (n) := Op.exists_graph.1 ⟨x n i, rfl⟩
    obtain ⟨y, rfl⟩ := Op.exists_graph.2 ⟨(h.map .fst).unique top (by simp [(p _).1]), (h.comap .inr).unique bot (by simp [(p _).2])⟩
    exact ⟨y, h⟩
  choose y h using this
  refine ⟨y, fun j => Op.graph_inj.1 (Copies.unique (Finset.univ.induction_on
    (motive := fun s => Copies Λ e (fun n => (∑ i ∈ s, a j i * x n i * b j i).graph) (∑ i ∈ s, a j i * y i * b j i).graph) zero fun i s n ih => ?_) (fix j).1 ?_)⟩
  · simp only [Finset.sum_insert n]; exact ((((fix j).2 i).1.mul (h i)).mul ((fix j).2 i).2).add ih
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ((t.eventually_ge_atTop {j}).mono fun n m => ?_) (mul_zero (2 : ℝ) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
  rw [dist_comm, Op.dist_graph, sub_eq_neg_add]; gcongr; exact l n j (by simpa using m)

instance [GaussianVarieties.Setting] : Solvable GaussianVarieties.Setting.R := ⟨fun a b c h => by
  have sum (j) (x : _ → GaussianVarieties.Setting.R) : MulOpposite.unop (∑ i, a j i * x i * b j i) = ∑ i, (b j i).unop * (x i).unop * (a j i).unop :=
    (Finset.unop_sum ..).trans (Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm)
  obtain ⟨x, e⟩ := exists_solution (b · · |>.unop) (a · · |>.unop) (c · |>.unop) fun s ε p =>
    have ⟨x, l⟩ := h s ε p; ⟨(x · |>.unop), fun j m => sum j x ▸ l j m⟩
  exact ⟨(.op <| x ·), fun j => MulOpposite.unop_injective ((sum j _).trans (e j))⟩⟩

end Arakelov.Theta.Exist
