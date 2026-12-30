import Gln.GaussianModel.Arakelov.FlagBundles.DiagonalResolution
import Gln.GaussianModel.Arakelov.FlagBundles.FirstChernClass
import Gln.GaussianModel.Arakelov.CycleClasses.GraphAction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Flag
open GaussianVarieties GaussianVarieties.Statement GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound Finset
open scoped CategoryTheory CategoryTheory.MonoidalCategory GaussianCohomology
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R)

structure IsChern (ν : ℕ → ∀ {X : Factor} {J : Type} [Fintype J], Family X J → (super γ).H (obj X)) : Prop where
  one (X k) : ν k (⊤ : Family X Unit) = 0 ^ k
  add {X I J r s} [Fintype I] [Fintype J] {E : Family X I} (M : Arrow X I J) (k) : let E' x := (E x).map (M.at x); let K x := E x ⊓ (M.at x).ker
    IsSub E (r + s) → IsSub K r → IsSub E' s → ν k E = ν k K + ∑ p ∈ antidiagonal k, k.choose p.1 • ((M.deg • toH γ (ω γ X)) ^ p.1 * ν p.2 E')
  pull {X Y J r} [Fintype J] {E : Family X J} (f : Morphism Y X) (k) : IsSub E r → ν k (E <| f ·) = pull γ f (ν k E)

variable {γ} in
theorem IsChern.chain {ν} (h : IsChern γ ν) {X J} [Fintype J] {E : Family X J} {m} (c : Chain ⊥ E m) {n : System X → ℕ} {f : System X → Line X}
    (plain : ∀ p ∈ m, p.1 = linear X ^ n p.1 ∧ Gives p.2 (f p.2).2) (k) : ν k E = (m.map fun p => (n p.1 • toH γ (ω γ X) - chern γ (f p.2)) ^ k).sum := by
  have bot {X J} [Fintype J] (k) : ν k (⊥ : Family X J) = 0 := by
    have := h.add (E := (⊥ : Family X J)) (J := J) (r := 0) (s := 0) ⟨0, 0, fun _ _ => MvPolynomial.isHomogeneous_zero ..⟩ k
    simp only [Pi.bot_apply, bot_inf_eq, Submodule.map_bot] at this
    cases k <;> simpa [Nat.sum_antidiagonal_succ, ← Pi.bot_def] using this .bot .bot .bot
  have iso {X I J} [Fintype I] [Fintype J] {E : Family X I} {G} (M : Arrow X I J) (a : IsSub E 1) (b : IsSub G 1) (e : ∀ x, (E x).map (M.at x) = G x) (k) :
      ν k E = ∑ p ∈ antidiagonal k, k.choose p.1 • ((M.deg • toH γ (ω γ X)) ^ p.1 * ν p.2 G) := by
    obtain rfl := funext e
    have z : (fun x => E x ⊓ (M.at x).ker) = ⊥ := funext fun x => Submodule.finrank_eq_zero.1 (by linarith [finrank_parts (E x) (M.at x), a.1 x, b.1 x])
    rw [h.add (r := 0) M k a (z ▸ .bot) b, z, bot, zero_add]
  have taut (X k) : ν k (X := X) (Qbar ∙ ·.1.rep) = (-toH γ (ω γ X)) ^ k := by
    induction k using Nat.strong_induction_on with | _ k ih
    have := iso (I := Unit) ⟨1, .of fun j _ => .X j, fun _ _ => MvPolynomial.isHomogeneous_X ..⟩ .top (.line (Free.linear (X := X)))
      (fun x => (Submodule.map_top _).trans ((Matrix.range_mulVecLin _).trans (by simp [Set.range_unique]; congr; ext; simp))) k
    rw [h.one, ← add_neg_cancel (toH γ (ω γ X)), (commute_toH ..).add_pow', ← sub_eq_zero, ← sum_sub_distrib, sum_eq_single_of_mem (0, k) (by simp) fun p m n => by
      rw [ih p.2 (by simp [Prod.ext_iff] at m n; omega), one_smul, sub_self]] at this
    exact .symm (by simpa [sub_eq_zero] using this)
  induction c with
  | refl => exact bot k
  | @step E G m S T _ s ih =>
    obtain ⟨⟨p : S = _, t, z, g⟩, rest⟩ := Multiset.forall_mem_cons.1 plain
    obtain ⟨_, _, φ, v, rfl, o, e⟩ := s.out; obtain ⟨_, a, b⟩ := s.sub
    obtain ⟨M, d, q⟩ := (p ▸ o).exists_arrow
    simp only [← (q _).1, ← (q _).2] at e
    have line (k) : ν k (Qbar ∙ v ·) = (-chern γ (f (ent v))) ^ k := by
      obtain ⟨N, c, n, e⟩ := Flag.exists_matrix (w := fun x => t x • ((f (ent v)).2 x).1.rep) g
      rw [iso ⟨0, N.map .C, fun _ _ => MvPolynomial.isHomogeneous_C ..⟩ (.line s.right) ((IsSub.line Free.linear).back (f (ent v)).2) fun x => ?_]
      · simp only [h.pull _ _ (.line Free.linear), taut]; cases k <;> simp [Nat.sum_antidiagonal_succ, chern]
      rw [Submodule.map_span, Set.image_singleton, ← Submodule.span_singleton_smul_eq (mul_ne_zero n (z x)).isUnit (Projectivization.rep _), mul_smul, ← e]
      simp [Arrow.at, Arakelov.Statement.valueAt, Function.comp_def]
    have := h.add (s := 1) M k b
    simp only [e, line] at this
    rw [this a (.line s.right), ih rest, ← ((commute_toH ..).smul_left _).add_pow', Multiset.map_cons, Multiset.sum_cons, add_comm, d, sub_eq_add_neg]

theorem IsChern.diagonal {ν} (h : IsChern γ ν) (X : Factor) (pos : 0 < X.d) :
    ∃ δ ∈ Submodule.span ℝ {ν X.d E | (n : ℕ) (E : Family (segre X X) (Fin n)) (r) (_ : IsSub E r)},
      Super.H.pull (T := super γ) (seg X X) δ = toH γ (W := obj X ⊗ obj X) (Λ.Δ (obj X).var γ) := by
  obtain ⟨t, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (diagonal_mem γ pos)
  obtain ⟨Y, π, onto, all⟩ := exists_chains t.support (·.2.2.1)
  choose! m c plain using fun E i => (all E i _ E.2.2.2).choose_spec.exists_plain
  choose n f a b using exists_power_and_line (X := Y)
  replace plain (E i p j) := And.intro (a _ (plain E i p j)) (b _ ((c E i).free p j).2)
  obtain ⟨δ, d⟩ := (segEquiv γ X X).surjective (toH γ (W := obj X ⊗ obj X) (Λ.Δ (obj X).var γ))
  refine ⟨δ, (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 X.d.factorial_ne_zero)).1 (Set.mem_of_eq_of_mem (SubvarietyCycleClass.pull_injective γ onto ?_)
    (sum_mem (t := t.support) fun E _ => Submodule.smul_mem _ (t E) (Submodule.subset_span ⟨_, _, _, E.2.2.2, rfl⟩))), d⟩
  have rate (p : System Y × System Y) := ((rate_log γ Y).nsmul (n p.1)).sub ((rate_log γ _).pull (f p.2).2)
  obtain ⟨w, sum, q⟩ := exists_weights (R := R) X.d
  obtain ⟨N, q⟩ := ((Filter.eventually_all_finset t.support).2 fun E _ => eventually_sum (m := m E) (w := w) fun p _ => q (rate p).1).exists
  have lim (j : ℕ) := Lim.pull π <| .of_seg (γ := γ) (x := fun i => (γ.n i : ℝ) ^ X.d • t.sum fun E t => t • cl R j (𝟙 _) E.2.2.1) (c := ((2 ^ j) ^ X.d : ℝ) • δ)
    ⟨_, (lead_adams γ j).congr fun i => by
      rw [map_smul, ← congrFun e j]; congr 1
      · erw [Blocks.volAt_prod X.blocks X.blocks]; simp [Blocks.volAt, Blocks.vol, Blocks.units]
      simp only [Finsupp.sum, Finset.sum_apply, map_sum, map_smul]; exact sum_congr rfl fun E _ => by rw [E.2.2.2.along]; rfl,
    by rw [AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, ← d]; rfl⟩
  convert (Lim.sum (w N) fun j _ => lim j).unique (.sum t fun E _ => lim_sum (m := m E) (fun p _ => rate p) X.d) fun i => ?_ using 1
  · simp only [← sum N, Finsupp.sum, AlgHom.map_smul_of_tower, smul_smul, ← sum_smul]
  · rw [map_sum]; exact sum_congr rfl fun E i => by rw [AlgHom.map_smul_of_tower, ← h.pull _ _ E.2.2.2, h.chain (c E i) (plain E i)]; rfl
  simp only [Finsupp.sum, map_sum, map_smul, smul_sum]
  refine sum_comm.trans (sum_congr rfl fun E i => ?_)
  simp only [← q E i, Finsupp.sum, smul_sum, E.2.2.2.pullCl, (c E i).cl (plain E i)]
  exact sum_congr rfl fun _ _ => by module

end Arakelov.Flag
