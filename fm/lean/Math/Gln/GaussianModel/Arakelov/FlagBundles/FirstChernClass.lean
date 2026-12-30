import Gln.GaussianModel.Arakelov.FlagBundles.ChernRoots

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Flag
open GaussianVarieties GaussianVarieties.Statement Function GaussianFoundations.Laurent RamanujanBound
open Weil (obj toH space segre)
variable {X Y Z : Factor} {S T : System X}

variable (X) in
abbrev Line := Σ Y, Morphism X Y

instance : Inhabited (Line X) := ⟨_, Weil.ident X⟩

theorem Free.exists_full (h : Free S) : ∃ (n : _) (f : Morphism X (space n)) (t : _ → Qbar), (∀ x, t x ≠ 0) ∧ ent (fun x => t x • (f x).1.rep) = S := by
  obtain ⟨n, v, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h.fg
  obtain rfl : ent (fun x j => Matrix.vecCons 0 v j x) = S := (congrArg _ (Matrix.range_cons 0 v)).trans (by simpa using e)
  obtain ⟨f, o⟩ := exists_morphism (Y := space n) h fun _ _ => False.elim
  choose t k using o
  exact ⟨n, f, t, fun x => left_ne_zero_of_smul ((funext (k x)).symm.trans_ne ((free_ent.1 h).2 x)), congrArg ent (funext₂ k).symm⟩

theorem Free.exists_gives (h : Free S) : ∃ (n : _) (f : Morphism X (space n)), Gives S f :=
  have ⟨n, f, t, z, e⟩ := h.exists_full; ⟨n, f, t, z, e ▸ mem_ent fun x => t x • (f x).1.rep⟩

theorem exists_power_and_line (S : System X) : ∃ (n : ℕ) (f : Line X), ((∃ n : ℕ, S = linear X ^ n) → S = linear X ^ n) ∧ (Free S → Gives S f.2) :=
  ⟨Classical.epsilon (S = linear X ^ ·), Classical.epsilon fun f => Gives S f.2, Classical.epsilon_spec,
    fun h => Classical.epsilon_spec (p := fun f : Line X => Gives S f.2) (have ⟨_, f, g⟩ := h.exists_gives; ⟨⟨_, f⟩, g⟩)⟩

theorem gives_back (f : Morphism X Y) : Gives (back f (linear Y)) f := ⟨1, by simp, fun j => ⟨_, mem_ent (·.1.rep) j, by simp; rfl⟩⟩

theorem Gives.exists_product {f : Morphism X Y} {g : Morphism X Z} (p : Gives S f) (q : Gives T g) (h : Free (S * T)) :
    ∃ u : Morphism X (segre Y Z), Gives (S * T) u ∧ Weil.comp (Weil.left ..) u = f ∧ Weil.comp (Weil.right ..) u = g := by
  obtain ⟨s, y, p⟩ := p; obtain ⟨t, z, q⟩ := q
  choose c ne e using fun x => Weil.rep_pair (f x) (g x)
  have mem : ∀ j, (fun x => s x * t x / c x * (Weil.pointsEquiv _ _ (f x, g x)).1.rep j) ∈ S * T := Weil.cell.surjective.forall.2 fun (i, j) =>
    Set.mem_of_eq_of_mem (funext fun x => by have := ne x; rw [e, Pi.mul_apply]; field_simp) (Submodule.mul_mem_mul (p i) (q j))
  obtain ⟨u, o⟩ := exists_morphism (free_ent.2 ⟨.of_ent fun x => ⟨_, _, h.1, by simp [y, z, ne], mem⟩, fun _ => Projectivization.rep_nonzero _⟩) 
    fun x => (Weil.pointsEquiv _ _ (f x, g x)).2
  replace o (x) := (o x).unique (Weil.on_rep _) (Weil.exists_rep _)
  refine ⟨u, ⟨fun x => s x * t x / c x, by simp [y, z, ne], by simpa only [← o] using mem⟩, ?_⟩
  cases f; cases g; constructor <;> exact (Morphism.mk.injEq ..).mpr (funext fun x => by simp [o])

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R)

def first (S : System X) : Λ (obj X).var γ := chernΛ γ (Classical.epsilon fun f => Gives S f.2)

theorem first_eq (h : Free S) {f : Morphism X Y} (k : Gives S f) : first γ S = chernΛ γ ⟨_, f⟩ := by
  obtain ⟨_, _, _, -, rfl⟩ := h.exists_full
  exact Weil.toH_injective γ (by rw [first, toH_chernΛ, toH_chernΛ]; exact (Classical.epsilon_spec (p := fun f : Line X => Gives _ f.2) ⟨⟨_, f⟩, k⟩).chern_eq k h)

theorem first_mul (h : Free S) (k : Free T) : first γ (S * T) = first γ S + first γ T := by
  obtain ⟨m, f, p⟩ := h.exists_gives; obtain ⟨n, g, q⟩ := k.exists_gives
  obtain ⟨u, r, rfl, rfl⟩ := p.exists_product q (h.mul k)
  rw [first_eq γ h p, first_eq γ k q, first_eq γ (h.mul k) r]
  apply Weil.toH_injective γ (W := obj X)
  rw [map_add, toH_chernΛ, toH_chernΛ, toH_chernΛ]
  simpa [chern, Weil.pull_comp γ u _ (Weil.comp _ u) fun _ => rfl] using congrArg (Weil.pull γ u) (add_eq_of_eq_sub (chern_segre (γ := γ) (space m) (space n))).symm

theorem first_prod {ι : Type} [Fintype ι] {S : ι → System X} (h : ∀ i, Free (S i)) (a : ι → ℕ) : Free (∏ i, S i ^ a i) ∧ first γ (∏ i, S i ^ a i) = ∑ i, a i • first γ (S i) := by
  have one : Free (1 : System X) ∧ first γ (1 : System X) = 0 := ⟨.one, by simpa using first_mul γ (X := X) .one .one⟩
  have mul {S T : System X} {x y} (p : Free S ∧ first γ S = x) (q : Free T ∧ first γ T = y) := And.intro (p.1.mul q.1) ((first_mul γ p.1 q.1).trans congr($(p.2) + $(q.2)))
  induction (.univ : Finset ι) using Finset.cons_induction with
  | empty => exact one
  | cons i _ _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    refine mul ?_ ih; generalize a i = n
    exact (n.rec (by simpa only [Nat.zero_eq, pow_zero, zero_smul]) fun _ k => by rw [pow_succ, succ_nsmul]; exact mul k ⟨h i, rfl⟩)

end Arakelov.Flag
