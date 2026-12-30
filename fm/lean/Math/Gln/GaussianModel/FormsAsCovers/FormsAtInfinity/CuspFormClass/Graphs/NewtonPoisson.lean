import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.PoissonFamily

namespace FormsAsCovers.Infinity.True.Single

open Newton Thom Finset Filter Topology
open Capelli (extend Mat leafForms Weights HasCharacter NonResonant)

noncomputable section

variable {n m : ℕ} {S : Set (FormOperator n)} {ht : Mat n → ℝ} {μ : Bool → Fin n → ℂ} {O : ℕ → FormOperator n} {U : Forms n} {B : FormOperator n}

theorem under_sub {ι : Type} {wt : ι → Mat n → ℝ} {U V} (h : B ∈ under wt U) (k : B ∈ under wt V) : B ∈ under wt fun i => U i - V i := fun M =>
  let ⟨a, h⟩ := h M; let ⟨b, k⟩ := k M
  ⟨a + b, fun i x m s => by simpa [add_mul] using norm_sub_le_of_le (h i x m s) (k i x m s)⟩

theorem under_plus {ι : Type} {wt : ι → Mat n → ℝ} {U V} (h : B ∈ under wt U) (k : B ∈ under wt V) : B ∈ under wt fun i => U i + V i := by
  simpa using under_sub h (under_sub (under_sub k k) k)

theorem under_comp {ι κ : Type} {wt : ι → Mat n → ℝ} {U} (h : B ∈ under wt U) (f : κ → ι) : B ∈ under (wt <| f ·) (U <| f ·) := fun M => (h M).imp fun _ l _ => l _

theorem ops_fam (b : B ∈ ops n) : B ∈ fam n := diffOps_fam (ops_le b)

theorem dif_mem (e : Bool) : cond e d₁ d₂ ∈ ops n := by cases e; exacts [d₂_mem, d₁_mem]

def errors (O : ℕ → FormOperator n) (k : Option Bool) (j : ℕ) : FormOperator n := k.elim (O (j + 1) - O j) fun e => cond e d₁ d₂ * O j

structure Solves (S : Set (FormOperator n)) (ht : Mat n → ℝ) (μ : Bool → Fin n → ℂ) (O : ℕ → FormOperator n) : Prop where
  fam (j) : O j ∈ fam n
  fixed (j γ b U) : right γ U = U → right γ (O j (extend b U)) = O j (extend b U)
  leaf (j : ℕ) {U : Forms n} {b : ℂ} : IsInput ht μ (2 * (n - 1)) U → b ≠ 0 → O j (extend b U) ∈ leafForms n (2 * (n - 1))
  bdd (U : Forms n) : IsInput ht μ (2 * (n - 1)) U → ∀ L : Set ℂ, IsCompact L → (∀ b ∈ L, b ≠ 0) → ∀ B ∈ S, B ∈ under (fun _ : ℕ × L => ht) fun a => O a.1 (extend a.2 U)
  small (k) (U : Forms n) : IsInput ht μ (2 * (n - 1)) U → ∀ L : Set ℂ, IsCompact L → (∀ b ∈ L, b ≠ 0) →
    ∀ B ∈ S, B ∈ under (fun (a : ℕ × L) g => scale a.1 * ht g) fun a => errors O k a.1 (extend a.2 U)

namespace Solves

variable (h : Solves S ht μ O)
include h

theorem error (k j) : errors O k j ∈ Thom.fam n := by cases k; exacts [sub_mem (h.fam _) (h.fam _), mul_mem (ops_fam (dif_mem _)) (h.fam _)]

theorem diag_leaf (u : IsInput ht μ (2 * (n - 1)) U) (j) : diag (O j) U ∈ leafForms n (2 * (n - 1)) := by
  have v (x : Point n) : ∃ V ∈ leafForms n (2 * (n - 1)), ∀ y, detAt y = detAt x → diag (O j) U y = V y := by
    by_cases z : detAt x = 0
    · exact ⟨0, zero_mem _, fun y e => Forms.apply_of_notMem _ fun m => m.2 (e.trans z)⟩
    · exact ⟨_, h.leaf j u z, fun y e => e ▸ diag_apply (h.fam j) _ y⟩
  choose V v e using v
  refine ⟨⟨fun c d u a b x s => ?_, fun x => ?_, fun x => ?_⟩, fun x => ?_⟩ <;> rw [e x x rfl]
  exacts [e x (rescale c d x) rfl ▸ (v x).1.invariant c d u a b x s, (v x).1.hol x, (v x).1.anti x, (v x).2 x]

theorem diag_fixed {γ} (z : right γ U = U) (j) : right γ (diag (O j) U) = diag (O j) U := Forms.ext fun x _ => by
  rw [right_apply, diag_apply (h.fam j), diag_apply (h.fam j), detAt_right, ← right_apply, h.fixed _ _ _ _ z]

theorem diag_step (j) : diag (errors O none j) U = diag (O (j + 1)) U - diag (O j) U := Forms.ext fun x _ => by
  rw [diag_apply (h.error _ _)]; simp [diag_apply (h.fam _), errors]

end Solves

theorem enough_solves (b : B ∈ ops n) : ∀ᶠ S in enough n, ∀ {ht μ O U}, Solves S ht μ O → IsInput ht μ (2 * (n - 1)) U →
    B ∈ under (fun _ => ht) (fun j => diag (O j) U) ∧ ∀ k, B ∈ under (fun j g => scale j * ht g) fun j => diag (errors O k j) U :=
  (enough_diag b).mono fun _ q ht μ _ U h u => ⟨q (fun _ => ht) _ {U | IsInput ht μ (2 * (n - 1)) U} h.fam (fun e _ => input_vary e) h.bdd U u,
    fun k => q (fun j g => scale j * ht g) _ {U | IsInput ht μ (2 * (n - 1)) U} (h.error k) (fun e _ => input_vary e) (h.small k) U u⟩

theorem exists_solves (two : 2 ≤ n) (N : ℕ) (f : S.Finite) (s : S ⊆ ops n) : ∃ k, ∀ {ht μ}, IsModerate N ht → (∀ e, NonResonant (μ e) k) →
    ∃ O η, Solves S ht μ O ∧ IsNice (2 * (n - 2)) η ∧ ∀ f, HasCharacter μ f → ∀ j, ∀ b ≠ 0, O j (extend b (W f)) - W f - d₁ (d₂ (η f)) ∈ ideal n b 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨k, c⟩ := (f.eventually_all.2 fun B b => converges (s b) N 1).exists
  refine ⟨k + 2 * n ^ 2, fun {ht μ} m res => ?_⟩
  obtain ⟨η, ν, gr⟩ := Capelli.Q_graph W (nice n (2 * (n - 2))) (fun e i j _ a => IsNice.leftD e i j a) (fun e i j _ a => IsNice.leftF e i j a)
    (fun e i j => W_left e i j two) res
  obtain ⟨O, o⟩ : ∃ O : ℕ → FormOperator n, ∀ j, O j = (Z j + d₁ * d₂ * K 1) * Capelli.Q μ k := ⟨_, fun _ => rfl⟩
  have md (j) : Z j + d₁ * d₂ * K 1 ∈ made n := add_mem (Z_made j) (mul_mem d_one_mul_d_two_mem_generated (K_made 1))
  have ap (j b U) : O j (extend b U) = Z j (seed μ k b U) + d₁ (d₂ (K 1 (seed μ k b U))) := by simp [o, seed]
  have grows {L : Set ℂ} {B : FormOperator n} {U : ℕ → L → Forms n} (h : Newton.Grows (fun x => ht x.1) (-(1 : ℕ)) fun j b => B (U j b)) :
      B ∈ under (fun (a : ℕ × L) g => scale a.1 * ht g) fun a => U a.1 a.2 := fun M => (h M).imp fun C l a => by simpa [scale, mul_assoc] using l a.1 a.2
  refine ⟨O, η, ⟨fun j => o j ▸ mul_mem (made_fam (md j)) (ops_fam (Capelli.Q_mem μ k)), fun j γ b U z => ?_, fun j U b i z => ?_, fun U u L a z B b => ?_,
    fun e U u L a z B b => ?_⟩, ν, fun f ch j b z => ?_⟩
  · simpa only [Module.End.mul_apply, LinearMap.add_apply, z, ap] using LinearMap.congr_fun ((right_made γ (md j)).mul_right (right_seed γ μ k b)) U
  · have a := i.seed_leaf k z
    have := good_basic (good_mul (l := 0) (good_mul d₁_good d₂_good rfl) (K_good 1)) (basic_of_leaf a)
    rw [zero_add] at this
    exact ap .. ▸ add_mem (Z_leaf a j) ⟨basic_leaf this, basic_degree this⟩
  · have y := u.ready m a z k
    simp only [ap]
    exact under_add (fun M => ((c B b m.isWeight _ y.d₁ y.d₂).bounded (s b) m.isWeight y.tame M).imp fun _ l a => l a.1 a.2)
      (fun B b M => (made_tame m.isWeight (mul_mem d_one_mul_d_two_mem_generated (K_made 1)) y.tame B b M).imp fun _ l a => l a.2) (s b)
  · have y := u.ready m a z k
    replace c := c B b m.isWeight _ y.d₁ y.d₂
    obtain _ | _ | _ := e
    · simpa only [errors, Option.elim, LinearMap.sub_apply, ap, add_sub_add_right_eq_sub, SetLike.mem_coe] using grows c.step
    · simpa [errors, ap, d₂_d₁_apply] using grows c.d₂
    · simpa [errors, ap] using grows c.d₁
  have g := gr f ch _ z; have c := W_closed f z
  convert add_mem (Z_fibre (W := seed μ k b (W f)) (by simpa [seed] using add_mem (d₁_ideal g) c.1) (by simpa [seed, d₂_d₁_apply] using add_mem (d₂_ideal g) c.2) j) g using 1
  simp only [ap, seed, Module.End.mul_apply]; abel

theorem d_one_d_two_mem_leafForms {d} (v : U ∈ leafForms n (2 * d)) : d₁ (d₂ U) ∈ leafForms n (2 * (d + 1)) := ⟨made_isLeafForm (B := d₁ * d₂) d_one_mul_d_two_mem_generated v.1, (IsDegree.d₂ v.2).d₁⟩

theorem potential_leaf (X : Forms (m + 2)) : d₁ (d₂ (potential X)) ∈ leafForms _ (2 * (m + 1)) := by
  rw [potential_apply, primitive]; exact d_one_d_two_mem_leafForms ((solve_projective _).leaf (etaPow_leaf m))

theorem right_comm_second_differential (γ) (X : Forms n) : right γ (d₁ (d₂ X)) = d₁ (d₂ (right γ X)) := LinearMap.congr_fun (right_made γ d_one_mul_d_two_mem_generated) X

theorem right_potential (γ) (X : Forms (m + 2)) : right γ (potential X) = potential (right γ X) := (right_primitive γ X).1

theorem mem_of_zero [NeZero n] {b : ℂ} (ne : b ≠ 0) (z : ∀ x, detAt x = b → U x = 0) : U ∈ ideal n b 0 := mem_ideal ne fun x _ e _ => by simp [value_eq, z x e]

set_option maxHeartbeats 800000 in
theorem exists_closures (two : 2 ≤ n) (N : ℕ) {P : Set (FormOperator n) → Prop} (p : ∀ᶠ S in enough _, P S) : ∃ S k, P S ∧ S ⊆ ops n ∧
    ∀ {ht μ f}, IsModerate N ht → HasCharacter μ f → BoundedBy ht f → (∀ e, NonResonant (μ e) k) → ∃ (O : _) (C : ℕ → Forms _), Solves S ht μ O ∧
      (∀ j x, (jetOf x (C j)).2 = 0) ∧ (∀ j, ∀ b ≠ 0, O j (extend b (W f)) ∈ round _) ∧ Fibrewise S ht f fun j => diag (O j) (W f) - C j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' two
  obtain ⟨S, p, fin, s⟩ := enough_finite p
  obtain ⟨R, ⟨sub, q⟩, g, r⟩ := enough_finite ((fin.eventually_all.2 fun B b => enough_mem (s b)).and (fin.eventually_all.2 fun B b => (enough_solves (s b)).and
    (eventually_all.2 fun e => enough_solves (mul_mem (s b) (dyWedgeOperator_ops e)))))
  obtain ⟨R₁, q₁, g₁, r₁⟩ := enough_finite (g.eventually_all.2 fun B b => (enough_mem (r b)).and (enough_potential (r b)))
  obtain ⟨R₂, q₂, g₂, r₂⟩ := enough_finite (g₁.eventually_all.2 fun B b => (enough_mem (r₁ b)).and (enough_solves (r₁ b)))
  obtain ⟨k, h⟩ := exists_solves (by omega) N g₂ r₂
  refine ⟨S, k, p, s, fun {ht μ f} mod ch l res => ?_⟩
  obtain ⟨T, η, h, ν, graph⟩ := h mod res
  obtain ⟨O, mem, o⟩ : ∃ O : ℕ → FormOperator _, (∀ j, O j ∈ fam _) ∧ ∀ j U, O j U = T j U + d₁ (d₂ (potential (T j U))) :=
    ⟨fun j => T j + d₁ * d₂ * potential * T j, fun j => add_mem (h.fam j) (mul_mem (mul_mem (made_fam d_one_mul_d_two_mem_generated) potential_fam) (h.fam j)), fun _ _ => rfl⟩
  have bound {ι : Type} {U : ι → Forms _} {B} (b : B ∈ R) (k : ∀ B ∈ R₁, B ∈ under (fun _ => ht) U) : B ∈ under (fun _ => ht) fun i => d₁ (d₂ (potential (U i))) := by
    simpa using (q₁ B b).2 (c := 1) (U := U) mod (by simp) (by simpa using k)
  have new : Solves R ht μ O := by
    refine ⟨mem, fun j γ b U z => by rw [o, map_add, right_comm_second_differential, right_potential, h.fixed _ _ _ _ z], fun j U b u z => o .. ▸ add_mem (h.leaf j u z) (potential_leaf _),
      fun U u L a z B b => ?_, fun e U u L a z B b => ?_⟩
    · have k B b := h.bdd U u L a z B (q₂ B b).1
      simpa only [o] using under_plus (k B (q₁ B b).1) (bound b k)
    have k B b := h.small e U u L a z B (q₂ B b).1
    obtain _ | e := e
    · simpa only [errors, Option.elim, LinearMap.sub_apply, o, map_sub, add_sub_add_comm] using under_plus (k B (q₁ B b).1) ((q₁ B b).2 mod (fun _ => scale_pos _) k)
    cases e <;> simpa [errors, o, d₂_d₁_apply] using k B (q₁ B b).1
  have i := isInput_W mod ch l
  have same j b x (e : detAt x = b) : (T j (extend b (W f)) - diag (T j) (W f)) x = 0 := by simp [diag_apply (h.fam j), e]
  refine ⟨O, fun j => d₁ (d₂ (potential (diag (T j) (W f)))) + d₁ (d₂ (η f)),
    { new with bdd U u L a z B b := new.bdd U u L a z B (sub B b), small k U u L a z B b := new.small k U u L a z B (sub B b) }, by simp [jetOf, d₂_d₁_apply],
    fun j b z => o .. ▸ mem_round (h.leaf j i z), fun j => sub_mem (new.diag_leaf i j) (add_mem (potential_leaf _) (d_one_d_two_mem_leafForms (d := m) (ν.leaf f))), fun j γ z => ?_,
    fun j b z => ?_, fun B b => ?_, fun B b => ?_, fun e B b => ?_⟩
  · rw [map_sub, map_add, right_comm_second_differential, right_comm_second_differential, right_potential, h.diag_fixed (z.right W_nice), new.diag_fixed (z.right W_nice), z.right ν]
  · convert add_mem (add_mem (graph f ch j b z) (d₁_ideal (d₂_ideal (mem_of_zero z (primitive_zero (same j b))))))
      (mem_of_zero (U := diag (O j) (W f) - O j (extend b (W f))) z fun x e => by simp [diag_apply (mem j), e]) using 1
    simp only [o, ← potential_apply, map_sub]; abel
  · exact under_sub ((q B b).1 new i).1 (under_add (bound (sub B b) fun B b => ((q₂ B b).2 h i).1) (tame_op (ν.tame mod l) (mul_mem d₁_mem d₂_mem)) (s b))
  · convert under_sub (((q B b).1 new i).2 none) ((q₁ B (sub B b)).2 mod scale_pos fun B b => ((q₂ B b).2 h i).2 none) using 3 with j
    simp only [new.diag_step, h.diag_step, map_sub]; abel
  convert under_mul (((q B b).2 e new i).2 (some e)) using 3 with j
  rw [errors, Option.elim, ← dyWedgeOperator_diag e (mem j)]; cases e <;> simp [d₂_d₁_apply]

end

end FormsAsCovers.Infinity.True.Single
