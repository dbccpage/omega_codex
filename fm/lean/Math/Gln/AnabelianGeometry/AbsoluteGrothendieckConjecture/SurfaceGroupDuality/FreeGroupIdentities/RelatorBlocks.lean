import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.FreeGroupIdentities.CupLinearity

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities
open AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem Matrix
noncomputable section
variable {R : Type} [CommRing R] {g n : ℕ}

def relatorBlocks {G : Type} [Group G] (s : Gen g n → G) : Fin (g + n) → G :=
  Fin.append (fun i : Fin g => s (ga i) * s (gb i) * (s (ga i))⁻¹ * (s (gb i))⁻¹)
    fun c : Fin n => s (gx c)

theorem surfaceRelator₄_blk {G : Type} [Group G] (s : Gen g n → G) :
    surfaceRelator₄ s = (List.ofFn (relatorBlocks s)).prod := by
  have h1 : (List.ofFn fun i : Fin g => relatorBlocks s (i.castLE (Nat.le_add_right g n))) =
      List.ofFn fun i : Fin g => s (ga i) * s (gb i) * (s (ga i))⁻¹ * (s (gb i))⁻¹ := by
    congr 1
    funext i
    exact Fin.append_left _ _ i
  have h2 : (List.ofFn fun c : Fin n => relatorBlocks s (c.natAdd g)) = List.ofFn fun c : Fin n => s (gx c) := by
    congr 1
    funext c
    exact Fin.append_right _ _ c
  rw [List.ofFn_add, List.prod_append, h1, h2]
  rfl

theorem prod_a0 (l : List (TwistedHeisenbergMatrix R)) (h : ∀ x ∈ l, x.a = 0) : l.prod.a = 0 :=
  Subgroup.list_prod_mem (heisenbergAZeroSubgroup (R := R)) fun x hx => h x hx

theorem exists_unit_prod_a_eq_mul : ∀ (m : ℕ) (E : Fin m → TwistedHeisenbergMatrix R) (p : Fin m), (∀ k, k ≠ p → (E k).a = 0) →
    ∃ v : Rˣ, (List.ofFn E).prod.a = v * (E p).a := by
  intro m
  induction m with
  | zero => intro E p; exact p.elim0
  | succ m ih =>
    intro E p h
    rw [List.ofFn_succ, List.prod_cons]
    cases p using Fin.cases with
    | zero =>
      refine ⟨1, ?_⟩
      have h0 : (List.ofFn fun i => E i.succ).prod.a = 0 := prod_a0 _ (by
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact h _ (Fin.succ_ne_zero i))
      rw [TwistedHeisenbergMatrix.mul_def]
      simp [h0]
    | succ p =>
      obtain ⟨v, hv⟩ := ih (fun i => E i.succ) p (fun k hk => h _ (fun e => hk (Fin.succ_injective _ e)))
      refine ⟨(E 0).u * v, ?_⟩
      rw [TwistedHeisenbergMatrix.mul_def]
      simp only [hv, h 0 (Fin.succ_ne_zero p).symm, Units.val_mul]
      ring

def heisenbergGenerators (u : Gen g n → Rˣ) (a b : Gen g n → R) : Gen g n → TwistedHeisenbergMatrix R := fun s => ⟨u s, a s, b s, 0⟩

theorem isUnit_relatorVector_cusp (u : Gen g n → Rˣ) (c : Fin n) : IsUnit (rho u (gx c)) := by
  have e : rho u (gx c) =
      (List.ofFn (relatorBlocks (heisenbergGenerators u (Pi.single (gx c) 1) (0 : Gen g n → R)))).prod.a := by
    rw [← surfaceRelator₄_blk]
    rfl
  obtain ⟨v, hv⟩ := exists_unit_prod_a_eq_mul _ (relatorBlocks (heisenbergGenerators u (Pi.single (gx c) 1) (0 : Gen g n → R))) (Fin.natAdd g c) (by
    intro k hk
    induction k using Fin.addCases with
    | left i =>
      have h1 : heisenbergGenerators u (Pi.single (gx c) 1) (0 : Gen g n → R) (ga i) ∈ heisenbergAZeroSubgroup :=
        mem_subgroupOfPredicate_iff.2 (by simp [heisenbergGenerators])
      have h2 : heisenbergGenerators u (Pi.single (gx c) 1) (0 : Gen g n → R) (gb i) ∈ heisenbergAZeroSubgroup :=
        mem_subgroupOfPredicate_iff.2 (by simp [heisenbergGenerators])
      rw [relatorBlocks, Fin.append_left]
      exact (heisenbergAZeroSubgroup (R := R)).mul_mem ((heisenbergAZeroSubgroup (R := R)).mul_mem ((heisenbergAZeroSubgroup (R := R)).mul_mem h1 h2) ((heisenbergAZeroSubgroup (R := R)).inv_mem h1))
        ((heisenbergAZeroSubgroup (R := R)).inv_mem h2)
    | right c' =>
      have hc : c' ≠ c := fun e => hk (by rw [e])
      rw [relatorBlocks, Fin.append_right]
      simp [heisenbergGenerators, hc])
  rw [e, hv, relatorBlocks, Fin.append_right]
  simp [heisenbergGenerators]

theorem heisenberg_mul_z (P Q : TwistedHeisenbergMatrix R) : (P * Q).z = P.z + Q.z + P.b * P.u * Q.a := rfl

theorem heisenberg_commutator_of_unit_eq_one (x y : TwistedHeisenbergMatrix R) (hx : x.u = 1) (hy : y.u = 1) (hx0 : x.z = 0) (hy0 : y.z = 0) :
    (x * y * x⁻¹ * y⁻¹).b = 0 ∧ (x * y * x⁻¹ * y⁻¹).z = x.b * y.a - y.b * x.a := by
  obtain ⟨u1, a1, b1, z1⟩ := x
  obtain ⟨u2, a2, b2, z2⟩ := y
  simp only at hx hy hx0 hy0
  subst hx hy hx0 hy0
  constructor <;> simp [TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def] <;> ring

theorem prod_z_eq_sum_of_b_eq_zero : ∀ (m : ℕ) (E : Fin m → TwistedHeisenbergMatrix R), (∀ k, (E k).b = 0) →
    (List.ofFn E).prod.z = ∑ k, (E k).z := by
  intro m
  induction m with
  | zero => intro E _; simp [TwistedHeisenbergMatrix.one_def]
  | succ m ih =>
    intro E h
    rw [List.ofFn_succ, List.prod_cons, heisenberg_mul_z, Fin.sum_univ_succ, h 0, zero_mul, zero_mul, add_zero,
      ih _ fun k => h k.succ]

theorem heisenberg_surfaceRelator_z_eq_symplectic_sum (s : Gen g n → TwistedHeisenbergMatrix R) (hu : ∀ j, (s j).u = 1) (hz : ∀ j, (s j).z = 0)
    (hb : ∀ c : Fin n, (s (gx c)).b = 0) :
    (surfaceRelator₄ s).z = ∑ i : Fin g, ((s (ga i)).b * (s (gb i)).a - (s (gb i)).b * (s (ga i)).a) := by
  have hC := fun i : Fin g => heisenberg_commutator_of_unit_eq_one (s (ga i)) (s (gb i)) (hu _) (hu _) (hz _) (hz _)
  have hQ : (List.ofFn fun c : Fin n => s (gx c)).prod ∈ heisenbergBZZeroSubgroup :=
    Subgroup.list_prod_mem (heisenbergBZZeroSubgroup (R := R)) fun x hx => by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx
      exact mem_subgroupOfPredicate_iff.2 ⟨hb c, hz _⟩
  have hP : (List.ofFn fun i : Fin g => s (ga i) * s (gb i) * (s (ga i))⁻¹ * (s (gb i))⁻¹).prod ∈ heisenbergBZeroSubgroup :=
    Subgroup.list_prod_mem (heisenbergBZeroSubgroup (R := R)) fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact mem_subgroupOfPredicate_iff.2 (hC i).1
  rw [surfaceRelator₄, heisenberg_mul_z, prod_z_eq_sum_of_b_eq_zero _ _ fun i => (hC i).1, (mem_subgroupOfPredicate_iff.1 hQ).2, mem_subgroupOfPredicate_iff.1 hP, zero_mul, zero_mul,
    add_zero, add_zero]
  exact Finset.sum_congr rfl fun i _ => (hC i).2

theorem cup_trivial_character_eq_sum (a w : Gen g n → R) :
    cup (1 : Gen g n → Rˣ) a w = ∑ c : Fin n, w (gx c) * a (gx c) +
      ∑ i : Fin g, (a (ga i) * w (gb i) - a (gb i) * w (ga i)) := by
  have hz := heisenberg_surfaceRelator_z_eq_symplectic_sum (heisenbergGenerators (1 : Gen g n → Rˣ) a (UnderlyingCochain 1 w)) (fun _ => rfl) (fun _ => rfl)
    (fun c => by simp [heisenbergGenerators, UnderlyingCochain, jd])
  have hz2 : (ev (1 : Gen g n → Rˣ) a (UnderlyingCochain 1 w)).z =
      ∑ i : Fin g, (UnderlyingCochain 1 w (ga i) * a (gb i) - UnderlyingCochain 1 w (gb i) * a (ga i)) := hz
  unfold cup
  rw [hz2, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [UnderlyingCochain, jd, Sum.elim_inl, Sum.elim_inr]
  ring

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities
