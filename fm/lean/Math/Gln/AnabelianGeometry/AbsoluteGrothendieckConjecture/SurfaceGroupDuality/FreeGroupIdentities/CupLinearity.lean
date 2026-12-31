import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.FreeGroupIdentities.HeisenbergGroup

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities
open AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem Matrix
noncomputable section
variable {R : Type} [CommRing R] {g n : ℕ}

def heisenbergTriplesLinearInA (k l : R) : Subgroup (TwistedHeisenbergMatrix R × TwistedHeisenbergMatrix R × TwistedHeisenbergMatrix R) := subgroupOfClosedPred
  (fun x => x.2.1.u = x.1.u ∧ x.2.2.u = x.1.u ∧ x.2.1.b = x.1.b ∧ x.2.2.b = x.1.b ∧
    x.2.2.a = k * x.1.a + l * x.2.1.a ∧ x.2.2.z = k * x.1.z + l * x.2.1.z)
  ⟨rfl, rfl, rfl, rfl, by simp [TwistedHeisenbergMatrix.one_def], by simp [TwistedHeisenbergMatrix.one_def]⟩
  (by
    rintro ⟨⟨u1, a1, b1, z1⟩, ⟨u2, a2, b2, z2⟩, ⟨u3, a3, b3, z3⟩⟩
      ⟨⟨v1, c1, d1, w1⟩, ⟨v2, c2, d2, w2⟩, ⟨v3, c3, d3, w3⟩⟩
      ⟨h1, h2, h3, h4, h5, h6⟩ ⟨h1', h2', h3', h4', h5', h6'⟩
    simp only at h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6'
    subst h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Prod.mk_mul_mk, TwistedHeisenbergMatrix.mul_def] <;> ring)
  (by
    rintro ⟨⟨u1, a1, b1, z1⟩, ⟨u2, a2, b2, z2⟩, ⟨u3, a3, b3, z3⟩⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Prod.inv_mk, TwistedHeisenbergMatrix.inv_def] <;> ring)

def heisenbergTriplesLinearInB (k l : R) : Subgroup (TwistedHeisenbergMatrix R × TwistedHeisenbergMatrix R × TwistedHeisenbergMatrix R) := subgroupOfClosedPred
  (fun x => x.2.1.u = x.1.u ∧ x.2.2.u = x.1.u ∧ x.2.1.a = x.1.a ∧ x.2.2.a = x.1.a ∧
    x.2.2.b = k * x.1.b + l * x.2.1.b ∧ x.2.2.z = k * x.1.z + l * x.2.1.z)
  ⟨rfl, rfl, rfl, rfl, by simp [TwistedHeisenbergMatrix.one_def], by simp [TwistedHeisenbergMatrix.one_def]⟩
  (by
    rintro ⟨⟨u1, a1, b1, z1⟩, ⟨u2, a2, b2, z2⟩, ⟨u3, a3, b3, z3⟩⟩
      ⟨⟨v1, c1, d1, w1⟩, ⟨v2, c2, d2, w2⟩, ⟨v3, c3, d3, w3⟩⟩
      ⟨h1, h2, h3, h4, h5, h6⟩ ⟨h1', h2', h3', h4', h5', h6'⟩
    simp only at h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6'
    subst h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Prod.mk_mul_mk, TwistedHeisenbergMatrix.mul_def] <;> ring)
  (by
    rintro ⟨⟨u1, a1, b1, z1⟩, ⟨u2, a2, b2, z2⟩, ⟨u3, a3, b3, z3⟩⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Prod.inv_mk, TwistedHeisenbergMatrix.inv_def] <;> ring)

theorem ev_a_z_linear_left (u : Gen g n → Rˣ) (a a' b : Gen g n → R) (k l : R) :
    (ev u (fun s => k * a s + l * a' s) b).a = k * (ev u a b).a + l * (ev u a' b).a ∧
    (ev u (fun s => k * a s + l * a' s) b).z = k * (ev u a b).z + l * (ev u a' b).z := by
  have hm := surfaceRelator_mem_subgroup (heisenbergTriplesLinearInA k l) (fun j => ((⟨u j, a j, b j, 0⟩ : TwistedHeisenbergMatrix R), (⟨u j, a' j, b j, 0⟩ : TwistedHeisenbergMatrix R),
    (⟨u j, k * a j + l * a' j, b j, 0⟩ : TwistedHeisenbergMatrix R))) (fun j => by simp [heisenbergTriplesLinearInA, mem_subgroupOfPredicate_iff])
  obtain ⟨-, -, -, -, h5, h6⟩ := hm
  simp only [surfaceRelator_fst, surfaceRelator_snd] at h5 h6
  exact ⟨h5, h6⟩

theorem ev_z_linear_right (u : Gen g n → Rˣ) (a b b' : Gen g n → R) (k l : R) :
    (ev u a (fun s => k * b s + l * b' s)).z = k * (ev u a b).z + l * (ev u a b').z := by
  have hm := surfaceRelator_mem_subgroup (heisenbergTriplesLinearInB k l) (fun j => ((⟨u j, a j, b j, 0⟩ : TwistedHeisenbergMatrix R), (⟨u j, a j, b' j, 0⟩ : TwistedHeisenbergMatrix R),
    (⟨u j, a j, k * b j + l * b' j, 0⟩ : TwistedHeisenbergMatrix R))) (fun j => by simp [heisenbergTriplesLinearInB, mem_subgroupOfPredicate_iff])
  obtain ⟨-, -, -, -, -, h6⟩ := hm
  simp only [surfaceRelator_fst, surfaceRelator_snd] at h6
  exact h6

theorem linear_eq_dotProduct_single {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → R) → R)
    (hf : ∀ (k l : R) (x y : ι → R), f (fun s => k * x s + l * y s) = k * f x + l * f y) (x : ι → R) :
    f x = x ⬝ᵥ fun s => f (Pi.single s 1) := by
  let L : (ι → R) →ₗ[R] R :=
    { toFun := f
      map_add' := fun x y => by
        have h := hf 1 1 x y
        simp only [one_mul] at h
        exact h
      map_smul' := fun c x => by
        have h := hf c 0 x x
        simp only [zero_mul, add_zero] at h
        simp only [RingHom.id_apply, smul_eq_mul]
        exact h }
  have e : f x = L x := rfl
  rw [e, L.pi_apply_eq_sum_univ x, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  show x i * f _ = x i * f _
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

theorem cup_a (u : Gen g n → Rˣ) (w : Gen g n → R) (k l : R) (x y : Gen g n → R) :
    cup u (fun s => k * x s + l * y s) w = k * cup u x w + l * cup u y w := by
  unfold cup
  rw [(ev_a_z_linear_left u x y (UnderlyingCochain u w) k l).2]
  have h : ∑ c : Fin n, w (gx c) * (k * x (gx c) + l * y (gx c)) =
      k * ∑ c : Fin n, w (gx c) * x (gx c) + l * ∑ c : Fin n, w (gx c) * y (gx c) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [h]
  ring

theorem cup_w (u : Gen g n → Rˣ) (a : Gen g n → R) (k l : R) (x y : Gen g n → R) :
    cup u a (fun s => k * x s + l * y s) = k * cup u a x + l * cup u a y := by
  unfold cup
  have hJ : UnderlyingCochain u (fun s => k * x s + l * y s) = fun s => k * UnderlyingCochain u x s + l * UnderlyingCochain u y s := by
    funext s
    simp only [UnderlyingCochain]
    ring
  rw [hJ, ev_z_linear_right u a (UnderlyingCochain u x) (UnderlyingCochain u y) k l]
  have h : ∑ c : Fin n, (k * x (gx c) + l * y (gx c)) * a (gx c) =
      k * ∑ c : Fin n, x (gx c) * a (gx c) + l * ∑ c : Fin n, y (gx c) * a (gx c) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [h]
  ring

theorem fox_eq_dotProduct_rho (u : Gen g n → Rˣ) (a : Gen g n → R) : foxRelatorValue u a = a ⬝ᵥ rho u :=
  linear_eq_dotProduct_single (foxRelatorValue u) (fun k l x y => (ev_a_z_linear_left u x y 0 k l).1) a

theorem cup_mat (u : Gen g n → Rˣ) (a w : Gen g n → R) : cup u a w = a ⬝ᵥ (CupProductMatrix u *ᵥ w) := by
  refine (linear_eq_dotProduct_single (fun x => cup u x w) (fun k l x y => cup_a u w k l x y) a).trans ?_
  congr 1
  funext s
  refine (linear_eq_dotProduct_single (fun y => cup u (Pi.single s 1) y) (fun k l x y => cup_w u _ k l x y) w).trans ?_
  rw [dotProduct_comm]
  rfl

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities
