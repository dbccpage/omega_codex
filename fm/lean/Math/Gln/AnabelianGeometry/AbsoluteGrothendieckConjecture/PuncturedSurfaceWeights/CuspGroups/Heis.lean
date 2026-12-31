import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]


@[ext] structure grp_Heis where
  a : ZMod p
  b : ZMod p
  c : ZMod p

instance grp_Heis_mul : Mul (grp_Heis p) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance grp_Heis_one : One (grp_Heis p) := ⟨⟨0, 0, 0⟩⟩
instance grp_Heis_inv : Inv (grp_Heis p) := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

theorem grp_heis_mul' (x y : grp_Heis p) : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl

instance grp_Heis_group : Group (grp_Heis p) :=
  Group.ofLeftAxioms
    (fun x y z => by simp only [grp_heis_mul']; ext <;> dsimp only <;> ring)
    (fun x => by
      show (⟨0 + x.a, 0 + x.b, 0 + x.c + 0 * x.b⟩ : grp_Heis p) = x
      ext <;> dsimp only <;> ring)
    (fun x => by
      show (⟨-x.a + x.a, -x.b + x.b, -x.c + x.a * x.b + x.c + -x.a * x.b⟩ : grp_Heis p) = ⟨0, 0, 0⟩
      ext <;> dsimp only <;> ring)

def grp_heis_equiv : grp_Heis p ≃ ZMod p × ZMod p × ZMod p where
  toFun x := (x.a, x.b, x.c)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv x := rfl
  right_inv q := rfl

theorem grp_heis_mul (x y : grp_Heis p) : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl

theorem grp_heis_one : (1 : grp_Heis p) = ⟨0, 0, 0⟩ := rfl

theorem grp_heis_inv (x : grp_Heis p) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl

theorem grp_heis_card : Nat.card (grp_Heis p) = p ^ 3 := by
  rw [Nat.card_congr (grp_heis_equiv p), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

theorem grp_heis_finite : Finite (grp_Heis p) := by
  have h := grp_heis_card p
  have hp := (Fact.out : p.Prime).pos
  exact Nat.finite_of_card_ne_zero (by rw [h]; positivity)

theorem grp_heis_pgroup : IsPGroup p (grp_Heis p) :=
  IsPGroup.of_card (grp_heis_card p)

theorem grp_heis_pow (y : grp_Heis p) (k : ℕ) :
    y ^ k = ⟨k * y.a, k * y.b, k * y.c + (k.choose 2 : ℕ) * (y.a * y.b)⟩ := by
  induction k with
  | zero => ext <;> simp [grp_heis_one]
  | succ k ih =>
    rw [pow_succ, ih, grp_heis_mul, Nat.choose_succ_succ']
    ext <;> simp <;> push_cast <;> ring

theorem grp_heis_exp (hp : p ≠ 2) (y : grp_Heis p) : y ^ p = 1 := by
  have hpr := (Fact.out : p.Prime)
  have h2 : 2 < p := lt_of_le_of_ne hpr.two_le (Ne.symm hp)
  have hd : p ∣ p.choose 2 := hpr.dvd_choose_self (by norm_num) h2
  have hc : ((p.choose 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [grp_heis_pow, hc, ZMod.natCast_self, grp_heis_one]
  ext <;> simp

theorem grp_heis_comm :
    (⟨1, 0, 0⟩ : grp_Heis p) * ⟨0, 1, 0⟩ * (⟨1, 0, 0⟩ : grp_Heis p)⁻¹ * (⟨0, 1, 0⟩ : grp_Heis p)⁻¹ =
      ⟨0, 0, 1⟩ := by
  simp only [grp_heis_mul, grp_heis_inv]
  ext <;> simp

theorem grp_heis_ne : (⟨0, 0, 1⟩ : grp_Heis p) ≠ 1 := by
  rw [grp_heis_one]
  intro h
  have := congrArg grp_Heis.c h
  simp at this

theorem grp_list_single {G : Type} [Monoid G] : ∀ {g : ℕ} (f : Fin g → G) (j0 : Fin g),
    (∀ j, j ≠ j0 → f j = 1) → (List.ofFn f).prod = f j0 := by
  intro g
  induction g with
  | zero => intro f j0; exact j0.elim0
  | succ g ih =>
    intro f j0 hf
    rw [List.ofFn_succ, List.prod_cons]
    cases j0 using Fin.cases with
    | zero =>
      have : (List.ofFn fun i : Fin g => f i.succ).prod = 1 := by
        apply List.prod_eq_one
        intro y hy
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
        exact hf _ (Fin.succ_ne_zero j)
      rw [this, mul_one]
    | succ j =>
      rw [hf 0 (Fin.succ_ne_zero j).symm, one_mul]
      exact ih (fun i => f i.succ) j (fun i hi => hf _ (fun h => hi (Fin.succ_injective _ h)))

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
