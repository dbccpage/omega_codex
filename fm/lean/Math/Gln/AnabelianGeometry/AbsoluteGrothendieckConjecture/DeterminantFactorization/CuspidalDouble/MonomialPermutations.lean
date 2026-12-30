import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupCusps.MonomialGroup
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
noncomputable section

section
variable {D X P : Type} [Group D] [MulAction D X] [Group P]

def monomialPermMk (z : D) (f : X → P) : monomialPermSubgroup D X P :=
  ⟨⟨fun s => (z • s.1, f s.1 * s.2), fun s => (z⁻¹ • s.1, (f (z⁻¹ • s.1))⁻¹ * s.2),
    fun s => by simp, fun s => by simp⟩, z, fun q a => by simp⟩

theorem monomialPermMk_apply (z : D) (f : X → P) (q : X) (a : P) :
    ((monomialPermMk z f : monomialPermSubgroup D X P) : Equiv.Perm (X × P)) (q, a) = (z • q, f q * a) := rfl

theorem monomialPermMk_mul (z z' : D) (f f' : X → P) :
    monomialPermMk z f * monomialPermMk z' f' = monomialPermMk (z * z') (fun q => f (z' • q) * f' q) := by
  apply Subtype.ext; ext1 ⟨q, a⟩
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, monomialPermMk_apply, mul_smul, mul_assoc]

theorem monomialPermMk_one : monomialPermMk (1 : D) (fun _ : X => (1 : P)) = 1 := by
  apply Subtype.ext; ext1 ⟨q, a⟩
  simp only [monomialPermMk_apply, one_smul, one_mul]; rfl

theorem monomialPermMk_inv (z : D) (f : X → P) :
    (monomialPermMk z f)⁻¹ = monomialPermMk z⁻¹ (fun q => (f (z⁻¹ • q))⁻¹) := by
  apply inv_eq_of_mul_eq_one_right
  rw [monomialPermMk_mul, mul_inv_cancel]
  simp only [mul_inv_cancel]
  exact monomialPermMk_one

def monomialHomOfCocycle {G : Type} [Group G] (j : G →* D) (co : G → X → P) (h1 : ∀ q, co 1 q = 1)
    (hm : ∀ g g' q, co (g * g') q = co g (j g' • q) * co g' q) : G →* monomialPermSubgroup D X P where
  toFun g := monomialPermMk (j g) (co g)
  map_one' := by
    rw [map_one]
    have : co 1 = fun _ => 1 := funext h1
    rw [this, monomialPermMk_one]
  map_mul' g g' := by
    rw [monomialPermMk_mul, map_mul]
    congr 1
    funext q
    exact hm g g' q

theorem monomialHomOfCocycle_apply {G : Type} [Group G] (j : G →* D) (co : G → X → P) (h1 : ∀ q, co 1 q = 1)
    (hm : ∀ g g' q, co (g * g') q = co g (j g' • q) * co g' q) (g : G) :
    monomialHomOfCocycle j co h1 hm g = monomialPermMk (j g) (co g) := rfl

variable {M : Type} [Group M]

def monomialPermMap (π : P →* M) : monomialPermSubgroup D X P →* monomialPermSubgroup D X M where
  toFun w := monomialPermMk (monomialUnderlying w) (fun q => π ((w : Equiv.Perm (X × P)) (q, 1)).2)
  map_one' := by
    apply Subtype.ext; ext1 ⟨q, a⟩
    simp only [monomialPermMk_apply]
    rw [← (monomialUnderlying_spec (1 : monomialPermSubgroup D X P)).fst q 1]
    simp
  map_mul' w w' := by
    apply Subtype.ext; ext1 ⟨q, a⟩
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, monomialPermMk_apply]
    rw [← (monomialUnderlying_spec (w * w')).fst q 1, ← (monomialUnderlying_spec w').fst q 1,
      ← (monomialUnderlying_spec w).fst ((w' : Equiv.Perm (X × P)) (q, 1)).1 1]
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
    rw [monomialPermSubgroup_eqv w ((w' : Equiv.Perm (X × P)) (q, 1)).1 ((w' : Equiv.Perm (X × P)) (q, 1)).2]
    simp only [map_mul, mul_assoc]

theorem monomialPermMap_apply (π : P →* M) (w : monomialPermSubgroup D X P) (q : X) (a : M) :
    ((monomialPermMap π w : monomialPermSubgroup D X M) : Equiv.Perm (X × M)) (q, a) =
      (((w : Equiv.Perm (X × P)) (q, 1)).1, π ((w : Equiv.Perm (X × P)) (q, 1)).2 * a) := by
  show (monomialUnderlying w • q, _) = _
  rw [(monomialUnderlying_spec w).fst q 1]

theorem monomialPermMap_mk (π : P →* M) (z : D) (f : X → P) :
    monomialPermMap π (monomialPermMk z f) = monomialPermMk z (fun q => π (f q)) := by
  apply Subtype.ext; ext1 ⟨q, a⟩
  rw [monomialPermMap_apply, monomialPermMk_apply, monomialPermMk_apply, mul_one]

theorem monomialPermMk_ext {z z' : D} {f f' : X → P} (hz : ∀ q : X, z • q = z' • q) (hf : ∀ q : X, f q = f' q) :
    monomialPermMk z f = monomialPermMk z' f' := by
  apply Subtype.ext; ext1 ⟨q, a⟩
  rw [monomialPermMk_apply, monomialPermMk_apply, hz, hf]

theorem inducedMonomialHom_eq_monomialPermMk (V : Subgroup D) (σ : D ⧸ V → D) (hσ : ∀ q, ((σ q : D) : D ⧸ V) = q)
    (θ : V →* P) (z : D) : inducedMonomialHom V σ hσ θ z = monomialPermMk z (inducedActionCocycle V σ hσ θ z) := by
  apply Subtype.ext; ext1 ⟨q, a⟩; rfl

theorem monomialPermMk_eq_conj (z : D) (f f' β : X → P) (h : ∀ q, f q = β (z • q) * f' q * (β q)⁻¹) :
    monomialPermMk z f = monomialPermMk 1 β * monomialPermMk z f' * (monomialPermMk 1 β)⁻¹ := by
  rw [monomialPermMk_inv, monomialPermMk_mul, monomialPermMk_mul]
  apply monomialPermMk_ext
  · intro q; simp
  · intro q; simp only [inv_one, one_smul]; rw [h]
end

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
