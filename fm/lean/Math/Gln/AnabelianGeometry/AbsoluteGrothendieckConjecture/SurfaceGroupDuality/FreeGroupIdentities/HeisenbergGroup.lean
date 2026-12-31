import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Duality.FormAndCone

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities
open AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section
variable {R : Type} [CommRing R] {g n : ℕ}

def heisenbergUnitHom : TwistedHeisenbergMatrix R →* Rˣ where
  toFun A := A.u
  map_one' := rfl
  map_mul' _ _ := rfl

def heisenbergProjA : TwistedHeisenbergMatrix R →* TwistedHeisenbergMatrix R where
  toFun A := ⟨A.u, A.a, 0, 0⟩
  map_one' := rfl
  map_mul' A B := by apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.mul_def]

def heisenbergProjB : TwistedHeisenbergMatrix R →* TwistedHeisenbergMatrix R where
  toFun A := ⟨A.u, 0, A.b, 0⟩
  map_one' := rfl
  map_mul' A B := by apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.mul_def]

def heisenbergInvUnitBToA : TwistedHeisenbergMatrix R →* TwistedHeisenbergMatrix R where
  toFun A := ⟨A.u⁻¹, A.b, 0, 0⟩
  map_one' := by apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.one_def]
  map_mul' A B := by apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.mul_def, mul_comm]

def heisenbergInvUnitAToB : TwistedHeisenbergMatrix R →* TwistedHeisenbergMatrix R where
  toFun A := ⟨A.u⁻¹, 0, A.a, 0⟩
  map_one' := by apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.one_def]
  map_mul' A B := by apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.mul_def, mul_comm]

def heisenbergCoboundaryA : Rˣ →* TwistedHeisenbergMatrix R where
  toFun v := ⟨v, v - 1, 0, 0⟩
  map_one' := by apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.one_def]
  map_mul' v w := by apply TwistedHeisenbergMatrix.ext <;> (try simp [TwistedHeisenbergMatrix.mul_def]) <;> ring

def heisenbergCoboundaryB : Rˣ →* TwistedHeisenbergMatrix R where
  toFun v := ⟨v, 0, ((v⁻¹ : Rˣ) : R) - 1, 0⟩
  map_one' := by apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.one_def]
  map_mul' v w := by apply TwistedHeisenbergMatrix.ext <;> (try simp [TwistedHeisenbergMatrix.mul_def, mul_comm]) <;> ring

theorem mem_eqLocus_iff_apply_eq {G H : Type} [Group G] [Group H] {f f' : G →* H} {x : G} :
    x ∈ f.eqLocus f' ↔ f x = f' x := Iff.rfl

def subgroupOfClosedPred {G : Type} [Group G] (P : G → Prop) (h1 : P 1) (hm : ∀ x y, P x → P y → P (x * y))
    (hi : ∀ x, P x → P x⁻¹) : Subgroup G where
  carrier := {x | P x}
  mul_mem' {x y} := hm x y
  one_mem' := h1
  inv_mem' {x} := hi x

theorem mem_subgroupOfPredicate_iff {G : Type} [Group G] {P : G → Prop} {h1 : P 1} {hm : ∀ x y, P x → P y → P (x * y)}
    {hi : ∀ x, P x → P x⁻¹} {x : G} : x ∈ subgroupOfClosedPred P h1 hm hi ↔ P x := Iff.rfl

def heisenbergAZeroSubgroup : Subgroup (TwistedHeisenbergMatrix R) := subgroupOfClosedPred (fun A => A.a = 0) rfl
  (by rintro ⟨u, a, b, z⟩ ⟨u', a', b', z'⟩ h h'; simp only at h h'; subst h h'; simp [TwistedHeisenbergMatrix.mul_def])
  (by rintro ⟨u, a, b, z⟩ h; simp only at h; subst h; simp [TwistedHeisenbergMatrix.inv_def])

def heisenbergBZeroSubgroup : Subgroup (TwistedHeisenbergMatrix R) := subgroupOfClosedPred (fun A => A.b = 0) rfl
  (by rintro ⟨u, a, b, z⟩ ⟨u', a', b', z'⟩ h h'; simp only at h h'; subst h h'; simp [TwistedHeisenbergMatrix.mul_def])
  (by rintro ⟨u, a, b, z⟩ h; simp only at h; subst h; simp [TwistedHeisenbergMatrix.inv_def])

def heisenbergBZZeroSubgroup : Subgroup (TwistedHeisenbergMatrix R) := subgroupOfClosedPred (fun A => A.b = 0 ∧ A.z = 0) ⟨rfl, rfl⟩
  (by
    rintro ⟨u, a, b, z⟩ ⟨u', a', b', z'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; simp [TwistedHeisenbergMatrix.mul_def])
  (by rintro ⟨u, a, b, z⟩ ⟨h1, h2⟩; simp only at h1 h2; subst h1 h2; simp [TwistedHeisenbergMatrix.inv_def])

theorem map_surfaceRelator_eq_prod_cusps {G H : Type} [Group G] [CommGroup H] (f : G →* H) (s : Gen g n → G) :
    f (surfaceRelator₄ s) = ∏ c : Fin n, f (s (gx c)) := by
  rw [map_surfaceRelator₅]
  unfold surfaceRelator₄
  have h : ∀ x y : H, x * y * x⁻¹ * y⁻¹ = 1 := fun x y => by
    rw [mul_comm x y, mul_inv_cancel_right, mul_inv_cancel]
  simp only [Function.comp_apply, h, List.prod_ofFn, Finset.prod_const_one, one_mul]

theorem surfaceRelator_mem_subgroup {G : Type} [Group G] (S : Subgroup G) (s : Gen g n → G) (h : ∀ j, s j ∈ S) :
    surfaceRelator₄ s ∈ S := by
  have e := map_surfaceRelator₅ S.subtype (fun j => (⟨s j, h j⟩ : S))
  have e2 : (S.subtype ∘ fun j => (⟨s j, h j⟩ : S)) = s := rfl
  rw [e2] at e
  rw [← e]
  exact (surfaceRelator₄ fun j => (⟨s j, h j⟩ : S)).2

theorem additive_surfaceRelator_eq_sum_cusps {G : Type} [Group G] (S : Subgroup G) (F : G → R)
    (hF : ∀ x y, x ∈ S → y ∈ S → F (x * y) = F x + F y) (s : Gen g n → G) (h : ∀ j, s j ∈ S) :
    F (surfaceRelator₄ s) = ∑ c : Fin n, F (s (gx c)) := by
  let L : S →* Multiplicative R := MonoidHom.mk' (fun x => Multiplicative.ofAdd (F x)) (fun x y => by
    simp only [Subgroup.coe_mul, hF x y x.2 y.2, ofAdd_add])
  have e := map_surfaceRelator_eq_prod_cusps L (fun j => (⟨s j, h j⟩ : S))
  have e1 := map_surfaceRelator₅ S.subtype (fun j => (⟨s j, h j⟩ : S))
  have e2 : (S.subtype ∘ fun j => (⟨s j, h j⟩ : S)) = s := rfl
  rw [e2] at e1
  have e3 : L (surfaceRelator₄ fun j => (⟨s j, h j⟩ : S)) = Multiplicative.ofAdd (F (surfaceRelator₄ s)) := by
    rw [← e1]; rfl
  rw [e3] at e
  have e4 := congrArg Multiplicative.toAdd e
  rw [toAdd_prod] at e4
  simpa [L] using e4

theorem surfaceRelator_fst {G H : Type} [Group G] [Group H] (t : Gen g n → G × H) :
    (surfaceRelator₄ t).1 = surfaceRelator₄ fun j => (t j).1 :=
  map_surfaceRelator₅ (MonoidHom.fst G H) t

theorem surfaceRelator_snd {G H : Type} [Group G] [Group H] (t : Gen g n → G × H) :
    (surfaceRelator₄ t).2 = surfaceRelator₄ fun j => (t j).2 :=
  map_surfaceRelator₅ (MonoidHom.snd G H) t

theorem ev_u_eq_surfaceRelator (u : Gen g n → Rˣ) (a b : Gen g n → R) : (ev u a b).u = surfaceRelator₄ u := by
  have h := map_surfaceRelator₅ heisenbergUnitHom (fun s => (⟨u s, a s, b s, 0⟩ : TwistedHeisenbergMatrix R))
  have e : (heisenbergUnitHom ∘ fun s => (⟨u s, a s, b s, 0⟩ : TwistedHeisenbergMatrix R)) = u := rfl
  rw [e] at h
  exact h

theorem ev_a_eq_fox (u : Gen g n → Rˣ) (a b : Gen g n → R) : (ev u a b).a = foxRelatorValue u a := by
  have h := map_surfaceRelator₅ heisenbergProjA (fun s => (⟨u s, a s, b s, 0⟩ : TwistedHeisenbergMatrix R))
  have e : (heisenbergProjA ∘ fun s => (⟨u s, a s, b s, 0⟩ : TwistedHeisenbergMatrix R)) =
      fun s => (⟨u s, a s, (0 : Gen g n → R) s, 0⟩ : TwistedHeisenbergMatrix R) := rfl
  rw [e] at h
  have h2 := congrArg TwistedHeisenbergMatrix.a h
  exact h2

theorem ev_b_eq_fox_inv (u : Gen g n → Rˣ) (a b : Gen g n → R) : (ev u a b).b = foxRelatorValue u⁻¹ b := by
  have h := map_surfaceRelator₅ heisenbergInvUnitBToA (fun s => (⟨u s, a s, b s, 0⟩ : TwistedHeisenbergMatrix R))
  have e : (heisenbergInvUnitBToA ∘ fun s => (⟨u s, a s, b s, 0⟩ : TwistedHeisenbergMatrix R)) =
      fun s => (⟨u⁻¹ s, b s, (0 : Gen g n → R) s, 0⟩ : TwistedHeisenbergMatrix R) := rfl
  rw [e] at h
  have h2 := congrArg TwistedHeisenbergMatrix.a h
  exact h2

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities
