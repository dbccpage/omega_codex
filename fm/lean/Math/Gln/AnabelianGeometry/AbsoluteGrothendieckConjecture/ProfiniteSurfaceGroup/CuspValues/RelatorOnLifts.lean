import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.WreathProduct

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
open Classical AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

abbrev surfaceGeneratorIndex₂ (g n : ℕ) : Type := Fin g ⊕ Fin g ⊕ Fin n

section
variable {X A : Type} [AddCommGroup A] {g n : ℕ}

def wreathLift (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (z : surfaceGeneratorIndex₂ g n → X → A) (i : surfaceGeneratorIndex₂ g n) : permWreathProduct X A := ⟨z i, s i⟩

def relatorOnLifts (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (z : surfaceGeneratorIndex₂ g n → X → A) : permWreathProduct X A :=
  rel (fun i => wreathLift s z (Sum.inl i)) (fun i => wreathLift s z (Sum.inr (Sum.inl i)))
    (fun c => wreathLift s z (Sum.inr (Sum.inr c)))

def relatorFunction (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (z : surfaceGeneratorIndex₂ g n → X → A) : X → A := (relatorOnLifts s z).f

theorem rel_σ (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (z : surfaceGeneratorIndex₂ g n → X → A) :
    (relatorOnLifts s z).σ = rel (fun i : Fin g => s (Sum.inl i)) (fun i : Fin g => s (Sum.inr (Sum.inl i)))
      (fun c : Fin n => s (Sum.inr (Sum.inr c))) := by
  show wreathPermHom (relatorOnLifts s z) = _
  unfold relatorOnLifts; rw [AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients.gr_map_rel]; rfl

theorem wreathMap_relatorOnLifts {B : Type} [AddCommGroup B] (φ : A →+ B) (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X)
    (z : surfaceGeneratorIndex₂ g n → X → A) : wreathMap φ (relatorOnLifts s z) = relatorOnLifts s (fun (i : surfaceGeneratorIndex₂ g n) (v : X) => φ (z i v)) := by
  unfold relatorOnLifts; rw [AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients.gr_map_rel]; rfl

theorem relatorFunction_map {B : Type} [AddCommGroup B] (φ : A →+ B) (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X)
    (z : surfaceGeneratorIndex₂ g n → X → A) : relatorFunction s (fun (i : surfaceGeneratorIndex₂ g n) (v : X) => φ (z i v)) = fun v : X => φ (relatorFunction s z v) := by
  unfold relatorFunction; rw [← wreathMap_relatorOnLifts]; rfl

theorem relatorFunction_add (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (z z' : surfaceGeneratorIndex₂ g n → X → A) :
    relatorFunction s (z + z') = relatorFunction s z + relatorFunction s z' := by
  let Z : surfaceGeneratorIndex₂ g n → X → A × A := fun i v => (z i v, z' i v)
  funext v
  have e1 : relatorFunction s z v = (relatorFunction s Z v).1 := congrFun (relatorFunction_map (AddMonoidHom.fst A A) s Z) v
  have e2 : relatorFunction s z' v = (relatorFunction s Z v).2 := congrFun (relatorFunction_map (AddMonoidHom.snd A A) s Z) v
  have e3 : relatorFunction s (z + z') v = (relatorFunction s Z v).1 + (relatorFunction s Z v).2 :=
    congrFun (relatorFunction_map (AddMonoidHom.fst A A + AddMonoidHom.snd A A) s Z) v
  rw [Pi.add_apply, e1, e2, e3]

def relatorAddHom (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) : (surfaceGeneratorIndex₂ g n → X → A) →+ (X → A) :=
  AddMonoidHom.mk' (relatorFunction s) (relatorFunction_add s)

theorem relatorHom_apply (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (z : surfaceGeneratorIndex₂ g n → X → A) : relatorAddHom s z = relatorFunction s z := rfl

def permCommutator (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (j : Fin g) : Equiv.Perm X :=
  s (Sum.inl j) * s (Sum.inr (Sum.inl j)) * (s (Sum.inl j))⁻¹ * (s (Sum.inr (Sum.inl j)))⁻¹

def commutatorPartialProd (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (i : Fin g) : Equiv.Perm X := Fin.partialProd (permCommutator s) i.castSucc

def cuspPartialProd (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (c : Fin n) : Equiv.Perm X :=
  (List.ofFn (permCommutator s)).prod * Fin.partialProd (fun c => s (Sum.inr (Sum.inr c))) c.castSucc

theorem relatorFunction_single_inl (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (i : Fin g) (δ : X → A) (w : X) :
    relatorFunction s (Pi.single (Sum.inl i) δ) w = δ ((commutatorPartialProd s i)⁻¹ w) -
      δ (s (Sum.inl i) ((s (Sum.inr (Sum.inl i)))⁻¹ ((s (Sum.inl i))⁻¹ ((commutatorPartialProd s i)⁻¹ w)))) := by
  set z : surfaceGeneratorIndex₂ g n → X → A := Pi.single (Sum.inl i) δ with hz
  have hx : ((List.ofFn fun c : Fin n => wreathLift s z (Sum.inr (Sum.inr c))).prod).f = 0 := permWreathProduct_list_prod_f_eq_zero _ (by
    intro e he
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 he
    simp [wreathLift, hz])
  simp only [relatorFunction, relatorOnLifts, rel]
  rw [permWreathProduct_mul_f, hx, Pi.zero_apply, add_zero]
  rw [permWreathProduct_ofFn_prod_f (fun j : Fin g => wreathLift s z (Sum.inl j) * wreathLift s z (Sum.inr (Sum.inl j)) *
      (wreathLift s z (Sum.inl j))⁻¹ * (wreathLift s z (Sum.inr (Sum.inl j)))⁻¹) (permCommutator s) (fun j => rfl) i
      (fun j hj => by
        have h1 : z (Sum.inl j) = 0 := by simp [hz, hj]
        have h2 : z (Sum.inr (Sum.inl j)) = 0 := by simp [hz]
        funext v; simp [wreathLift, h1, h2]) w]
  have h1 : z (Sum.inl i) = δ := by simp [hz]
  have h2 : z (Sum.inr (Sum.inl i)) = 0 := by simp [hz]
  simp [wreathLift, h1, h2, commutatorPartialProd, mul_inv_rev, Equiv.Perm.mul_apply, sub_eq_add_neg]

theorem relatorFunction_single_inr_inl (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (i : Fin g) (δ : X → A) (w : X) :
    relatorFunction s (Pi.single (Sum.inr (Sum.inl i)) δ) w = δ ((s (Sum.inl i))⁻¹ ((commutatorPartialProd s i)⁻¹ w)) -
      δ (s (Sum.inr (Sum.inl i)) (s (Sum.inl i) ((s (Sum.inr (Sum.inl i)))⁻¹
        ((s (Sum.inl i))⁻¹ ((commutatorPartialProd s i)⁻¹ w))))) := by
  set z : surfaceGeneratorIndex₂ g n → X → A := Pi.single (Sum.inr (Sum.inl i)) δ with hz
  have hx : ((List.ofFn fun c : Fin n => wreathLift s z (Sum.inr (Sum.inr c))).prod).f = 0 := permWreathProduct_list_prod_f_eq_zero _ (by
    intro e he
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 he
    simp [wreathLift, hz])
  simp only [relatorFunction, relatorOnLifts, rel]
  rw [permWreathProduct_mul_f, hx, Pi.zero_apply, add_zero]
  rw [permWreathProduct_ofFn_prod_f (fun j : Fin g => wreathLift s z (Sum.inl j) * wreathLift s z (Sum.inr (Sum.inl j)) *
      (wreathLift s z (Sum.inl j))⁻¹ * (wreathLift s z (Sum.inr (Sum.inl j)))⁻¹) (permCommutator s) (fun j => rfl) i
      (fun j hj => by
        have h1 : z (Sum.inl j) = 0 := by simp [hz]
        have h2 : z (Sum.inr (Sum.inl j)) = 0 := by simp [hz, hj]
        funext v; simp [wreathLift, h1, h2]) w]
  have h1 : z (Sum.inl i) = 0 := by simp [hz]
  have h2 : z (Sum.inr (Sum.inl i)) = δ := by simp [hz]
  simp [wreathLift, h1, h2, commutatorPartialProd, mul_inv_rev, Equiv.Perm.mul_apply, sub_eq_add_neg]

theorem relatorFunction_single_inr_inr (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (c : Fin n) (δ : X → A) (w : X) :
    relatorFunction s (Pi.single (Sum.inr (Sum.inr c)) δ) w = δ ((cuspPartialProd s c)⁻¹ w) := by
  set z : surfaceGeneratorIndex₂ g n → X → A := Pi.single (Sum.inr (Sum.inr c)) δ with hz
  set L := List.ofFn fun j : Fin g => wreathLift s z (Sum.inl j) * wreathLift s z (Sum.inr (Sum.inl j)) *
      (wreathLift s z (Sum.inl j))⁻¹ * (wreathLift s z (Sum.inr (Sum.inl j)))⁻¹ with hL
  have hCf : L.prod.f = 0 := permWreathProduct_list_prod_f_eq_zero _ (by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he
    have h1 : z (Sum.inl j) = 0 := by simp [hz]
    have h2 : z (Sum.inr (Sum.inl j)) = 0 := by simp [hz]
    funext v; simp [wreathLift, h1, h2])
  have hCσ : L.prod.σ = (List.ofFn (permCommutator s)).prod := by
    show wreathPermHom L.prod = _
    rw [hL, map_list_prod, List.map_ofFn]; rfl
  simp only [relatorFunction, relatorOnLifts, rel]
  rw [← hL, permWreathProduct_mul_f, hCf, Pi.zero_apply, zero_add, hCσ,
    permWreathProduct_ofFn_prod_f (fun c => wreathLift s z (Sum.inr (Sum.inr c))) (fun c => s (Sum.inr (Sum.inr c))) (fun _ => rfl) c
      (fun j hj => by show z _ = 0; simp [hz, hj]) _]
  have h1 : z (Sum.inr (Sum.inr c)) = δ := by simp [hz]
  simp [wreathLift, h1, cuspPartialProd, mul_inv_rev, Equiv.Perm.mul_apply]

end
end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
