import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.Statement

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.HomologyBoundFreeResolution

open Finsupp

variable {Δ : Type} [Group Δ] {Y Z W : Type}

def perm (Y : Type) : Δ →* Equiv.Perm (Y × Δ) where
  toFun g := (Equiv.refl Y).prodCongr (Equiv.mulLeft g)
  map_one' := by ext p <;> simp
  map_mul' g h := by ext p <;> simp [mul_assoc]

theorem stabOf_perm (p : Y × Δ) : ArtinAllFieldsProofs.Dim.stabOf (perm (Δ := Δ) Y) p = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  have h : (perm Y g p).2 = p.2 := congrArg Prod.snd (show perm Y g p = p from hg)
  exact Subgroup.mem_bot.2 (by simpa [perm] using h)

noncomputable def act (g : Δ) : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] ((Y × Δ) →₀ ℤ) :=
  lmapDomain ℤ ℤ (perm Y g)

theorem act_apply (g : Δ) (m : (Y × Δ) →₀ ℤ) : act g m = mapDomain (perm Y g) m := rfl

@[simp]
theorem act_single (g : Δ) (y : Y) (h : Δ) (n : ℤ) :
    act g (single (y, h) n) = single (y, g * h) n := by
  simp [act_apply, perm]

theorem act_act (g h : Δ) (m : (Y × Δ) →₀ ℤ) : act g (act h m) = act (g * h) m := by
  simp only [act_apply, ← mapDomain_comp, map_mul, Equiv.Perm.coe_mul]

@[simp]
theorem act_one (m : (Y × Δ) →₀ ℤ) : act 1 m = m := by
  simp [act_apply, Equiv.Perm.coe_one]

def Eqv (φ : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] ((Z × Δ) →₀ ℤ)) : Prop :=
  ∀ g m, φ (act g m) = act g (φ m)

noncomputable def lift (f : Y → ((Z × Δ) →₀ ℤ)) : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] ((Z × Δ) →₀ ℤ) :=
  linearCombination ℤ fun p => act p.2 (f p.1)

@[simp]
theorem lift_single (f : Y → ((Z × Δ) →₀ ℤ)) (y : Y) (h : Δ) (n : ℤ) :
    lift f (single (y, h) n) = n • act h (f y) := by
  simp [lift]

theorem eqv_lift (f : Y → ((Z × Δ) →₀ ℤ)) : Eqv (lift f) := by
  intro g m
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p n =>
    obtain ⟨y, h⟩ := p
    simp [act_act]

theorem Eqv.comp {φ : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] ((Z × Δ) →₀ ℤ)}
    {ψ : ((Z × Δ) →₀ ℤ) →ₗ[ℤ] ((W × Δ) →₀ ℤ)} (hφ : Eqv φ) (hψ : Eqv ψ) : Eqv (ψ ∘ₗ φ) := by
  intro g m
  simp [hφ g m, hψ g (φ m)]

theorem Eqv.add {φ ψ : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] ((Z × Δ) →₀ ℤ)} (hφ : Eqv φ) (hψ : Eqv ψ) :
    Eqv (φ + ψ) := by
  intro g m
  simp [hφ g m, hψ g m]

theorem Eqv.sub {φ ψ : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] ((Z × Δ) →₀ ℤ)} (hφ : Eqv φ) (hψ : Eqv ψ) :
    Eqv (φ - ψ) := by
  intro g m
  simp [hφ g m, hψ g m]

theorem eqv_id : Eqv (LinearMap.id : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] _) := fun _ _ => rfl

theorem eqv_zero : Eqv (0 : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] ((Z × Δ) →₀ ℤ)) := fun _ _ => by simp

theorem Eqv.eq_lift {φ : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] ((Z × Δ) →₀ ℤ)} (hφ : Eqv φ) :
    lift (fun y => φ (single (y, 1) 1)) = φ := by
  refine Finsupp.lhom_ext fun p n => ?_
  obtain ⟨y, h⟩ := p
  have : single (y, h) n = n • act h (single (y, (1 : Δ)) (1 : ℤ)) := by simp
  rw [lift_single, ← hφ, this, map_smul]

theorem Eqv.ext {φ ψ : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] ((Z × Δ) →₀ ℤ)} (hφ : Eqv φ) (hψ : Eqv ψ)
    (h : ∀ y, φ (single (y, 1) 1) = ψ (single (y, 1) 1)) : φ = ψ := by
  rw [← hφ.eq_lift, ← hψ.eq_lift]
  simp only [h]

theorem lift_comp {φ : ((Z × Δ) →₀ ℤ) →ₗ[ℤ] ((W × Δ) →₀ ℤ)} (hφ : Eqv φ)
    (f : Y → ((Z × Δ) →₀ ℤ)) : φ ∘ₗ lift f = lift (fun y => φ (f y)) := by
  refine Finsupp.lhom_ext fun p n => ?_
  obtain ⟨y, h⟩ := p
  simp [hφ h (f y)]

noncomputable def liftAt (Z : Type) (k : (Y × Δ) →₀ ℤ) :
    (Y → ((Z × Δ) →₀ ℤ)) →ₗ[ℤ] ((Z × Δ) →₀ ℤ) where
  toFun f := lift f k
  map_add' f f' := by
    induction k using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]; abel
    | single p n => obtain ⟨y, h⟩ := p; simp [smul_add]
  map_smul' c f := by
    induction k using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
    | single p n =>
      obtain ⟨y, h⟩ := p
      simp only [lift_single, Pi.smul_apply, map_smul, RingHom.id_apply]
      rw [smul_comm]

noncomputable def comp (y : Y) : ((Y × Δ) →₀ ℤ) →ₗ[ℤ] (Δ →₀ ℤ) :=
  lapply y ∘ₗ linearCombination ℤ (fun p : Y × Δ => single p.1 (single p.2 (1 : ℤ)))

noncomputable def inc (y : Y) : (Δ →₀ ℤ) →ₗ[ℤ] ((Y × Δ) →₀ ℤ) :=
  lmapDomain ℤ ℤ (Prod.mk y)

@[simp]
theorem inc_single (y : Y) (h : Δ) (n : ℤ) : inc y (single h n) = single (y, h) n := by
  simp [inc]

theorem comp_single [DecidableEq Y] (y z : Y) (h : Δ) (n : ℤ) :
    comp y (single (z, h) n) = if z = y then single h n else 0 := by
  split_ifs with e
  · subst e; simp [comp]
  · simp [comp, Finsupp.single_eq_of_ne (Ne.symm e)]

theorem mem_of_comp {S : Submodule ℤ ((Y × Δ) →₀ ℤ)} (m : (Y × Δ) →₀ ℤ)
    (h : ∀ y, inc y (comp y m) ∈ S) : m ∈ S := by
  classical
  have key : ∀ (s : Finset Y), (∀ p ∈ m.support, p.1 ∈ s) → ∑ y ∈ s, inc y (comp y m) = m := by
    intro s hs
    conv_rhs => rw [← m.sum_single]
    conv_lhs => rw [← m.sum_single]
    simp only [Finsupp.sum, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_eq_single p.1]
    · rw [comp_single, if_pos rfl, inc_single]
    · intro y _ hy
      rw [comp_single, if_neg (Ne.symm hy), map_zero]
    · intro hn
      exact absurd (hs p hp) hn
  rw [← key (m.support.image Prod.fst) fun p hp => Finset.mem_image_of_mem _ hp]
  exact S.sum_mem fun y _ => h y

end ArtinAllFieldsLemmas.HomologyBoundFreeResolution
