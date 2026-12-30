import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.Projectivity

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem gr_card_hom {G H : Type} [Group G] [Group H] (φ : G →* H) :
    Nat.card G = Nat.card φ.range * Nat.card φ.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]

theorem gr_card_A (l : ℕ) : Nat.card (Multiplicative (ZMod l)) = l := by
  rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod l)), Nat.card_zmod]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F] (U : Subgroup F) (A : Type) [CommGroup A]

def gr_Z : Subgroup (F → (F ⧸ U) → A) where
  carrier := {c | (∀ (f g : F) (a : F ⧸ U), c (f * g) a = c f a * c g (f⁻¹ • a)) ∧ IsLocallyConstant c}
  one_mem' := ⟨fun _ _ _ => (mul_one 1).symm, IsLocallyConstant.const _⟩
  mul_mem' := fun {c c'} hc hc' => ⟨fun f g a => by
      simp only [Pi.mul_apply]; rw [hc.1, hc'.1]; exact mul_mul_mul_comm _ _ _ _,
    hc.2.mul hc'.2⟩
  inv_mem' := fun {c} hc => ⟨fun f g a => by simp only [Pi.inv_apply]; rw [hc.1, mul_inv],
    (hc.2.comp (fun w : (F ⧸ U) → A => w⁻¹) : _)⟩

def gr_H : Subgroup (U →* A) where
  carrier := {χ | IsLocallyConstant χ}
  one_mem' := IsLocallyConstant.const _
  mul_mem' := fun {χ ψ} h h' => by
    show IsLocallyConstant (fun x => χ x * ψ x); exact h.mul h'
  inv_mem' := fun {χ} h => by
    show IsLocallyConstant (⇑χ⁻¹); exact (h.comp (fun w : A => w⁻¹) : _)

theorem gr_hom_lc (hU : IsOpen (U : Set F)) {P : Type} [Group P] (c : F → (F ⧸ U) → P)
    (hc : ∀ (f g : F) (a : F ⧸ U), c (f * g) a = c f a * c g (f⁻¹ • a)) (hl : IsLocallyConstant c) :
    IsLocallyConstant (gr_hom c hc) :=
  (hl.prodMk (gr_rho_lc U hU)).comp
    (fun p : ((F ⧸ U) → P) × Equiv.Perm (F ⧸ U) => (⟨p.1, p.2⟩ : gr_W (F ⧸ U) P))

def gr_R : gr_Z U A →* gr_H U A where
  toFun c := ⟨gr_res (gr_hom c.1 c.2.1) (gr_hom_right c.1 c.2.1) U ((1 : F) : F ⧸ U) (gr_fix U),
    (c.2.2.comp_continuous continuous_subtype_val).comp (fun w : (F ⧸ U) → A => w ((1 : F) : F ⧸ U))⟩
  map_one' := Subtype.ext (MonoidHom.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (MonoidHom.ext fun _ => rfl)

theorem gr_R_apply (c : gr_Z U A) (u : U) : ((gr_R U A c : gr_H U A) : U →* A) u = c.1 u ((1 : F) : F ⧸ U) := rfl

theorem gr_R_surj (hU : IsOpen (U : Set F)) : Function.Surjective (gr_R U A) := by
  intro χ
  refine ⟨⟨cosetCocycle U χ.1, subgroup_hom_cocycle_mul U χ.1, isLocallyConstant_cosetCocycle U hU χ.1 χ.2⟩, Subtype.ext (MonoidHom.ext fun u => ?_)⟩
  rw [gr_R_apply]
  exact cosetCocycle_base_coset U χ.1 u

def gr_d (hU : IsOpen (U : Set F)) : ((F ⧸ U) → A) →* gr_Z U A where
  toFun m := ⟨fun f a => m a * (m (f⁻¹ • a))⁻¹, fun f g a => by
      simp only [mul_inv_rev, mul_smul]; group, by
      have : (fun (f : F) (a : F ⧸ U) => m a * (m (f⁻¹ • a))⁻¹) =
          (fun σ : Equiv.Perm (F ⧸ U) => fun a => m a * (m (σ⁻¹ a))⁻¹) ∘ gr_rho := by
        funext f a; simp only [Function.comp_apply, gr_rho_inv]
      rw [this]; exact (gr_rho_lc U hU).comp _⟩
  map_one' := Subtype.ext (funext fun _ => funext fun _ => by simp)
  map_mul' m m' := Subtype.ext (funext fun _ => funext fun _ => by
    show m _ * m' _ * (m _ * m' _)⁻¹ = m _ * (m _)⁻¹ * (m' _ * (m' _)⁻¹)
    rw [mul_inv]; exact mul_mul_mul_comm _ _ _ _)

theorem gr_d_apply (hU : IsOpen (U : Set F)) (m : (F ⧸ U) → A) (f : F) (a : F ⧸ U) :
    (gr_d U A hU m).1 f a = m a * (m (f⁻¹ • a))⁻¹ := rfl

theorem gr_range_d (hU : IsOpen (U : Set F)) : (gr_d U A hU).range = (gr_R U A).ker := by
  ext c
  constructor
  · rintro ⟨m, rfl⟩
    rw [MonoidHom.mem_ker]
    refine Subtype.ext (MonoidHom.ext fun u => ?_)
    rw [gr_R_apply, gr_d_apply, gr_fix U _ (U.inv_mem u.2), mul_inv_cancel]
    rfl
  · intro hc
    rw [MonoidHom.mem_ker] at hc
    have h0 : ∀ u : U, c.1 u ((1 : F) : F ⧸ U) = 1 := fun u => by
      have := congrArg (fun χ : gr_H U A => (χ : U →* A) u) hc
      exact this
    refine ⟨fun a => c.1 (gr_sec U a) a, Subtype.ext (funext fun f => funext fun a => ?_)⟩
    rw [gr_d_apply]
    symm
    apply eq_mul_inv_of_mul_eq
    set b := f⁻¹ • a
    have hm := gr_mem U f a
    have e1 : f * gr_sec U b = gr_sec U a * ((gr_sec U a)⁻¹ * f * gr_sec U b) := by group
    have e2 := c.2.1 f (gr_sec U b) a
    rw [e1, c.2.1, gr_sec_inv] at e2
    have e3 := h0 ⟨_, hm⟩
    simp only at e3
    rw [e3, mul_one] at e2
    exact e2.symm

theorem gr_card_ker_d (hU : IsOpen (U : Set F)) : Nat.card (gr_d U A hU).ker = Nat.card A := by
  refine Nat.card_congr
    { toFun := fun m => m.1 ((1 : F) : F ⧸ U)
      invFun := fun z => ⟨fun _ => z, by
        rw [MonoidHom.mem_ker]; exact Subtype.ext (funext fun _ => funext fun _ => mul_inv_cancel z)⟩
      left_inv := fun m => ?_
      right_inv := fun z => rfl }
  have hm := m.2
  rw [MonoidHom.mem_ker] at hm
  apply Subtype.ext
  funext a
  have := congrArg (fun c : gr_Z U A => c.1 (gr_sec U a) a) hm
  simp only [gr_d_apply, gr_sec_inv] at this
  exact (mul_inv_eq_one.1 this).symm
end

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
