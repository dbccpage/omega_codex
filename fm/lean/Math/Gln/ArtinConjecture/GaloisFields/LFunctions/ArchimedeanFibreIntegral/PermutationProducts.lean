import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanFibreIntegral.TopPairing
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KernelIntegralOmega
open Equiv

section comb
variable (ι : Type) (q q' : ℕ)

def R : (Unit ⊕ Fin q' ⊕ ι ⊕ Fin q) ≃ (Unit ⊕ Fin q' ⊕ Fin q) ⊕ ι where
  toFun := Sum.elim (fun u => .inl (.inl u)) (Sum.elim (fun i => .inl (.inr (.inl i)))
    (Sum.elim (fun i => .inr i) (fun k => .inl (.inr (.inr k)))))
  invFun := Sum.elim (Sum.elim (fun u => .inl u) (Sum.elim (fun i => .inr (.inl i)) (fun k => .inr (.inr (.inr k)))))
    (fun i => .inr (.inr (.inl i)))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _ | _) | _) <;> rfl

def φ1 : Perm (Unit ⊕ Fin q' ⊕ Fin q) →* Perm (Unit ⊕ Fin q' ⊕ ι ⊕ Fin q) :=
  (R ι q q').symm.permCongrHom.toMonoidHom.comp ((Perm.sumCongrHom _ ι).comp (MonoidHom.inl _ _))

def κ' : Perm (Fin q) →* Perm (ι ⊕ Fin q) := (Perm.sumCongrHom _ _).comp (MonoidHom.inr _ _)

def φ2 : Perm (ι ⊕ Fin q) →* Perm (Unit ⊕ Fin q' ⊕ ι ⊕ Fin q) :=
  (Perm.sumCongrHom _ _).comp ((MonoidHom.inr _ _).comp ((Perm.sumCongrHom _ _).comp (MonoidHom.inr _ _)))

variable {ι q q'}

theorem φ1_apply (a : Perm (Unit ⊕ Fin q' ⊕ Fin q)) (s) :
    φ1 ι q q' a s = (R ι q q').symm (Sum.map a id (R ι q q' s)) := rfl

theorem φ2_apply (b : Perm (ι ⊕ Fin q)) (s : Unit ⊕ Fin q' ⊕ ι ⊕ Fin q) :
    φ2 ι q q' b s = Sum.map id (Sum.map id b) s := rfl

theorem κ'_apply (π : Perm (Fin q)) (w : ι ⊕ Fin q) : κ' ι q π w = Sum.map id π w := rfl

theorem φ1_inj : Function.Injective (φ1 ι q q') := by
  intro a b h
  have h1 := (R ι q q').symm.permCongrHom.injective h
  have h2 := Perm.sumCongrHom_injective h1
  exact (Prod.ext_iff.mp h2).1

theorem perm_extension_apply_inr_inr_inl (a : Perm (Unit ⊕ Fin q' ⊕ Fin q)) (j : ι) :
    φ1 ι q q' a (.inr (.inr (.inl j))) = .inr (.inr (.inl j)) := rfl

end comb

section X
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)
variable {X}

theorem sign_φ1 (a : Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q)) : Perm.sign (φ1 X.ι X.q X.q' a) = Perm.sign a := by
  show Perm.sign (((R X.ι X.q X.q').symm.symm.trans (Perm.sumCongr a 1)).trans (R X.ι X.q X.q').symm) = _
  rw [Perm.sign_symm_trans_trans, Perm.sign_sumCongr, Perm.sign_one, mul_one]

theorem sign_φ2 (b : Perm (X.ι ⊕ Fin X.q)) : Perm.sign (φ2 X.ι X.q X.q' b) = Perm.sign b := by
  show Perm.sign (Perm.sumCongr 1 (Perm.sumCongr 1 b)) = _
  have h := Perm.sign_sumCongr (1 : Perm Unit) (Perm.sumCongr (1 : Perm (Fin X.q')) b)
  have h2 := Perm.sign_sumCongr (1 : Perm (Fin X.q')) b
  rw [Perm.sign_one, one_mul] at h h2
  rw [← h2]
  convert h using 1
  congr
  exact Subsingleton.elim _ _

theorem mem_φ1 (p : Perm (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q)) (hp : ∀ j : X.ι, p (.inr (.inr (.inl j))) = .inr (.inr (.inl j))) :
    ∃ a, φ1 X.ι X.q X.q' a = p := by
  set p' : Perm ((Unit ⊕ Fin X.q' ⊕ Fin X.q) ⊕ X.ι) := (R X.ι X.q X.q').permCongr p with hp'
  have hr : ∀ j, p' (.inr j) = .inr j := fun j => by
    simp only [hp', permCongr_apply]
    exact congrArg (R X.ι X.q X.q') (hp j)
  have hm : Set.MapsTo p' (Set.range Sum.inr) (Set.range Sum.inr) := by
    rintro _ ⟨j, rfl⟩; exact ⟨j, (hr j).symm⟩
  obtain ⟨⟨a, c⟩, hac⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ((Perm.perm_mapsTo_inl_iff_mapsTo_inr p').mpr hm)
  have hc : c = 1 := by
    refine Equiv.ext fun j => ?_
    have := hr j
    rw [← hac] at this
    simpa using this
  subst hc
  refine ⟨a, ?_⟩
  ext s
  rw [φ1_apply]
  have : Sum.map a id (R X.ι X.q X.q' s) = p' (R X.ι X.q X.q' s) := by
    rw [← hac]; rfl
  rw [this, hp', permCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem good_fact (g : Perm (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q)) (h0 : (R X.ι X.q X.q' (g (.inl ()))).isLeft)
    (h1 : ∀ i, (R X.ι X.q X.q' (g (.inr (.inl i)))).isLeft) : ∃ a b, g = φ1 X.ι X.q X.q' a * φ2 X.ι X.q X.q' b := by
  let f : X.ι → X.ι ⊕ Fin X.q := fun j => match g⁻¹ (.inr (.inr (.inl j))) with
    | .inr (.inr w) => w
    | _ => .inl j
  have hf : ∀ j, g (.inr (.inr (f j))) = .inr (.inr (.inl j)) := by
    intro j
    have hg : g (g⁻¹ (.inr (.inr (.inl j)))) = .inr (.inr (.inl j)) := by simp
    simp only [f]
    generalize g⁻¹ (.inr (.inr (.inl j))) = s at hg
    rcases s with u | i | w
    · exfalso; have := h0; rw [show (() : Unit) = u from rfl, hg] at this; simp [R] at this
    · exfalso; have := h1 i; rw [hg] at this; simp [R] at this
    · exact hg
  have hfi : Function.Injective f := by
    intro j j' h
    have := hf j
    rw [h, hf j'] at this
    simpa using this.symm
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair f Sum.inl hfi Sum.inl_injective
  obtain ⟨a, ha⟩ := mem_φ1 (g * φ2 X.ι X.q X.q' σ⁻¹) fun j => by
    rw [Perm.mul_apply, φ2_apply]
    have : σ⁻¹ (.inl j) = f j := by rw [← hσ j]; simp
    simp only [Sum.map_inr, Sum.map_inl, id]
    rw [this, hf j]
  refine ⟨a, σ, ?_⟩
  rw [ha, map_inv, inv_mul_cancel_right]

theorem card_I : (Finset.univ.filter fun p : Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q) × Perm (X.ι ⊕ Fin X.q) =>
    φ1 X.ι X.q X.q' p.1 * φ2 X.ι X.q X.q' p.2 = 1).card = X.q.factorial := by
  let κ : Perm (Fin X.q) → Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q) := fun π => Perm.sumCongr 1 (Perm.sumCongr 1 π)
  have hκ : ∀ π, φ1 X.ι X.q X.q' (κ π) = φ2 X.ι X.q X.q' (κ' X.ι X.q π) := fun π => by
    ext s; rcases s with _ | _ | _ | _ <;> rfl
  have hS : (Finset.univ.filter fun p : Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q) × Perm (X.ι ⊕ Fin X.q) =>
      φ1 X.ι X.q X.q' p.1 * φ2 X.ι X.q X.q' p.2 = 1) = Finset.univ.image fun π => (κ π, κ' X.ι X.q π⁻¹) := by
    ext ⟨c, d⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      have h2 : φ1 X.ι X.q X.q' c = φ2 X.ι X.q X.q' d⁻¹ := by rw [map_inv]; exact eq_inv_of_mul_eq_one_left h
      have hfix : ∀ j, (d⁻¹ : Perm (X.ι ⊕ Fin X.q)) (.inl j) = .inl j := fun j => by
        have := congrArg (fun p : Perm _ => p (.inr (.inr (.inl j)))) h2
        simp only [perm_extension_apply_inr_inr_inl, φ2_apply, Sum.map_inr] at this
        exact (Sum.inr_injective (Sum.inr_injective this)).symm
      have hm : Set.MapsTo ⇑(d⁻¹ : Perm (X.ι ⊕ Fin X.q)) (Set.range Sum.inl) (Set.range Sum.inl) := by
        rintro _ ⟨j, rfl⟩; exact ⟨j, (hfix j).symm⟩
      obtain ⟨⟨e, π⟩, hep⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
      have he : e = 1 := by
        refine Equiv.ext fun j => ?_; have := hfix j; rw [← hep] at this; simpa using this
      subst he
      have hd : d⁻¹ = κ' X.ι X.q π := hep.symm
      refine ⟨π, φ1_inj (ι := X.ι) (q := X.q) (q' := X.q') ?_, ?_⟩
      · rw [hκ, h2, hd]
      · rw [map_inv, ← hd, inv_inv]
    · rintro ⟨π, rfl, rfl⟩
      rw [hκ, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  rw [hS, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  intro π π' h
  have := congrArg Prod.snd h
  simp only at this
  have h3 := Perm.sumCongrHom_injective this
  exact inv_injective (Prod.ext_iff.mp h3).2

theorem sum_prod (F : Perm (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q) → ℂ)
    (hF : ∀ g, F g ≠ 0 → ∃ a b, g = φ1 X.ι X.q X.q' a * φ2 X.ι X.q X.q' b) :
    ∑ a, ∑ b, F (φ1 X.ι X.q X.q' a * φ2 X.ι X.q X.q' b) = (X.q.factorial : ℂ) * ∑ g, F g := by
  rw [← card_I (X := X)]
  rw [← Finset.sum_product' (f := fun a b => F (φ1 X.ι X.q X.q' a * φ2 X.ι X.q X.q' b)), Finset.univ_product_univ]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (_ × _)) (fun p => φ1 X.ι X.q X.q' p.1 * φ2 X.ι X.q X.q' p.2)
    (fun p => F (φ1 X.ι X.q X.q' p.1 * φ2 X.ι X.q X.q' p.2)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h1 : ∑ p ∈ Finset.univ.filter (fun p : _ × _ => φ1 X.ι X.q X.q' p.1 * φ2 X.ι X.q X.q' p.2 = g), F (φ1 X.ι X.q X.q' p.1 * φ2 X.ι X.q X.q' p.2) =
      ((Finset.univ.filter fun p : _ × _ => φ1 X.ι X.q X.q' p.1 * φ2 X.ι X.q X.q' p.2 = g).card : ℂ) * F g := by
    rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2], Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  by_cases h0 : F g = 0
  · simp [h0]
  obtain ⟨a, b, rfl⟩ := hF g h0
  congr 2
  refine Finset.card_bij' (fun p _ => (a⁻¹ * p.1, p.2 * b⁻¹)) (fun p _ => (a * p.1, p.2 * b)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [map_mul, map_mul, map_inv, map_inv]
    calc (φ1 X.ι X.q X.q' a)⁻¹ * φ1 X.ι X.q X.q' p.1 * (φ2 X.ι X.q X.q' p.2 * (φ2 X.ι X.q X.q' b)⁻¹)
        = (φ1 X.ι X.q X.q' a)⁻¹ * (φ1 X.ι X.q X.q' p.1 * φ2 X.ι X.q X.q' p.2) * (φ2 X.ι X.q X.q' b)⁻¹ := by group
      _ = 1 := by rw [hp]; group
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [map_mul, map_mul]
    calc φ1 X.ι X.q X.q' a * φ1 X.ι X.q X.q' p.1 * (φ2 X.ι X.q X.q' p.2 * φ2 X.ι X.q X.q' b)
        = φ1 X.ι X.q X.q' a * (φ1 X.ι X.q X.q' p.1 * φ2 X.ι X.q X.q' p.2) * φ2 X.ι X.q X.q' b := by group
      _ = φ1 X.ι X.q X.q' a * φ2 X.ι X.q X.q' b := by rw [hp]; group
  · intro p _; simp
  · intro p _; simp

end X
end ArtinGaloisProofs.KernelIntegralOmega
