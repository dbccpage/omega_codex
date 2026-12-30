import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.InducedTraces
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF
open scoped Topology
noncomputable section
namespace ArtinGaloisProofs.deg1

theorem frob_tr {A B : Type} [CommRing A] [CommRing B] (b : A ≃+* B) (σ : A → A) (σ' : B → B)
    (hc : ∀ z, σ' (b z) = b (σ z)) (q : ℕ)
    (h : ∀ (ζ : A) (m : ℕ), 0 < m → ζ ^ q ^ m = ζ → σ ζ = ζ ^ q) :
    ∀ (ζ : B) (m : ℕ), 0 < m → ζ ^ q ^ m = ζ → σ' ζ = ζ ^ q := by
  intro ζ m hm hζ
  have h1 : (b.symm ζ) ^ q ^ m = b.symm ζ := by rw [← map_pow, hζ]
  have h2 := h _ m hm h1
  calc σ' ζ = σ' (b (b.symm ζ)) := by rw [RingEquiv.apply_symm_apply]
    _ = b (σ (b.symm ζ)) := hc _
    _ = ζ ^ q := by rw [h2, map_pow, RingEquiv.apply_symm_apply]

variable {x y : LF} (e : Ext x y) (hs : Function.Surjective e.f)

def cj (σ : x.Kb ≃ₐ[x.K] x.Kb) : y.Kb ≃ₐ[y.K] y.Kb where
  toRingEquiv := (e.b.symm.trans σ.toRingEquiv).trans e.b
  commutes' := by
    intro c
    obtain ⟨a, rfl⟩ := hs c
    show e.b (σ (e.b.symm (algebraMap y.K y.Kb (e.f a)))) = _
    rw [← e.comm, RingEquiv.symm_apply_apply, σ.commutes]

theorem galoisConj_apply₄ (σ : x.Kb ≃ₐ[x.K] x.Kb) (z : x.Kb) : cj e hs σ (e.b z) = e.b (σ z) := by
  show e.b (σ (e.b.symm (e.b z))) = _
  rw [RingEquiv.symm_apply_apply]

theorem algEquiv_ext_image {σ τ : y.Kb ≃ₐ[y.K] y.Kb} (h : ∀ z, σ (e.b z) = τ (e.b z)) : σ = τ :=
  AlgEquiv.ext fun u => by rw [← RingEquiv.apply_symm_apply e.b u]; exact h _

def cjH : (x.Kb ≃ₐ[x.K] x.Kb) →* (y.Kb ≃ₐ[y.K] y.Kb) where
  toFun := cj e hs
  map_one' := algEquiv_ext_image e fun z => by rw [galoisConj_apply₄]; rfl
  map_mul' := fun σ τ => algEquiv_ext_image e fun z => by
    rw [galoisConj_apply₄, AlgEquiv.mul_apply, AlgEquiv.mul_apply, galoisConj_apply₄, galoisConj_apply₄]

theorem galoisConjHom_apply₂ (σ : x.Kb ≃ₐ[x.K] x.Kb) (z : x.Kb) : cjH e hs σ (e.b z) = e.b (σ z) := galoisConj_apply₄ e hs σ z

theorem continuous_galoisConjHom₂ : Continuous (cjH e hs) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one, Filter.tendsto_def]
  intro s hs1
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff y.K y.Kb s).1 hs1
  let B := Module.finBasis y.K E
  let M : IntermediateField x.K x.Kb := IntermediateField.adjoin x.K (Set.range fun i => e.b.symm (B i : y.Kb))
  have : Finite (Set.range fun i => e.b.symm (B i : y.Kb)) := Set.finite_range _
  have : FiniteDimensional x.K M :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  refine (krullTopology_mem_nhds_one_iff x.K x.Kb _).2 ⟨M, inferInstance, fun σ hσ => hEs ?_⟩
  have hfix : ∀ i, cjH e hs σ (B i : y.Kb) = B i := fun i => by
    have hm : e.b.symm (B i : y.Kb) ∈ M := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    have h1 : σ (e.b.symm (B i : y.Kb)) = e.b.symm (B i : y.Kb) :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ hm
    conv_lhs => rw [← RingEquiv.apply_symm_apply e.b (B i : y.Kb)]
    rw [galoisConjHom_apply₂, h1, RingEquiv.apply_symm_apply]
  have hL : ((cjH e hs σ).toLinearMap.comp E.val.toLinearMap) = E.val.toLinearMap :=
    B.ext fun i => hfix i
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => ?_
  exact LinearMap.congr_fun hL ⟨a, ha⟩


def cr (σ : y.Kb ≃ₐ[y.K] y.Kb) : x.Kb ≃ₐ[x.K] x.Kb where
  toRingEquiv := (e.b.trans σ.toRingEquiv).trans e.b.symm
  commutes' := by
    intro c
    show e.b.symm (σ (e.b (algebraMap x.K x.Kb c))) = _
    rw [e.comm, σ.commutes, ← e.comm, RingEquiv.symm_apply_apply]

theorem cr_apply_symm (σ : y.Kb ≃ₐ[y.K] y.Kb) (z : y.Kb) : cr e σ (e.b.symm z) = e.b.symm (σ z) := by
  show e.b.symm (σ (e.b (e.b.symm z))) = _
  rw [RingEquiv.apply_symm_apply]

theorem algEquiv_ext_symm_image {σ τ : x.Kb ≃ₐ[x.K] x.Kb} (h : ∀ z, σ (e.b.symm z) = τ (e.b.symm z)) : σ = τ :=
  AlgEquiv.ext fun u => by rw [← RingEquiv.symm_apply_apply e.b u]; exact h _

def crH : (y.Kb ≃ₐ[y.K] y.Kb) →* (x.Kb ≃ₐ[x.K] x.Kb) where
  toFun := cr e
  map_one' := algEquiv_ext_symm_image e fun z => by rw [cr_apply_symm]; rfl
  map_mul' := fun σ τ => algEquiv_ext_symm_image e fun z => by
    rw [cr_apply_symm, AlgEquiv.mul_apply, AlgEquiv.mul_apply, cr_apply_symm, cr_apply_symm]

theorem W_le' (hq : x.q = y.q) : y.W ≤ x.W.comap (MonoidHom.prodMap (crH e) (MonoidHom.id (Multiplicative ℤ))) := by
  show Subgroup.closure _ ≤ _
  rw [Subgroup.closure_le]
  rintro ⟨σ, d⟩ ⟨h1, h2⟩
  apply Subgroup.subset_closure
  refine ⟨h1, ?_⟩
  rw [hq]
  exact frob_tr e.b.symm σ (crH e σ) (fun z => cr_apply_symm e σ z) y.q h2

theorem cjH_cr_eq_self (σ : y.Kb ≃ₐ[y.K] y.Kb) : cjH e hs (cr e σ) = σ := algEquiv_ext_image e fun z => by
  rw [galoisConjHom_apply₂]
  conv_lhs => rw [← RingEquiv.symm_apply_apply e.b z]
  rw [cr_apply_symm, RingEquiv.apply_symm_apply]

def Φ : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ →* (y.Kb ≃ₐ[y.K] y.Kb) × Multiplicative ℤ :=
  MonoidHom.prodMap (cjH e hs) (MonoidHom.id _)

theorem W_le (hq : x.q = y.q) : x.W ≤ y.W.comap (Φ e hs) := by
  show Subgroup.closure _ ≤ _
  rw [Subgroup.closure_le]
  rintro ⟨σ, d⟩ ⟨h1, h2⟩
  apply Subgroup.subset_closure
  refine ⟨h1, ?_⟩
  rw [← hq]
  exact frob_tr e.b σ (cjH e hs σ) (fun z => galoisConjHom_apply₂ e hs σ z) x.q h2

def φ (hq : x.q = y.q) : x.W →* y.W :=
  ((Φ e hs).comp x.W.subtype).codRestrict y.W fun w => W_le e hs hq w.2

theorem φ_fst (hq : x.q = y.q) (w : x.W) : (φ e hs hq w).1.1 = cjH e hs w.1.1 := rfl

theorem deg_φ (hq : x.q = y.q) (w : x.W) : deg (φ e hs hq w) = deg w := rfl

theorem im_φ (hq : x.q = y.q) (w : x.W) : e.Im (φ e hs hq w) w := fun z => (galoisConjHom_apply₂ e hs _ z).symm

theorem φ_cont (hq : x.q = y.q) : Continuous (φ e hs hq) := by
  have hv : (Subtype.val ∘ (φ e hs hq) : x.W → _) = fun w => (cjH e hs w.1.1, w.1.2) := rfl
  have hc : Continuous fun w : x.W => (cjH e hs w.1.1, w.1.2) :=
    ((continuous_galoisConjHom₂ e hs).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  rw [← hv] at hc
  exact continuous_induced_rng.2 hc

theorem φ_surj (hq : x.q = y.q) : Function.Surjective (φ e hs hq) := by
  intro w'
  have hw : ((cr e w'.1.1, w'.1.2) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) ∈ x.W :=
    W_le' e hq w'.2
  refine ⟨⟨_, hw⟩, Subtype.ext (Prod.ext (cjH_cr_eq_self e hs _) rfl)⟩

theorem φ_uniq (hq : x.q = y.q) {w' : y.W} {w : x.W} (h : e.Im w' w) : w' = φ e hs hq w := by
  have hd := ArtinGaloisProofs.SmallnessUnderOperations.deg_im e (f := 1) (by rw [pow_one, hq]) h
  refine Subtype.ext (Prod.ext (algEquiv_ext_image e fun z => ?_) ?_)
  · rw [← h z, φ_fst, galoisConjHom_apply₂]
  · apply Multiplicative.toAdd.injective
    have : deg w' = deg w := by rw [hd, Nat.cast_one, one_mul]
    exact this

end ArtinGaloisProofs.deg1
