import Gln.AnabelianGeometry.SectionConjecture.Statement.ConstantReduction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.UnramifiedSpecialisation
open scoped IntermediateField Classical
open Module

section basic
variable {F F' L L' : Type} [Field F] [Field F'] [Field L] [Field L']

theorem nonunits_comap (W : ValuationSubring L) (i : F →+* L) (x : F) : x ∈ (W.comap i).nonunits ↔ i x ∈ W.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or]

theorem exists_comap (i : F →+* L) (v : ValuationSubring F) : ∃ W : ValuationSubring L, W.comap i = v := by
  obtain ⟨A, hA, hl⟩ := IsLocalRing.exists_factor_valuationRing (i.comp v.subtype)
  refine ⟨A, ?_⟩
  ext x
  refine ⟨fun hx => ?_, fun hx => hA ⟨x, hx⟩⟩
  by_contra h
  have h0 : x ≠ 0 := by rintro rfl; exact h v.zero_mem
  have h1 : x⁻¹ ∈ v := (v.mem_or_inv_mem x).resolve_left h
  have h2 : IsUnit (⟨x⁻¹, h1⟩ : v) := by
    refine hl.map_nonunit _ (IsUnit.of_mul_eq_one ⟨i x, hx⟩ (Subtype.ext ?_))
    simp [h0]
  obtain ⟨y, hy⟩ := h2.exists_right_inv
  have : x⁻¹ * (y : F) = 1 := congrArg Subtype.val hy
  have : (y : F) = x := by field_simp at this; exact this
  exact h (this ▸ y.2)

theorem sends_unique {S : Red L L'} {x : L} {y y' : L'} (h : S.Sends x y) (h' : S.Sends x y') : y = y' :=
  h.2.symm.trans h'.2

theorem sends_zero (S : Red L L') : S.Sends 0 0 := ⟨S.W.zero_mem, map_zero S.r⟩

theorem sends_add {S : Red L L'} {x x' : L} {y y' : L'} (h : S.Sends x y) (h' : S.Sends x' y') : S.Sends (x + x') (y + y') :=
  ⟨S.W.add_mem _ _ h.1 h'.1, by rw [← h.2, ← h'.2, ← map_add]; rfl⟩

theorem sends_sum {S : Red L L'} {ι : Type} (s : Finset ι) (x : ι → L) (y : ι → L') (h : ∀ i, S.Sends (x i) (y i)) :
    S.Sends (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using sends_zero S
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact sends_add (h a) ih

theorem exists_sends {S : Red L L'} (hS : Function.Surjective S.r) (y : L') : ∃ x, S.Sends x y := by
  obtain ⟨x, hx⟩ := hS y
  exact ⟨x, x.2, hx⟩

theorem exists_over {R : Red F F'} (hR : Function.Surjective R.r) (S : Red L L') (i : F →+* L) (h : S.W.comap i = R.W) :
    ∃ j : F' →+* L', S.Over R i j := by
  have hm (x : R.W) : (i.comp R.W.subtype) x ∈ S.W := by
    exact h.ge x.2
  let f : R.W →+* L' := S.r.comp ((i.comp R.W.subtype).codRestrict S.W hm)
  have hk : RingHom.ker R.r ≤ RingHom.ker f := fun x hx => by
    have h1 : x.1 ∈ (S.W.comap i).nonunits := by rw [h]; exact (R.ker x).1 hx
    exact (S.ker _).2 ((nonunits_comap _ _ _).1 h1)
  refine ⟨R.r.liftOfSurjective hR ⟨f, hk⟩, h, ?_⟩
  rintro a b ⟨ha, rfl⟩
  exact ⟨hm ⟨a, ha⟩, (R.r.liftOfRightInverse_comp_apply _ _ ⟨f, hk⟩ ⟨a, ha⟩).symm⟩

def residue (W : ValuationSubring L) : Red L (IsLocalRing.ResidueField W) where
  W := W
  r := IsLocalRing.residue W
  ker x := by rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.coe_mem_nonunits_iff]

def pull (S : Red L L') (i : F →+* L) : Red F L' where
  W := S.W.comap i
  r := S.r.comp ((i.comp (S.W.comap i).subtype).codRestrict S.W fun x => x.2)
  ker x := by rw [nonunits_comap]; exact S.ker _

theorem pull_sends (S : Red L L') (i : F →+* L) (x : F) (y : L') : (pull S i).Sends x y ↔ S.Sends (i x) y := Iff.rfl

theorem over_trans {Ω κ : Type} [Field Ω] [Field κ] {ρ : Red Ω κ} {R : Red F F'} {S : Red L L'} {i : Ω →+* F} {j : κ →+* F'}
    {i' : F →+* L} {j' : F' →+* L'} (h : R.Over ρ i j) (h' : S.Over R i' j') : S.Over ρ (i'.comp i) (j'.comp j) :=
  ⟨by rw [← ValuationSubring.comap_comap, h'.1, h.1], fun a b hab => h'.2 _ _ (h.2 a b hab)⟩

theorem exists_red {κ : Type} [Field κ] [Algebra κ F'] [Algebra F L] {R : Red F F'} (hR : Function.Surjective R.r)
    (W : ValuationSubring L) (h : W.comap (algebraMap F L) = R.W) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra F' L') (_ : Algebra κ L') (_ : IsScalarTower κ F' L') (S : Red L L'),
      S.W = W ∧ Function.Surjective S.r ∧ S.Over R (algebraMap F L) (algebraMap F' L') := by
  obtain ⟨j, hj⟩ := exists_over hR (residue W) (algebraMap F L) h
  let := j.toAlgebra
  let := (j.comp (algebraMap κ F')).toAlgebra
  exact ⟨_, _, j.toAlgebra, (j.comp (algebraMap κ F')).toAlgebra, .of_algebraMap_eq fun _ => rfl, residue W, rfl,
    IsLocalRing.residue_surjective, hj⟩

variable [Algebra F L] [Algebra F' L']

theorem exists_action {R : Red F F'} {S : Red L L'} (hR : Function.Surjective R.r) (hS : Function.Surjective S.r)
    (h : S.Over R (algebraMap F L) (algebraMap F' L')) :
    ∃ φ : stab F S.W →* (L' ≃ₐ[F'] L'), ∀ σ x y, S.Sends x y → S.Sends (σ.1 x) (φ σ y) := by
  have h1 (σ : stab F S.W) : ∃ τ : L' ≃ₐ[F'] L', ∀ x y, S.Sends x y → S.Sends (σ.1 x) (τ y) := by
    obtain ⟨j, hj⟩ := exists_over hS S (σ.1 : L →+* L) (by ext x; exact σ.2 x)
    have hc (b : F') : j (algebraMap F' L' b) = algebraMap F' L' b := by
      obtain ⟨a, ha⟩ := exists_sends hR b
      have h2 := hj.2 _ _ (h.2 a b ha)
      rw [RingHom.coe_coe, AlgEquiv.commutes] at h2
      exact sends_unique h2 (h.2 a b ha)
    have hs : Function.Surjective j := fun y => by
      obtain ⟨x, hx⟩ := exists_sends hS y
      obtain ⟨x, rfl⟩ := σ.1.surjective x
      exact ⟨S.r ⟨x, (σ.2 x).1 hx.1⟩, sends_unique (hj.2 x _ ⟨_, rfl⟩) hx⟩
    exact ⟨.ofBijective ⟨j, hc⟩ ⟨j.injective, hs⟩, hj.2⟩
  choose φ hφ using h1
  refine ⟨MonoidHom.mk' φ fun σ τ => AlgEquiv.ext fun y => ?_, hφ⟩
  obtain ⟨x, hx⟩ := exists_sends hS y
  exact sends_unique (hφ (σ * τ) x y hx) (hφ σ _ _ (hφ τ x y hx))

theorem action_injective [Finite (L ≃ₐ[F] L)] {S : Red L L'} (hn : (Nat.card (L ≃ₐ[F] L) : L') ≠ 0)
    (hsc : ∀ y : L, y ≠ 0 → ∃ (a : F) (y' : L'), y' ≠ 0 ∧ S.Sends (algebraMap F L a * y) y')
    (φ : stab F S.W →* (L' ≃ₐ[F'] L')) (hφ : ∀ σ x y, S.Sends x y → S.Sends (σ.1 x) (φ σ y)) : Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  ext x
  by_contra hx
  obtain ⟨a, y', hy', hy⟩ := hsc (σ.1 x - x) (sub_ne_zero.2 hx)
  have := Fintype.ofFinite φ.ker
  have h1 := sends_sum Finset.univ (fun τ : φ.ker => τ.1.1 (algebraMap F L a * (σ.1 x - x))) (fun _ => y') fun τ => by
    have := hφ τ.1 _ _ hy
    rwa [show φ τ.1 = 1 from τ.2] at this
  have h2 : ∑ τ : φ.ker, τ.1.1 (algebraMap F L a * (σ.1 x - x)) = 0 := by
    simp only [map_mul, AlgEquiv.commutes, map_sub, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [mul_eq_zero, sub_eq_zero]
    exact .inr (Fintype.sum_equiv (Equiv.mulRight (⟨σ, hσ⟩ : φ.ker)) _ _ fun _ => rfl)
  rw [h2] at h1
  have h3 := sends_unique h1 (sends_zero S)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_eq_zero, ← Nat.card_eq_fintype_card] at h3
  obtain ⟨c, hc⟩ := (Subgroup.card_subgroup_dvd_card φ.ker).trans (Subgroup.card_subgroup_dvd_card (stab F S.W))
  exact hn (by rw [hc, Nat.cast_mul, h3.resolve_right hy', zero_mul])

theorem finrank_adjoin (k : Type) [Field k] [Algebra k F] [Algebra k L] [IsScalarTower k F L] (t : F) :
    finrank k⟮algebraMap F L t⟯ L = finrank k⟮t⟯ F * finrank F L := by
  rw [finrank_mul_finrank]
  have h : k⟮t⟯.map (IsScalarTower.toAlgHom k F L) = k⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map]; simp
  rw [← h]
  symm
  exact Algebra.finrank_eq_of_equiv_equiv (k⟮t⟯.equivMap (IsScalarTower.toAlgHom k F L)).toRingEquiv (RingEquiv.refl L) (by ext; rfl)
end basic

section const
variable {Ω κ F F' L L' : Type} [Field Ω] [Field κ] [Field F] [Field F'] [Field L] [Field L'] [Algebra Ω F] [Algebra κ F']
  {ρ : Red Ω κ} {R : Red F F'} {t : F} {t' : F'}

theorem const_transcendental (h : R.Const ρ t t') : Transcendental Ω t := fun ht => by
  obtain ⟨a, rfl⟩ := h.curve.const t ht
  have ha : a ∈ ρ.W := h.above.1 ▸ (h.sends.1 : a ∈ R.W.comap (algebraMap Ω F))
  have := sends_unique h.sends (h.above.2 a _ ⟨ha, rfl⟩)
  exact h.transcendental (this ▸ isAlgebraic_algebraMap _)

variable [Algebra F L] [Algebra Ω L] [IsScalarTower Ω F L] [Algebra F' L'] [Algebra κ L'] [IsScalarTower κ F' L'] {S : Red L L'}

theorem const_over (h : R.Const ρ t t') (hL : IsCurve Ω L) (hS : Function.Surjective S.r)
    (ho : S.Over R (algebraMap F L) (algebraMap F' L')) : S.Const ρ (algebraMap F L t) (algebraMap F' L' t') where
  onto₀ := h.onto₀
  onto := hS
  above := by
    rw [IsScalarTower.algebraMap_eq Ω F L, IsScalarTower.algebraMap_eq κ F' L']
    exact over_trans h.above ho
  curve := hL
  sends := ho.2 _ _ h.sends
  transcendental := (transcendental_algebraMap_iff (algebraMap F' L').injective).2 h.transcendental

omit [Algebra Ω F] [Algebra κ F'] [Algebra Ω L] [IsScalarTower Ω F L] [Algebra κ L'] [IsScalarTower κ F' L'] in
theorem pull_over (hS : Function.Surjective S.r) (ho : S.Over R (algebraMap F L) (algebraMap F' L')) (σ : L ≃ₐ[F] L) :
    Function.Surjective (pull S (σ : L →+* L)).r ∧ (pull S (σ : L →+* L)).Over R (algebraMap F L) (algebraMap F' L') := by
  refine ⟨fun y => ?_, ?_, fun a b hab => ?_⟩
  · obtain ⟨x, hx⟩ := exists_sends hS y
    obtain ⟨x, rfl⟩ := σ.surjective x
    exact ⟨⟨x, hx.1⟩, hx.2⟩
  · rw [← ho.1]
    ext x
    simp [pull]
  · rw [pull_sends, RingHom.coe_coe, AlgEquiv.commutes]
    exact ho.2 a b hab
end const

end SectionsAndComplements.FunctionField₂.UnramifiedSpecialisation
