import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
open scoped Classical
open CategoryTheory ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.BracketOperatorPositive
variable {B : Base} (D : Datum B)
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem fn_comp {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} (ψ ψ' : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ))
    (f : Fu D U ρ) : Rep.fn D (ψ ≫ ψ') f = Rep.fn D ψ' (Rep.fn D ψ f) := rfl

theorem doubleCosetOperator_comp_apply_eq_sum_sum {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t t' : FiniteAdelicGL₁₁ D} {mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M}
    {ψ ψ' : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)} {Rs Rs' : Finset (FiniteAdelicGL₁₁ D)}
    (h : IsDoubleCosetOperator D U ρ t mact ψ) (h' : IsDoubleCosetOperator D U ρ t' mact ψ') (hR : IsReps D U t Rs) (hR' : IsReps D U t' Rs')
    (f : Fu D U ρ) (g : FiniteAdelicGL₁₁ D) :
    (Rep.fn D (ψ ≫ ψ') f).1 g = ∑ y ∈ Rs', ∑ x ∈ Rs, mact y (mact x (f.1 (g * y * x))) := by
  rw [fn_comp, h' Rs' hR' _ g]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h Rs hR f (g * y), map_sum]

theorem hom_ext_fn {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {ψ ψ' : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)}
    (h : ∀ f, Rep.fn D ψ f = Rep.fn D ψ' f) : ψ = ψ' := by
  first
  | exact Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext h))
  | exact Rep.hom_ext (LinearMap.ext h)
  | (ext f x; exact congrFun (congrArg Subtype.val (h f)) x)

theorem doubleCosetOperator_comm_of_bijection {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t t' : FiniteAdelicGL₁₁ D} {mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M}
    {ψ ψ' : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)} {Rs Rs' : Finset (FiniteAdelicGL₁₁ D)}
    (h : IsDoubleCosetOperator D U ρ t mact ψ) (h' : IsDoubleCosetOperator D U ρ t' mact ψ') (hR : IsReps D U t Rs) (hR' : IsReps D U t' Rs')
    (hmul : ∀ y ∈ Rs', ∀ x ∈ Rs, ∀ m, mact y (mact x m) = mact (y * x) m)
    (hmul' : ∀ x ∈ Rs, ∀ y ∈ Rs', ∀ m, mact x (mact y m) = mact (x * y) m)
    (hcomp : ∀ x ∈ Rs, ∀ y ∈ Rs', ∀ (u : U) m, mact (x * y * u) (ρ u⁻¹ m) = mact (x * y) m)
    (i : FiniteAdelicGL₁₁ D × FiniteAdelicGL₁₁ D → FiniteAdelicGL₁₁ D × FiniteAdelicGL₁₁ D)
    (hi : ∀ p ∈ Rs' ×ˢ Rs, i p ∈ Rs ×ˢ Rs')
    (hinj : ∀ p ∈ Rs' ×ˢ Rs, ∀ q ∈ Rs' ×ˢ Rs, i p = i q → p = q)
    (hsurj : ∀ q ∈ Rs ×ˢ Rs', ∃ p ∈ Rs' ×ˢ Rs, i p = q)
    (hu : ∀ p ∈ Rs' ×ˢ Rs, ∃ u : U, p.1 * p.2 = (i p).1 * (i p).2 * u) :
    ψ ≫ ψ' = ψ' ≫ ψ := by
  refine hom_ext_fn D fun f => Subtype.ext (funext fun g => ?_)
  show (Rep.fn D (ψ ≫ ψ') f).1 g = (Rep.fn D (ψ' ≫ ψ) f).1 g
  rw [doubleCosetOperator_comp_apply_eq_sum_sum D h h' hR hR' f g, doubleCosetOperator_comp_apply_eq_sum_sum D h' h hR' hR f g, ← Finset.sum_product' Rs' Rs (fun y x => mact y (mact x (f.1 (g * y * x)))),
    ← Finset.sum_product' Rs Rs' (fun x y => mact x (mact y (f.1 (g * x * y))))]
  refine Finset.sum_bij (fun p _ => i p) hi hinj (fun q hq => by obtain ⟨p, hp, hpq⟩ := hsurj q hq; exact ⟨p, hp, hpq⟩) ?_
  intro p hp
  obtain ⟨u, hpu⟩ := hu p hp
  have hp' := hi p hp
  rw [Finset.mem_product] at hp hp'
  show mact p.1 (mact p.2 (f.1 (g * p.1 * p.2))) = mact (i p).1 (mact (i p).2 (f.1 (g * (i p).1 * (i p).2)))
  rw [hmul _ hp.1 _ hp.2, hmul' _ hp'.1 _ hp'.2, mul_assoc g p.1, hpu, ← mul_assoc, ← mul_assoc, f.2 u,
    hcomp _ hp'.1 _ hp'.2, mul_assoc]

theorem fiber_const {α Q : Type} [DecidableEq Q] (s : Finset α) (π : α → Q) (F : α → M) (c : Q) (v : M)
    (hv : ∀ a ∈ s, π a = c → F a = v) : ∑ a ∈ s with π a = c, F a = (s.filter fun a => π a = c).card • v := by
  rw [Finset.sum_congr rfl (fun a ha => hv a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2), Finset.sum_const]

theorem comm_count {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t t' : FiniteAdelicGL₁₁ D} {mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M}
    {ψ ψ' : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)} {Rs Rs' : Finset (FiniteAdelicGL₁₁ D)}
    (h : IsDoubleCosetOperator D U ρ t mact ψ) (h' : IsDoubleCosetOperator D U ρ t' mact ψ') (hR : IsReps D U t Rs) (hR' : IsReps D U t' Rs')
    (hmul : ∀ y ∈ Rs', ∀ x ∈ Rs, ∀ m, mact y (mact x m) = mact (y * x) m)
    (hmul' : ∀ x ∈ Rs, ∀ y ∈ Rs', ∀ m, mact x (mact y m) = mact (x * y) m)
    (hcomp : ∀ x ∈ Rs, ∀ y ∈ Rs', ∀ (u : U) m, mact (x * y * u) (ρ u⁻¹ m) = mact (x * y) m)
    (hcnt : ∀ g : FiniteAdelicGL₁₁ D, ((Rs ×ˢ Rs').filter fun q => (q.1 * q.2)⁻¹ * g ∈ U).card =
      ((Rs' ×ˢ Rs).filter fun q => (q.1 * q.2)⁻¹ * g ∈ U).card) :
    ψ ≫ ψ' = ψ' ≫ ψ := by
  refine hom_ext_fn D fun f => Subtype.ext (funext fun g => ?_)
  show (Rep.fn D (ψ ≫ ψ') f).1 g = (Rep.fn D (ψ' ≫ ψ) f).1 g
  rw [doubleCosetOperator_comp_apply_eq_sum_sum D h h' hR hR' f g, doubleCosetOperator_comp_apply_eq_sum_sum D h' h hR' hR f g,
    ← Finset.sum_product' Rs' Rs (fun y x => mact y (mact x (f.1 (g * y * x)))),
    ← Finset.sum_product' Rs Rs' (fun x y => mact x (mact y (f.1 (g * x * y))))]
  set F : FiniteAdelicGL₁₁ D → M := fun z => mact z (f.1 (g * z)) with hF
  have e1 : ∀ p ∈ Rs' ×ˢ Rs, mact p.1 (mact p.2 (f.1 (g * p.1 * p.2))) = F (p.1 * p.2) := by
    intro p hp; rw [Finset.mem_product] at hp; rw [hmul _ hp.1 _ hp.2, hF, mul_assoc]
  have e2 : ∀ p ∈ Rs ×ˢ Rs', mact p.1 (mact p.2 (f.1 (g * p.1 * p.2))) = F (p.1 * p.2) := by
    intro p hp; rw [Finset.mem_product] at hp; rw [hmul' _ hp.1 _ hp.2, hF, mul_assoc]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  have hc : ∀ p ∈ Rs ×ˢ Rs', ∀ z : FiniteAdelicGL₁₁ D, (p.1 * p.2)⁻¹ * z ∈ U → F z = F (p.1 * p.2) := by
    intro p hp z hz
    rw [Finset.mem_product] at hp
    have hzz : z = p.1 * p.2 * ((⟨_, hz⟩ : U) : FiniteAdelicGL₁₁ D) := by simp only; group
    rw [hF]; dsimp only
    rw [hzz, ← mul_assoc g, f.2 ⟨_, hz⟩, hcomp _ hp.1 _ hp.2]
  let π : FiniteAdelicGL₁₁ D × FiniteAdelicGL₁₁ D → FiniteAdelicGL₁₁ D ⧸ U := fun p => QuotientGroup.mk (p.1 * p.2)
  let T : Finset (FiniteAdelicGL₁₁ D ⧸ U) := (Rs' ×ˢ Rs).image π ∪ (Rs ×ˢ Rs').image π
  rw [← Finset.sum_fiberwise_of_maps_to (s := Rs' ×ˢ Rs) (t := T) (g := π)
      (fun p hp => Finset.mem_union_left _ (Finset.mem_image_of_mem π hp)),
    ← Finset.sum_fiberwise_of_maps_to (s := Rs ×ˢ Rs') (t := T) (g := π)
      (fun p hp => Finset.mem_union_right _ (Finset.mem_image_of_mem π hp))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcard : ((Rs' ×ˢ Rs).filter fun p => π p = c).card = ((Rs ×ˢ Rs').filter fun p => π p = c).card := by
    have := hcnt c.out
    have key : ∀ p : FiniteAdelicGL₁₁ D × FiniteAdelicGL₁₁ D, (π p = c ↔ (p.1 * p.2)⁻¹ * c.out ∈ U) := by
      intro p
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      exact QuotientGroup.eq
    simp only [key]; exact this.symm
  by_cases hne : ∃ p ∈ Rs ×ˢ Rs', π p = c
  · obtain ⟨p0, hp0, hpc⟩ := hne
    have hv : ∀ p ∈ Rs ×ˢ Rs', π p = c → F (p.1 * p.2) = F (p0.1 * p0.2) := by
      intro p _ hp
      apply hc p0 hp0
      exact QuotientGroup.eq.1 (hpc.trans hp.symm)
    have hv' : ∀ p ∈ Rs' ×ˢ Rs, π p = c → F (p.1 * p.2) = F (p0.1 * p0.2) := by
      intro p _ hp
      apply hc p0 hp0
      exact QuotientGroup.eq.1 (hpc.trans hp.symm)
    rw [fiber_const _ π _ c _ hv', fiber_const _ π _ c _ hv, hcard]
  · push Not at hne
    have h0 : ((Rs ×ˢ Rs').filter fun p => π p = c) = ∅ := Finset.filter_eq_empty_iff.2 fun p hp => hne p hp
    have h0' : ((Rs' ×ˢ Rs).filter fun p => π p = c) = ∅ := by
      rw [← Finset.card_eq_zero, hcard, h0, Finset.card_empty]
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [Finset.filter_eq_empty_iff] at h0 h0'
    rw [Finset.sum_eq_zero (fun p hp => if_neg (h0' hp)), Finset.sum_eq_zero (fun p hp => if_neg (h0 hp))]

end ArtinGaloisProofs.BracketOperatorPositive
