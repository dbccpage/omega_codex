import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.Statement
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement
open DworkFamily.St (Fld Qb)

def IsPrimeDegreeGaloisStep₂ (A B : Fld) : Prop :=
  ∃ h : A ≤ B, letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    FiniteDimensional A B ∧ IsGalois A B ∧ (Module.finrank A B).Prime

def IsPrimeDegreeGaloisTower : Fld → Fld → Prop := Relation.ReflTransGen IsPrimeDegreeGaloisStep₂

theorem le_of_isPrimeDegreeGaloisTower {A B : Fld} (h : IsPrimeDegreeGaloisTower A B) : A ≤ B := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨hle, -⟩ := hs; exact ih.trans hle

theorem cyc_split (A B : Type) [Field A] [Field B] [Algebra A B] [FiniteDimensional A B] [IsGalois A B]
    [IsCyclic (B ≃ₐ[A] B)] (h1 : Module.finrank A B ≠ 1) : ∃ M : IntermediateField A B,
      IsGalois A M ∧ (Module.finrank A M).Prime ∧ Module.finrank M B < Module.finrank A B := by
  obtain ⟨l, hl, c, hcd⟩ := Nat.exists_prime_and_dvd h1
  let _ : CommGroup (B ≃ₐ[A] B) := IsCyclic.commGroup
  obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := B ≃ₐ[A] B)
  have hord : orderOf g = l * c := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, IsGalois.card_aut_eq_finrank, hcd]
  let H : Subgroup (B ≃ₐ[A] B) := Subgroup.zpowers (g ^ l)
  have hH : Nat.card H = c := by
    rw [Nat.card_zpowers, orderOf_pow' g hl.ne_zero, hord, Nat.gcd_mul_right_left,
      Nat.mul_div_cancel_left c hl.pos]
  have hMB : Module.finrank (IntermediateField.fixedField H) B = c := by
    rw [IntermediateField.finrank_fixedField_eq_card, hH]
  have hc0 : 0 < c := hMB ▸ Module.finrank_pos
  have hAM : Module.finrank A (IntermediateField.fixedField H) = l := by
    have := Module.finrank_mul_finrank A (IntermediateField.fixedField H) B
    rw [hMB, hcd] at this
    exact Nat.eq_of_mul_eq_mul_right hc0 this
  have hn : H.Normal := inferInstance
  exact ⟨IntermediateField.fixedField H, inferInstance, hAM ▸ hl, by
    rw [hMB, hcd]; exact lt_mul_of_one_lt_left hc0 hl.one_lt⟩

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem cyc_refine : ∀ (d : ℕ) (A B : Fld) (h : A ≤ B),
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    FiniteDimensional A B → IsGalois A B → IsCyclic (B ≃ₐ[A] B) → Module.finrank A B = d → IsPrimeDegreeGaloisTower A B := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro A B h
    let _ : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
    intro hf hg hc hd
    by_cases h1 : d = 1
    · subst h1
      have hs := (finrank_eq_one_iff_of_nonzero' (1 : B) one_ne_zero).1 hd
      have hBA : B ≤ A := by
        intro x hx
        obtain ⟨a, ha⟩ := hs ⟨x, hx⟩
        rw [Algebra.smul_def, mul_one] at ha
        have := congrArg Subtype.val ha
        change (a : Qb) = x at this
        exact this ▸ a.2
      rw [le_antisymm h hBA]
      exact Relation.ReflTransGen.refl
    · obtain ⟨M, gAM, pAM, hlt⟩ := cyc_split A B (hd ▸ h1)
      have : IsScalarTower ℚ A B := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by rfl)
      obtain ⟨Mf, hMf⟩ : ∃ Mf : Fld, Mf = IntermediateField.lift (M.restrictScalars ℚ) := ⟨_, rfl⟩
      have memMf : ∀ x : B, (x : Qb) ∈ Mf ↔ x ∈ M := fun x => by
        subst hMf; exact IntermediateField.mem_lift x
      have hMfB : Mf ≤ B := hMf ▸ IntermediateField.lift_le _
      have hAMf : A ≤ Mf := fun x hx => (memMf ⟨x, h hx⟩).2 (M.algebraMap_mem ⟨x, hx⟩)
      let _ : Algebra A Mf := (IntermediateField.inclusion hAMf).toRingHom.toAlgebra
      let _ : Algebra Mf B := (IntermediateField.inclusion hMfB).toRingHom.toAlgebra
      have : IsScalarTower A Mf B := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by rfl)
      let e : M ≃ₐ[A] Mf := AlgEquiv.ofBijective
        ({ toFun := fun x => ⟨((x : B) : Qb), (memMf x.1).2 x.2⟩
           map_one' := by rfl
           map_mul' := fun _ _ => by rfl
           map_zero' := by rfl
           map_add' := fun _ _ => by rfl
           commutes' := fun _ => by rfl } : M →ₐ[A] Mf)
        ⟨fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun z : Mf => (z : Qb)) hxy)),
         fun y => ⟨⟨⟨y.1, hMfB y.2⟩, (memMf ⟨y.1, hMfB y.2⟩).1 y.2⟩, Subtype.ext rfl⟩⟩
      have gM : IsGalois A Mf := IsGalois.of_algEquiv e
      have fM : Module.finrank A Mf = Module.finrank A M := e.toLinearEquiv.finrank_eq.symm
      have dM : FiniteDimensional A Mf := e.toLinearEquiv.finiteDimensional
      have dB : FiniteDimensional Mf B := Module.Finite.of_restrictScalars_finite A Mf B
      have gB : IsGalois Mf B := IsGalois.tower_top_of_isGalois A Mf B
      have cB : IsCyclic (B ≃ₐ[Mf] B) :=
        isCyclic_of_injective
          ({ toFun := fun σ => σ.restrictScalars A
             map_one' := by rfl
             map_mul' := fun _ _ => by rfl } : (B ≃ₐ[Mf] B) →* (B ≃ₐ[A] B))
          (AlgEquiv.restrictScalars_injective A)
      have e1 : Module.finrank A Mf * Module.finrank Mf B = d :=
        hd ▸ Module.finrank_mul_finrank A Mf B
      have p1 : (Module.finrank A Mf).Prime := fM ▸ pAM
      have lt1 : Module.finrank Mf B < d := by
        rw [← e1]; exact lt_mul_of_one_lt_left Module.finrank_pos p1.one_lt
      exact Relation.ReflTransGen.head ⟨hAMf, dM, gM, p1⟩ (ih _ lt1 Mf B hMfB dB gB cB rfl)

theorem tower_refine {K K' : Fld} (h : ArtinGalois.Fam.CycTower K K') : IsPrimeDegreeGaloisTower K K' := by
  obtain ⟨m, Kc, h0, hm, hs⟩ := h
  have : ∀ j : Fin (m + 1), IsPrimeDegreeGaloisTower K (Kc j) := by
    intro j
    induction j using Fin.induction with
    | zero => rw [h0]; exact Relation.ReflTransGen.refl
    | succ j ih =>
      obtain ⟨hle, hf, hg, hc⟩ := hs j
      exact ih.trans (cyc_refine _ _ _ hle hf hg hc rfl)
  exact hm ▸ this _

theorem totCx_of_le {B : ArtinGalois.Fam.Base} {K : Fld} [NumberField K] (h : B.E ≤ K) : IsTotallyComplex K := by
  let _ : Algebra B.E K := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact isTotallyComplex_of_algebra B.E K

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
