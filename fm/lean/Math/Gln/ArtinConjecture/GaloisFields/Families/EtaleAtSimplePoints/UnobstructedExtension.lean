import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.OccurringPoints
set_option autoImplicit false
namespace ArtinGaloisProofs.f6_63v
open ArtinGalois.Fam Matrix

section abs
variable {L L' : Type} [Field L] [Field L'] {T H X : Type} {rk : ℕ → ℕ}

def UnobstructedCondition (D : Dat L T H rk) (gen : X → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) L) (β : ℕ) : Prop :=
  ∃ P : FreeAlgebra L X,
    let e : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) L := fun i => FreeAlgebra.lift L (fun s => gen s i) P
    (∀ x ∈ D.GeneralizedEigenvectorCycles β, x ∉ D.B β → e β *ᵥ x ∉ D.B β) ∧ ∀ x ∈ D.GeneralizedEigenvectorCycles (β + 1), e (β + 1) *ᵥ x ∈ D.B (β + 1)

noncomputable def fmap (ι : L →+* L') : FreeAlgebra L X →+* FreeAlgebra L' X := by
  let _ := ι.toAlgebra
  exact (FreeAlgebra.lift L (FreeAlgebra.ι L')).toRingHom

theorem lift_fmap (ι : L →+* L') {n : ℕ} (gen : X → Matrix (Fin n) (Fin n) L) (P : FreeAlgebra L X) :
    FreeAlgebra.lift L' (fun s => (gen s).map ι) (fmap ι P) = (FreeAlgebra.lift L gen P).map ι := by
  let _ := ι.toAlgebra
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    have h1 : fmap ι (algebraMap L (FreeAlgebra L X) r) = algebraMap L' (FreeAlgebra L' X) (ι r) := by
      show (FreeAlgebra.lift L (FreeAlgebra.ι L')) (algebraMap L (FreeAlgebra L X) r) = _
      rw [AlgHom.commutes]; rfl
    rw [h1, AlgHom.commutes, AlgHom.commutes]
    ext a b
    simp [Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  | grade1 s =>
    have h1 : fmap ι (FreeAlgebra.ι L s) = FreeAlgebra.ι L' s := by
      show (FreeAlgebra.lift L (FreeAlgebra.ι L')) (FreeAlgebra.ι L s) = _
      rw [FreeAlgebra.lift_ι_apply]
    rw [h1, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  | mul a b ha hb =>
    rw [map_mul, map_mul, ha, hb, map_mul, Matrix.map_mul]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, Matrix.map_add _ (map_add ι)]

theorem unobstructedCondition_map {ι : L →+* L'} (C : FieldExtensionCoordinates ι) (D : Dat L T H rk) (gen : X → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) L) (β : ℕ)
    (h : UnobstructedCondition D gen β) : UnobstructedCondition (D.map ι) (fun s i => (gen s i).map ι) β := by
  obtain ⟨P, ha, hb⟩ := h
  refine ⟨fmap ι P, ?_, ?_⟩
  · intro x hx hn
    simp only [lift_fmap ι (fun s => gen s β) P]
    intro hm
    have hc := (B_iff C D β _).1 hm
    obtain ⟨j, hj⟩ : ∃ j, C.cv j x ∉ D.B β := by
      by_contra hne
      push Not at hne
      exact hn ((B_iff C D β x).2 hne)
    refine ha _ (coordinateVector_mem_genEigenvectors C D hx j) hj ?_
    have := hc j
    rwa [C.coordinateVector_map_mulVec] at this
  · intro x hx
    simp only [lift_fmap ι (fun s => gen s (β + 1)) P]
    refine (B_iff C D (β + 1) _).2 fun j => ?_
    rw [C.coordinateVector_map_mulVec]
    exact hb _ (coordinateVector_mem_genEigenvectors C D hx j)

theorem unobstructedCondition_cast {rk' : ℕ → ℕ} (h : rk' = rk) (D' : Dat L T H rk') (D : Dat L T H rk)
    (gen' : X → ∀ i, Matrix (Fin (rk' i)) (Fin (rk' i)) L) (gen : X → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) L)
    (hd : ∀ i a b, D'.d i a b = D.d i (Fin.cast (congrFun h _) a) (Fin.cast (congrFun h _) b))
    (ho : ∀ t i a b, D'.op t i a b = D.op t i (Fin.cast (congrFun h _) a) (Fin.cast (congrFun h _) b))
    (he : ∀ t, D'.ev t = D.ev t)
    (hh : ∀ x i a b, D'.hY x i a b = D.hY x i (Fin.cast (congrFun h _) a) (Fin.cast (congrFun h _) b))
    (hg : ∀ s i a b, gen' s i a b = gen s i (Fin.cast (congrFun h _) a) (Fin.cast (congrFun h _) b)) (β : ℕ) :
    UnobstructedCondition D' gen' β ↔ UnobstructedCondition D gen β := by
  subst h
  have : D' = D := by
    cases D'; cases D
    simp only [Dat.mk.injEq]
    refine ⟨funext fun i => ?_, funext fun t => funext fun i => ?_, funext he, funext fun x => funext fun i => ?_⟩
    · ext a b; exact hd i a b
    · ext a b; exact ho t i a b
    · ext a b; exact hh x i a b
  have hg' : gen' = gen := funext fun s => funext fun i => by ext a b; exact hg s i a b
  subst this hg'
  exact Iff.rfl
end abs

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)

noncomputable def operatorGeneratorsAtPoint {L : Type} [Field L] (y : bT D c →+* L) :
    (H ⊕ {g : DworkFamily.St.AbsGaloisRat // GalK D g}) → ∀ i, Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n i)) L :=
  fun s i => Sum.elim (fun h => C.hY y h i) (fun g => C.galoisMatrixAtPoint y g.1 i) s

theorem unobstructed_iff_simple_and_condition {L : Type} [Field L] (y : bT D c →+* L) (β : ℕ) :
    C.IsUnobstructed₂ β y ↔ C.Simple β y ∧ (∀ g, GalK D g → InvAt g y) ∧ UnobstructedCondition (matricesAtPoint C y) (operatorGeneratorsAtPoint C y) β := by
  have e : ∀ i, (fun s : H ⊕ {g : DworkFamily.St.AbsGaloisRat // GalK D g} => operatorGeneratorsAtPoint C y s i) =
      Sum.elim (fun h => C.hY y h i) (fun g => C.galoisMatrixAtPoint y g.1 i) := fun i => funext fun s => by cases s <;> rfl
  unfold Cx.IsUnobstructed₂ UnobstructedCondition
  simp only [e]
  cases β <;> exact Iff.rfl

theorem unobstructed_comp_fieldHom {L L' : Type} [Field L] [Field L'] (ι : L →+* L') (y : bT D c →+* L) (β : ℕ)
    (hC : C.FamilyComplexHypotheses) (h : C.IsUnobstructed₂ β y) : C.IsUnobstructed₂ β (ι.comp y) := by
  obtain ⟨K⟩ := nonempty_fieldExtensionCoordinates ι
  rw [unobstructed_iff_simple_and_condition] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(simple_comp C hC ι y β).2 h1, fun g hg t t' ht => ?_, ?_⟩
  · show ι (y t') = ι (y t); rw [h2 g hg t t' ht]
  · have := unobstructedCondition_map K (matricesAtPoint C y) (operatorGeneratorsAtPoint C y) β h3
    refine (unobstructedCondition_cast (funext fun i => rankAtPoint_comp_eq ι y _) _ _ _ _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ => rfl) (fun _ _ _ _ => rfl) (fun s i a b => ?_) β).2 this
    cases s <;> rfl

end ArtinGaloisProofs.f6_63v
