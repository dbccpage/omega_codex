import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.SimplicityInvariance
import Gln.ArtinConjecture.GaloisFields.Families.OccurrenceLocus.Main
set_option autoImplicit false
namespace ArtinGaloisProofs.f6_63v
open ArtinGalois.Fam Matrix

section cast
variable {L : Type} [Field L] {T H : Type}

theorem dat_cast {rk rk' : ℕ → ℕ} (h : rk' = rk) (D' : Dat L T H rk') (D : Dat L T H rk)
    (hd : ∀ i a b, D'.d i a b = D.d i (Fin.cast (congrFun h _) a) (Fin.cast (congrFun h _) b))
    (ho : ∀ t i a b, D'.op t i a b = D.op t i (Fin.cast (congrFun h _) a) (Fin.cast (congrFun h _) b))
    (he : ∀ t, D'.ev t = D.ev t)
    (hh : ∀ x i a b, D'.hY x i a b = D.hY x i (Fin.cast (congrFun h _) a) (Fin.cast (congrFun h _) b)) :
    (∀ i, D'.EigensystemOccursInDegree i ↔ D.EigensystemOccursInDegree i) ∧ (∀ β, D'.Simple β ↔ D.Simple β) ∧ (∀ i, D'.Pres i ↔ D.Pres i) := by
  subst h
  have : D' = D := by
    cases D'; cases D
    simp only [Dat.mk.injEq]
    refine ⟨funext fun i => ?_, funext fun t => funext fun i => ?_, funext he, funext fun x => funext fun i => ?_⟩
    · ext a b; exact hd i a b
    · ext a b; exact ho t i a b
    · ext a b; exact hh x i a b
  subst this
  exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
end cast

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)

noncomputable def matricesAtPoint {L : Type} [Field L] (y : bT D c →+* L) : Dat L (bT D c) H (fun i => rankAtPoint y fun n => C.rk n i) where
  d i := matrixFamilyAtPoint y fun n => C.d n i
  op t i := matrixFamilyAtPoint y fun n => C.opT n (t.at n) i
  ev := y
  hY h i := C.hY y h i

theorem occurs_iff_matricesAtPoint {L : Type} [Field L] (y : bT D c →+* L) (i : ℕ) : C.OccursInDegree i y ↔ (matricesAtPoint C y).EigensystemOccursInDegree i := by
  cases i <;> exact Iff.rfl

theorem simple_iff {L : Type} [Field L] (y : bT D c →+* L) (β : ℕ) : C.Simple β y ↔ (matricesAtPoint C y).Simple β := by
  cases β <;> exact Iff.rfl

theorem find_congr {P Q : ℕ → Prop} (h : P = Q) (i1 : DecidablePred P) (i2 : DecidablePred Q)
    (j1 : Decidable (∃ r, P r)) (j2 : Decidable (∃ r, Q r)) :
    @dite _ (∃ r, P r) j1 (fun h => @Nat.find P i1 h) (fun _ => 0) =
      @dite _ (∃ r, Q r) j2 (fun h => @Nat.find Q i2 h) (fun _ => 0) := by
  subst h
  obtain rfl := Subsingleton.elim i1 i2
  obtain rfl := Subsingleton.elim j1 j2
  rfl

theorem rankAtPoint_comp_eq {L L' : Type} [Field L] [Field L'] (ι : L →+* L') (y : bT D c →+* L) (rk : ℕ → ℕ) :
    rankAtPoint (ι.comp y) rk = rankAtPoint y rk := by
  unfold rankAtPoint
  refine find_congr (funext fun r => propext ⟨fun h => ι.injective ?_, fun h => ?_⟩) _ _ _ _
  · simpa using h
  · simp [h]

theorem matricesAtPoint_comp {L L' : Type} [Field L] [Field L'] (ι : L →+* L') (y : bT D c →+* L) :
    (∀ i, (matricesAtPoint C (ι.comp y)).EigensystemOccursInDegree i ↔ ((matricesAtPoint C y).map ι).EigensystemOccursInDegree i) ∧
    (∀ β, (matricesAtPoint C (ι.comp y)).Simple β ↔ ((matricesAtPoint C y).map ι).Simple β) ∧
    (∀ i, (matricesAtPoint C (ι.comp y)).Pres i ↔ ((matricesAtPoint C y).map ι).Pres i) :=
  dat_cast (funext fun i => rankAtPoint_comp_eq ι y _) _ _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => rfl)

theorem occurs_comp_iff_occurs {L L' : Type} [Field L] [Field L'] (ι : L →+* L') (y : bT D c →+* L) (i : ℕ) :
    C.OccursInDegree i (ι.comp y) ↔ C.OccursInDegree i y := by
  obtain ⟨K⟩ := nonempty_fieldExtensionCoordinates ι
  rw [occurs_iff_matricesAtPoint, occurs_iff_matricesAtPoint, (matricesAtPoint_comp C ι y).1, occurs_map_iff_occurs K]

theorem pres {R : ℕ → ℕ} (hR : ∀ n i, C.rk n i ≤ R i) {L : Type} [Field L] (y : bT D c →+* L) (i : ℕ) :
    (matricesAtPoint C y).Pres i := by
  intro t x hx
  cases i with
  | zero =>
    simp only [Dat.B, Submodule.mem_bot] at hx ⊢
    rw [hx, Matrix.mulVec_zero]
  | succ j =>
    obtain ⟨w, rfl⟩ := hx
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ⟨w, rfl⟩)
    refine ⟨(matrixFamilyAtPoint y fun n => C.opT n (t.at n) j) *ᵥ w, ?_⟩
    show (matrixFamilyAtPoint y fun n => C.d n j) *ᵥ ((matrixFamilyAtPoint y fun n => C.opT n (t.at n) j) *ᵥ w) =
      (matrixFamilyAtPoint y fun n => C.opT n (t.at n) (j + 1)) *ᵥ ((matrixFamilyAtPoint y fun n => C.d n j) *ᵥ w)
    refine ArtinGaloisProofs.f6_61.extendByZero_injective (ArtinGaloisProofs.f6_61.y_ind y (hR · (j + 1))).2 ?_
    rw [← ArtinGaloisProofs.f6_61.pad_mv y (hR · j) (hR · (j + 1)) (fun n => C.d n j),
      ← ArtinGaloisProofs.f6_61.pad_mv y (hR · j) (hR · j) (fun n => C.opT n (t.at n) j),
      ← ArtinGaloisProofs.f6_61.pad_mv y (hR · (j + 1)) (hR · (j + 1)) (fun n => C.opT n (t.at n) (j + 1)),
      ← ArtinGaloisProofs.f6_61.pad_mv y (hR · j) (hR · (j + 1)) (fun n => C.d n j),
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul,
      ← ArtinGaloisProofs.f6_61.pad_mul (hR · j), ← ArtinGaloisProofs.f6_61.pad_mul (hR · (j + 1))]
    rw [show (fun n => C.d n j * C.opT n (t.at n) j) = (fun n => C.opT n (t.at n) (j + 1) * C.d n j) from
      funext fun n => C.opT_isChain n _ j]

theorem simple_comp (hC : C.FamilyComplexHypotheses) {L L' : Type} [Field L] [Field L'] (ι : L →+* L') (y : bT D c →+* L) (β : ℕ) :
    C.Simple β (ι.comp y) ↔ C.Simple β y := by
  obtain ⟨K⟩ := nonempty_fieldExtensionCoordinates ι
  obtain ⟨R, hR⟩ := hC.rankBounded
  rw [simple_iff, simple_iff, (matricesAtPoint_comp C ι y).2.1]
  exact ⟨simple_of_map K _ β (pres C hR y β), simple_map K _ β⟩

end ArtinGaloisProofs.f6_63v
