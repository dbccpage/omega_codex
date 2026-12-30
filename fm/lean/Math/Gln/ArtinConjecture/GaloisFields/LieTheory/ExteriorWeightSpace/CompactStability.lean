import Gln.ArtinConjecture.GaloisFields.LieTheory.ExteriorWeightSpace.TransvectionStability
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ExteriorPowerWeights
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam exteriorPower

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (e : Fin D.β ≃ PositiveRootIndex₂ D j) (t : T0 D)

def invertibleDiagonalUnit (d : Fin D.N → ℂ) (hd : ∀ a, d a ≠ 0) : GL (Fin D.N) ℂ where
  val := Matrix.diagonal d
  inv := Matrix.diagonal (fun a => (d a)⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext a; exact mul_inv_cancel₀ (hd a)
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext a; exact inv_mul_cancel₀ (hd a)

theorem isConjInvariantDiagonal_loc (ι0 : D.K →+* ℂ) (d : Fin D.N → ℂ) (hd : ∀ a, d a ≠ 0) :
    IsConjInvariantDiagonal D (loc D ι0 (invertibleDiagonalUnit D d hd)) (fun ι => if ι = ι0 ∨ ι = cj D ι0 then d else 1) := by
  refine ⟨fun ι => ?_, fun ι => ?_, fun ι a => ?_⟩
  · simp only [loc]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, ?_⟩
      · rw [Units.val_one, ← Matrix.diagonal_one]; rfl
      · rw [inv_one, Units.val_one, ← Matrix.diagonal_one]; congr 1; funext a; simp
  · have : (cj D ι = ι0 ∨ cj D ι = cj D ι0) ↔ (ι = ι0 ∨ ι = cj D ι0) := by
      constructor
      · rintro (h | h)
        · right; rw [← h, conjEmbedding_conjEmbedding_self]
        · left; exact conjEmbedding_inj D h
      · rintro (h | h)
        · right; rw [h]
        · left; rw [h, conjEmbedding_conjEmbedding_self]
    simp only [this]
  · simp only
    split_ifs
    · exact hd a
    · exact one_ne_zero

def Stab (ι0 : D.K →+* ℂ) : Submonoid (GL (Fin D.N) ℂ) where
  carrier := {g | ∀ x ∈ S D j e t, ExteriorPairMap D.β (adL D (loc D ι0 g)) x ∈ S D j e t}
  mul_mem' {g g'} hg hg' x hx := by
    rw [loc_mul, adjointAction_mul_eq_comp, exteriorPairMap_comp, LinearMap.comp_apply]
    exact hg _ (hg' x hx)
  one_mem' x hx := by
    rw [loc_one, adjointAction_one_eq_id, exteriorPairMap_id]; exact hx

theorem stab_all (ι0 : D.K →+* ℂ) (h0 : Phi D j ι0) (g : GL (Fin D.N) ℂ) : g ∈ Stab D j e t ι0 := by
  obtain ⟨L, L', d, hM⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (g : Matrix (Fin D.N) (Fin D.N) ℂ)
  let tv : Matrix.TransvectionStruct (Fin D.N) ℂ → GL (Fin D.N) ℂ := fun s => tvU D s.i s.j s.hij s.c
  have htv : ∀ l : List (Matrix.TransvectionStruct (Fin D.N) ℂ),
      (((l.map tv).prod : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) =
        (l.map Matrix.TransvectionStruct.toMatrix).prod := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih => rw [List.map_cons, List.prod_cons, Units.val_mul, ih, List.map_cons, List.prod_cons]; rfl
  have hdet1 : ∀ l : List (Matrix.TransvectionStruct (Fin D.N) ℂ),
      ((l.map Matrix.TransvectionStruct.toMatrix).prod).det = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih => rw [List.map_cons, List.prod_cons, Matrix.det_mul, ih, Matrix.TransvectionStruct.det, one_mul]
  have hd : ∀ a, d a ≠ 0 := by
    have hg : (g : Matrix (Fin D.N) (Fin D.N) ℂ).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    rw [hM, Matrix.det_mul, Matrix.det_mul, hdet1, hdet1, Matrix.det_diagonal, one_mul, mul_one] at hg
    exact fun a => Finset.prod_ne_zero_iff.1 hg a (Finset.mem_univ a)
  have hg : g = (L.map tv).prod * invertibleDiagonalUnit D d hd * (L'.map tv).prod := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, htv, htv]
    exact hM
  have hmem : ∀ l : List (Matrix.TransvectionStruct (Fin D.N) ℂ), (l.map tv).prod ∈ Stab D j e t ι0 := by
    intro l
    apply Submonoid.list_prod_mem
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx
    exact fun y hy => exteriorPairMap_transvection_mem D j e t ι0 h0 s.i s.j s.hij s.c y hy
  rw [hg]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hmem L)
    (fun y hy => exteriorPairMap_mem_of_diagonal D j e t _ _ (isConjInvariantDiagonal_loc D ι0 d hd) y hy)) (hmem L')

theorem exteriorPairMap_mem_of_unitaryCompact (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D k) (x : WW D) (hx : x ∈ S D j e t) :
    ExteriorPairMap D.β (adL D k) x ∈ S D j e t := by
  let Φf : Finset (D.K →+* ℂ) := Finset.univ.filter (Phi D j)
  let kT : Finset (D.K →+* ℂ) → (D.K →+* ℂ) → GL (Fin D.N) ℂ :=
    fun T ι => if ι ∈ T ∨ cj D ι ∈ T then k ι else 1
  have hall : kT Φf = k := by
    funext ι
    simp only [kT]
    rw [if_pos]
    by_cases h : Phi D j ι
    · left; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    · right; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, phi_or D j ι h⟩
  have key : ∀ T : Finset (D.K →+* ℂ), T ⊆ Φf → ∀ y ∈ S D j e t, ExteriorPairMap D.β (adL D (kT T)) y ∈ S D j e t := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _ y hy
      have h1 : kT ∅ = 1 := by funext ι; simp [kT]
      rw [h1, adjointAction_one_eq_id, exteriorPairMap_id]; exact hy
    | insert ι0 T hι0 ih =>
      intro hT y hy
      have h0 : Phi D j ι0 := (Finset.mem_filter.1 (hT (Finset.mem_insert_self _ _))).2
      have hT' : T ⊆ Φf := fun z hz => hT (Finset.mem_insert_of_mem hz)
      have hc0 : cj D ι0 ∉ T := fun h => not_phi_conj_of_phi D j ι0 h0 (Finset.mem_filter.1 (hT' h)).2
      have hsplit : kT (insert ι0 T) = loc D ι0 (k ι0) * kT T := by
        funext ι
        simp only [kT, loc, Pi.mul_apply, Finset.mem_insert]
        by_cases h1 : ι = ι0
        · subst h1
          rw [if_pos (Or.inl (Or.inl rfl)), if_pos (Or.inl rfl), if_neg (by tauto), mul_one]
        · by_cases h2 : ι = cj D ι0
          · subst h2
            rw [if_pos (Or.inr (Or.inl (conjEmbedding_conjEmbedding_self D ι0))), if_pos (Or.inr rfl), conjEmbedding_conjEmbedding_self,
              if_neg (by tauto), mul_one, (hk ι0).1]
          · have h3 : cj D ι ≠ ι0 := fun h => h2 (by rw [← h, conjEmbedding_conjEmbedding_self])
            rw [if_neg (by tauto : ¬(ι = ι0 ∨ ι = cj D ι0)), one_mul]
            by_cases h4 : ι ∈ T ∨ cj D ι ∈ T
            · rw [if_pos (by tauto), if_pos h4]
            · rw [if_neg (by tauto), if_neg h4]
      rw [hsplit, adjointAction_mul_eq_comp, exteriorPairMap_comp, LinearMap.comp_apply]
      exact stab_all D j e t ι0 h0 (k ι0) _ (ih hT' y hy)
  rw [← hall]
  exact key Φf subset_rfl x hx

end ArtinGaloisProofs.ExteriorPowerWeights
