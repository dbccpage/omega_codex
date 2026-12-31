import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralMeasure
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureMeasurability
open ArtinGalois.AdelicMeasuresSpectralDensities

def IsUnipotentUpperTriangular {R : Type} [CommRing R] {r : ℕ} (M : Matrix (Fin r) (Fin r) R) : Prop :=
  (∀ i j, j < i → M i j = 0) ∧ ∀ i, M i i = 1

section tri
variable {R : Type} [CommRing R] {r : ℕ}

theorem upperTriangular_mul_apply_diag {A B : Matrix (Fin r) (Fin r) R} (hA : ∀ i j, j < i → A i j = 0)
    (hB : ∀ i j, j < i → B i j = 0) (i : Fin r) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hA i l h, zero_mul]
    · rw [hB l i h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem upperTriangular_mul_apply_eq_zero_of_lt {A B : Matrix (Fin r) (Fin r) R} (hA : ∀ i j, j < i → A i j = 0)
    (hB : ∀ i j, j < i → B i j = 0) (i j : Fin r) (hij : j < i) : (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge l i with h | h
  · rw [hA i l h, zero_mul]
  · rw [hB l j (lt_of_lt_of_le hij h), mul_zero]

theorem isUnipotentUpperTriangular_mul {A B : Matrix (Fin r) (Fin r) R} (hA : IsUnipotentUpperTriangular A) (hB : IsUnipotentUpperTriangular B) : IsUnipotentUpperTriangular (A * B) :=
  ⟨upperTriangular_mul_apply_eq_zero_of_lt hA.1 hB.1, fun i => by rw [upperTriangular_mul_apply_diag hA.1 hB.1, hA.2, hB.2, one_mul]⟩

theorem isUnipotentUpperTriangular_one : IsUnipotentUpperTriangular (1 : Matrix (Fin r) (Fin r) R) :=
  ⟨fun i j h => Matrix.one_apply_ne (ne_of_gt h), fun i => Matrix.one_apply_eq i⟩

variable (R r) in
def UpperUnitriangularSubgroup : Subgroup (GL (Fin r) R) where
  carrier := {g | IsUnipotentUpperTriangular g.val}
  one_mem' := isUnipotentUpperTriangular_one
  mul_mem' := fun {a b} ha hb => by
    show IsUnipotentUpperTriangular (a * b).val
    rw [Units.val_mul]; exact isUnipotentUpperTriangular_mul ha hb
  inv_mem' := fun {g} hg => by
    have hlow : ∀ i j, j < i → (g⁻¹).val i j = 0 := by
      have hbt : (g.val).BlockTriangular id := fun i j h => hg.1 i j h
      let _ : Invertible g.val := Units.invertible g
      have := Matrix.blockTriangular_inv_of_blockTriangular hbt
      intro i j h
      rw [Matrix.coe_units_inv]
      exact this h
    refine ⟨hlow, fun i => ?_⟩
    have e : ((g⁻¹).val * g.val) i i = 1 := by rw [Units.inv_mul]; exact Matrix.one_apply_eq i
    rwa [upperTriangular_mul_apply_diag hlow hg.1, hg.2, mul_one] at e

theorem det_eq_one_of_UT {M : Matrix (Fin r) (Fin r) R} (hM : IsUnipotentUpperTriangular M) : M.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j h => hM.1 i j h)]
  exact Finset.prod_eq_one fun i _ => hM.2 i

end tri

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem UA_le_upperUnitriangularSubgroup : AdelicUpperUnipotent k r ≤ UpperUnitriangularSubgroup (RamanujanSelberg.Ad k) r :=
  (Subgroup.closure_le _).2 fun u hu => ⟨fun i j h => hu.1 h, hu.2⟩

theorem reduce (M : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (hM : IsUnipotentUpperTriangular M) :
    ∃ L : Matrix (Fin r) (Fin r) k, IsUnipotentUpperTriangular L ∧ ∀ i j, i < j → (L.map (algebraMap k (RamanujanSelberg.Ad k)) * M) i j ∈ GT.San.D0 k := by
  choose R hR using fun x : RamanujanSelberg.Ad k => GT.San.exists_rep (K := k) x
  suffices h : ∀ m : ℕ, ∃ L : Matrix (Fin r) (Fin r) k, IsUnipotentUpperTriangular L ∧
      ∀ i j, i < j → j.val < m → (L.map (algebraMap k (RamanujanSelberg.Ad k)) * M) i j ∈ GT.San.D0 k by
    obtain ⟨L, hL, hD⟩ := h r
    exact ⟨L, hL, fun i j hij => hD i j hij j.2⟩
  intro m
  induction m with
  | zero => exact ⟨1, isUnipotentUpperTriangular_one, fun i j _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨L, hL, hLD⟩ := ih
    by_cases hm : m < r
    · set j0 : Fin r := ⟨m, hm⟩ with hj0
      set x : Fin r → RamanujanSelberg.Ad k := fun i => (L.map (algebraMap k (RamanujanSelberg.Ad k)) * M) i j0 - algebraMap k _ (L i j0) with hx
      set E : Matrix (Fin r) (Fin r) k := Matrix.of fun i j => if j = j0 ∧ i < j0 then R (x i) - L i j0 else 0 with hE
      have hEm : ∀ i j, (E.map (algebraMap k (RamanujanSelberg.Ad k)) * M) i j =
          if i < j0 then algebraMap k (RamanujanSelberg.Ad k) (R (x i) - L i j0) * M j0 j else 0 := by
        intro i j
        rw [Matrix.mul_apply, Finset.sum_eq_single j0]
        · by_cases hi : i < j0
          · simp [hE, hi]
          · simp [hE, hi]
        · intro l _ hl; simp [hE, hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨L + E, ⟨fun i j h => ?_, fun i => ?_⟩, fun i j hij hj => ?_⟩
      · have : E i j = 0 := by
          simp only [hE, Matrix.of_apply]; rw [if_neg]; rintro ⟨rfl, h2⟩; exact absurd (h.trans h2) (lt_irrefl _)
        rw [Matrix.add_apply, hL.1 i j h, this, add_zero]
      · have : E i i = 0 := by
          simp only [hE, Matrix.of_apply]; rw [if_neg]; rintro ⟨rfl, h2⟩; exact lt_irrefl _ h2
        rw [Matrix.add_apply, hL.2 i, this, add_zero]
      · have key : ((L + E).map (algebraMap k (RamanujanSelberg.Ad k)) * M) i j =
            (L.map (algebraMap k (RamanujanSelberg.Ad k)) * M) i j + (E.map (algebraMap k (RamanujanSelberg.Ad k)) * M) i j := by
          rw [Matrix.map_add _ (map_add _), Matrix.add_mul, Matrix.add_apply]
        rw [key, hEm]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
        · have hlt : j < j0 := hj'
          rw [hM.1 j0 j hlt]; simp only [mul_zero, ite_self, add_zero]
          exact hLD i j hij hj'
        · have hjj : j = j0 := Fin.ext hj'
          subst hjj
          rw [if_pos hij, hM.2, mul_one, map_sub]
          have := hR (x i)
          convert this using 1
          simp only [hx]; ring
    · exact ⟨L, hL, fun i j hij hj => hLD i j hij (by have := j.2; omega)⟩

theorem UT_map_algebraMap {L : Matrix (Fin r) (Fin r) k} (hL : IsUnipotentUpperTriangular L) : IsUnipotentUpperTriangular (L.map (algebraMap k (RamanujanSelberg.Ad k))) :=
  ⟨fun i j h => by rw [Matrix.map_apply, hL.1 i j h, map_zero], fun i => by rw [Matrix.map_apply, hL.2 i, map_one]⟩

theorem exists_bound_on_adelicUnipotent (φ : RamanujanSelberg.G k r → ℂ) (hφ : Continuous φ) (hinv : ∀ (a : RationalGeneralLinear k r) g, φ (a.1 * g) = φ g) :
    ∃ C, ∀ u : AdelicUpperUnipotent k r, ‖φ u.1‖ ≤ C := by
  obtain ⟨C0, hC0, hD0⟩ := GT.San.D0_compact (K := k)
  let E : Fin r → Fin r → Set (RamanujanSelberg.Ad k) := fun i j => if j < i then {0} else if i = j then {1} else C0
  let S : Set (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := Set.univ.pi fun i => Set.univ.pi fun j => E i j
  have hS : IsCompact S := isCompact_univ_pi fun i => isCompact_univ_pi fun j => by
    simp only [E]; split_ifs
    exacts [isCompact_singleton, isCompact_singleton, hC0]
  have hS' : IsCompact ((fun M : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k) => M.adjugate) '' S) :=
    hS.image continuous_id.matrix_adjugate
  let C' : Set (RamanujanSelberg.G k r) := (fun g : RamanujanSelberg.G k r => ((g.val, (g⁻¹).val) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k) ×
    Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))) ⁻¹' (S ×ˢ ((fun M : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k) => M.adjugate) '' S))
  have hC' : IsCompact C' := SymplecticTransfer.gl_closedEmb.isCompact_preimage (hS.prod hS')
  obtain ⟨B, hB⟩ := hC'.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨B, fun u => ?_⟩
  have hUT : IsUnipotentUpperTriangular u.1.val := UA_le_upperUnitriangularSubgroup u.2
  obtain ⟨L, hL, hLD⟩ := reduce u.1.val hUT
  let γ : GL (Fin r) k := Matrix.GeneralLinearGroup.mkOfDetNeZero L (by rw [det_eq_one_of_UT hL]; exact one_ne_zero)
  let a : RationalGeneralLinear k r := ⟨GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ, γ, rfl⟩
  have hval : (a.1 * u.1).val = L.map (algebraMap k (RamanujanSelberg.Ad k)) * u.1.val := rfl
  have hg : IsUnipotentUpperTriangular (a.1 * u.1).val := by rw [hval]; exact isUnipotentUpperTriangular_mul (UT_map_algebraMap hL) hUT
  have hgS : (a.1 * u.1).val ∈ S := by
    intro i _ j _
    simp only [E]
    split_ifs with h1 h2
    · exact hg.1 i j h1
    · subst h2; exact hg.2 i
    · have hij : i < j := lt_of_le_of_ne (not_lt.1 h1) h2
      rw [hval]; exact hD0 (hLD i j hij)
  have hmem : a.1 * u.1 ∈ C' := by
    refine ⟨hgS, (a.1 * u.1).val, hgS, ?_⟩
    show ((a.1 * u.1).val).adjugate = ((a.1 * u.1)⁻¹).val
    rw [Matrix.coe_units_inv, Matrix.inv_def, det_eq_one_of_UT hg, Ring.inverse_one, one_smul]
  calc ‖φ u.1‖ = ‖φ (a.1 * u.1)‖ := by rw [hinv]
    _ ≤ B := hB _ hmem

end ArtinGaloisProofs.SpectralMeasureMeasurability
