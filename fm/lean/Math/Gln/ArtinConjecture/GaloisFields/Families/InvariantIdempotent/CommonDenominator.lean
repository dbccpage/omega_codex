import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.IntoEigenspace
import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.ActionOnCycles
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.IdempotentChainMapExistence
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)

section kl
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {A : Type} [CommRing A] {σ : bS D c →+* A}
  {C : Cx D c H} {r : ℕ → ℕ} {K : Type} [Field K]

theorem common_denom (ρ0 : A →+* K) (hfrac : ∀ z : K, ∃ a b : A, ρ0 b ≠ 0 ∧ z * ρ0 b = ρ0 a)
    {ι' : Type} [Fintype ι'] (z : ι' → K) : ∃ (b : A) (a : ι' → A), ρ0 b ≠ 0 ∧ ∀ j, z j * ρ0 b = ρ0 (a j) := by
  classical
  choose α β hβ hz using fun j => hfrac (z j)
  refine ⟨∏ j, β j, fun j => α j * ∏ i ∈ Finset.univ.erase j, β i, ?_, fun j => ?_⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hβ j
  · rw [← Finset.mul_prod_erase Finset.univ β (Finset.mem_univ j), map_mul, map_mul, ← mul_assoc, hz j]

theorem opE_ofFn_eq_sum {m : ℕ} (f : Fin m → bT D c × A) (i : ℕ) :
    C.opE σ r (List.ofFn f) i = ∑ j, (f j).2 • C.tR σ r (f j).1 i := by
  simp [Cx.opE, Cx.tR, List.sum_ofFn]

theorem yE_ofFn_eq_sum {L : Type} [CommRing L] (ρ : A →+* L) (y : bT D c →+* L) {m : ℕ} (f : Fin m → bT D c × A) :
    yE ρ y (List.ofFn f) = ∑ j, ρ (f j).2 * y (f j).1 := by
  simp [yE, List.sum_ofFn]

theorem t0_exists (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (hm : ∃ m, ∀ i, m < i → r i = 0) (ρ0 : A →+* K)
    (hfrac : ∀ z : K, ∃ a b : A, ρ0 b ≠ 0 ∧ z * ρ0 b = ρ0 a) (y : bT D c →+* K) :
    ∃ (t0 : List (bT D c × A)) (b : A), ρ0 b ≠ 0 ∧ yE ρ0 y t0 = ρ0 b ∧ IntoGE C σ r y ρ0 (C.opE σ r t0) := by
  classical
  obtain ⟨m, hm⟩ := hm
  let Z : ∀ j : Fin (m + 1), Submodule K (Fin (r j.val) → K) := fun j => C.BaseChangeCycles₂ σ r ρ0 j.val
  let Bm : ∀ j : Fin (m + 1), Submodule K (Fin (r j.val) → K) := fun j => C.BaseChangedBoundaries₃ σ r ρ0 j.val
  let op : bT D c → ∀ j : Fin (m + 1), Matrix (Fin (r j.val)) (Fin (r j.val)) K :=
    fun s j => (C.tR σ r s j.val).map ρ0
  have hmo : ∀ q : ℕ, (1 : Matrix (Fin q) (Fin q) A).map ρ0 = 1 := fun q => Matrix.map_one _ (map_zero ρ0) (map_one ρ0)
  have hop : OpHyp Z Bm op :=
    { hZ := fun s j x hx => chain_Z (tR_chain hP hpat s) ρ0 hx
      hB := fun s j x hx => chain_B (tR_chain hP hpat s) ρ0 hx
      hmul := fun s t j x hx => by
        have := sub_mem_BR_of_chainHomotopic (tR_mul hP hpat s t) ρ0 hx
        simpa [op, Matrix.map_mul, mulVec_mulVec] using this
      hadd := fun s t j x hx => by
        have := sub_mem_BR_of_chainHomotopic (tR_add hP hpat s t) ρ0 hx
        simpa [op, Matrix.map_add _ (map_add ρ0), add_mulVec] using this
      hone := fun j x hx => by
        have := sub_mem_BR_of_chainHomotopic (tR_one hP hpat) ρ0 hx
        simpa [op, hmo] using this }
  obtain ⟨M, k, s, hMe⟩ := idem_cohom hop y
  let z : Option (Fin M) → K := fun o => o.elim (1 + ∑ j, k j * y (s j)) k
  obtain ⟨b, a, hb, ha⟩ := common_denom ρ0 hfrac z
  have ha0 : (1 + ∑ j, k j * y (s j)) * ρ0 b = ρ0 (a none) := ha none
  have haj : ∀ j, k j * ρ0 b = ρ0 (a (some j)) := fun j => ha (some j)
  let t0 : List (bT D c × A) := (1, a none) :: List.ofFn (fun j => (s j, -a (some j)))
  refine ⟨t0, b, hb, ?_, ?_⟩
  · have e : ∑ j, ρ0 (-a (some j)) * y (s j) = -((∑ j, k j * y (s j)) * ρ0 b) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_neg, ← haj j]; ring
    simp only [t0, yE_cons_eq_add, yE_ofFn_eq_sum]
    rw [e, map_one, mul_one, ← ha0]; ring
  · intro i x hx
    by_cases hi : i ≤ m
    · let j : Fin (m + 1) := ⟨i, by omega⟩
      obtain ⟨h1, -, h3⟩ := hMe j x hx
      have hge : OneSubEigenDifferenceMatrix op y k s j *ᵥ x ∈ C.GeneralizedEigenCycles σ r y ρ0 i := ⟨h1, fun u => h3 u⟩
      refine mem_genEigenvectors_of_sub_mem_coboundaries y hP hpat ρ0 (x' := ρ0 b • (OneSubEigenDifferenceMatrix op y k s j *ᵥ x)) ?_ (smul_mem_genEigenvectors y hP hpat ρ0 _ hge)
      have e1 : C.opE σ r t0 i = a none • C.tR σ r 1 i + ∑ j, (-a (some j)) • C.tR σ r (s j) i := by
        simp [t0, opE_cons, opE_ofFn_eq_sum]
      have e2 : (C.opE σ r t0 i).map ρ0 =
          ρ0 b • OneSubEigenDifferenceMatrix op y k s j + ρ0 (a none) • ((C.tR σ r 1 i).map ρ0 - 1) := by
        have s1 : ∀ p q, ∑ x : Fin M, -(ρ0 (a (some x)) * ρ0 (C.tR σ r (s x) i p q)) =
            -(ρ0 b * ∑ x : Fin M, k x * ρ0 (C.tR σ r (s x) i p q)) := by
          intro p q
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x _ => by rw [← haj x]; ring
        have s2 : ∀ p q, ∑ x : Fin M, k x * (ρ0 (C.tR σ r (s x) i p q) - y (s x) * (1 : Matrix (Fin (r i)) (Fin (r i)) K) p q) =
            (∑ x : Fin M, k x * ρ0 (C.tR σ r (s x) i p q)) - (∑ x : Fin M, k x * y (s x)) * (1 : Matrix (Fin (r i)) (Fin (r i)) K) p q := by
          intro p q
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
        ext p q
        simp only [e1, OneSubEigenDifferenceMatrix, op, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
          smul_eq_mul, map_add, map_mul, map_sum, map_neg, neg_mul]
        rw [s1, s2, ← ha0]; ring
      rw [e2, add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (by simpa [hmo] using sub_mem_BR_of_chainHomotopic (tR_one hP hpat) ρ0 hx)
    · have hr : r i = 0 := hm i (by omega)
      have hv : ∀ v : Fin (r i) → K, v = 0 := fun v => funext fun q => absurd q.2 (by omega)
      rw [hv ((C.opE σ r t0 i).map ρ0 *ᵥ x)]
      exact mem_genEigen_of_mem_boundaries y hP hpat ρ0 (Submodule.zero_mem _)

end kl
end ArtinGaloisProofs.IdempotentChainMapExistence
