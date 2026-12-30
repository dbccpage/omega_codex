import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.EigenvectorsAlongLimit
import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Filter Topology ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenEigenLimitMap

variable {B : Base} {D : Datum B} {c : Coef B}

theorem not_in_S0_union_Rn_zero {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ D.S0 w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w := fun ⟨v, hv, ho⟩ =>
  hw ⟨v, hv.elim id fun h => by simp [Datum.AuxiliaryPlaceSet₂] at h, ho⟩

theorem place_below_unique₃ {A K : DworkFamily.St.Fld} (h : A ≤ K) {w : RamanujanSelberg.Pl K} {v v' : RamanujanSelberg.Pl A} (h1 : PlaceLiesAbove w v) (h2 : PlaceLiesAbove w v') : v = v' := by
  obtain ⟨P, -, a1, b1⟩ := h1
  obtain ⟨Q, -, a2, b2⟩ := h2
  let i : NumberField.RingOfIntegers A →+* NumberField.RingOfIntegers K :=
    NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom
  have e : ∀ P : Ideal DworkFamily.St.Zb, P.under (NumberField.RingOfIntegers A) =
      (P.under (NumberField.RingOfIntegers K)).comap i := fun P => by ext x; rfl
  exact IsDedekindDomain.HeightOneSpectrum.ext (by rw [← b1, ← b2, e P, e Q, a1, a2])

theorem out_n {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ D.S0 w) : ∀ᶠ n in NatHyperfilter₂, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
  refine Filter.hyperfilter_le_cofinite ?_
  rw [Filter.mem_cofinite]
  refine Set.Finite.subset (s := {n | ∃ i, PlaceLiesAbove w (D.q i n)}) ?_ ?_
  · refine Set.Subsingleton.finite fun n hn m hm => ?_
    obtain ⟨i, hi⟩ := hn
    obtain ⟨j, hj⟩ := hm
    exact congrArg Prod.snd (D.hq (a₁ := (i, n)) (a₂ := (j, m)) (place_below_unique₃ D.hFK hi hj))
  · intro n hn
    obtain ⟨v, hv, ho⟩ := not_not.1 hn
    rcases hv with hv | hv
    · exact absurd ⟨v, hv, ho⟩ hw
    · unfold Datum.AuxiliaryPlaceSet₂ at hv
      split at hv
      · exact hv.elim
      · obtain ⟨i, rfl⟩ := hv; exact ⟨i, ho⟩

theorem heckeMapsToLevelZero_ex (n : ℕ) (t : AbstractLevelHeckeAlgebra D c n) : ∃ t0, HeckeMapsToLevelZero n t t0 := by
  obtain ⟨P, hP⟩ : ∃ P, AbstractLevelHeckeAlgebra.mk D c P = t := Ideal.Quotient.mk_surjective t
  exact ⟨_, P, hP, rfl⟩

theorem heckeMapsToLevelZero_T (n : ℕ) (w : RamanujanSelberg.Pl D.K) (hn : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (h0 : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w) (j : ℕ) :
    HeckeMapsToLevelZero n (T D c n ⟨w, hn⟩ j) (T D c 0 ⟨w, h0⟩ j) := by
  by_cases hj : 0 < j ∧ j ≤ D.N
  · refine ⟨MvPolynomial.X (Sum.inl (⟨w, hn⟩, ⟨j - 1, by omega⟩)), by rw [T, dif_pos hj], ?_⟩
    rw [MvPolynomial.eval₂Hom_X', T, dif_pos hj]
    simp only [dif_pos h0]
  · by_cases h : j = 0
    · exact ⟨1, by rw [T, dif_neg hj, if_pos h]; exact map_one (Ideal.Quotient.mk _),
        by rw [map_one, T, dif_neg hj, if_pos h]; exact map_one (Ideal.Quotient.mk _)⟩
    · exact ⟨0, by rw [T, dif_neg hj, if_neg h]; exact map_zero (Ideal.Quotient.mk _),
        by rw [map_zero, T, dif_neg hj, if_neg h]; exact map_zero (Ideal.Quotient.mk _)⟩

theorem exists_levelZero_system_of_occ {H : Type} (C : Cx D c H) (y : bT D c →+* Ql B.p) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (i : ℕ)
    (ι : (Fin (rankAtPoint y fun n => C.rk n i) → Ql B.p) →ₗ[Ql B.p] (Fin (C.rk 0 i) → Ql B.p))
    (hι : IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι) (ho : C.OccursInDegree i y) :
    ∃ x ∈ Z0 f0 C.rk C.d i, x ∉ B0 f0 C.rk C.d i ∧ ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), 0 < j → j ≤ D.N → ∃ k : ℕ,
      ((C.opT 0 (T D c 0 w j) i).map f0 - y (heckeOperatorFamily w.1 j) • (1 : Matrix (Fin (C.rk 0 i)) (Fin (C.rk 0 i)) (Ql B.p))) ^ k
        *ᵥ x ∈ B0 f0 C.rk C.d i := by
  obtain ⟨hZ, hB, hinj, hlim⟩ := hι
  obtain ⟨x, ⟨hx, hge⟩, hxB⟩ := ho
  refine ⟨ι x, hZ x hx, fun h => hxB (hinj x hx h), fun w j _ _ => ?_⟩
  set t := heckeOperatorFamily (D := D) (c := c) w.1 j with ht
  obtain ⟨k, hk⟩ := hge t
  refine ⟨k, ?_⟩
  set M : Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n i)) (Ql B.p) :=
    matrixFamilyAtPoint y fun n => C.opT n (t.at n) i with hM
  set A := (C.opT 0 (T D c 0 w j) i).map f0 with hA
  have hAB : ∀ v ∈ B0 f0 C.rk C.d i, A *ᵥ v ∈ B0 f0 C.rk C.d i := by
    cases i with
    | zero => intro v hv; rw [(Submodule.mem_bot _).1 hv, Matrix.mulVec_zero]; exact zero_mem _
    | succ i =>
      rintro v ⟨u, rfl⟩
      refine ⟨(C.opT 0 (T D c 0 w j) i).map f0 *ᵥ u, ?_⟩
      simp only [Matrix.mulVecLin_apply, hA, Matrix.mulVec_mulVec, ← Matrix.map_mul, C.opT_isChain 0 (T D c 0 w j) i]
  have hw : ¬ D.LiesAbovePlaceSet₂ D.S0 w.1 := fun ⟨v, hv, ho⟩ => w.2 ⟨v, Or.inl hv, ho⟩
  have hz : ∀ z ∈ CyclesAtPoint₂ y C.rk C.d i, ι (M *ᵥ z) - A *ᵥ ι z ∈ B0 f0 C.rk C.d i := by
    intro z hz
    let t0 : ℕ → AbstractLevelHeckeAlgebra D c 0 := fun n =>
      if ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w.1 then T D c 0 w j else (heckeMapsToLevelZero_ex n (t.at n)).choose
    have ht0 : ∀ n, HeckeMapsToLevelZero n (t.at n) (t0 n) := fun n => by
      by_cases hn : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w.1
      · simp only [t0, if_pos hn]
        rw [show t.at n = T D c n ⟨w.1, hn⟩ j from dif_pos hn]
        exact heckeMapsToLevelZero_T n w.1 hn w.2 j
      · simp only [t0, if_neg hn]
        exact (heckeMapsToLevelZero_ex n (t.at n)).choose_spec
    obtain ⟨b, hb, hl⟩ := hlim t t0 ht0 z hz
    refine lim_mem _ _ b _ _ hb ((out_n hw).mono fun n hn => ?_) hl
    simp only [t0, if_pos hn, hA]
  have hit := iterate (L := Ql B.p) ι (Matrix.toLinAlgEquiv' M) (Matrix.toLinAlgEquiv' A) (CyclesAtPoint₂ y C.rk C.d i)
    (B0 f0 C.rk C.d i) (fun z hz' => mulVec_mem_cycles_at_point C y t i z hz') hAB hz (y t) x hx k
  rw [← map_one (Matrix.toLinAlgEquiv' (R := Ql B.p) (n := Fin (rankAtPoint y fun n => C.rk n i))),
    ← map_one (Matrix.toLinAlgEquiv' (R := Ql B.p) (n := Fin (C.rk 0 i))), ← map_smul, ← map_smul, ← map_sub, ← map_sub,
    ← map_pow, ← map_pow] at hit
  simp only [Matrix.toLinAlgEquiv'_apply] at hit
  simpa using sub_mem (hB _ hk) hit.2

end ArtinGaloisProofs.GenEigenLimitMap
