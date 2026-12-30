import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.DoubleCosetOperator
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetSumOperator
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

variable {B : Base} {D : Datum B}

abbrev SupportedAtPlaceSubgroup (D : Datum B) (w : RamanujanSelberg.Pl D.K) : Subgroup (FiniteAdelicGL₁₁ D) :=
  (MonoidHom.pi fun w' : {w' : RamanujanSelberg.Pl D.K // w' ≠ w} => atW D w'.1).ker

lemma mem_supportedAtPlaceSubgroup_iff {w : RamanujanSelberg.Pl D.K} {x : FiniteAdelicGL₁₁ D} : x ∈ SupportedAtPlaceSubgroup D w ↔ ∀ w', w' ≠ w → atW D w' x = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h w' hne; exact congrFun h ⟨w', hne⟩
  · intro h; funext w'; exact h w'.1 w'.2

lemma In_S0_of_p {w : RamanujanSelberg.Pl D.K} (hw : (B.p : 𝓞 D.K) ∈ w.asIdeal) : D.LiesAbovePlaceSet₂ (↑D.S0) w := by
  let f : 𝓞 D.F →+* 𝓞 D.K := RingOfIntegers.mapRingHom (IntermediateField.inclusion D.hFK).toRingHom
  have hp : (B.p : 𝓞 D.F) ∈ w.asIdeal.comap f := by rw [Ideal.mem_comap, map_natCast]; exact hw
  have : (w.asIdeal.comap f).IsPrime := Ideal.comap_isPrime _ _
  let v : RamanujanSelberg.Pl D.F := ⟨w.asIdeal.comap f, inferInstance, fun hb => by
    rw [hb, Ideal.mem_bot] at hp
    exact B.fp.out.ne_zero (by exact_mod_cast hp)⟩
  obtain ⟨P, hP, hP2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (R := 𝓞 D.K) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 D.K) Zb)]; exact bot_le)
  refine ⟨v, D.hS0 v hp, P, hP, hP2, ?_⟩
  ext x
  rw [Ideal.under_def, Ideal.mem_comap]
  change _ ↔ f x ∈ w.asIdeal
  rw [← hP2, Ideal.mem_comap]
  have : algebraMap (𝓞 D.F) Zb x = algebraMap (𝓞 D.K) Zb (f x) := RingOfIntegers.ext rfl
  rw [this]

lemma twAct_congr {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type)
    [CommRing A] [Algebra O A] {U : Type} (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) {u v : U} (h1 : act u = act v)
    (h2 : ε u = ε v) : twAct Lt A act ε u = twAct Lt A act ε v := by
  unfold twAct; simp only [h1, h2]

lemma twRep_triv {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type)
    [CommRing A] [Algebra O A] {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) {u : U} (h1 : act u = act 1)
    (h2 : ε u = ε 1) : twRep Lt A act ε u = 1 := by
  unfold twRep
  split_ifs with h
  · exact (twAct_congr Lt A act ε h1 h2).trans h.1
  · rfl

section triv
variable {n : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w)
include hw

lemma notP : ¬ D.LiesAbovePlaceSet₂ D.P w := fun ⟨v, hv, h⟩ => hw ⟨v, Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv), h⟩
lemma notRn : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := fun ⟨v, hv, h⟩ => hw ⟨v, Or.inr hv, h⟩
lemma p_not_mem_asIdeal : (B.p : 𝓞 D.K) ∉ w.asIdeal := fun h => by
  obtain ⟨v, hv, hov⟩ := In_S0_of_p h
  exact hw ⟨v, Or.inl hv, hov⟩

lemma pPart_eq {u : FiniteAdelicGL₁₁ D} (hu : u ∈ SupportedAtPlaceSubgroup D w) : pPart D u = pPart D 1 := by
  funext w'
  simp only [pPart, map_one]
  refine mem_supportedAtPlaceSubgroup_iff.1 hu w'.1 fun h => p_not_mem_asIdeal hw ?_
  rw [← h]; exact w'.2

lemma normDetCharacter_eq {u : FiniteAdelicGL₁₁ D} (hu : u ∈ SupportedAtPlaceSubgroup D w) : normDetCharacter D u = normDetCharacter D 1 := by
  unfold normDetCharacter
  refine finprod_congr fun w' => finprod_congr fun hw' => ?_
  have hne : w' ≠ w := fun h => notP hw (h ▸ hw')
  rw [mem_supportedAtPlaceSubgroup_iff.1 hu w' hne, map_one]

lemma logD_eq_logD_one_of_supportedAtPlace {u : FiniteAdelicGL₁₁ D} (hu : u ∈ SupportedAtPlaceSubgroup D w) : logLowerBlockDet D n u = logLowerBlockDet D n 1 := by
  unfold logLowerBlockDet
  refine finprod_congr fun w' => finprod_congr fun hw' => ?_
  have hne : w' ≠ w := fun h => notRn hw (h ▸ hw')
  rw [mem_supportedAtPlaceSubgroup_iff.1 hu w' hne, map_one]

lemma coefficientModuleRep_triv (c : Coef B) (W0 : BasicWeightData D) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) :
    ∀ u : LevelSubgroup D n cc, u.1 ∈ SupportedAtPlaceSubgroup D w → coefficientModuleRep D c W0 n 𝔞 cc u = 1 := by
  intro u hu
  have hp : pPart D u.1 = pPart D 1 := pPart_eq hw hu
  have hn : inverseNebentypus D c n 𝔞 u.1 = inverseNebentypus D c n 𝔞 1 := by
    simp only [inverseNebentypus, normDetCharacter_eq hw hu, logD_eq_logD_one_of_supportedAtPlace hw hu]
  exact twRep_triv _ _ _ _ hp hn

lemma mem_LevelSubgroup_of_loc (cc : ℕ) {y : FiniteAdelicGL₁₁ D} (hy : ∀ w', w' ≠ w → atW D w' y = 1) (hGO : atW D w y ∈ IntegralGeneralLinear₃ D w) :
    y ∈ LevelSubgroup D n cc := by
  apply Subgroup.subset_closure
  intro w'
  by_cases hne : w' = w
  · subst hne
    have h1 : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' := fun ⟨v, hv, h⟩ => hw ⟨v, Or.inl hv.1, h⟩
    exact ⟨fun h => (h1 h).elim, fun h => (notP hw h).elim, fun h => (notRn hw h).elim, fun _ => hGO⟩
  · have h1 : (1 : FiniteAdelicGL₁₁ D) ∈ LevelSubgroupConditions D n cc := (ArtinGaloisProofs.LevelSubgroupCompactOpen.Mon D n cc).one_mem
    have := h1 w'
    rw [map_one] at this
    rw [hy w' hne]; exact this
end triv

lemma inv_val_diag {w : RamanujanSelberg.Pl D.K} (g : GL (Fin D.N) (w.adicCompletion D.K)) (e : Fin D.N → w.adicCompletion D.K)
    (hg : g.val = Matrix.diagonal e) (he : ∀ i, e i ≠ 0) : (g⁻¹).val = Matrix.diagonal fun i => (e i)⁻¹ := by
  have h1 : (g⁻¹).val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc (g⁻¹).val = (g⁻¹).val * (g.val * Matrix.diagonal fun i => (e i)⁻¹) := by
        rw [hg, Matrix.diagonal_mul_diagonal]; simp [he]
    _ = Matrix.diagonal fun i => (e i)⁻¹ := by rw [← mul_assoc, h1, one_mul]

lemma mem_integralPoints_of_diagonal_unit {w : RamanujanSelberg.Pl D.K} (g : GL (Fin D.N) (w.adicCompletion D.K)) (e : Fin D.N → w.adicCompletion D.K)
    (hg : g.val = Matrix.diagonal e) (he : ∀ i, Valued.v (e i) = 1) : g ∈ IntegralGeneralLinear₃ D w := by
  have hne : ∀ i, e i ≠ 0 := fun i h => by simpa [h] using he i
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [hg, Matrix.diagonal_apply]; split_ifs with h
    · subst h; rw [he]
    · simp
  · rw [inv_val_diag g e hg hne, Matrix.diagonal_apply]; split_ifs with h
    · subst h; rw [map_inv₀, he, inv_one]
    · simp

lemma ratio_mem {n cc : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w)
    (pat : w.adicCompletion D.K → Fin D.N → w.adicCompletion D.K)
    (hpat : ∀ π π', IsUnif π → IsUnif π' → ∀ j, pat π j ≠ 0 ∧ Valued.v (pat π' j * (pat π j)⁻¹) = 1)
    {t t' : FiniteAdelicGL₁₁ D} {π π' : w.adicCompletion D.K} (hπ : IsUnif π) (hπ' : IsUnif π')
    (ht : IsLocAt D w (Matrix.diagonal (pat π)) t) (ht' : IsLocAt D w (Matrix.diagonal (pat π')) t') :
    t' * t⁻¹ ∈ LevelSubgroup D n cc := by
  apply mem_LevelSubgroup_of_loc hw
  · intro w' hne; rw [map_mul, map_inv, ht.2 w' hne, ht'.2 w' hne, inv_one, mul_one]
  · apply mem_integralPoints_of_diagonal_unit _ (fun j => pat π' j * (pat π j)⁻¹) _ (fun j => (hpat π π' hπ hπ' j).2)
    rw [map_mul, map_inv, Units.val_mul, ht'.1, inv_val_diag _ (pat π) ht.1 (fun j => (hpat π π' hπ hπ' j).1),
      Matrix.diagonal_mul_diagonal]

lemma unif_ne {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K} (h : IsUnif π) : π ≠ 0 := fun e => by
  unfold IsUnif at h; rw [e, map_zero] at h; exact WithZero.zero_ne_coe h

lemma unif_ratio {w : RamanujanSelberg.Pl D.K} {π π' : w.adicCompletion D.K} (h : IsUnif π) (h' : IsUnif π') :
    Valued.v (π' * π⁻¹) = 1 := by
  unfold IsUnif at h h'
  rw [map_mul, map_inv₀, h, h', mul_inv_cancel₀ WithZero.exp_ne_zero]

end ArtinGaloisProofs.DoubleCosetSumOperator
