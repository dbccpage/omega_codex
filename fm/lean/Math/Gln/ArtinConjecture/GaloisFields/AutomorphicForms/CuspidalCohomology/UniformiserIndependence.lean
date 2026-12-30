import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.DoubleCosets
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
open AutomorphicCohomology.DoubleCosetOrbitIsotypic (cmp_loc cmp_loc_ne)
open ArtinGaloisProofs.l1a (mem_prod loc_mem comm_of gl_ext)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.c1
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
variable {B : Base} (D : Datum B)

theorem comp_eq (g : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) (a b : Fin D.N) : comp D g w a b = (localComponentGL w g).val a b := rfl

theorem loc_entry {w : RamanujanSelberg.Pl D.K} {j : ℕ} {ϖ : (w.adicCompletion D.K)ˣ} {t : FiniteAdelicGL₁₁ D} (h : IsLoc D w j ϖ t)
    (a b : Fin D.N) : (localComponentGL w t).val a b = if a = b then (if a.val < j then (ϖ : w.adicCompletion D.K) else 1) else 0 := by
  rw [← comp_eq, h a b w]
  by_cases hab : a = b
  · by_cases ha : a.val < j
    · simp [hab, ha]
    · simp [hab, ha]
  · simp [hab]

theorem loc_entry_ne {w w' : RamanujanSelberg.Pl D.K} (hw : w' ≠ w) {j : ℕ} {ϖ : (w.adicCompletion D.K)ˣ} {t : FiniteAdelicGL₁₁ D}
    (h : IsLoc D w j ϖ t) : localComponentGL w' t = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [← comp_eq, h a b w']
  by_cases hab : a = b
  · simp [hab, hw, Matrix.one_apply]
  · simp [hab, Matrix.one_apply]

theorem unif_class (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (hU : ∀ g, g ∈ U ↔ g ∈ prodGL Uw) (w : RamanujanSelberg.Pl D.K) (hw : Uw w = RamanujanSelberg.KO w D.N) (j : ℕ)
    {ϖ ϖ' : (w.adicCompletion D.K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) (hϖ' : RamanujanSelberg.Unif w ϖ') {t t' : FiniteAdelicGL₁₁ D}
    (ht : IsLoc D w j ϖ t) (ht' : IsLoc D w j ϖ' t') : (t : FiniteAdelicGL₁₁ D ⧸ U) = (t' : FiniteAdelicGL₁₁ D ⧸ U) := by
  have hv : Valued.v ((ϖ'⁻¹ * ϖ : (w.adicCompletion D.K)ˣ) : w.adicCompletion D.K) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hϖ, hϖ', inv_mul_cancel₀ (by simp)]
  have hv' : Valued.v ((ϖ⁻¹ * ϖ' : (w.adicCompletion D.K)ˣ) : w.adicCompletion D.K) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hϖ, hϖ', inv_mul_cancel₀ (by simp)]
  let O := IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers D.K w
  let c : O := ⟨((ϖ'⁻¹ * ϖ : (w.adicCompletion D.K)ˣ) : w.adicCompletion D.K),
    (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hv.le⟩
  let c' : O := ⟨((ϖ⁻¹ * ϖ' : (w.adicCompletion D.K)ˣ) : w.adicCompletion D.K),
    (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hv'.le⟩
  have hcc : c * c' = 1 := Subtype.ext (by
    show ((ϖ'⁻¹ * ϖ : (w.adicCompletion D.K)ˣ) : w.adicCompletion D.K) * ((ϖ⁻¹ * ϖ' : (w.adicCompletion D.K)ˣ) : w.adicCompletion D.K) = 1
    rw [← Units.val_mul]; simp)
  let d : Fin D.N → O := fun a => if a.val < j then c else 1
  let d' : Fin D.N → O := fun a => if a.val < j then c' else 1
  have hdd : ∀ a, d a * d' a = 1 := fun a => by
    simp only [d, d']; split_ifs
    · exact hcc
    · exact one_mul 1
  let Y : GL (Fin D.N) O := ⟨Matrix.diagonal d, Matrix.diagonal d', by rw [Matrix.diagonal_mul_diagonal]; simp [hdd],
    by
      rw [Matrix.diagonal_mul_diagonal, show (fun i => d' i * d i) = fun _ => (1 : O) from funext fun i => by rw [mul_comm]; exact hdd i]
      exact Matrix.diagonal_one⟩
  let X : GL (Fin D.N) (w.adicCompletion D.K) := Matrix.GeneralLinearGroup.map O.subtype Y
  have hX : X ∈ Uw w := by rw [hw]; exact ⟨Y, rfl⟩
  have key : t = t' * localToAdelicGL w X := gl_ext fun w' => by
    rw [map_mul]
    by_cases e : w' = w
    · subst e
      rw [cmp_loc]
      refine Units.ext (Matrix.ext fun a b => ?_)
      rw [Units.val_mul, Matrix.mul_apply, loc_entry D ht a b, Finset.sum_eq_single a]
      · rw [loc_entry D ht' a a, if_pos rfl]
        show _ = _ * (Y.val a b : w'.adicCompletion D.K)
        show _ = _ * ((Matrix.diagonal d) a b : w'.adicCompletion D.K)
        by_cases hab : a = b
        · subst hab
          rw [Matrix.diagonal_apply_eq, if_pos rfl]
          by_cases ha : a.val < j
          · simp only [d, ha, if_true, c]
            rw [← Units.val_mul, mul_inv_cancel_left]
          · simp [d, ha]
        · rw [Matrix.diagonal_apply_ne _ hab, if_neg hab]; simp
      · intro k _ hk
        rw [loc_entry D ht' a k, if_neg (Ne.symm hk), zero_mul]
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [cmp_loc_ne e, loc_entry_ne D e ht, loc_entry_ne D e ht', mul_one]
  rw [key]
  exact QuotientGroup.mk_mul_of_mem _ ((hU _).2 (loc_mem hX))

theorem loc_zero {w : RamanujanSelberg.Pl D.K} {ϖ : (w.adicCompletion D.K)ˣ} {t : FiniteAdelicGL₁₁ D} (h : IsLoc D w 0 ϖ t) : t = 1 :=
  gl_ext fun w' => by
    rw [map_one]
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [← comp_eq, h a b w']
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]

def opF (U : Subgroup (FiniteAdelicGL₁₁ D)) {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (d : MonoidAlgebra ℂ (FiniteAdelicGL₁₁ D)) (hd : d ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).hecke) :
    Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ) :=
  Rep.ofHom ⟨((ArithmeticGroupCohomology.transl V d).comp (LevelInvariantFunctions₂ D U).subtype).codRestrict _ fun f => by
      have h1 : f.1 ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).sub V := fun k g' => by
        rw [show ((ArithmeticGroupCohomology.Level.triv ℂ U).χ k).val = 1 from rfl, one_smul]; exact f.2 k.1 k.2 g'
      have h2 := (ArithmeticGroupCohomology.Level.triv ℂ U).transl_mem hd h1
      intro u hu g
      have := h2 ⟨u, hu⟩ g
      rw [show ((ArithmeticGroupCohomology.Level.triv ℂ U).χ ⟨u, hu⟩).val = 1 from rfl, one_smul] at this
      exact this,
    fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show ArithmeticGroupCohomology.transl V d (fun y => σ γ (f.1 ((iK D γ)⁻¹ * y))) g = σ γ (ArithmeticGroupCohomology.transl V d f.1 ((iK D γ)⁻¹ * g))
      rw [ArtinGaloisProofs.l1a.transl_lin]
      congr 1
      exact ArithmeticGroupCohomology.transl_left V d f.1 _ g)⟩

theorem heckeOpFunction_val (U : Subgroup (FiniteAdelicGL₁₁ D)) {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (d : MonoidAlgebra ℂ (FiniteAdelicGL₁₁ D)) (hd : d ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).hecke) (f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) (g : FiniteAdelicGL₁₁ D) :
    ((opF D U σ d hd).hom f).1 g = ArithmeticGroupCohomology.transl V d f.1 g := rfl

theorem heckeOperator_eq_of_coset_eq (U : Subgroup (FiniteAdelicGL₁₁ D)) {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {t t' : FiniteAdelicGL₁₁ D} {φ φ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)} (h : IsDoubleCosetHeckeOperator₃ D U σ t φ) (h' : IsDoubleCosetHeckeOperator₃ D U σ t' φ')
    (e : (t : FiniteAdelicGL₁₁ D ⧸ U) = (t' : FiniteAdelicGL₁₁ D ⧸ U)) : φ = φ' := by
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun F => Subtype.ext (funext fun g => ?_))
  show ((φ.hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) : FiniteAdelicGL₁₁ D → V) g = ((φ'.hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) : FiniteAdelicGL₁₁ D → V) g
  rw [h F g, h' F g, e]

theorem heckeEnd_one {U : Subgroup (FiniteAdelicGL₁₁ D)} {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)} (h : IsDoubleCosetHeckeOperator₃ D U σ 1 ψ) (i : ℕ) : CohomologyEndomorphism₂ D U σ ψ i = 1 := by
  have horb : MulAction.orbit U ((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = {((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)} := by
    ext x
    rw [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩
      show (((u : FiniteAdelicGL₁₁ D) * 1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = _
      rw [mul_one, QuotientGroup.eq, mul_one]
      exact U.inv_mem u.2
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  have hψ : ψ = 𝟙 _ := by
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun F => Subtype.ext (funext fun g => ?_))
    have e := h F g
    rw [horb, finsum_mem_singleton] at e
    refine e.trans ?_
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (1 : FiniteAdelicGL₁₁ D)
    rw [show Quotient.out ((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = 1 * (u : FiniteAdelicGL₁₁ D) from hu, one_mul]
    exact F.2 u u.2 g
  subst hψ
  unfold CohomologyEndomorphism₂
  rw [CategoryTheory.Functor.map_id]
  rfl

abbrev standardHeckeOperator (w : RamanujanSelberg.Pl D.K) (k : ℕ) : MonoidAlgebra ℂ (FiniteAdelicGL₁₁ D) := dbl ℂ (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) (UnitaryTraceFormula.tk w D.N k)

theorem standardHeckeOperator_hecke (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (w : RamanujanSelberg.Pl D.K)
    (hw : Uw w = RamanujanSelberg.KO w D.N) (k : ℕ) : standardHeckeOperator D w k ∈ (ArithmeticGroupCohomology.Level.triv ℂ (prodGL Uw)).hecke :=
  (ArtinGaloisProofs.l1a.place Uw w (hw.trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL) k k).1

theorem isHk_standardHeckeOperator (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (hU : U = prodGL Uw) (w : RamanujanSelberg.Pl D.K) (hw : Uw w = RamanujanSelberg.KO w D.N) (k : ℕ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V) :
    IsDoubleCosetHeckeOperator₃ D U σ (localToAdelicGL w (UnitaryTraceFormula.tk w D.N k)) (opF D U σ (standardHeckeOperator D w k) (hU ▸ standardHeckeOperator_hecke D Uw w hw k)) := fun f g =>
  ArtinGaloisProofs.l1a.sum_doubleCoset_eq_sum_orbit Uw w (hw.trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL) _ (ArtinGaloisProofs.l1a.orb_fin _ _ (ArtinGaloisProofs.l1a.heckeElement_offDiag_eq_zero _ _)) U (fun g => by rw [hU]) f.1 f.2 g

theorem mem_GE_iff (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (hU : U = prodGL Uw) (S : Set (RamanujanSelberg.Pl D.K)) (hKO : ∀ w ∉ S, Uw w = RamanujanSelberg.KO w D.N)
    {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
    (i : ℕ) (x : HcV D U σ i) :
    x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i ↔ ∀ w (hw : w ∉ S) (j : Fin D.N), ∃ k : ℕ,
      ((CohomologyEndomorphism₂ D U σ (opF D U σ (standardHeckeOperator D w (j.val + 1)) (hU ▸ standardHeckeOperator_hecke D Uw w (hKO w hw) (j.val + 1))) i -
        ev D w (j.val + 1) (A w) • 1) ^ k) x = 0 := by
  have hU' : ∀ g, g ∈ U ↔ g ∈ prodGL Uw := fun g => by rw [hU]
  constructor
  · intro hx w hw j
    simp only [GeneralisedHeckeEigenspace₂, Submodule.mem_iInf] at hx
    have hxp := hx w hw ⟨j.val + 1, by omega⟩ (SymplecticTransfer.unif w) (ArtinGaloisProofs.l1a.unif_isUniformizer D w) _ (ArtinGaloisProofs.l1a.loc_is D w (j.val + 1)) _
      (isHk_standardHeckeOperator D U Uw hU w (hKO w hw) (j.val + 1) σ)
    exact (Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun a b hab y hy => by
        rw [LinearMap.mem_ker] at hy ⊢
        rw [← Nat.sub_add_cancel hab, pow_add, Module.End.mul_apply, hy, map_zero])).1 hxp
  · intro h
    simp only [GeneralisedHeckeEigenspace₂, Submodule.mem_iInf]
    intro w hw j ϖ hϖ t ht φ hφ
    by_cases hj : j.val = 0
    · rw [hj] at ht
      rw [loc_zero D ht] at hφ
      refine Submodule.mem_iSup_of_mem 1 ?_
      have hev : ev D w j.val (A w) = 1 := by simp [hj, ev, Multiset.esymm]
      rw [LinearMap.mem_ker, heckeEnd_one D hφ, hev, pow_one, one_smul, sub_self, LinearMap.zero_apply]
    · have hjN : j.val - 1 < D.N := by omega
      have e : (j : ℕ) = (j.val - 1) + 1 := by omega
      obtain ⟨k, hk⟩ := h w hw ⟨j.val - 1, hjN⟩
      have hφ' := heckeOperator_eq_of_coset_eq D U hφ (isHk_standardHeckeOperator D U Uw hU w (hKO w hw) (j.val - 1 + 1) σ)
        (unif_class D U Uw hU' w (hKO w hw) _ hϖ (ArtinGaloisProofs.l1a.unif_isUniformizer D w) (e ▸ ht) (ArtinGaloisProofs.l1a.loc_is D w (j.val - 1 + 1)))
      refine Submodule.mem_iSup_of_mem k ?_
      rw [LinearMap.mem_ker, hφ', e]
      exact hk
end ArtinGaloisProofs.c1
