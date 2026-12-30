import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.UnipotentMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.JordanTypeLift
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.UnlinkedSupports
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.MonodromyLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.MonodromyStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.Y
namespace InertialTypeEquations
variable {l n s : ℕ} [Fact l.Prime]

theorem z_fac {A : Type} [Ring A] (w : Aˣ) (m : ℤ) :
    ∃ u : A, Commute ((w : A) - 1) u ∧ ((w ^ m : Aˣ) : A) - 1 = ((w : A) - 1) * u := by
  have c0 : Commute ((w : A) - 1) (w : A) := (Commute.refl _).sub_left (Commute.one_left _)
  have nat : ∀ k : ℕ, ∃ u : A, Commute ((w : A) - 1) u ∧ ((w ^ k : Aˣ) : A) - 1 = ((w : A) - 1) * u := fun k =>
    ⟨∑ i ∈ Finset.range k, (w : A) ^ i, Commute.sum_right _ _ _ fun i _ => c0.pow_right i, by
      rw [mul_geom_sum, Units.val_pow_eq_pow_val]⟩
  cases m with
  | ofNat k => simpa using nat k
  | negSucc k =>
    obtain ⟨u, cu, e⟩ := nat (k + 1)
    have c1 : Commute ((w : A) - 1) ((w ^ (k + 1) : Aˣ) : A) := by
      rw [Units.val_pow_eq_pow_val]
      exact c0.pow_right _
    refine ⟨u * (-(((w ^ (k + 1))⁻¹ : Aˣ) : A)), cu.mul_right c1.units_inv_right.neg_right, ?_⟩
    rw [zpow_negSucc, ← mul_assoc, ← e, mul_neg, sub_mul, Units.mul_inv, one_mul, neg_sub]

theorem jordanTypeEquations_zpow {F : Type} [Field F] {b : Fin s → ℕ} {w : GL (Fin n) F} (h : TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) w.val) (m : ℤ) :
    TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (w ^ m).val := by
  obtain ⟨h1, h2⟩ := (PolarisedDeformation.mt1.jordanTypeEquations_iff b _).1 h
  have e := PolarisedDeformation.mt1.sum_eq h1
  obtain ⟨u, cu, eu⟩ := z_fac w m
  refine (PolarisedDeformation.mt1.jordanTypeEquations_iff b _).2 ⟨?_, fun I => ?_⟩
  · rw [e] at h1 ⊢
    exact PolarisedDeformation.mt1.charpoly_of_nil ⟨n, RankTwoModularityLifting.UnipotentMatrixRanks.z_nil (PolarisedDeformation.mt1.nil_of_charpoly h1) m⟩
  · rw [eu, cu.mul_pow]
    exact (Matrix.rank_mul_le_left _ _).trans (h2 I)

theorem typeIdeal_eq_bot {A : Type} [CommRing A] {b : Fin s → ℕ} {c : Fin s → A} {σ : Matrix (Fin n) (Fin n) A}
    (h : TameTaylorWilesSystems.JordanTypeEquations b c σ) : TameTaylorWilesSystems.tyI b c σ = ⊥ := by
  refine eq_bot_iff.2 (Ideal.span_le.2 ?_)
  rintro r (⟨i, rfl⟩ | ⟨I, u, v, rfl⟩)
  · simp [h.1]
  · simpa using h.2 I u v

theorem typeIdeal_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (b : Fin s → ℕ) (w : GL (Fin n) A) :
    (TameTaylorWilesSystems.tyI b (fun _ => 1) w.val).map f = TameTaylorWilesSystems.tyI b (fun _ => 1) (Matrix.GeneralLinearGroup.map f w).val := by
  rw [TameTaylorWilesSystems.TameRingJordanTypes.typeIdeal_map₂]
  congr 1
  ext
  simp

theorem typeIdeal_eq_bot_iff {b : Fin s → ℕ} (w : GL (Fin n) (Ol l)) : TameTaylorWilesSystems.tyI b (fun _ => 1) w.val = ⊥ ↔
    TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) w).val := by
  rw [← Ideal.map_eq_bot_iff_of_injective (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective, typeIdeal_map]
  exact ⟨TameTaylorWilesSystems.HeckeEigensystems.jordanTypeEquations_of_tyI, typeIdeal_eq_bot⟩

theorem jordanTypeEquations_inertia_of_generator {K : Fld} {P : Ideal Zb} {R : Rep n (Ol l)} {τ : G} {b : Fin s → ℕ} (hτ : TameTaylorWilesSystems.GeneratesProLInertia l K P τ)
    (hR : IsRep (loc K P) R) (hr : ∀ g ∈ loc K P, red R g = 1) (h : TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val)
    {g : G} (hg : g ∈ Ine P ⊓ Gal K) : TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R g).val := by
  refine (typeIdeal_eq_bot_iff (R g)).1 (eq_bot_iff.2 fun x hx => RankTwoModularityLifting.UnipotentMatrixRanks.sep (l := l) fun ε he => ?_)
  obtain ⟨m, hm⟩ := RankTwoModularityLifting.UnipotentMatrixRanks.zp hτ hR hr hg he
  have h1 : TameTaylorWilesSystems.tyI b (fun _ => 1) (R τ ^ m).val = ⊥ := (typeIdeal_eq_bot_iff _).2 (by
    rw [map_zpow]
    exact jordanTypeEquations_zpow h m)
  have h2 := Ideal.mem_map_of_mem (RankTwoModularityLifting.UnipotentMatrixRanks.mk (l := l) ε he) hx
  rw [typeIdeal_map, ← hm, ← map_zpow, ← typeIdeal_map, h1, Ideal.map_bot] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2

theorem exists_card_le_sum_le_of_exact {s₀ : ℕ} {b : Fin s → ℕ} {b₀ : Fin s₀ → ℕ} {σ : Matrix (Fin n) (Fin n) (Ql l)}
    (h : TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) σ) (h₀ : TameTaylorWilesSystems.JordanTypeEquations b₀ (fun _ => 1) σ) (ex : TameTaylorWilesSystems.Exact b₀ σ) (I : Finset (Fin s)) :
    ∃ J : Finset (Fin s₀), J.card ≤ I.card ∧ ∑ j ∈ I, b j ≤ ∑ j ∈ J, b₀ j := by
  obtain ⟨h1, h2⟩ := (PolarisedDeformation.mt1.jordanTypeEquations_iff b _).1 h
  have e := PolarisedDeformation.mt1.sum_eq h1
  have e₀ := PolarisedDeformation.mt1.sum_eq ((PolarisedDeformation.mt1.jordanTypeEquations_iff b₀ _).1 h₀).1
  have le : ∑ j ∈ I, b j ≤ n := e ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ I)
  by_cases c : I.card ≤ s₀
  · obtain ⟨J, hJ, z⟩ := ex _ c
    have := h2 I
    exact ⟨J, hJ.le, by omega⟩
  · exact ⟨Finset.univ, by simp; omega, by omega⟩
end InertialTypeEquations
end AutomorphyLifting.Y
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice AutomorphyLifting.E.CMTypeTargetWeight AutomorphyLifting.X.MonodromyLiftingTowers
namespace InertialTypeEquations
variable {l n : ℕ} [Fact l.Prime]

theorem exists_representatives_containing (hFl : PolarisedDeformation.K.Fl) {F : Fld} (fF : FiniteDimensional ℚ F) {S : Set (Ideal Zb)} {B : Finset ℕ}
    (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P) {P₀ : Ideal Zb} (h₀ : P₀ ∈ S) :
    ∃ T : Finset (Ideal Zb), P₀ ∈ T ∧ GreenbergWilesCohomology.Reps F T ∧ (∀ P ∈ T, P ∈ S) ∧ ∀ P ∈ S, ¬ GreenbergWilesCohomology.Out F T P := by
  obtain ⟨T, z, a, b, c⟩ := hFl.2.2.1 S F B {P₀} fF hS ⟨by simpa using (hS _ h₀).1, by simp⟩ (by simpa using h₀)
  exact ⟨T, z (by simp), a, b, c⟩

theorem exists_exact_inertial_type_data (hTG : TameTaylorWilesSystems.T.TameGal) (hFl : PolarisedDeformation.K.Fl) (hJ : DworkFamily.T.UnipotentJordanForm) {K : Fld} {U : Set (Ideal Zb)} {R r : Rep n (Ol l)}
    (fd : Fd K) (dU : IsSplitPlaceSetAwayFromEll l K U) (nl : n < l) (cU : ∀ P ∈ U, loc K P ≤ Gal (cyc l))
    (tr : ∀ P ∈ U, ∀ g ∈ loc K P, red r g = 1)
    (nil : ∀ P ∈ U, ∀ x ∈ Ine P ⊓ Gal K, IsNilpotent ((gen R x).val - 1)) {P₀ : Ideal Zb} (h₀ : P₀ ∈ U) :
    ∃ Y : TameTypeData l n, Y.Ok K ∅ (red r) ∧ Y.U K = U ∧ P₀ ∈ Y.T ∧ ∀ P ∈ Y.T, TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (fun _ => 1) (gen R (Y.τ P)).val ∧
      TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val := by
  have fK : FiniteDimensional ℚ K := fd.1.fd
  obtain ⟨B, hB⟩ := dU.fin
  obtain ⟨T, m₀, rT, tT, cT⟩ := exists_representatives_containing hFl (F := kp K) (S := U) (B := B) fd.1.tr.1
    (fun P hP => ⟨dU.max P hP, hB P hP⟩) h₀
  have place : ∀ P, ∃ (s : ℕ) (nf : Fin s → ℕ) (τ : G) (cc : Fin s → Ql l), P ∈ U → TameTaylorWilesSystems.GeneratesProLInertia l K P τ ∧
      ∑ j, nf j = n ∧ (∀ j, 0 < nf j) ∧ Function.Injective cc ∧
      (∀ j, cc j ^ TameTaylorWilesSystems.residueFieldCard₃ K P = cc j ∧ ‖cc j - 1‖ < 1) ∧
      TameTaylorWilesSystems.JordanTypeEquations nf (fun _ => 1) (gen R τ).val ∧ TameTaylorWilesSystems.Exact nf (gen R τ).val := fun P => by
    by_cases h : P ∈ U
    · obtain ⟨τ, hτ⟩ := (hTG l 0 (⊥ : Cf l) K P ⟨fK, dU.max P h, dU.ne P h⟩ inferInstance).1
      obtain ⟨s, m, pos, sum, te, ex⟩ := hJ l n (gen R τ).val (nil P h τ hτ.1)
      have hs : s ≤ n := by
        rw [← sum]
        calc s = ∑ _j : Fin s, 1 := by simp
          _ ≤ ∑ j, m j := Finset.sum_le_sum fun j _ => pos j
      refine ⟨s, m, τ, fun j => RankTwoModularityLifting.PrimeTypeCoefficientField.zt l ^ j.val, fun _ => ⟨hτ, sum, pos, fun i j e => ?_, fun j => ?_, te, ex⟩⟩
      · exact Fin.ext (RankTwoModularityLifting.PrimeTypeCoefficientField.isPrimitiveRoot_zt.pow_inj (lt_of_lt_of_le i.2 (hs.trans nl.le)) (lt_of_lt_of_le j.2 (hs.trans nl.le)) e)
      · have hy : (RankTwoModularityLifting.PrimeTypeCoefficientField.zt l ^ j.val) ^ l = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, RankTwoModularityLifting.PrimeTypeCoefficientField.isPrimitiveRoot_zt.pow_eq_one, one_pow]
        have hq : TameTaylorWilesSystems.residueFieldCard₃ K P % l = 1 % l := PolarisedDeformation.th3.q_mod fK (dU.max P h) (dU.ne P h) (cU P h)
        refine ⟨?_, TameTaylorWilesSystems.RootOfUnityCharacter₂.close_one (N := 1) (by rwa [pow_one])⟩
        rw [pow_eq_pow_mod _ hy, hq, ← pow_eq_pow_mod _ hy, pow_one]
    · exact ⟨0, Fin.elim0, 1, Fin.elim0, fun z => (h z).elim⟩
  choose sf nf τ cc hY using place
  let Y : TameTypeData l n := ⟨T, sf, nf, τ, cc⟩
  have hU : Y.U K = U := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out h
      exact dU.inv Q (tT Q hQ) g hg
    · exact cT P
  refine ⟨Y, ⟨rT, hU.symm ▸ dU, Set.empty_disjoint _, fun P hP => cU P (tT P hP), fun P hP => tr P (tT P hP),
    fun P hP => (hY P (tT P hP)).2.1, fun P hP => (hY P (tT P hP)).2.2.1, fun P hP => (hY P (tT P hP)).1,
    fun P hP => (hY P (tT P hP)).2.2.2.1, fun P hP => (hY P (tT P hP)).2.2.2.2.1⟩, hU, m₀,
    fun P hP => (hY P (tT P hP)).2.2.2.2.2⟩

theorem monodromy_exists_type_extension (hFl : PolarisedDeformation.K.Fl) {K L : Fld} [NumberField K] [NumberField L] {Y : TameTypeData l n} {ρ : Rep n (kl l)}
    (fK : Fd K) (fL : Fd L) (le : K ≤ L) (hom : IsHom (Gal K) ρ)
    (ok : Y.Ok K ∅ ρ) (sp : ∀ P ∈ Y.U K, loc K P ≤ Gal L) {P₀ : Ideal Zb} (h₀ : P₀ ∈ Y.T) :
    ∃ Y' : TameTypeData l n, P₀ ∈ Y'.T ∧ Y'.U L = Y.U K ∧ Y'.Ok L ∅ ρ ∧
      (∀ R : Rep n (Ol l), IsRep (Gal K) R → ExY Y R → ExY Y' R) ∧
      ∀ π : Cusp K (Fin n), (∀ P ∈ Y.T, HasParahoricFixedVector π P (Y.n P)) → ∀ P ∈ Y'.T, HasParahoricFixedVector π P (Y'.n P) := by
  have GK : Gal K ≤ Gal (kp K) := Gal_anti fK.1.le
  have GL' : Gal (kp L) ≤ Gal (kp K) := Gal_anti (maximalReal_mono le)
  obtain ⟨B, hB⟩ := ok.dv.fin
  let S : Set (Ideal Zb) := {P | ∃ Q ∈ Y.T, ∃ g ∈ Gal K, P = g • Q}
  have SU : ∀ P ∈ S, P ∈ Y.U K := by
    rintro _ ⟨Q, hQ, g, hg, rfl⟩ o
    exact o Q hQ ⟨g, GK hg, rfl⟩
  obtain ⟨T, m₀, rT, tT, cT⟩ := exists_representatives_containing hFl fL.1.tr.1 (S := S) (B := B)
    (fun P h => ⟨ok.dv.max P (SU P h), hB P (SU P h)⟩) (P₀ := P₀) ⟨P₀, h₀, 1, one_mem _, (one_smul _ _).symm⟩
  have ex : ∀ P, ∃ (Q : Ideal Zb) (g : G), P ∈ T → Q ∈ Y.T ∧ g ∈ Gal K ∧ P = g • Q := fun P => by
    by_cases h : P ∈ T
    · obtain ⟨Q, hQ, g, hg, e⟩ := tT P h
      exact ⟨Q, g, fun _ => ⟨hQ, hg, e⟩⟩
    · exact ⟨P, 1, fun z => (h z).elim⟩
  choose q g hq using ex
  let Y' : TameTypeData l n := ⟨T, fun P => Y.s (q P), fun P => Y.n (q P), fun P => g P * Y.τ (q P) * (g P)⁻¹, fun P => Y.c (q P)⟩
  have hU : Y'.U L = Y.U K := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, t, ht, rfl⟩ := not_out h
      exact ok.dv.inv Q (SU Q (tT Q hQ)) t (GL' ht)
    · intro h
      obtain ⟨Q, hQ, t, ht, rfl⟩ := not_out h
      by_cases tK : t ∈ Gal K
      · exact cT _ ⟨Q, hQ, t, tK, rfl⟩
      · obtain ⟨c, hc⟩ := mh1.exists_conj
        obtain ⟨Q', hQ', u, hu', e⟩ := not_out (cT _ ⟨Q, hQ, c * t,
          fK.1.two c (hu.conj_mem hc) t ht (fK.1.cx c hc) tK, rfl⟩)
        intro o
        refine o Q' hQ' ⟨c⁻¹ * u, mul_mem (inv_mem (PolarisedDeformation.hu.conj_mem hc)) hu', ?_⟩
        rw [mul_smul, ← e, mul_smul, inv_smul_smul]
  have back : ∀ P ∈ T, ∀ x ∈ loc L P, (g P)⁻¹ * x * g P ∈ loc K (q P) := fun P h x hx => by
    obtain ⟨a, b, c⟩ := hq P h
    exact (loc_smul fK.1 (GK b)).1 (c ▸ loc_mono le hx)
  have conj : ∀ (a x : G), x = a * (a⁻¹ * x * a) * a⁻¹ := fun a x => by group
  refine ⟨Y', m₀, hU, ⟨rT, hU.symm ▸ mt1.isSplitPlaceSetAwayFromEll_of_le fK fL le ok.dv, Set.empty_disjoint _, fun P h x hx => ?_,
    fun P h x hx => ?_, fun P h => ok.sum _ (hq P h).1, fun P h => ok.pos _ (hq P h).1, fun P h => ?_,
    fun P h => ok.inj _ (hq P h).1, fun P h j => ?_⟩, fun R rep hR P h => ?_, fun π hπ P h => ?_⟩
  · rw [conj (g P) x]
    exact (mm1.galOver_cyc l).2 _ (Gal_bot _) _ (ok.q _ (hq P h).1 (back P h x hx))
  · rw [conj (g P) x, isHom_map_conj₃ hom (hq P h).2.1 (loc_le (back P h x hx)), ok.triv _ (hq P h).1 _ (back P h x hx)]
    simp
  · refine mt1.lgen_of_inertia_eq (inertia_inf_gal_eq_of_decomposition_le le (sp P (SU P (tT P h)))).symm ?_
    have := inertiaGenerator_smul (hq P h).2.1 (ok.gen _ (hq P h).1)
    rwa [← (hq P h).2.2] at this
  · have e : TameTaylorWilesSystems.residueFieldCard₃ L P = TameTaylorWilesSystems.residueFieldCard₃ K (q P) := by
      have e1 : GaloisComparison.qq L P = GaloisComparison.qq K P := residueCard_eq_of_split₂ le (rT.1 P h) (sp P (SU P (tT P h)))
      have := ok.reps.1 _ (hq P h).1
      have b := (hq P h).2.1
      have e2 := qq_smul_eq_of_conj_mem (K := K) (P := q P) (g := g P) (fun x hx => mul_mem (mul_mem b hx) (inv_mem b))
        (fun x hx => mul_mem (mul_mem (inv_mem b) hx) b)
      rw [← (hq P h).2.2] at e2
      exact e1.trans e2
    rw [e]
    exact ok.root _ (hq P h).1 j
  · exact jordanTypeEquations_and_exact_conj rep (hq P h).2.1 (ok.gen _ (hq P h).1).1.2 (hR _ (hq P h).1)
  · have := parahoricFixed_smul (hq P h).2.1 (hπ _ (hq P h).1)
    rwa [← (hq P h).2.2] at this
end InertialTypeEquations
end AutomorphyLifting.Y
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice AutomorphyLifting.E.CMTypeTargetWeight AutomorphyLifting.X.MonodromyLiftingTowers
namespace InertialTypeEquations

def MoO {l n : ℕ} [Fact l.Prime] (K : Fld) (ι : Ql l ≃+* ℂ) (R : Rep n (Ol l)) (P : Ideal Zb) : Prop :=
  ∃ (M : Fld) (_ : NumberField M) (A : Cusp M (Fin n)), FieldTower₃ K M ∧ IsUnitaryConjSelfDual A ∧ IsAttachedHalfExponent A ι (hf n) R ∧ ∃ g ∈ Gal K,
    ∃ τ ∈ Ine P ⊓ Gal K, ∃ (s : ℕ) (b : Fin s → ℕ), TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val ∧
      TameTaylorWilesSystems.Exact b (gen R τ).val ∧ HasParahoricFixedVector A (g • P) b

theorem raise' (hR : LevelRaisingWithDrift) (hH : HarrisStepWithLevel) (hC : CrystallineWeightBounds) (hB : AutomorphyLifting.T.BfF) (hJ : DworkFamily.T.UnipotentJordanForm) (hTG : TameTaylorWilesSystems.T.TameGal)
    (hAt : E.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hK : PolarisedDeformation.K.Kill) (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) (n : ℕ) :
    ∃ C : ℕ, ∀ (l s : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι h (π : Cusp K (Fin n))
    (r R : Rep n (Ol l)) (U : Set (Ideal Zb)), C < l → HasBigImageAndCyclotomicIndex l n K R → Sw K ι s h π r R U →
    (∀ P : Ideal Zb, P.IsMaximal → Sph π P) → (∀ P ∈ U, loc K P ≤ Gal (cyc l)) →
    (∀ P ∈ U, ∀ g ∈ loc K P, red r g = 1) → (∀ P ∈ U, ∀ x ∈ Ine P ⊓ Gal K, IsNilpotent ((gen R x).val - 1)) →
    ∀ P₀ ∈ U, MoO K ι R P₀ := by
  obtain ⟨C₁, h1⟩ := hR n
  obtain ⟨C₂, h2⟩ := hH n
  refine ⟨C₁ + C₂ + n, ?_⟩
  intro l s _ K _ ι h π r R U lC kp0 sw sph cU tr nil P₀ h₀
  have lp : l.Prime := Fact.out
  have n1 := sw.rg.one
  have n0 : 0 < n := by omega
  have fK := sw.rg.fd
  have s0 := sw.odd.pos
  obtain ⟨t, ht⟩ := sw.odd
  have ha : 2 * (-((n : ℤ) - 1) * t) = ((n : ℤ) - 1) * (1 - s) := by
    rw [ht]
    push_cast
    ring
  generalize -((n : ℤ) - 1) * t = a at ha
  obtain ⟨Y, ok, hYU, m₀, hty⟩ := exists_exact_inertial_type_data (R := R) (r := r) hTG hFl hJ fK sw.dv (by omega) cU tr nil h₀
  subst hYU
  have bigr := LiftBaseChangeFields.big_iso sw.tgt.iso sw.big
  have irr : Irr (Gal K) (red r) := Irr.mono bigr.1 inf_le_left
  have nn : n ≤ n * n := Nat.le_mul_of_pos_right n n0
  obtain ⟨T₁, rT, tT, cT⟩ := reps_of hFl fK.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}) (B := {l})
    fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  obtain ⟨lo, hi, hc⟩ := hC l n K ι (wc n s a K)
  have isoL : ∀ σ ∈ Lifts (Gal K) (red r), AutomorphyLiftingStatement.Iso (Gal K) (red r) (red σ) := fun σ hσ =>
    ⟨1, fun g hg => by simp [hσ.2 g hg]⟩
  obtain ⟨π₅, σ, rg5, w5, at5, li5, lv5, ex5⟩ := h1 l K ι (wc n s a K) π r Y T₁ lo hi R (by omega)
    ⟨sw.rg, (Wt_wc_iff_AP s0 ha).2 sw.ap, (hB l (n * n) K lp).2.1 n nn sw.bf, lt_of_le_of_lt nn kp0.2, sw.att, bigr, ok,
      fun P m _ => sph P m, fun P hP => parahoricFixed_of_spherical (ok.pos P hP) (ok.sum P hP) (sph P (ok.reps.1 P hP))⟩
    rT (fun P hP => (tT P hP).2)
    (fun P m hl => by
      obtain ⟨Q, hQ, g, hg, e⟩ := not_out (cT P ⟨m, hl⟩)
      exact ⟨Q, hQ, g, hg, e⟩)
    (fun π' σ rg w at' li sp P hP hl => hc π' σ n1 rg.conjSelfDual₂ w at' (irr.iso (isoL σ li)) P (tT P hP).1 hl
      (sp P (tT P hP).1 hl)) sw.tgt.rep sw.tgt.iso hty
  have u5 := rg5.conjSelfDual₂.1
  obtain ⟨B₅, hB₅⟩ := (hLo n K π₅ ⊥ n0 fK u5).2.2.1
  obtain ⟨B, hBU⟩ := ok.dv.fin
  let Z : Set (Ideal Zb) := {P | P.IsMaximal ∧ P ∉ Y.U K ∧ ¬ Sph π₅ P}
  have zB : ∀ P ∈ Z, ¬ Off (B ∪ B₅) P := fun P hP o =>
    hP.2.2 (hB₅ P hP.1 fun p hp => o p (Finset.mem_union_right _ hp))
  obtain ⟨N, fN, -, hk⟩ := hK n K π₅ Z (B ∪ B₅) fK u5 zB
  obtain ⟨L, tL, fL, kpL, sU, sZ⟩ := tow hFl hIm fK sw.tgt.rep kp0 fN (S := Y.U K) (Z := Z) (B := B ∪ B₅)
    (fun P hP => ⟨ok.dv.max P hP, fun o => hBU P hP fun p hp => o p (Finset.mem_union_left _ hp)⟩)
    (fun P hP => ⟨hP.1, zB P hP⟩) ok.dv.inv
    (fun P hP g hg => ⟨max_smul hP.1 g, fun z => hP.2.1 (by simpa using ok.dv.inv _ z g⁻¹ (inv_mem hg)),
      fun z => hP.2.2 (by
        simpa using ((hLo n K π₅ (g • P) n0 fK u5).2.2.2.2.2.2.2.2.2.2 g⁻¹ (inv_mem hg) rg5.conjSelfDual₂).2.1 z)⟩)
    fun P hP => hP.2.1
  have := mt1.nf fL
  have le := le_of_fieldTower₃ tL
  have isoR : AutomorphyLiftingStatement.Iso (Gal L) (red R) (red σ) := (sw.tgt.iso.trans (isoL σ li5)).mono (Gal_anti le)
  have A := (hAt l n K ι π₅ (hf n) σ).2 n0 u5 at5
  obtain ⟨π₆, u6, bc6⟩ := A.2.2.2.2.2.2 L tL (TensorProductLifting.irr_gen ((Irr.mono kpL.1.1 inf_le_left).iso isoR))
  have at6 : IsAttachedHalfExponent π₆ ι (hf n) σ := (A.1 L π₆ le).1 bc6
  have up := hUp n K L π₅ π₆ fK tL u5 u6 bc6
  have okσ : Y.Ok K ∅ (red σ) := { ok with triv := fun P hP g hg => (li5.2 g hg.2).trans (ok.triv P hP g hg) }
  obtain ⟨Y', m₁, hU', ok', ex', par'⟩ := monodromy_exists_type_extension hFl fK fL le li5.1.1.red okσ sU m₀
  have sph6 : ∀ P : Ideal Zb, P.IsMaximal → P ∉ Y'.U L → Sph π₆ P := fun P m hP => by
    rw [hU'] at hP
    by_cases z : Sph π₅ P
    · exact (up.2.2.2.2.2.2 P).2.1 z
    · refine (hk L π₆ tL u6 bc6 P ⟨m, hP, z⟩ (sZ P ⟨m, hP, z⟩).2).1 ?_
      exact ((lv5.out P m hP fun hl => z (lv5.ell P m hl)).resolve_left z).2
  have fdK : FiniteDimensional ℚ K := fK.1.fd
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  obtain ⟨M, _, A', t4, cA, aA, g, hg, pA⟩ := h2 l s L ι h π₆ σ R Y' (by omega) kpL.2
    ⟨sw.nd, sw.odd, sw.ns, (hB l _ K lp).1 L sw.bf tL, (hB l _ K lp).1 L sw.bs tL,
      ⟨n1, fL, up.2.1 rg5.conjSelfDual₂, regularAlgebraic_baseChange_of_tower hUp fK tL u5 u6 bc6 rg5.ra, up.2.2.2.1 rg5.gd⟩,
      (up.2.2.2.2.2.1 s).1 ((Wt_wc_iff_AP s0 ha).1 w5), at6, sph6, ok'.dv,
      ⟨sw.tgt.rep.mono (Gal_anti le), DworkFamily.BrauerDescentCMFields.pol_mono fK fL le sw.tgt.pol, isoR, fun P m hP hl g hg =>
        sw.tgt.unr P m (hU' ▸ hP) hl g ⟨hg.1, Gal_anti le hg.2⟩⟩, kpL.1,
      fun P m hl => by
        have z := Lw.res n l K L P R R ⟨fdK, m, hl⟩ ⟨fL.1.fd, m, hl⟩ (loc_mono le) (sw.tgt.rep.mono loc_le)
          (sw.tgt.rep.mono (loc_le.trans (Gal_anti le))) (.refl _ _)
        exact ⟨z.1 (sw.ht P m hl).1, z.2 _ (sw.ht P m hl).2.1, (sw.ht P m hl).2.2⟩, sw.weightSubLt⟩ ok'
    (fun P hP => by
      have z := par' π₅ lv5.par P hP
      exact (((up.2.2.2.2.2.2 P).2.2.2.2.1 (kb.iwa_of_parF z)).1 _ _).1 z)
    (ex' σ li5.1 ex5) (ex' R sw.tgt.rep hty) P₀ m₁
  have z := (ok'.gen P₀ m₁).1
  exact ⟨M, inferInstance, A', tL.trans t4, cA, aA, g, Gal_anti le hg, Y'.τ P₀, ⟨z.1, Gal_anti le z.2⟩, _, Y'.n P₀,
    (ex' R sw.tgt.rep hty P₀ m₁).1, (ex' R sw.tgt.rep hty P₀ m₁).2, pA⟩
end InertialTypeEquations
end AutomorphyLifting.Y
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice AutomorphyLifting.E.CMTypeTargetWeight AutomorphyLifting.X.MonodromyLiftingTowers
namespace InertialTypeEquations

theorem core (hW : E.JacobiSumWeightsMetabelianRigidity) (hR : LevelRaisingWithDrift) (hH : HarrisStepWithLevel) (hC : CrystallineWeightBounds) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : AutomorphyLifting.T.BfF)
    (hQ : DworkFamily.T.GrothendieckQuasiUnipotence) (hJ : DworkFamily.T.UnipotentJordanForm) (hTG : TameTaylorWilesSystems.T.TameGal) (hAt : E.At) (hWt : WtEx) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo)
    (hK : PolarisedDeformation.K.Kill) (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) (n : ℕ) : ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime]
    (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (r R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), C < l → 1 < n →
    Fd K → n * n < (Gal (cyc l)).relIndex (Gal K) → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → IsPolarisedLift K R r →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧ PadicHodge.D.dR n l K P R h ∧ Regular n P h) →
    ∀ (P₀ : Ideal Zb) (N₀ : Fld), P₀.IsMaximal → (l : Zb) ∉ P₀ → FiniteDimensional ℚ N₀ →
    (∃ (K₂ : Fld) (_ : NumberField K₂) (π₂ : Cusp K₂ (Fin n)), FieldTower₃ K K₂ ∧ IsWeakBaseChangeOf π π₂ ∧ Rg π₂ ∧ IsAttachedHalfExponent π₂ ι (hf n) r ∧
      IsDefiniteUnitaryBaseField l n K₂ ∧ Irr (Gal K₂) (red r) ∧ Spl K₂ P₀ ∧ loc K₂ P₀ ≤ Gal (cyc l) ∧ ∀ g ∈ loc K₂ P₀, red R g = 1) ∧
    ∃ K₃, FieldTower₃ K K₃ ∧ loc K₃ P₀ ≤ Gal N₀ ∧ MoO K₃ ι R P₀ := by
  obtain ⟨C, hC'⟩ := raise' hR hH hC hB hJ hTG hAt hUp hLo hK hFl hIm n
  refine ⟨C + 2 * n, ?_⟩
  intro l _ K _ ι π r R h lC n1 fK idx cπ ra att lf hl P₀ N₀ m₀ l₀ f₀
  have lp : l.Prime := Fact.out
  have n0 : 0 < n := by omega
  have uπ : π.Unitary := cπ.1
  have fdK : FiniteDimensional ℚ K := fK.1.fd
  obtain ⟨s, os, ls, spr⟩ := spread (hWt l n K R h n0 fK.1 lf.rep
    ((TensorProductLifting.irr_gen lf.big.1).mono inf_le_left) lf.pol fun P m z => (hl P m z).2.1)
  have s0 := os.pos
  obtain ⟨t, ht⟩ := id os
  have ha : 2 * (-((n : ℤ) - 1) * t) = ((n : ℤ) - 1) * (1 - s) := by
    rw [ht]
    push_cast
    ring
  generalize -((n : ℤ) - 1) * t = a at ha
  obtain ⟨X, fX, gX, tX, hX⟩ := exists_field_preserving_bigImage hIm fK lf.rep ⟨lf.big, idx⟩
  obtain ⟨K₁, t1, -, dj, bf1, -⟩ := (hB l (n * n * s) K lp).2.2 X fK fX gX
  have kp1 := hX K₁ (le_of_fieldTower₃ t1) dj
  obtain ⟨B₀, hB₀, o₀⟩ : ∃ B₀ : Finset ℕ, (∀ P' : Ideal Zb, P'.IsMaximal → Off B₀ P' → Sph π P') ∧ ¬ Off B₀ P₀ := by
    obtain ⟨B₀, hB₀⟩ := (hLo n K π ⊥ n0 fK uπ).2.2.1
    have := m₀
    obtain ⟨p, pp, hp⟩ := CharactersWithLocalConditions.exists_prime_under P₀
    exact ⟨insert p B₀, fun P m o => hB₀ P m fun q hq => o q (Finset.mem_insert_of_mem hq),
      fun o => o p (by simp) pp hp⟩
  obtain ⟨B₁, hB₁⟩ := lf.ae
  obtain ⟨N₁, f1, le0, hN₁⟩ : ∃ N : Fld, FiniteDimensional ℚ N ∧ N₀ ≤ N ∧ ∀ (K' : Fld) [NumberField K']
      (π' : Cusp K' (Fin n)), FieldTower₃ K K' → π'.Unitary → IsWeakBaseChangeOf π π' → ∀ P : Ideal Zb, P.IsMaximal → loc K' P ≤ Gal N →
      HasIwahoriFixedVector π' P := by
    obtain ⟨N₁, f1, hN₁⟩ := hIw n K π n0 fK uπ
    exact ⟨N₁ ⊔ N₀, fd_sup f1 f₀, le_sup_right, fun K' _ π' a b c P m z =>
      hN₁ K' π' a b c P m (z.trans (Gal_anti le_sup_left))⟩
  obtain ⟨B, hBdef⟩ : ∃ B, insert l (B₀ ∪ B₁) = B := ⟨_, rfl⟩
  have lB : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B P := fun P h o => o l (by simp [← hBdef]) lp h
  have oB : ∀ {P : Ideal Zb}, Off B P → Off B₀ P ∧ Off B₁ P := fun o => off_of (hBdef ▸ o)
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P}
  obtain ⟨Nq, fq, -, kq⟩ := DworkFamily.ClearedFamilyPolarisation.exists_field_inertia_unipotent_uniform hQ hFl fdK lf.rep (Z := U) (B := B) fun P h => h
  obtain ⟨N, fN, nN, KN, XN, hCr⟩ := cris_ex (n := n) (l := l) hFl fdK
    (fd_sup (fd_sup f1 (fd_cyc (pow_pos lp.pos n))) (fd_sup (fd_sup fX fq) (fd_cyc lp.pos))) lf.rep
    fun P m h => (hl P m h).1
  have tw : ∀ {k M : Fld}, Fd k → K ≤ k → HasBigImageAndCyclotomicIndex l n k R → FiniteDimensional ℚ M → ∃ k', FieldTower₃ k k' ∧ Fd k' ∧
      HasBigImageAndCyclotomicIndex l n k' R ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl k' P ∧ loc k' P ≤ Gal M := fun f le k fM => by
    obtain ⟨k', a, b, c, -, d⟩ := tow hFl hIm f (lf.rep.mono (Gal_anti le)) k fM (S := ∅)
      (Z := {P | P.IsMaximal ∧ ¬ Off B P}) (B := B) (fun _ z => z.elim) (fun _ z => z) (fun _ z => z.elim)
      (fun P z g _ => ⟨max_smul z.1 g, by rw [off_smul]; exact z.2⟩) fun _ _ z => z
    exact ⟨k', a, b, c, fun P m o => d P ⟨m, o⟩⟩
  obtain ⟨K₂, t2, f2, kp2, tb⟩ := tw bf1.fd (le_of_fieldTower₃ t1) kp1 fN
  have big2 := kp2.1
  have t12 : FieldTower₃ K K₂ := t1.trans t2
  have : FiniteDimensional ℚ K₂ := f2.1.fd
  have : FiniteDimensional ℚ N := fN
  have : NumberField K₂ := mt1.nf f2
  have irr2 : Irr (Gal K₂) (red r) :=
    (Irr.mono big2.1 inf_le_left).iso (lf.iso.mono (Gal_anti (le_of_fieldTower₃ t12)))
  have A₁ := (hAt l n K ι π (hf n) r).2 n0 uπ att
  obtain ⟨π₂, u2, bc2⟩ := A₁.2.2.2.2.2.2 K₂ t12 (TensorProductLifting.irr_gen irr2)
  have att2 : IsAttachedHalfExponent π₂ ι (hf n) r := (A₁.1 K₂ π₂ (le_of_fieldTower₃ t12)).1 bc2
  have up2 := hUp n K K₂ π π₂ fK t12 uπ u2 bc2
  have sph2 : ∀ P : Ideal Zb, Off B P → P.IsMaximal → Sph π₂ P := fun P o m =>
    (up2.2.2.2.2.2.2 P).2.1 (hB₀ P m (oB o).1)
  have rg : Rg π₂ := ⟨n1, f2, up2.2.1 cπ, regularAlgebraic_baseChange_of_tower hUp fK t12 uπ u2 bc2 ra, fun P m => by
    by_cases o : Off B P
    · exact .inr (sph2 P o m)
    · exact .inl (tb P m o).1⟩
  have bf2 : IsDefiniteUnitaryBaseField l (n * n * s) K₂ := (hB l _ K₁ lp).1 K₂ bf1 t2
  have dv : IsSplitPlaceSetAwayFromEll l K₂ U := ⟨fun _ h => h.1, fun P h => (tb P h.1 h.2.1).1, fun P h => h.2.2,
    ⟨B, fun P h => h.2.1⟩, fun P h g _ => ⟨max_smul h.1 g, by rw [off_smul]; exact h.2.1,
      by rw [nat_smul_mem]; exact h.2.2⟩⟩
  have nn : n ≤ n * n := Nat.le_mul_of_pos_right n n0
  have nns : n * n ≤ n * n * s := Nat.le_mul_of_pos_right _ s0
  have U₀ : P₀ ∈ U := ⟨m₀, fun o => o₀ (oB o).1, l₀⟩
  refine ⟨⟨K₂, inferInstance, π₂, t12, bc2, rg, att2, (hB l _ K₂ lp).2.1 n (nn.trans nns) bf2, irr2,
    (tb P₀ m₀ U₀.2.1).1, (tb P₀ m₀ U₀.2.1).2.trans (Gal_anti ((le_sup_right.trans le_sup_right).trans XN)),
    fun g hg => tX g (Gal_anti ((le_sup_left.trans (le_sup_left.trans le_sup_right)).trans XN)
      ((tb P₀ m₀ U₀.2.1).2 hg))⟩, ?_⟩
  obtain ⟨π₃, r₃, c3, w3, at3, iso3, loc3⟩ := hW l n K₂ ι π₂ r U (wc n s a K₂) rg
    ((hB l _ K₂ lp).2.1 n (nn.trans nns) bf2) (progressionWeight_admissible s0 ha) att2 irr2 dv
    (fun P h => ⟨hN₁ K₂ π₂ t12 u2 bc2 P h.1
        (((tb P h.1 h.2.1).2).trans (Gal_anti ((le_sup_left.trans le_sup_left).trans XN))),
      ((tb P h.1 h.2.1).2).trans (Gal_anti ((le_sup_right.trans le_sup_left).trans XN))⟩)
    (fun P m h => by
      have := m
      exact (hCr P m h).2.trans (qq_le_of_local_galois_fixes (tb P m (lB P h)).2))
    (fun P m hU h => sph2 P (by
      by_contra o
      exact hU ⟨m, o, h⟩) m)
  have sm : ∀ P : Ideal Zb, Off B P → (l : Zb) ∉ P := fun P o h => lB P h o
  obtain ⟨N₃, f3, -, hk⟩ := hK n K₂ π₃ {P | P.IsMaximal ∧ ¬ Off B P} B f2 c3.1 fun P h => h.2
  obtain ⟨K₃, t3, f3', kp3, tb3⟩ := tw f2 (le_of_fieldTower₃ t12) kp2 f3
  have big3 := kp3.1
  have t13 : FieldTower₃ K K₃ := t12.trans t3
  have : NumberField K₃ := mt1.nf f3'
  have le23 : K₂ ≤ K₃ := le_of_fieldTower₃ t3
  have le13 : K ≤ K₃ := le_of_fieldTower₃ t13
  have isoR : AutomorphyLiftingStatement.Iso (Gal K₃) (red R) (red r₃) :=
    (lf.iso.mono (Gal_anti le13)).trans (iso3.mono (Gal_anti le23)).symm
  have A₃ := (hAt l n K₂ ι π₃ (hf n) r₃).2 n0 c3.1 at3
  obtain ⟨π₄, u4, bc4⟩ := A₃.2.2.2.2.2.2 K₃ t3 (TensorProductLifting.irr_gen ((Irr.mono big3.1 inf_le_left).iso isoR))
  have at4 : IsAttachedHalfExponent π₄ ι (hf n) r₃ := (A₃.1 K₃ π₄ le23).1 bc4
  have up4 := hUp n K₂ K₃ π₃ π₄ f2 t3 c3.1 u4 bc4
  have sph4 : ∀ P : Ideal Zb, P.IsMaximal → Sph π₄ P := fun P m => by
    by_cases o : Off B P
    · exact (up4.2.2.2.2.2.2 P).2.1 ((loc3 P m).2 (fun h => h.2.1 o) (sm P o))
    · refine (hk K₃ π₄ t3 u4 bc4 P ⟨m, o⟩ (tb3 P m o).2).1 ((loc3 P m).1 ?_)
      by_cases h : (l : Zb) ∈ P
      · exact .inr h
      · exact .inl ⟨m, o, h⟩
  have bf3 : IsDefiniteUnitaryBaseField l (n * n * s) K₃ := (hB l _ K₂ lp).1 K₃ bf2 t3
  have lN : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → loc K₃ P ≤ Gal N := fun P m o =>
    (loc_mono le23).trans (tb P m o).2
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  refine ⟨K₃, t13, (lN P₀ m₀ U₀.2.1).trans (Gal_anti ((le0.trans (le_sup_left.trans le_sup_left)).trans XN)), ?_⟩
  exact hC' l s K₃ ι h π₄ r₃ R U (by omega) kp3
    ⟨fun d => by have := Nat.le_of_dvd (by omega) d; omega, os, ls, (hB l _ K₃ lp).2.1 _ nns bf3,
      (hB l _ K₃ lp).2.1 _ (Nat.mul_le_mul_right s nn) bf3,
      ⟨n1, f3', up4.2.1 c3, regularAlgebraic_baseChange_of_tower hUp f2 t3 c3.1 u4 bc4 ⟨_, w3⟩, fun P m => .inr (sph4 P m)⟩,
      (up4.2.2.2.2.2.1 s).1 ((Wt_wc_iff_AP s0 ha).1 w3), at4, fun P m _ => sph4 P m, mt1.isSplitPlaceSetAwayFromEll_of_le f2 f3' le23 dv,
      ⟨lf.rep.mono (Gal_anti le13), DworkFamily.BrauerDescentCMFields.pol_mono fK f3' le13 lf.pol, isoR, fun P m hU hl g hg =>
        hB₁ P m (oB (by
          by_contra o
          exact hU ⟨m, o, hl⟩)).2 g ⟨hg.1, Gal_anti le13 hg.2⟩⟩, big3,
      fun P m z => by
        have r3 : IsRep (loc K₃ P) R := lf.rep.mono (loc_le.trans (Gal_anti le13))
        exact ⟨(Lw.res n l N K₃ P R R ⟨fN, m, z⟩ ⟨f3'.1.fd, m, z⟩ (fun x hx => ⟨hx.1, lN P m (lB P z) hx⟩)
          (lf.rep.mono (loc_le.trans (Gal_anti KN))) r3 (.refl _ _)).1 (hCr P m z).1,
          (Lw.res n l K K₃ P R R ⟨fdK, m, z⟩ ⟨f3'.1.fd, m, z⟩ (loc_mono le13)
            (lf.rep.mono loc_le) r3 (.refl _ _)).2 _ (hl P m z).2.1, (hl P m z).2.2⟩, spr⟩ sph4
    (fun P z => (lN P z.1 z.2.1).trans (Gal_anti ((le_sup_right.trans le_sup_right).trans XN)))
    (fun P z g hg => by
      obtain ⟨Y₀, hY₀⟩ := isoR
      rw [hY₀ g hg.2, tX g (Gal_anti ((le_sup_left.trans (le_sup_left.trans le_sup_right)).trans XN)
        (lN P z.1 z.2.1 hg))]
      simp)
    (fun P z x hx => kq P z x ⟨⟨hx.1, Gal_anti le13 hx.2⟩,
      Gal_anti ((le_sup_right.trans (le_sup_left.trans le_sup_right)).trans XN)
        (lN P z.1 z.2.1 ⟨Ine_le_Dec P hx.1, hx.2⟩)⟩) P₀ U₀
end InertialTypeEquations
end AutomorphyLifting.Y
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice AutomorphyLifting.E.CMTypeTargetWeight AutomorphyLifting.X.MonodromyLiftingTowers
open InertialTypeEquations

theorem exactMonodromy_of_galoisRepresentationExists (hH : HarrisStepWithLevel) (hD : ParDom) (h4 : AutomorphyLifting.X.G4W) (hHt : AutomorphyLifting.X.HtW) (hW : E.JacobiSumWeightsMetabelianRigidity) (hR : LevelRaisingWithDrift) (hC : CrystallineWeightBounds)
    (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : AutomorphyLifting.T.BfF) (hQ : DworkFamily.T.GrothendieckQuasiUnipotence) (hJ : DworkFamily.T.UnipotentJordanForm) (hTG : TameTaylorWilesSystems.T.TameGal) (hAt : E.At) (hWt : WtEx)
    (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hK : PolarisedDeformation.K.Kill) (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) (hG : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) :
    AutomorphyLifting.Y.ExactMonodromy := by
  intro n
  obtain ⟨C₁, h1⟩ := core hW hR hH hC hIw hB hQ hJ hTG hAt hWt hUp hLo hK hFl hIm n
  obtain ⟨C₂, h2⟩ := h4 n
  obtain ⟨C₃, h3⟩ := hHt n
  refine ⟨C₁ + C₂ + C₃ + 2 * n, ?_⟩
  intro l _ K _ ι π r lC n1 fK idx cπ ra att big sph P m hl iw s b pos sum
  have n0 : 0 < n := by omega
  have uπ : π.Unitary := cπ.1
  obtain ⟨cm, -⟩ := cπ.2
  obtain ⟨wt, w⟩ := id ra
  have ht := h3 l K ι π r wt n1 (fun d => by have := Nat.le_of_dvd (by omega) d; omega) cπ w att big
    (.inr ⟨by omega, idx⟩) sph
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) := AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen (Irr.mono big.1 inf_le_left))
  have lf : IsPolarisedLift K r r := ⟨att.1, ((hG l n K ι π n0 fK cπ ra).2 r att ss).1, ⟨1, fun g _ => by simp⟩, by
    obtain ⟨B, hB⟩ := att.2
    exact ⟨B, fun Q mQ o => (hB Q mQ o).2.1⟩, big⟩
  have co := h1 l K ι π r r _ (by omega) n1 fK idx cπ ra att lf (fun Q mQ z => ⟨⟨K, le_rfl, fK.1.fd, (ht Q mQ z).1⟩,
    (ht Q mQ z).2, fun j _ => ⟨Multiset.Nodup.map (fun i i' e => by
      have a := (w (ι.toRingHom.comp (j.comp (algebraMap K Qb)))).1
      have := i.2
      have := i'.2
      rcases lt_trichotomy i i' with c | c | c
      · have := a c.le
        have : i.val < i'.val := c
        omega
      · exact c
      · have := a c.le
        have : i'.val < i.val := c
        omega) Finset.univ.nodup, by simp⟩⟩) P
  constructor
  · intro par
    obtain ⟨⟨K₂, _, π₂, t, bc, rg, at2, bf, irr, spl, cy, tr⟩, -⟩ := co ⊥ m hl inferInstance
    have f2 : FiniteDimensional ℚ K₂ := rg.fd.1.fd
    obtain ⟨τ, hτ⟩ := (hTG l 0 (⊥ : Cf l) K₂ P ⟨f2, m, hl⟩ inferInstance).1
    have up := (hUp n K K₂ π π₂ fK t uπ rg.conjSelfDual₂.1 bc).2.2.2.2.2.2 P
    have ty := h2 l K₂ ι π₂ r P s b τ rg at2 bf (by omega) irr hl spl cy tr hτ (((up.2.2.2.2.1 iw).1 s b).1 par)
    exact ⟨K₂, f2, fun g hg => jordanTypeEquations_inertia_of_generator hτ (at2.1.mono loc_le) tr ty ⟨hg.1.1, hg.2⟩⟩
  · rintro ⟨N, fN, hN⟩
    obtain ⟨-, K₃, t, lN, M, _, A, t', cA, aA, g, hg, τ, hτ, s₀, b₀, te, ex, pA⟩ := co N m hl fN
    have le := le_of_fieldTower₃ t
    have tM := t.trans t'
    have gK := Gal_anti le hg
    have bc := (((hAt l n K ι π (hf n) r).2 n0 uπ att).1 M A (le_of_fieldTower₃ tM)).2 aA
    have iw' : HasIwahoriFixedVector π (g • P) :=
      ((hLo n K π P n0 fK uπ).2.2.2.2.2.2.2.2.2.2 g (Gal_anti fK.1.le gK) cπ).2.2.2.1 iw
    have p1 := ((((hUp n K M π A fK tM uπ cA.1 bc).2.2.2.2.2.2 (g • P)).2.2.2.2.1 iw').1 s₀ b₀).2 pA
    have p2 := parahoricFixed_smul (inv_mem gK) p1
    rw [inv_smul_smul] at p2
    exact hD n K π P s₀ s b₀ b n0 uπ p2 pos sum
      (exists_card_le_sum_le_of_exact (hN τ ⟨⟨hτ.1, Gal_anti le hτ.2⟩, lN ⟨Ine_le_Dec P hτ.1, hτ.2⟩⟩) te ex)
end AutomorphyLifting.Y
end
end
