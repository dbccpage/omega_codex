import Gln.Functoriality.SmallRank.LinearAlgebra.CommutingMatrices.CommonEigenvectors
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.MiddleDegreeStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.NumberFields.CMFields.UnramifiedPrimeNotSquare
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.ResiduePointsCoeffRing
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}

theorem alg_eq (R : UnitaryCohomologyData F E q N m) (o : OE E) :
    algebraMap (OE E) R.T o = R.cS (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) o) := rfl

theorem res_alg (R : UnitaryCohomologyData F E q N m) (h : R.Ok) (o : OE E) : R.res (algebraMap (OE E) R.T o) = rs E o := by
  rw [alg_eq, h.resS]
  congr 1
  exact (PolarisedDeformation.aug E q N).commutes o

theorem res_range (R : UnitaryCohomologyData F E q N m) (h : R.Ok) (hx : ∀ x : R.D.I, ∃ o : OE E, R.res (X x) = rs E o) (t : R.T) :
    R.res t ∈ (rs E).range := by
  have hA : ∀ a : Aco E q N m, R.res (C a) ∈ (rs E).range := by
    intro a
    induction a using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on' with
      | add p r hp hr =>
        rw [map_add, map_add, map_add]
        exact add_mem hp hr
      | monomial n c =>
        have e : AdjoinRoot.mk (∑ i ∈ Finset.range (l ^ m), Polynomial.X ^ i : Polynomial (PolarisedDeformation.DiamondGroupRing E q N)) (Polynomial.monomial n c) =
            AdjoinRoot.of _ c * AdjoinRoot.root _ ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        rw [e, map_mul, map_mul, map_pow, map_pow, h.resT, one_pow, mul_one]
        exact ⟨_, (h.resS c).symm⟩
  induction t using MvPolynomial.induction_on with
  | C a => exact hA a
  | add p r hp hr =>
    rw [map_add]
    exact add_mem hp hr
  | mul_X p i hp =>
    rw [map_mul]
    obtain ⟨o, ho⟩ := hx i
    exact mul_mem hp ⟨o, ho.symm⟩

theorem fin_quot (R : UnitaryCohomologyData F E q N m) (fd : FiniteDimensional ℚ_[l] E) (h : R.Ok)
    (hx : ∀ x : R.D.I, ∃ o : OE E, R.res (X x) = rs E o) : Finite (R.T ⧸ RingHom.ker R.res) := by
  have hf : Finite (rs E).range := (LocalLiftingRing.oEx l E fd).1
  have hs : ((R.res.range : Subring (kl l)) : Set (kl l)) ⊆ ((rs E).range : Subring (kl l)) := by
    rintro _ ⟨t, rfl⟩
    exact res_range R h hx t
  have : Finite R.res.range := (Set.toFinite (((rs E).range : Subring (kl l)) : Set (kl l))).subset hs
  exact Finite.of_equiv _ (RingHom.quotientKerEquivRange R.res).symm.toEquiv

theorem sig_inj (fd : FiniteDimensional ℚ_[l] E) (φ : OE E →+* ℂ) : Function.Injective φ := by
  have := DworkFamily.StableLatticeBoundedMonoid.pid E fd
  rw [injective_iff_map_eq_zero]
  intro o ho
  by_contra h0
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hne : RingHom.ker φ ≠ ⊥ := fun e => h0 (by
    have : o ∈ RingHom.ker φ := ho
    rw [e] at this
    exact this)
  have hmax : (RingHom.ker φ).IsMaximal := IsPrime.to_maximal_ideal hne
  have e := IsLocalRing.eq_maximalIdeal hmax
  have hl : (l : OE E) ∈ RingHom.ker φ := e ▸ LocalLiftingRing.mem_lam.2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  have : ((l : ℕ) : ℂ) = 0 := by simpa using hl
  exact (Nat.Prime.ne_zero Fact.out) (by exact_mod_cast this)

theorem ex_sig (ι : Ql l ≃+* ℂ) (hm : 0 < m) : Nonempty (Aco E q N m →+* ℂ) := by
  have h1 : 1 < l ^ m := Nat.one_lt_pow hm.ne' (Nat.Prime.one_lt Fact.out)
  have hz := (Complex.isPrimitiveRoot_exp (l ^ m) (by omega)).geom_sum_eq_zero h1
  let τ : OE E →+* ℂ := (ι : Ql l →+* ℂ).comp (OE E).subtype
  let f : PolarisedDeformation.DiamondGroupRing E q N →+* ℂ := τ.comp (PolarisedDeformation.aug E q N : PolarisedDeformation.DiamondGroupRing E q N →+* OE E)
  exact ⟨AdjoinRoot.lift f _ (by simpa [Polynomial.eval₂_finsetSum] using hz)⟩

theorem neat_level_of_lrg (hN : NeatLevelUnitary) (R : UnitaryCohomologyData F E q N m) (h : R.Ok) (h2 : l ≠ 2) {C₀ : ℕ} (hL : PolarisedDeformation.Lrg C₀ l F) :
    IsTorsionFreeLevel (unitaryRationalToAdelic F) R.Y.L.K := by
  have hw : (l : 𝓞 F) ∈ R.w₀.asIdeal := h.fs.2.2
  refine hN F R.Y.L.K R.w₀ l Fact.out h2 hw (TotallyRealModularity.StableLatticeIwasawa.absNorm_eq_and_notMem_sq_of_splitsCompletely hL.2 _ hw).2 fun k hk i j => ?_
  rw [R.Y.hK] at hk
  exact h.neat _ (Subgroup.mem_iInf.1 hk R.w₀) i j

section eig
variable {T V : Type} [CommRing T] [Algebra ℂ T] [AddCommGroup V] [Module T V]
def eigenvectorSubring (v : V) : Subring T where
  carrier := {t | ∃ z : ℂ, t • v = algebraMap ℂ T z • v}
  mul_mem' := by
    rintro s t ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b * a, by rw [mul_smul, hb, smul_comm, ha, map_mul, mul_smul]⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro s t ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [add_smul, ha, hb, map_add, add_smul]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro s ⟨a, ha⟩
    exact ⟨-a, by rw [neg_smul, ha, map_neg, neg_smul]⟩

theorem hp_mem {R₀ : Type} [CommRing R₀] (S : Subring R₀) (n q' : ℕ) (t : ℕ → R₀) (ht : ∀ j, t j ∈ S) (i : ℕ) :
    (UnitarySimilitudeShimura.hpoly n q' t).coeff i ∈ S := by
  rw [UnitarySimilitudeShimura.hpoly, Polynomial.finsetSum_coeff]
  refine sum_mem fun j _ => ?_
  rw [Polynomial.coeff_monomial]
  split_ifs
  · exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem (natCast_mem _ _) _)) (ht j)
  · exact zero_mem _
end eig

theorem eval_map {A I : Type} [CommRing A] (θ : MvPolynomial I A →+* ℂ) (t : MvPolynomial I A) :
    aeval (fun i => θ (X i)) (MvPolynomial.map (θ.comp C) t) = θ t := by
  induction t using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp
abbrev MiddleDegreeFlatCohomology (R : UnitaryCohomologyData F E q N m) (Λ : Type) [CommRing Λ] [Algebra (Aco E q N m) Λ] : Type :=
  coh R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))
abbrev modO (R : UnitaryCohomologyData F E q N m) (Λ : Type) [CommRing Λ] [Algebra (Aco E q N m) Λ] : Module (OE E) (MiddleDegreeFlatCohomology R Λ) :=
  Module.compHom _ (algebraMap (OE E) R.T)
theorem tower (R : UnitaryCohomologyData F E q N m) (Λ : Type) [CommRing Λ] [Algebra (Aco E q N m) Λ] :
    letI := modO R Λ
    IsScalarTower (OE E) R.T (MiddleDegreeFlatCohomology R Λ) :=
  letI := modO R Λ
  ⟨fun o t y => by
    show (o • t) • y = algebraMap (OE E) R.T o • t • y
    rw [Algebra.smul_def, mul_smul]⟩
end LocallySymmetricDeRham.ResiduePointsCoeffRing
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham
open LocallySymmetricDeRham.ResiduePointsCoeffRing in
set_option maxHeartbeats 1000000 in
theorem midOf_holds : MidOf := by
  intro hS6 hBC hChr hSat hClo hSQ hNL hCF hPt hEig hRed hRun hAco hAct hStr hComm hGlob hSy hyp226
  obtain ⟨C₁, h6⟩ := hS6
  obtain ⟨C₂, hNo⟩ := hNL
  refine ⟨max (max C₁ C₂) 5, ?_⟩
  intro l _ F _ _ ι E q N m R Λ _ _ M _ _ T ρ x hVA hU5 hL fd hOk hres hΛ hsur hM hSQT hprim hρ hρo hρx
  have hL1 : PolarisedDeformation.Lrg C₁ l F := ⟨lt_of_le_of_lt (by omega) hL.1, hL.2⟩
  have hL2 : PolarisedDeformation.Lrg C₂ l F := ⟨lt_of_le_of_lt (by omega) hL.1, hL.2⟩
  have hl2 : l ≠ 2 := by
    have := hL.1
    omega
  have hUn : UnitaryLift.Unr F := hU5.1.1
  have hU4 : UnitaryTraceFormula.IsLargeCMField F 4 := ⟨⟨hUn, fun w hw => le_trans (by norm_num) (hU5.1.2 w hw)⟩, hU5.2.1, hU5.2.2⟩
  obtain ⟨hFL, hRd⟩ := hAco l E q N m fd hOk.pos
  obtain ⟨σ₀⟩ := ex_sig (E := E) (q := q) (N := N) ι hOk.pos
  have hC := fun σ => hRun hAct hStr hComm hGlob hSy l F E q N m R σ hOk
  choose aσ haσ using fun σ => (hC σ).1
  obtain ⟨-, -, -, hOff, hFI, -⟩ := hC σ₀
  have hfin : Finite (Aco E q N m ⧸ RingHom.ker (algebraMap (Aco E q N m) Λ)) :=
    Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective hsur).symm.toEquiv
  obtain ⟨-, Φ, hΦ1, hΦ2, hΦ3, hΦ4⟩ := hBC l F E (Aco E q N m) R.D.I R.Y.L R.Y.a R.B
    (RingHom.ker (algebraMap (Aco E q N m) Λ)) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)) aσ fd hUn hFL hRd hOff
    (neat_level_of_lrg hyp226 R hOk hl2 hL) hFI hfin (fun σ t => haσ σ t)
  obtain ⟨h6a, h6b, h6c⟩ := h6 l F E q N m R Λ hVA hU5 hUn hL1 fd hOk hΛ hsur
  have := DworkFamily.StableLatticeBoundedMonoid.pid E fd
  have el : algebraMap (OE E) R.T (l : OE E) = (l : R.T) := map_natCast _ _
  obtain ⟨P₀, f₀, c₀, hs₀, hk₀⟩ := hSQT
  obtain ⟨P, f, fsur, ftor⟩ := hSQ (OE E) R.T
    (coh R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)))
    (coh R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) ((unitaryRationalToAdelic F).comp (siegel F).subtype) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))) M
    (resSiegel R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))).hom
    (RingHom.ker R.res) (l : OE E) (RingHom.ker_isPrime _) hM (fun t ht => hprim t ht) (fin_quot R fd hOk hres)
    ⟨P₀, f₀, c₀, hs₀, fun x hx => by rw [el]; exact hk₀ x hx⟩ (fun c => by rw [el]; exact h6c c) h6b
  letI := modO R Λ
  haveI := tower R Λ
  have h6a' : Module.Finite (OE E) (MiddleDegreeFlatCohomology R Λ) := h6a
  have hw₀ : R.w₀ ∈ R.D.Y ∪ R.D.Z := Finset.mem_union_right _ hOk.fs.2.1
  have htor : ∀ y : MiddleDegreeFlatCohomology R Λ, (∀ σ, Φ σ y = 0) → Tors (OE E) y := fun y hy => by
    obtain ⟨o, h0, ho⟩ := hΦ3 y hy
    exact ⟨o, h0, (algebraMap_smul R.T o y).symm.trans ho⟩
  have hR2 : ∀ a ∈ Algebra.adjoin (OE E) (Set.range R.relationCoordinates), ∀ n : ℕ, (∀ y : MiddleDegreeFlatCohomology R Λ, Tors (OE E) (a ^ n • y)) →
      ∀ y : MiddleDegreeFlatCohomology R Λ, Tors (OE E) (a • y) := fun a ha n hn =>
    hRed (OE E) (Aco E q N m) R.D.I (MiddleDegreeFlatCohomology R Λ) (fun σ => coh (aσ σ) ℂ (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))) Φ h6a' hΦ1 _
      R.relationCoordinates htor (fun σ => by
        obtain ⟨-, hLev, hTy, -, -, hSph⟩ := hC σ
        obtain ⟨s, h1, h2⟩ := (hChr F hU4 (R.Y.L.mapCharacterComplex σ) (R.D.Y ∪ R.D.Z) _ (aσ σ) hLev ⟨R.w₀, hw₀, hTy⟩
          (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))).1
        refine ⟨s, fun v hv i => ?_, h2⟩
        rcases i with ⟨⟨w, hw1, hw2⟩, n⟩ | g
        · have hmem : MvPolynomial.map σ ((R.hp w).coeff n) ∈ eigenvectorSubring (T := MvPolynomial R.D.I ℂ) v := by
            have e : MvPolynomial.map σ ((R.hp w).coeff n) =
                (UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) (fun j => MvPolynomial.map σ (seqAt (D := R.D) X w j))).coeff n := by
              rw [UnitaryCohomologyData.hp, ← Polynomial.coeff_map, UnitarySimilitudeShimura.CC.hpoly_map]
              rfl
            rw [e]
            refine hp_mem _ _ _ _ (fun j => ?_) n
            unfold seqAt
            split_ifs with h
            · rw [MvPolynomial.map_X]
              have hY : w ∉ R.D.Y := fun hy => hw1 (hOk.sub.1 (Finset.mem_union_left _ hy))
              have hZ : w ∉ R.D.Y ∪ R.D.Z := fun hy => hw1 (hOk.sub.1 hy)
              exact h1 v hv _ w j hZ (hSph (aσ σ) (haσ σ) ⟨(w, j), h⟩ hY)
            · rw [map_one]
              exact one_mem _
          exact hmem
        · refine ⟨σ (AdjoinRoot.of (∑ i ∈ Finset.range (l ^ m), Polynomial.X ^ i : Polynomial (PolarisedDeformation.DiamondGroupRing E q N)) g), ?_⟩
          show MvPolynomial.map σ (C _) • v = _
          rw [MvPolynomial.map_C]) a ha n hn
      (fun σ o ho h => ho ((injective_iff_map_eq_zero (σ.comp (algebraMap (OE E) (Aco E q N m)))).1 (sig_inj fd _) o h)) hΦ2
  obtain ⟨J, hJ, θ, hθ, hclo⟩ := hPt hClo l E R.T (MiddleDegreeFlatCohomology R Λ) M _ R.res R.relationCoordinates P f T ρ x fd h6a' (res_alg R hOk)
    (fun t => by
      obtain ⟨o, ho⟩ := res_range R hOk hres t
      exact ⟨o, ho.symm⟩) fsur
    (fun y hy => by
      obtain ⟨o, h0, ho⟩ := hy
      exact ftor y.1 y.2 ⟨o, h0, (algebraMap_smul R.T o (y.1 : MiddleDegreeFlatCohomology R Λ)).trans ho⟩)
    hM hprim hρ hρo hρx hR2
  have hform : ∀ j, ∃ Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4), R.Form ι (θ j) Pi := fun j => by
    let τ : OE E →+* ℂ := (ι : Ql l →+* ℂ).comp (OE E).subtype
    let θ' : R.T →+* ℂ := ((ι : Ql l →+* ℂ).comp (Ol l).subtype).comp (θ j)
    have hθ1 : ∀ o, θ' (algebraMap _ _ o) = τ o := fun o => by
      exact congrArg ι ((hθ j).1 o)
    have hθ0 : ∀ t : R.T, (∀ y : MiddleDegreeFlatCohomology R Λ, Tors (OE E) (t • y)) → θ' t = 0 := fun t ht => by
      show ι _ = 0
      rw [(hθ j).2.2 t ht]
      simp
    obtain ⟨v, hv0, hv⟩ := hEig (OE E) (Aco E q N m) R.D.I (MiddleDegreeFlatCohomology R Λ)
      (fun σ => coh (aσ σ) ℂ (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))) Φ h6a' hΦ1 τ θ' (sig_inj fd τ) (hΦ4 τ) hθ1 hθ0
    have hmapθ : ∀ t, aeval (fun i => θ' (X i)) (MvPolynomial.map (θ'.comp C) t) = ι (θ j t) := fun t => eval_map θ' t
    have hno := hNo l F ι E q N m R (θ'.comp C) (aσ _) (aeval fun i => θ' (X i)) (θ j) hVA hU5 hUn hL2 fd hOk (haσ _)
      (hθ j).2.1 hmapθ
    obtain ⟨-, hLev, hTy, -⟩ := hC (θ'.comp C)
    obtain ⟨-, Pi, c1, c2, c3⟩ := (hChr F hU4 (R.Y.L.mapCharacterComplex (θ'.comp C)) (R.D.Y ∪ R.D.Z) _ (aσ _) hLev ⟨R.w₀, hw₀, hTy⟩
      (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))).2 v (aeval fun i => θ' (X i)) hv0 hv hno
    exact ⟨Pi, hCF l F ι E q N m R (θ'.comp C) (aσ _) (aeval fun i => θ' (X i)) (θ j) Pi hSat hOk (haσ _) (hθ j).2.1
      hmapθ (hθ j).1 c1 c2 c3⟩
  choose Pi hPi using hform
  exact ⟨J, hJ, θ, Pi, hPi, hclo⟩
theorem _root_.ArithmeticGroupCohomology.middleDegreeUnitary2_of : FlatCoefficientCohomologyFiniteness → UnitaryCohomologyBaseChange → Chr → SatakeHeckePolynomialGL4 → PointSeparatedAlgebra → SubQTor → NoLowU → ChrForm → PtAlg → HeckePointHasEigenvector → ReducedOfSemisimple →
    ComplexSystemsSatisfyHypotheses → CoeffRingLocalFreeReduced → ActMk → LocStr → LocComm → LocGlob → UnitarySystemExists → NeatLevelUnitary → ArithmeticGroupCohomology.SiegelMiddleDegreeResidue := midOf_holds
end LocallySymmetricDeRham
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.StratumTorsionChase
variable {l : ℕ} [Fact l.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}

theorem neat_level_of_unramified (hN : NeatLevelUnitary) (R : UnitaryCohomologyData F E q N m) (h : R.Ok) (h2 : l ≠ 2) (hU : UnramIn l F) :
    IsTorsionFreeLevel (unitaryRationalToAdelic F) R.Y.L.K := by
  have hw : (l : 𝓞 F) ∈ R.w₀.asIdeal := h.fs.2.2
  refine hN F R.Y.L.K R.w₀ l Fact.out h2 hw (not_sq_unr Fact.out hU _ hw) fun k hk i j => ?_
  rw [R.Y.hK] at hk
  exact h.neat _ (Subgroup.mem_iInf.1 hk R.w₀) i j

end LocallySymmetricDeRham.StratumTorsionChase
namespace LocallySymmetricDeRham
open LocallySymmetricDeRham.ResiduePointsCoeffRing in
set_option maxHeartbeats 1000000 in
theorem middleDegreeUnitary3_of : S6int3 → UnitaryCohomologyBaseChange → Chr → SatakeHeckePolynomialGL4 → PointSeparatedAlgebra → SubQTor → NoLowU3 → ChrForm → PtAlg → HeckePointHasEigenvector → ReducedOfSemisimple → ComplexSystemsSatisfyHypotheses → CoeffRingLocalFreeReduced →
    ActMk → LocStr → LocComm → LocGlob → UnitarySystemExists → NeatLevelUnitary → MiddleDegreeUnitary3 := by
  intro hS6 hBC hChr hSat hClo hSQ hNL hCF hPt hEig hRed hRun hAco hAct hStr hComm hGlob hSy hyp226
  obtain ⟨C₁, h6⟩ := hS6
  obtain ⟨C₂, hNo⟩ := hNL
  refine ⟨max (max C₁ C₂) 5, ?_⟩
  intro l _ F _ _ ι E q N m R Λ _ _ M _ _ T ρ x hVA hU5 hL fd hOk hres hΛ hsur hM hSQT hprim hρ hρo hρx
  have hL1 : IsLargeUnramifiedPrime C₁ l F := ⟨lt_of_le_of_lt (by omega) hL.1, hL.2⟩
  have hL2 : IsLargeUnramifiedPrime C₂ l F := ⟨lt_of_le_of_lt (by omega) hL.1, hL.2⟩
  have hl2 : l ≠ 2 := by
    have := hL.1
    omega
  have hUn : UnitaryLift.Unr F := hU5.1.1
  have hU4 : UnitaryTraceFormula.IsLargeCMField F 4 := ⟨⟨hUn, fun w hw => le_trans (by norm_num) (hU5.1.2 w hw)⟩, hU5.2.1, hU5.2.2⟩
  obtain ⟨hFL, hRd⟩ := hAco l E q N m fd hOk.pos
  obtain ⟨σ₀⟩ := ex_sig (E := E) (q := q) (N := N) ι hOk.pos
  have hC := fun σ => hRun hAct hStr hComm hGlob hSy l F E q N m R σ hOk
  choose aσ haσ using fun σ => (hC σ).1
  obtain ⟨-, -, -, hOff, hFI, -⟩ := hC σ₀
  have hfin : Finite (Aco E q N m ⧸ RingHom.ker (algebraMap (Aco E q N m) Λ)) :=
    Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective hsur).symm.toEquiv
  obtain ⟨-, Φ, hΦ1, hΦ2, hΦ3, hΦ4⟩ := hBC l F E (Aco E q N m) R.D.I R.Y.L R.Y.a R.B
    (RingHom.ker (algebraMap (Aco E q N m) Λ)) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)) aσ fd hUn hFL hRd hOff
    (LocallySymmetricDeRham.StratumTorsionChase.neat_level_of_unramified hyp226 R hOk hl2 hL.2) hFI hfin (fun σ t => haσ σ t)
  obtain ⟨h6a, h6b, h6c⟩ := h6 l F E q N m R Λ hVA hU5 hUn hL1 fd hOk hΛ hsur
  have := DworkFamily.StableLatticeBoundedMonoid.pid E fd
  have el : algebraMap (OE E) R.T (l : OE E) = (l : R.T) := map_natCast _ _
  obtain ⟨P₀, f₀, c₀, hs₀, hk₀⟩ := hSQT
  obtain ⟨P, f, fsur, ftor⟩ := hSQ (OE E) R.T
    (coh R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)))
    (coh R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) ((unitaryRationalToAdelic F).comp (siegel F).subtype) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))) M
    (resSiegel R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))).hom
    (RingHom.ker R.res) (l : OE E) (RingHom.ker_isPrime _) hM (fun t ht => hprim t ht) (fin_quot R fd hOk hres)
    ⟨P₀, f₀, c₀, hs₀, fun x hx => by rw [el]; exact hk₀ x hx⟩ (fun c => by rw [el]; exact h6c c) h6b
  letI := modO R Λ
  haveI := tower R Λ
  have h6a' : Module.Finite (OE E) (MiddleDegreeFlatCohomology R Λ) := h6a
  have hw₀ : R.w₀ ∈ R.D.Y ∪ R.D.Z := Finset.mem_union_right _ hOk.fs.2.1
  have htor : ∀ y : MiddleDegreeFlatCohomology R Λ, (∀ σ, Φ σ y = 0) → Tors (OE E) y := fun y hy => by
    obtain ⟨o, h0, ho⟩ := hΦ3 y hy
    exact ⟨o, h0, (algebraMap_smul R.T o y).symm.trans ho⟩
  have hR2 : ∀ a ∈ Algebra.adjoin (OE E) (Set.range R.relationCoordinates), ∀ n : ℕ, (∀ y : MiddleDegreeFlatCohomology R Λ, Tors (OE E) (a ^ n • y)) →
      ∀ y : MiddleDegreeFlatCohomology R Λ, Tors (OE E) (a • y) := fun a ha n hn =>
    hRed (OE E) (Aco E q N m) R.D.I (MiddleDegreeFlatCohomology R Λ) (fun σ => coh (aσ σ) ℂ (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))) Φ h6a' hΦ1 _
      R.relationCoordinates htor (fun σ => by
        obtain ⟨-, hLev, hTy, -, -, hSph⟩ := hC σ
        obtain ⟨s, h1, h2⟩ := (hChr F hU4 (R.Y.L.mapCharacterComplex σ) (R.D.Y ∪ R.D.Z) _ (aσ σ) hLev ⟨R.w₀, hw₀, hTy⟩
          (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))).1
        refine ⟨s, fun v hv i => ?_, h2⟩
        rcases i with ⟨⟨w, hw1, hw2⟩, n⟩ | g
        · have hmem : MvPolynomial.map σ ((R.hp w).coeff n) ∈ eigenvectorSubring (T := MvPolynomial R.D.I ℂ) v := by
            have e : MvPolynomial.map σ ((R.hp w).coeff n) =
                (UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) (fun j => MvPolynomial.map σ (seqAt (D := R.D) X w j))).coeff n := by
              rw [UnitaryCohomologyData.hp, ← Polynomial.coeff_map, UnitarySimilitudeShimura.CC.hpoly_map]
              rfl
            rw [e]
            refine hp_mem _ _ _ _ (fun j => ?_) n
            unfold seqAt
            split_ifs with h
            · rw [MvPolynomial.map_X]
              have hY : w ∉ R.D.Y := fun hy => hw1 (hOk.sub.1 (Finset.mem_union_left _ hy))
              have hZ : w ∉ R.D.Y ∪ R.D.Z := fun hy => hw1 (hOk.sub.1 hy)
              exact h1 v hv _ w j hZ (hSph (aσ σ) (haσ σ) ⟨(w, j), h⟩ hY)
            · rw [map_one]
              exact one_mem _
          exact hmem
        · refine ⟨σ (AdjoinRoot.of (∑ i ∈ Finset.range (l ^ m), Polynomial.X ^ i : Polynomial (PolarisedDeformation.DiamondGroupRing E q N)) g), ?_⟩
          show MvPolynomial.map σ (C _) • v = _
          rw [MvPolynomial.map_C]) a ha n hn
      (fun σ o ho h => ho ((injective_iff_map_eq_zero (σ.comp (algebraMap (OE E) (Aco E q N m)))).1 (sig_inj fd _) o h)) hΦ2
  obtain ⟨J, hJ, θ, hθ, hclo⟩ := hPt hClo l E R.T (MiddleDegreeFlatCohomology R Λ) M _ R.res R.relationCoordinates P f T ρ x fd h6a' (res_alg R hOk)
    (fun t => by
      obtain ⟨o, ho⟩ := res_range R hOk hres t
      exact ⟨o, ho.symm⟩) fsur
    (fun y hy => by
      obtain ⟨o, h0, ho⟩ := hy
      exact ftor y.1 y.2 ⟨o, h0, (algebraMap_smul R.T o (y.1 : MiddleDegreeFlatCohomology R Λ)).trans ho⟩)
    hM hprim hρ hρo hρx hR2
  have hform : ∀ j, ∃ Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4), R.Form ι (θ j) Pi := fun j => by
    let τ : OE E →+* ℂ := (ι : Ql l →+* ℂ).comp (OE E).subtype
    let θ' : R.T →+* ℂ := ((ι : Ql l →+* ℂ).comp (Ol l).subtype).comp (θ j)
    have hθ1 : ∀ o, θ' (algebraMap _ _ o) = τ o := fun o => by
      exact congrArg ι ((hθ j).1 o)
    have hθ0 : ∀ t : R.T, (∀ y : MiddleDegreeFlatCohomology R Λ, Tors (OE E) (t • y)) → θ' t = 0 := fun t ht => by
      show ι _ = 0
      rw [(hθ j).2.2 t ht]
      simp
    obtain ⟨v, hv0, hv⟩ := hEig (OE E) (Aco E q N m) R.D.I (MiddleDegreeFlatCohomology R Λ)
      (fun σ => coh (aσ σ) ℂ (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))) Φ h6a' hΦ1 τ θ' (sig_inj fd τ) (hΦ4 τ) hθ1 hθ0
    have hmapθ : ∀ t, aeval (fun i => θ' (X i)) (MvPolynomial.map (θ'.comp C) t) = ι (θ j t) := fun t => eval_map θ' t
    have hno := hNo l F ι E q N m R (θ'.comp C) (aσ _) (aeval fun i => θ' (X i)) (θ j) hVA hU5 hUn hL2 fd hOk (haσ _)
      (hθ j).2.1 hmapθ
    obtain ⟨-, hLev, hTy, -⟩ := hC (θ'.comp C)
    obtain ⟨-, Pi, c1, c2, c3⟩ := (hChr F hU4 (R.Y.L.mapCharacterComplex (θ'.comp C)) (R.D.Y ∪ R.D.Z) _ (aσ _) hLev ⟨R.w₀, hw₀, hTy⟩
      (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))).2 v (aeval fun i => θ' (X i)) hv0 hv hno
    exact ⟨Pi, hCF l F ι E q N m R (θ'.comp C) (aσ _) (aeval fun i => θ' (X i)) (θ j) Pi hSat hOk (haσ _) (hθ j).2.1
      hmapθ (hθ j).1 c1 c2 c3⟩
  choose Pi hPi using hform
  exact ⟨J, hJ, θ, Pi, hPi, hclo⟩
end LocallySymmetricDeRham
end
end
