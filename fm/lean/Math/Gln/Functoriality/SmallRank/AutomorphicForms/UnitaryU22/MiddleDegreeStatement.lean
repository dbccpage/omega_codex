import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.DegreeShiftingStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
variable {l : ℕ} [Fact l.Prime]
abbrev Aco (E : Cf l) (q N m : ℕ) : Type := GeometricSumRing (PolarisedDeformation.DiamondGroupRing E q N) (l ^ m)
structure UnitaryCohomologyData (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) where
  D : Shape F
  κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m
  Y : UnitaryHeckeSystem D (Aco E q N m) κ
  w₀ : Pl F
  lam : D.J w₀ →* Multiplicative (ZMod (l ^ m))
  B : Finset (Pl F)
  res : MvPolynomial D.I (Aco E q N m) →+* kl l
variable {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
abbrev UnitaryCohomologyData.T (R : UnitaryCohomologyData F E q N m) : Type := MvPolynomial R.D.I (Aco E q N m)
def UnitaryCohomologyData.hp (R : UnitaryCohomologyData F E q N m) (w : Pl F) : Polynomial R.T := UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) (seqAt (D := R.D) X w)
def UnitaryCohomologyData.cS (R : UnitaryCohomologyData F E q N m) : PolarisedDeformation.DiamondGroupRing E q N →+* R.T := C.comp (AdjoinRoot.of _)
structure UnitaryCohomologyData.Ok (R : UnitaryCohomologyData F E q N m) : Prop where
  ok : R.D.Ok
  pos : 0 < m
  fs : FSPair R.w₀ (l ^ m) (R.D.J R.w₀) R.lam ∧ R.w₀ ∈ R.D.Z ∧ R.w₀ ∈ UnitaryTraceFormula.ovP F l
  neat : ∀ k ∈ R.D.J R.w₀, ∀ i j, Valued.v (k.val i j - (1 : Matrix (Fin 4) (Fin 4) (Fv R.w₀)) i j) < 1
  at₀ : ∀ u : R.D.J R.w₀, R.κ R.w₀ u = AdjoinRoot.root _ ^ (Multiplicative.toAdd (R.lam u)).val
  atc : R.D.J (cP (E := F) R.w₀) = TameTaylorWilesSystems.Kx _ 4 ∧ R.κ (cP (E := F) R.w₀) = 1
  ker : ∃ J', IsLev J' ∧ (∀ w ∉ R.D.Y ∪ R.D.Z, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ∧
    ∀ k : R.Y.L.K, k.1 ∈ unitaryProductLevel₃ J' → R.Y.L.χ k = 1
  sub : R.D.Y ∪ R.D.Z ⊆ R.B ∧ UnitaryTraceFormula.ovP F l ⊆ R.B ∧ ∀ w ∈ R.B, cP (E := F) w ∈ R.B
  full : (∀ w ∉ R.B, cP (E := F) w ≠ w → ∀ i, 1 ≤ i → i ≤ 4 → (w, i) ∈ R.D.I) ∧ ∀ x ∈ R.D.I, x.1 ∉ R.B ∨ x.1 ∈ R.D.Y
  resS : ∀ s, R.res (R.cS s) = rs E (PolarisedDeformation.aug E q N s)
  resT : R.res (C (AdjoinRoot.root _)) = 1
  gen : ∀ B : Finset ℕ, ∃ p : ℕ, p.Prime ∧ p ∉ B ∧ (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal F) ∧
    ∀ w ∈ UnitaryTraceFormula.ovP F p, w ∉ R.B ∧ ∃ α : Fin 4 → kl l, LocalGlobalTorsion.IsGenericQuadruple (p : kl l) α ∧
      (R.hp w).map R.res = ∏ j, (Polynomial.X - Polynomial.C (α j))
  auxiliaryCondition₂ : ∀ (U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (Z : Finset (Pl F)), IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) → ∃ w ∉ R.B ∪ Z,
    cP (E := F) w ≠ w ∧ (∃ a : Fˣ, ((AutomorphicRepresentationsGL.principalIdele₂ F a).2)⁻¹ * (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (R.D.ϖ w)).2 ∈ U) ∧ LocalGlobalTorsion.qw w ≡ 1 [MOD l] ∧
    ((R.hp w).map R.res).eval 1 ≠ 0
structure UnitaryCohomologyData.Form (R : UnitaryCohomologyData F E q N m) (ι : Ql l ≃+* ℂ) (θ : R.T →+* Ol l) (Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4)) : Prop where
  alg : ∀ o : OE E, (θ (R.cS (algebraMap _ _ o)) : Ql l) = o
  red : ∀ t, residue _ (θ t) = R.res t
  coh : UnitaryTraceFormula.Coh 0 Pi ∧ UnitaryTraceFormula.SphIn Pi
  sph : ∀ w ∉ R.D.Y ∪ R.D.Z, (Pi.loc w).Sph
  sat : ∀ w ∉ R.B, cP (E := F) w ≠ w → ∀ i,
    ι (θ ((R.hp w).coeff i)) = (UnitaryTraceFormula.NormalizedHeckePolynomial 4 w (AutomorphicTensorProduct.sat (Pi.loc w))).coeff i
  iwahoriVectorExists : ∀ w ∈ R.D.Y, ∃ v, v ≠ 0 ∧
    v ∈ TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (fun g => ι (θ (C (R.Y.L.chi (R.D.j w g))))) ∧
    ∀ i (h : (w, i) ∈ R.D.I), TameTaylorWilesSystems.hkR (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (fun g => ι (θ (C (R.Y.L.chi (R.D.j w g)))))
      (TameTaylorWilesSystems.diagonalPowerOnSet (R.D.ϖ w) (TameTaylorWilesSystems.firstS 4 i)) v = ι (θ (X ⟨(w, i), h⟩)) • v
def UnitaryCohomologyData.relationCoordinates (R : UnitaryCohomologyData F E q N m) : ({w : Pl F // w ∉ R.B ∧ cP (E := F) w ≠ w} × ℕ) ⊕ PolarisedDeformation.DiamondGroupRing E q N → R.T :=
  Sum.elim (fun x => (R.hp x.1.1).coeff x.2) R.cS
def IsTorsionSubquotient (T : Type) [CommRing T] (r : T) (M M' : Type) [AddCommGroup M] [Module T M] [AddCommGroup M'] [Module T M'] :
    Prop := ∃ (P : Submodule T M') (f : P →ₗ[T] M) (c : ℕ), Function.Surjective f ∧ ∀ x ∈ P, r ^ c • x = 0
def SiegelMiddleDegreeSubquotient : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (q N m : ℕ) (R : UnitaryCohomologyData F E q N m) (Λ : Type) [CommRing Λ] [Algebra (Aco E q N m) Λ] (M : Type) [AddCommGroup M]
  [Module R.T M] (T : CompleteNoetherianLocalAlgebra E) (ρ : T.R →+* AddMonoid.End M) (x : _ → T.R), ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → PolarisedDeformation.Lrg C₀ l F →
  FiniteDimensional ℚ_[l] E → R.Ok → Finite Λ → Function.Surjective (algebraMap (Aco E q N m) Λ) → Finite M →
  IsTorsionSubquotient R.T (l : R.T) M (coh R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) ((unitaryRationalToAdelic F).comp (siegel F).subtype)
    (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))) →
  (∀ t, R.res t = 0 → ∃ k : ℕ, ∀ y : M, t ^ k • y = 0) → Function.Injective ρ →
  (∀ (o : OE E) y, ρ (algebraMap _ _ o) y = R.cS (algebraMap _ _ o) • y) → (∀ i y, ρ (x i) y = R.relationCoordinates i • y) →
  ∃ (J : Type) (_ : Finite J) (θ : J → R.T →+* Ol l) (Pi : J → AutomorphicRepresentationsGL.Cusp F (Fin 4)), (∀ j, R.Form ι (θ j) (Pi j)) ∧
    LocalGlobalTorsion.SatisfiesPointRelations T x fun j i => θ j (R.relationCoordinates i)
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace ArithmeticGroupCohomology
def SiegelMiddleDegreeResidue : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (q N m : ℕ) (R : UnitaryCohomologyData F E q N m) (Λ : Type) [CommRing Λ] [Algebra (Aco E q N m) Λ] (M : Type) [AddCommGroup M]
  [Module R.T M] (T : CompleteNoetherianLocalAlgebra E) (ρ : T.R →+* AddMonoid.End M) (x : _ → T.R), ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → PolarisedDeformation.Lrg C₀ l F →
  FiniteDimensional ℚ_[l] E → R.Ok → (∀ z : R.D.I, ∃ o : OE E, R.res (X z) = rs E o) → Finite Λ → Function.Surjective (algebraMap (Aco E q N m) Λ) → Finite M →
  IsTorsionSubquotient R.T (l : R.T) M (coh R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) ((unitaryRationalToAdelic F).comp (siegel F).subtype)
    (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))) →
  (∀ t, R.res t = 0 → ∃ k : ℕ, ∀ y : M, t ^ k • y = 0) → Function.Injective ρ →
  (∀ (o : OE E) y, ρ (algebraMap _ _ o) y = R.cS (algebraMap _ _ o) • y) → (∀ i y, ρ (x i) y = R.relationCoordinates i • y) →
  ∃ (J : Type) (_ : Finite J) (θ : J → R.T →+* Ol l) (Pi : J → AutomorphicRepresentationsGL.Cusp F (Fin 4)), (∀ j, R.Form ι (θ j) (Pi j)) ∧
    LocalGlobalTorsion.SatisfiesPointRelations T x fun j i => θ j (R.relationCoordinates i)
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.CoefficientRingLocal

abbrev phi (S : Type) [CommRing S] (n : ℕ) : S[X] := ∑ i ∈ Finset.range n, X ^ i

theorem root_pow {S : Type} [CommRing S] (n : ℕ) : AdjoinRoot.root (phi S n) ^ n = 1 := by
  have h : ∑ i ∈ Finset.range n, AdjoinRoot.root (phi S n) ^ i = 0 := by
    have := AdjoinRoot.mk_self (f := phi S n)
    simpa [map_sum, phi] using this
  have := geom_sum_mul (AdjoinRoot.root (phi S n)) n
  rw [h, zero_mul] at this
  exact (sub_eq_zero.1 this.symm)

theorem adj_ind {S G : Type} [CommRing S] [AddCommGroup G] {f : (AddMonoidAlgebra S G)[X]}
    (P : Subring (AdjoinRoot f)) (h1 : ∀ g s, AdjoinRoot.of f (AddMonoidAlgebra.single g s) ∈ P)
    (h2 : AdjoinRoot.root f ∈ P) (x : AdjoinRoot f) : x ∈ P := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact P.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      refine P.mul_mem ?_ (P.pow_mem h2 n)
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => simpa using P.zero_mem
      | add a b ha hb => rw [map_add]; exact P.add_mem ha hb
      | single g s => exact h1 g s

theorem isReduced_adjoinRoot_groupAlgebra (K G : Type) [Field K] [CharZero K] [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n] :
    IsReduced (AdjoinRoot (phi (AddMonoidAlgebra K G) n)) := by
  set f := phi (AddMonoidAlgebra K G) n with hf
  let μ : Multiplicative (G × ZMod n) →* AdjoinRoot f :=
    { toFun := fun p => AdjoinRoot.of f (AddMonoidAlgebra.single p.toAdd.1 1) * AdjoinRoot.root f ^ p.toAdd.2.val
      map_one' := by
        simp only [toAdd_one, Prod.fst_zero, Prod.snd_zero, ZMod.val_zero, pow_zero, mul_one]
        rw [← AddMonoidAlgebra.one_def, map_one]
      map_mul' := fun a b => by
        have e : AdjoinRoot.root f ^ (a.toAdd.2 + b.toAdd.2).val =
            AdjoinRoot.root f ^ a.toAdd.2.val * AdjoinRoot.root f ^ b.toAdd.2.val := by
          rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ (root_pow n)]
        have e2 : (AddMonoidAlgebra.single (a.toAdd.1 + b.toAdd.1) (1 : K) : AddMonoidAlgebra K G) =
            AddMonoidAlgebra.single a.toAdd.1 1 * AddMonoidAlgebra.single b.toAdd.1 1 := by
          simp [AddMonoidAlgebra.single_mul_single]
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, e, e2, map_mul]
        ring }
  let F := AddMonoidAlgebra.lift K (AdjoinRoot f) (G × ZMod n) μ
  have hsg : ∀ (p : G × ZMod n) s, F (AddMonoidAlgebra.single p s) =
      s • μ (Multiplicative.ofAdd p) := fun p s => AddMonoidAlgebra.lift_single _ _ _
  have hs : Function.Surjective F.toRingHom := by
    intro x
    refine adj_ind (f := f) F.toRingHom.range (fun g s => ⟨AddMonoidAlgebra.single (g, 0) s, ?_⟩)
      ⟨AddMonoidAlgebra.single (0, 1) 1, ?_⟩ x
    · show F _ = _
      rw [hsg, Algebra.smul_def, AdjoinRoot.algebraMap_eq']
      show AdjoinRoot.of f _ * (AdjoinRoot.of f _ * AdjoinRoot.root f ^ (0 : ZMod n).val) = _
      rw [ZMod.val_zero, pow_zero, mul_one, ← map_mul]
      congr 1
      simp [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.smul_single]
    · show F _ = _
      rw [hsg, one_smul]
      show AdjoinRoot.of f (AddMonoidAlgebra.single 0 1) * AdjoinRoot.root f ^ (1 : ZMod n).val = _
      rcases eq_or_ne n 1 with h1 | h1
      · have h0 : (1 : AdjoinRoot f) = 0 := by
          have hf1 : f = 1 := by rw [hf, h1]; simp [phi]
          have := AdjoinRoot.mk_self (f := f)
          rw [show AdjoinRoot.mk f f = AdjoinRoot.mk f 1 from congrArg (AdjoinRoot.mk f) hf1, map_one] at this
          exact this
        have := subsingleton_of_zero_eq_one h0.symm
        exact Subsingleton.elim _ _
      · rw [ZMod.val_one'' h1, pow_one, ← AddMonoidAlgebra.one_def, map_one, one_mul]
  have := F.toRingHom.isSemisimpleRing_of_surjective hs
  infer_instance

variable {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l}

theorem red_of (S K G : Type) [CommRing S] [IsDomain S] [Field K] [CharZero K] [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n]
    (h : S →+* K) (hi : Function.Injective h) : IsReduced (AdjoinRoot (phi (AddMonoidAlgebra S G) n)) := by
  have := isReduced_adjoinRoot_groupAlgebra K G n
  let h' : AddMonoidAlgebra S G →+* AddMonoidAlgebra K G := AddMonoidAlgebra.mapRingHom G h
  have hi' : Function.Injective h' := by
    intro x y e
    ext g
    have := congrArg (fun z => AddMonoidAlgebra.coeff z g) e
    exact hi (by simpa [h'] using this)
  have hm : (phi (AddMonoidAlgebra S G) n).map h' = phi (AddMonoidAlgebra K G) n := by
    simp [phi, Polynomial.map_sum]
  have hmon : ∀ (R : Type) [CommRing R] [Nontrivial R], (phi R n).Monic := fun R _ _ =>
    Polynomial.monic_geom_sum_X (NeZero.ne n)
  nontriviality AddMonoidAlgebra S G
  have : Nontrivial (AddMonoidAlgebra K G) := inferInstance
  let φ := AdjoinRoot.map h' (phi (AddMonoidAlgebra S G) n) (phi (AddMonoidAlgebra K G) n) hm.symm.dvd
  refine isReduced_of_injective φ ((injective_iff_map_eq_zero φ).2 fun x hx => ?_)
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    have e : φ (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (p.map h') := by
      have : φ.comp (AdjoinRoot.mk _) = (AdjoinRoot.mk _).comp (Polynomial.mapRingHom h') := by
        refine Polynomial.ringHom_ext (fun a => ?_) ?_
        · simp [φ, ← AdjoinRoot.of.eq_def]
        · simp [φ]
      exact congrArg (fun g => g p) this
    rw [e, AdjoinRoot.mk_eq_zero, ← Polynomial.modByMonic_eq_zero_iff_dvd (hmon _), ← hm,
      ← Polynomial.map_modByMonic _ (hmon _)] at hx
    have h0 : p %ₘ phi (AddMonoidAlgebra S G) n = 0 :=
      Polynomial.map_injective h' hi' (by simpa using hx)
    rw [AdjoinRoot.mk_eq_zero, ← Polynomial.modByMonic_eq_zero_iff_dvd (hmon _)]
    exact h0

theorem isReduced_coefficientRing (q N m : ℕ) : IsReduced (ArithmeticGroupCohomology.Aco E q N m) := by
  have : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  exact red_of (LocalLiftingRing.OE E) (Ql l) (Fin q → ZMod (l ^ N)) (l ^ m) (LocalLiftingRing.OE E).subtype Subtype.val_injective

theorem sub_one_mem {B : Type} [CommRing B] (M : Ideal B) [M.IsPrime] (hl : (l : B) ∈ M) {u : B} {k : ℕ}
    (hu : u ^ l ^ k = 1) : u - 1 ∈ M := by
  have hc : CharP (B ⧸ M) l := (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).2 (by
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 hl)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h : (Ideal.Quotient.mk M u - 1) ^ l ^ k = 0 := by
    rw [sub_pow_char_pow, ← map_pow, hu]; simp
  simpa using pow_eq_zero_iff (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) |>.1 h

theorem finite_free_coefficientRing (q N m : ℕ) : Module.Finite (LocalLiftingRing.OE E) (ArithmeticGroupCohomology.Aco E q N m) ∧ Module.Free (LocalLiftingRing.OE E) (ArithmeticGroupCohomology.Aco E q N m) := by
  have hm : (phi (PolarisedDeformation.DiamondGroupRing E q N) (l ^ m)).Monic := Polynomial.monic_geom_sum_X (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
  let pb := AdjoinRoot.powerBasis' hm
  have h1 : Module.Finite (PolarisedDeformation.DiamondGroupRing E q N) (ArithmeticGroupCohomology.Aco E q N m) := pb.finite
  have h2 : Module.Free (PolarisedDeformation.DiamondGroupRing E q N) (ArithmeticGroupCohomology.Aco E q N m) := Module.Free.of_basis pb.basis
  exact ⟨Module.Finite.trans (PolarisedDeformation.DiamondGroupRing E q N) _, Module.Free.of_basis ((Module.Free.chooseBasis (LocalLiftingRing.OE E) (PolarisedDeformation.DiamondGroupRing E q N)).smulTower pb.basis)⟩

theorem isLocalRing_coefficientRing (q N m : ℕ) (hm : 0 < m) : IsLocalRing (ArithmeticGroupCohomology.Aco E q N m) := by
  set f := phi (PolarisedDeformation.DiamondGroupRing E q N) (l ^ m) with hf
  have hl : (Fact.out : l.Prime).one_lt.le = (Fact.out : l.Prime).one_lt.le := rfl
  have hfin := (finite_free_coefficientRing (E := E) q N m).1
  have hres0 : (l : kl l) = 0 := by
    have := (LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃ (E := E) (o := (l : LocalLiftingRing.OE E))).2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    simpa using this
  let ψ : ArithmeticGroupCohomology.Aco E q N m →+* kl l := AdjoinRoot.lift ((LocalLiftingRing.rs E).comp (PolarisedDeformation.aug E q N : PolarisedDeformation.DiamondGroupRing E q N →+* LocalLiftingRing.OE E)) 1 (by
    simp [hf, phi, Polynomial.eval₂_finsetSum, hres0, hm.ne'])
  have : Nontrivial (ArithmeticGroupCohomology.Aco E q N m) := ψ.domain_nontrivial
  have hmax : ∀ M : Ideal (ArithmeticGroupCohomology.Aco E q N m), M.IsMaximal → M.comap (algebraMap (LocalLiftingRing.OE E) _) = maximalIdeal _ := fun M hM =>
    IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
  have hlM : ∀ M : Ideal (ArithmeticGroupCohomology.Aco E q N m), M.IsMaximal → (l : ArithmeticGroupCohomology.Aco E q N m) ∈ M := fun M hM => by
    have h1 : (l : LocalLiftingRing.OE E) ∈ M.comap (algebraMap (LocalLiftingRing.OE E) _) := by
      rw [hmax M hM]; exact LocalLiftingRing.mem_lam.2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    simpa using h1
  have hg : ∀ M : Ideal (ArithmeticGroupCohomology.Aco E q N m), M.IsMaximal → ∀ g, AdjoinRoot.of f (AddMonoidAlgebra.single g 1) - 1 ∈ M :=
    fun M hM g => by
    have := hM.isPrime
    refine sub_one_mem (k := N) M (hlM M hM) ?_
    rw [← map_pow, AddMonoidAlgebra.single_pow]
    have : (l ^ N) • g = 0 := by
      funext i
      simp
    rw [this, one_pow, ← AddMonoidAlgebra.one_def, map_one]
  have hT : ∀ M : Ideal (ArithmeticGroupCohomology.Aco E q N m), M.IsMaximal → AdjoinRoot.root f - 1 ∈ M := fun M hM => by
    have := hM.isPrime
    exact sub_one_mem (k := m) M (hlM M hM) (root_pow _)
  let J₀ : Ideal (ArithmeticGroupCohomology.Aco E q N m) := Ideal.span ({AdjoinRoot.root f - 1} ∪
    Set.range fun g => AdjoinRoot.of f (AddMonoidAlgebra.single g 1) - 1)
  have hJ : ∀ M : Ideal (ArithmeticGroupCohomology.Aco E q N m), M.IsMaximal → J₀ ≤ M := fun M hM => Ideal.span_le.2 (by
    rintro _ (h | ⟨g, rfl⟩)
    · exact (Set.mem_singleton_iff.1 h) ▸ hT M hM
    · exact hg M hM g)
  have hdec : ∀ x : ArithmeticGroupCohomology.Aco E q N m, ∃ o : LocalLiftingRing.OE E, x - algebraMap _ _ o ∈ J₀ := fun x => by
    have := adj_ind (f := f) (((algebraMap (LocalLiftingRing.OE E) (ArithmeticGroupCohomology.Aco E q N m ⧸ J₀)).range).comap (Ideal.Quotient.mk J₀)) (fun g s => ?_) ?_ x
    · obtain ⟨o, ho⟩ := this
      refine ⟨o, ?_⟩
      rw [← Ideal.Quotient.eq, ← ho]
      rfl
    · refine ⟨s, ?_⟩
      have e : (AddMonoidAlgebra.single g s : PolarisedDeformation.DiamondGroupRing E q N) = algebraMap (LocalLiftingRing.OE E) _ s * AddMonoidAlgebra.single g 1 := by
        simp [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.smul_single]
      have e1 : Ideal.Quotient.mk J₀ (AdjoinRoot.of f (AddMonoidAlgebra.single g 1)) = 1 := by
        rw [← map_one (Ideal.Quotient.mk J₀), Ideal.Quotient.eq]
        exact Ideal.subset_span (Or.inr ⟨g, rfl⟩)
      rw [e, map_mul, map_mul, e1, mul_one]
      rfl
    · refine ⟨1, ?_⟩
      have e1 : Ideal.Quotient.mk J₀ (AdjoinRoot.root f) = 1 := by
        rw [← map_one (Ideal.Quotient.mk J₀), Ideal.Quotient.eq]
        exact Ideal.subset_span (Or.inl rfl)
      simp only [map_one]
      exact e1.symm
  refine IsLocalRing.of_unique_max_ideal ?_
  obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal (ArithmeticGroupCohomology.Aco E q N m)
  refine ⟨M₀, hM₀, fun M hM => ?_⟩
  have key : ∀ M M' : Ideal (ArithmeticGroupCohomology.Aco E q N m), M.IsMaximal → M'.IsMaximal → M ≤ M' := fun M M' h h' x hx => by
    obtain ⟨o, ho⟩ := hdec x
    have h1 : algebraMap (LocalLiftingRing.OE E) _ o ∈ M := by
      have := M.sub_mem hx (hJ M h ho)
      simpa using this
    have h2 : o ∈ M'.comap (algebraMap (LocalLiftingRing.OE E) _) := by
      rw [hmax M' h', ← hmax M h]; exact h1
    have := M'.add_mem (hJ M' h' ho) h2
    simpa using this
  exact le_antisymm (key _ _ hM hM₀) (key _ _ hM₀ hM)

end LocallySymmetricDeRham.CoefficientRingLocal
end
end
