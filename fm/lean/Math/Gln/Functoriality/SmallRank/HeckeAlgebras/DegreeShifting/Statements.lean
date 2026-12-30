import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.EmbeddingStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.MiddleDegreeStatement
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
def LargePrimeSplits : Prop := ∀ (C l : ℕ) (F : Fld) [NumberField F] [IsCMField F], l.Prime → PolarisedDeformation.Lrg C l F →
  ∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w ∧ cP (E := F) w ≠ w
def StablePlaceSetExists : Prop := ∀ (l : ℕ) (F : Fld) [NumberField F] [IsCMField F] (w₀ : Pl F) (n : ℕ), l.Prime →
  (∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w ∧ cP (E := F) w ≠ w) → w₀ ∈ UnitaryTraceFormula.ovP F l → n ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F) →
  ∃ (Js : Finset (Pl F)) (b : ℕ), b ≤ 3 ∧ 2 * Js.card + b + n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧
    ∀ w ∈ Js, w ∈ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∈ Js ∧ w ≠ w₀
abbrev GroupRingModPower {l : ℕ} [Fact l.Prime] (E : Cf l) (q N m : ℕ) : Type := PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m
structure Coef {l : ℕ} [Fact l.Prime] (E E' : Cf l) (q N m : ℕ) where
  L : Type
  [cr : CommRing L]
  [aA : Algebra (Aco E' q N m) L]
  [aL : Algebra (GroupRingModPower E q N m) L]
  e : L →+* kl l
  g : PolarisedDeformation.DiamondGroupRing E q N →+* PolarisedDeformation.DiamondGroupRing E' q N
attribute [instance] Coef.cr Coef.aA Coef.aL
structure Coef.Ok {l : ℕ} [Fact l.Prime] {E E' : Cf l} {q N m : ℕ} (C : Coef E E' q N m) : Prop where
  fin : Finite C.L
  onto : Function.Surjective (groupRingToCoefficients E' q N m C.L)
  root : algebraMap (Aco E' q N m) C.L (AdjoinRoot.root _) = 1
  retr : ∃ p : C.L →ₗ[GroupRingModPower E q N m] GroupRingModPower E q N m, ∀ x, p (algebraMap _ C.L x) = x
  nil : ∀ x, C.e x = 0 → IsNilpotent x
  comp : ∀ s, algebraMap (GroupRingModPower E q N m) C.L (Ideal.Quotient.mk _ s) = groupRingToCoefficients E' q N m C.L (C.g s)
  res : ∀ s, C.e (groupRingToCoefficients E' q N m C.L s) = rs E' (PolarisedDeformation.aug E' q N s)
  oo : ∀ (o : OE E) (o' : OE E'), (o : Ql l) = o' → C.g (algebraMap _ _ o) = algebraMap _ _ o'
  aug : ∀ s, ((PolarisedDeformation.aug E' q N (C.g s) : OE E') : Ql l) = PolarisedDeformation.aug E q N s
  pow : (l : C.L) ^ m = 0
def LamEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E E' : Cf l) (q N m : ℕ), E ≤ E' → FiniteDimensional ℚ_[l] E' → 0 < m →
  ∃ C : Coef E E' q N m, C.Ok
def PieceEx : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (E E' : Cf l)
  (q N m : ℕ) (Y Yu B X : Finset (Pl F)) (c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N) ϖ (a : LocalGlobalTorsion.opI Yu B → OE E) (u : Pl F → OE E)
  (ρb : Rep 2 (kl l)) (w₀ : Pl F) (C : Coef E E' q N m) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2))
  (Z' : SiegelHeckeSystem C.L Y (fun w y => groupRingToCoefficients E' q N m C.L (C.g (c w y))) (LocalGlobalTorsion.opI Yu B) ϖ J) (ψ cyc : LocalGlobalTorsion.RC F C.L) (n b : ℕ) (Js : Finset (Pl F)),
  ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → PolarisedDeformation.Lrg C₀ l F → 5 ≤ l → (∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w ∧ cP (E := F) w ≠ w) →
  (LocalGlobalTorsion.heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B c ϖ u).Ok → (∀ w : LocalGlobalTorsion.opI Yu B, if w.1 ∈ Yu then a w = u w else DerivedPatching.Trc ρb w.1 (a w)) →
  E ≤ E' → FiniteDimensional ℚ_[l] E' → 0 < m → C.Ok → w₀ ∈ UnitaryTraceFormula.ovP F l →
  (∀ w ∈ X, cP (E := F) w ∈ X ∧ cP (E := F) w ≠ w ∧ w ∉ B) →
  IsLev J ∧ (∀ w ∈ X, IsDet1 w (J w)) ∧ (∀ w ∉ X, w ≠ w₀ → w ≠ cP (E := F) w₀ → J w = DerivedPatching.IwahoriLevelOn Y w) →
  IsIwahoriCongruenceSubgroup w₀ m (J w₀) → IsIwahoriCongruenceSubgroup (cP (E := F) w₀) m (J (cP (E := F) w₀)) →
  (∀ a, ∃ o : OE E', (ψ.η a : C.L) = groupRingToCoefficients E' q N m C.L (algebraMap _ _ o)) →
  (∀ a, ∃ o : OE E', (cyc.η a : C.L) = groupRingToCoefficients E' q N m C.L (algebraMap _ _ o)) →
  (∀ w ∉ UnitaryTraceFormula.ovP F l, cyc.Unr w ∧ ∀ ϖ', TameTaylorWilesSystems.Unif ϖ' → (cyc.loc w ϖ'.val : C.L) = LocalGlobalTorsion.qw w) →
  (∀ w ∈ UnitaryTraceFormula.ovP F l, ∀ y (n : ℤ), Valued.v y = 1 → CongruentIntModPow w m y n → (cyc.loc w y : C.L) * n = 1) →
  (∀ w ∉ X, (w ∉ UnitaryTraceFormula.ovP F l ∨ w ∈ Js) → ψ.Unr w) → (∀ w ∈ X, ∀ y, Valued.v (y - 1) < 1 → ψ.loc w y = 1) →
  (∀ w ∈ UnitaryTraceFormula.ovP F l, w ∉ Js → ∀ y (n : ℤ), Valued.v y = 1 → CongruentIntModPow w m y n → (ψ.loc w y : C.L) * n ^ 2 = 1) →
  b ≤ 3 → 2 * Js.card + b + n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F) → (∀ w ∈ Js, w ∈ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∈ Js ∧ w ≠ w₀) →
  Finite (coh Z'.a C.L (rationalToAdelicPGL F) n) →
  DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e fun w => C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w))))))
    (coh Z'.a C.L (rationalToAdelicPGL F) n) ≠ ⊥ →
  ∃ pc : LocalGlobalTorsion.Pc (LocalGlobalTorsion.heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B c ϖ u) E', pc.Ok ρb w₀ X ∧
    (∀ θ R, LocalGlobalTorsion.Adm pc X θ R → LocalGlobalTorsion.IsLimitOfGL4CuspForms ι pc w₀ X θ R) ∧
    ∀ f ∈ RingHom.ker pc.ev, ∀ x ∈ DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e
      fun w => C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))))) (coh Z'.a C.L (rationalToAdelicPGL F) n),
      (MvPolynomial.map ((groupRingToCoefficients E' q N m C.L).comp C.g)
        (rename (Set.inclusion (Set.subset_union_left : {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} ⊆ LocalGlobalTorsion.opI Yu B)) f) :
        MvPolynomial (LocalGlobalTorsion.opI Yu B) C.L) • x = 0
def RunEx2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type)
  [CommRing Λ] [Algebra (Aco E q N m) Λ] (U : PGLCohomologyData F E q N m Λ) (b n : ℕ), U.Ok → b ≤ 3 →
  2 * U.Js.card + b + n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F) → ∃ (R : UnitaryCohomologyData F E q N m) (σ : R.T →+* _), U.Run R σ ∧
    (∀ S₀ : Subring (kl l), (∀ s, U.res (C s) ∈ S₀) → (∀ w, U.res (U.var w) ∈ S₀) → ∀ z, R.res (X z) ∈ S₀) ∧
    letI : Module R.T (coh U.Z.a Λ (rationalToAdelicPGL F) n) := Module.compHom _ σ
    IsTorsionSubquotient R.T (l : R.T) (coh U.Z.a Λ (rationalToAdelicPGL F) n) (coh R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ))
      ((unitaryRationalToAdelic F).comp (siegel F).subtype) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)))
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DegreeShiftingLevels
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E E' : Cf l} {q N m : ℕ}
theorem residue_eq_of_coe_eq₂ {x : OE E} {y : OE E'} (h : (x : Ql l) = y) : rs E x = rs E' y := by
  show residue _ _ = residue _ _
  congr 1
  exact Subtype.ext h
theorem coef_red {C : Coef E E' q N m} (hC : C.Ok) (s : PolarisedDeformation.DiamondGroupRing E q N) :
    algebraMap (GroupRingModPower E q N m) C.L (algebraMap (PolarisedDeformation.DiamondGroupRing E q N) (GroupRingModPower E q N m) s) = groupRingToCoefficients E' q N m C.L (C.g s) := hC.comp s
theorem coef_res {C : Coef E E' q N m} (hC : C.Ok) (s : PolarisedDeformation.DiamondGroupRing E q N) :
    C.e (groupRingToCoefficients E' q N m C.L (C.g s)) = rs E (PolarisedDeformation.aug E q N s) := by
  rw [hC.res]; exact (residue_eq_of_coe_eq₂ (hC.aug s).symm).symm
theorem lam_pow {C : Coef E E' q N m} (hC : C.Ok) : (l : GroupRingModPower E q N m) ^ m = 0 := by
  obtain ⟨p, hp⟩ := hC.retr
  rw [← hp ((l : GroupRingModPower E q N m) ^ m), map_pow, map_natCast, hC.pow, map_zero]
theorem matrix_eq_algebraMap_groupRing {I : Type} {C : Coef E E' q N m} (hC : C.Ok) (a : I → OE E) :
    DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N : PolarisedDeformation.DiamondGroupRing E q N →+* OE E) a = RingHom.ker (eval₂Hom (C.e.comp ((algebraMap (GroupRingModPower E q N m) C.L).comp
      (algebraMap (PolarisedDeformation.DiamondGroupRing E q N) (GroupRingModPower E q N m)))) fun w => C.e (algebraMap (GroupRingModPower E q N m) C.L
        (algebraMap (PolarisedDeformation.DiamondGroupRing E q N) (GroupRingModPower E q N m) (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) (a w))))) := by
  unfold DerivedPatching.residualSystemMaximalIdeal
  refine congrArg RingHom.ker (MvPolynomial.ringHom_ext (fun s => ?_) fun i => ?_)
  · simp only [RingHom.comp_apply, eval₂Hom_C, coef_red hC, coef_res hC]; rfl
  · simp only [RingHom.comp_apply, eval₂Hom_X', coef_red hC, coef_res hC]
    have : (PolarisedDeformation.aug E q N) (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) (a i)) = a i := (PolarisedDeformation.aug E q N).commutes _
    rw [this]
theorem desc (hD : PGLLevelDescent) (hL : PolarisedDeformation.Lrg 5 l F) {Y : Finset (Pl F)} {I : Set (Pl F)} {c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N} {ϖ}
    (a : I → OE E) (Z : DerivedPatching.PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) Y c I ϖ) (C : Coef E E' q N m) (hC : C.Ok)
    (J J₁ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) (hT : DerivedPatching.Tm Y c ϖ) (hs : Small Y I J) (hs₁ : Small Y I J₁)
    (h₁ : ∀ w ∈ I, J₁ w = DerivedPatching.IwahoriLevelOn Y w)
    (h₂ : ∀ w, J w ≤ J₁ w ∧ ((J w).subgroupOf (J₁ w)).Normal ∧ ¬ l ∣ (J₁ w).relIndex (DerivedPatching.IwahoriLevelOn Y w))
    (cc : ∀ w : Pl F, Fv w → C.L) (hcc : cc = fun w y => algebraMap (GroupRingModPower E q N m) C.L
      (algebraMap (PolarisedDeformation.DiamondGroupRing E q N) (GroupRingModPower E q N m) (c w y))) (Z' : SiegelHeckeSystem C.L Y cc I ϖ J)
    (𝔞 : Ideal (MvPolynomial I (PolarisedDeformation.DiamondGroupRing E q N)))
    (h : ∀ f ∈ 𝔞, ∀ n ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F), ∀ x ∈ DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e fun w =>
      C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))))) (coh Z'.a C.L (rationalToAdelicPGL F) n),
      (MvPolynomial.map ((groupRingToCoefficients E' q N m C.L).comp C.g) f : MvPolynomial I C.L) • x = 0) :
    ∀ j, ∀ f ∈ 𝔞 ^ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1),
      ∀ x ∈ DerivedPatching.PrimaryPart (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N : PolarisedDeformation.DiamondGroupRing E q N →+* OE E) a) (Z.H (GroupRingModPower E q N m) j), f • x = 0 := by
  subst hcc
  have e1 : (algebraMap (GroupRingModPower E q N m) C.L).comp (algebraMap (PolarisedDeformation.DiamondGroupRing E q N) (GroupRingModPower E q N m)) =
      (groupRingToCoefficients E' q N m C.L).comp C.g := RingHom.ext (coef_red hC)
  have e2 : (fun w => C.e (algebraMap (GroupRingModPower E q N m) C.L (algebraMap (PolarisedDeformation.DiamondGroupRing E q N) (GroupRingModPower E q N m)
      (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) (a w))))) = fun w => C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))) :=
    funext fun w => by rw [coef_red hC]
  refine hD l F (PolarisedDeformation.DiamondGroupRing E q N) (GroupRingModPower E q N m) C.L (kl l) Y c I ϖ J J₁ Z Z' C.e (fun w => algebraMap _ _ (a w)) _ 𝔞 Fact.out hL hT
    hC.fin ⟨m, lam_pow hC⟩ hC.retr hC.nil hs hs₁ h₁ h₂ (matrix_eq_algebraMap_groupRing hC a) fun f hf n hn x hx => ?_
  rw [e1]
  refine h f hf n hn x ?_
  rw [← e2]
  exact hx
theorem ann_of (hD : PGLLevelDescent) (hL : PolarisedDeformation.Lrg 5 l F) {Y Yu B : Finset (Pl F)} {c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N} {ϖ}
    (a : LocalGlobalTorsion.opI Yu B → OE E) (Z : DerivedPatching.PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) Y c (LocalGlobalTorsion.opI Yu B) ϖ) (C : Coef E E' q N m) (hC : C.Ok)
    (J J₁ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) (hT : DerivedPatching.Tm Y c ϖ) (hs : Small Y (LocalGlobalTorsion.opI Yu B) J)
    (hs₁ : Small Y (LocalGlobalTorsion.opI Yu B) J₁) (h₁ : ∀ w ∈ LocalGlobalTorsion.opI Yu B, J₁ w = DerivedPatching.IwahoriLevelOn Y w)
    (h₂ : ∀ w, J w ≤ J₁ w ∧ ((J w).subgroupOf (J₁ w)).Normal ∧ ¬ l ∣ (J₁ w).relIndex (DerivedPatching.IwahoriLevelOn Y w))
    (Z' : SiegelHeckeSystem C.L Y (fun w y => groupRingToCoefficients E' q N m C.L (C.g (c w y))) (LocalGlobalTorsion.opI Yu B) ϖ J)
    (𝔠 : Ideal (MvPolynomial {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} (PolarisedDeformation.DiamondGroupRing E q N)))
    (h : ∀ f ∈ 𝔠, ∀ n ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F), ∀ x ∈ DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e fun w =>
      C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))))) (coh Z'.a C.L (rationalToAdelicPGL F) n),
      (MvPolynomial.map ((groupRingToCoefficients E' q N m C.L).comp C.g)
        (rename (Set.inclusion (Set.subset_union_left : {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} ⊆ LocalGlobalTorsion.opI Yu B)) f) :
        MvPolynomial (LocalGlobalTorsion.opI Yu B) C.L) • x = 0) :
    𝔠 ^ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1) ≤
      LocalGlobalTorsion.primaryCohomologyAnnihilator Z (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N : PolarisedDeformation.DiamondGroupRing E q N →+* OE E) a) (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m) := by
  let ρ : MvPolynomial {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} (PolarisedDeformation.DiamondGroupRing E q N) →+* MvPolynomial (LocalGlobalTorsion.opI Yu B) (PolarisedDeformation.DiamondGroupRing E q N) :=
    (rename (Set.inclusion (Set.subset_union_left : {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} ⊆ LocalGlobalTorsion.opI Yu B))).toRingHom
  let 𝔟 : Ideal (MvPolynomial (LocalGlobalTorsion.opI Yu B) (PolarisedDeformation.DiamondGroupRing E q N)) := ⨅ n : Fin (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1),
    (Module.annihilator (MvPolynomial (LocalGlobalTorsion.opI Yu B) C.L) (DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e fun w =>
      C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))))) (coh Z'.a C.L (rationalToAdelicPGL F) n))).comap
      (MvPolynomial.map ((groupRingToCoefficients E' q N m C.L).comp C.g))
  have hb : 𝔠.map ρ ≤ 𝔟 := Ideal.map_le_iff_le_comap.2 fun f hf => by
    refine Ideal.mem_comap.2 (Ideal.mem_iInf.2 fun n => Ideal.mem_comap.2 (Module.mem_annihilator.2 fun x => ?_))
    exact Subtype.ext (h f hf n (Nat.lt_succ_iff.1 n.2) x.1 x.2)
  have hd := desc hD hL a Z C hC J J₁ hT hs hs₁ h₁ h₂ _ (funext fun w => funext fun y => (coef_red hC _).symm) Z' 𝔟
    fun f hf n hn x hx => by
      have := Module.mem_annihilator.1 (Ideal.mem_comap.1 ((Ideal.mem_iInf.1 hf) ⟨n, Nat.lt_succ_iff.2 hn⟩)) ⟨x, hx⟩
      exact congrArg Subtype.val this
  intro f hf
  have hρ : ρ f ∈ 𝔟 ^ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1) :=
    Ideal.pow_right_mono hb _ (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hf)
  refine Ideal.mem_iInf.2 fun j => Ideal.mem_comap.2 (Module.mem_annihilator.2 fun x => ?_)
  exact Subtype.ext (hd j _ hρ x.1 x.2)
end ArithmeticGroupCohomology.DegreeShiftingLevels
end
end
section
open MonoidAlgebra IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LevelIdealQuotient
open TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂
variable {S : Type} [CommRing S] {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {n : ℕ} (L : Level S (TameTaylorWilesSystems.Gv v n))

def IsDiagonalElement₅ (t : TameTaylorWilesSystems.Gv v n) : Prop := ∀ i j, i ≠ j → t.val i j = 0
def HasIncreasingDiagonalValuation (t : TameTaylorWilesSystems.Gv v n) : Prop := ∀ i j, i ≤ j → Valued.v (t.val i i) ≤ Valued.v (t.val j j)

variable {t s : TameTaylorWilesSystems.Gv v n}

theorem IsDiagonalElement₅.mul_apply (h : IsDiagonalElement₅ t) (M : Matrix (Fin n) (Fin n) (TameTaylorWilesSystems.Fv v)) (i j : Fin n) :
    (t.val * M) i j = t.val i i * M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [h i k hk.symm, zero_mul]) (by simp)]

theorem IsDiagonalElement₅.apply_mul (h : IsDiagonalElement₅ t) (M : Matrix (Fin n) (Fin n) (TameTaylorWilesSystems.Fv v)) (i j : Fin n) :
    (M * t.val) i j = M i j * t.val j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hk => by rw [h k j hk, mul_zero]) (by simp)]

theorem IsDiagonalElement₅.mul_inv_apply (h : IsDiagonalElement₅ t) (i j : Fin n) : t.val i i * (t⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) (TameTaylorWilesSystems.Fv v)) i j := by
  rw [← h.mul_apply, Units.mul_inv]

theorem IsDiagonalElement₅.ne (h : IsDiagonalElement₅ t) (i : Fin n) : t.val i i ≠ 0 := fun h0 => by
  have := h.mul_inv_apply i i
  rw [h0, zero_mul, Matrix.one_apply_eq] at this
  exact zero_ne_one this

theorem IsDiagonalElement₅.inv (h : IsDiagonalElement₅ t) : IsDiagonalElement₅ t⁻¹ := fun i j hij => by
  have := h.mul_inv_apply i j
  rw [Matrix.one_apply_ne hij] at this
  exact (mul_eq_zero.1 this).resolve_left (h.ne i)

theorem IsDiagonalElement₅.inv_apply (h : IsDiagonalElement₅ t) (i : Fin n) : (t⁻¹).val i i = (t.val i i)⁻¹ := by
  have := h.mul_inv_apply i i
  rw [Matrix.one_apply_eq] at this
  exact eq_inv_of_mul_eq_one_right this

theorem IsDiagonalElement₅.mul (h : IsDiagonalElement₅ t) (h' : IsDiagonalElement₅ s) : IsDiagonalElement₅ (t * s) := fun i j hij => by
  rw [Units.val_mul, h.mul_apply, h' i j hij, mul_zero]

theorem IsDiagonalElement₅.comm (h : IsDiagonalElement₅ t) (h' : IsDiagonalElement₅ s) : t * s = s * t := by
  refine Units.ext ?_
  ext i j
  rw [Units.val_mul, Units.val_mul, h.mul_apply, h'.mul_apply]
  by_cases e : i = j
  · subst e; exact mul_comm _ _
  · rw [h i j e, h' i j e, mul_zero, mul_zero]

theorem conj_apply (h : IsDiagonalElement₅ t) (g : TameTaylorWilesSystems.Gv v n) (i j : Fin n) :
    (t⁻¹ * g * t).val i j = (t.val i i)⁻¹ * g.val i j * t.val j j := by
  rw [Units.val_mul, Units.val_mul, h.apply_mul, h.inv.mul_apply, h.inv_apply]

theorem conj_diag (h : IsDiagonalElement₅ t) (g : TameTaylorWilesSystems.Gv v n) (i : Fin n) : (t⁻¹ * g * t).val i i = g.val i i := by
  rw [conj_apply h]; field_simp [h.ne i]

theorem v_conj (a b y : TameTaylorWilesSystems.Fv v) : Valued.v (a⁻¹ * y * b) = (Valued.v b * (Valued.v a)⁻¹) * Valued.v y := by
  rw [map_mul, map_mul, map_inv₀]; ac_rfl

theorem r_le {a b : TameTaylorWilesSystems.Fv v} (h : Valued.v b ≤ Valued.v a) : Valued.v b * (Valued.v a)⁻¹ ≤ 1 :=
  mul_inv_le_one_of_le₀ h zero_le

theorem conj_int (ht : IsDiagonalElement₅ t) (g : TameTaylorWilesSystems.Gv v n) (i j : Fin n) (h : Valued.v (t.val j j) ≤ Valued.v (t.val i i))
    (hg : Valued.v (g.val i j) ≤ 1) : Valued.v ((t⁻¹ * g * t).val i j) ≤ 1 := by
  rw [conj_apply ht, v_conj]; exact mul_le_one' (r_le h) hg

theorem conj_lt (ht : IsDiagonalElement₅ t) (g : TameTaylorWilesSystems.Gv v n) (i j : Fin n) (h : Valued.v (t.val j j) ≤ Valued.v (t.val i i))
    (hg : Valued.v (g.val i j) < 1) : Valued.v ((t⁻¹ * g * t).val i j) < 1 := by
  rw [conj_apply ht, v_conj]
  exact (mul_le_mul_left (r_le h) _).trans_lt (by rwa [one_mul])

theorem lower_conj (ht : IsDiagonalElement₅ t) (hd : HasIncreasingDiagonalValuation t) {y : TameTaylorWilesSystems.Gv v n} (hy : y ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v n)
    (hl : ∀ i j, i < j → y.val i j = 0) : t⁻¹ * y * t ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v n := by
  have hl' : ∀ i j, i < j → (y⁻¹).val i j = 0 := by
    have hb : Matrix.BlockTriangular y.val OrderDual.toDual := fun i j h => hl i j h
    have := Matrix.blockTriangular_inv_of_blockTriangular hb
    intro i j h; rw [Matrix.coe_units_inv]; exact this h
  have hy' := (TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx).1 hy
  have hyi := (TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx).1 ((TameTaylorWilesSystems.IwahoriSubgroup₃ v n).inv_mem hy)
  have gen : ∀ g : TameTaylorWilesSystems.Gv v n, (∀ i j, i < j → g.val i j = 0) → (∀ i j, Valued.v (g.val i j) ≤ 1) →
      ∀ i j, Valued.v ((t⁻¹ * g * t).val i j) ≤ 1 := by
    intro g hg hg1 i j
    rcases lt_or_ge i j with h | h
    · rw [conj_apply ht, hg i j h]; simp
    · exact conj_int ht g i j (hd j i h) (hg1 i j)
  rw [TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx]
  refine ⟨fun i j => ⟨gen y hl (fun i j => (hy'.1 i j).1) i j, ?_⟩, fun i j h => ?_⟩
  · have e : (t⁻¹ * y * t)⁻¹ = t⁻¹ * y⁻¹ * t := by group
    rw [e]; exact gen y⁻¹ hl' (fun i j => (hyi.1 i j).1) i j
  · exact conj_lt ht y i j (hd j i h.le) (hy'.2 i j h)

theorem upperTriangular_conj_diagonal (ht : IsDiagonalElement₅ t) {g : TameTaylorWilesSystems.Gv v n} (hg : IsIntegralUnitriangular g.val) (hv : ∀ i j, Valued.v ((t⁻¹ * g * t).val i j) ≤ 1) :
    IsIntegralUnitriangular (t⁻¹ * g * t).val :=
  ⟨fun i j hij => by rw [conj_apply ht, hg.1 i j hij]; simp,
   fun i => by rw [conj_diag ht, hg.2.1 i], hv⟩

theorem conj_Nn (ht : IsDiagonalElement₅ t) {g : TameTaylorWilesSystems.Gv v n} (hg : g ∈ (IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v n)))
    (h : t⁻¹ * g * t ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v n) : t⁻¹ * g * t ∈ (IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v n)) := by
  have hh := (TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx).1 h
  have e : (t⁻¹ * g * t)⁻¹ = t⁻¹ * g⁻¹ * t := by group
  refine ⟨upperTriangular_conj_diagonal ht hg.1 fun i j => (hh.1 i j).1, ?_⟩
  rw [e]; exact upperTriangular_conj_diagonal ht hg.2 fun i j => by rw [← e]; exact (hh.1 i j).2

theorem diagonal_conj_mem (ht : IsDiagonalElement₅ t) (hd : HasIncreasingDiagonalValuation t) {g : TameTaylorWilesSystems.Gv v n} (hg : g ∈ (IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v n))) :
    t * g * t⁻¹ ∈ (IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v n)) := by
  have hs : IsDiagonalElement₅ t⁻¹ := ht.inv
  have ut : ∀ g' : TameTaylorWilesSystems.Gv v n, IsIntegralUnitriangular g'.val → IsIntegralUnitriangular ((t⁻¹)⁻¹ * g' * t⁻¹).val := fun g' hg' =>
    upperTriangular_conj_diagonal hs hg' fun i j => by
      rcases lt_or_ge j i with h | h
      · rw [conj_apply hs, hg'.1 i j h]; simp
      · refine conj_int hs g' i j ?_ (hg'.2.2 i j)
        rw [ht.inv_apply, ht.inv_apply, map_inv₀, map_inv₀]
        exact inv_anti₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (ht.ne i))) (hd i j h)
  have e : ((t⁻¹)⁻¹ * g * t⁻¹)⁻¹ = (t⁻¹)⁻¹ * g⁻¹ * t⁻¹ := by group
  have h1 : t * g * t⁻¹ = (t⁻¹)⁻¹ * g * t⁻¹ := by rw [inv_inv]
  rw [h1]
  exact ⟨ut g hg.1, by rw [e]; exact ut g⁻¹ hg.2⟩

theorem reps_N (ht : IsDiagonalElement₅ t) (hd : HasIncreasingDiagonalValuation t) :
    ∃ X : Finset (TameTaylorWilesSystems.Gv v n), Reps (TameTaylorWilesSystems.IwahoriSubgroup₃ v n) t X ∧ ∀ x ∈ X, x ∈ (IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v n)) :=
  TameTaylorWilesSystems.DoubleCosetRepresentatives₅.reps_exist (TameTaylorWilesSystems.DoubleCosetRepresentatives₅.Nn_le TameTaylorWilesSystems.finIdx) (TameTaylorWilesSystems.finIdx F v n (fun i => i.val) (fun i => i.val) t).1 fun u hu => by
    obtain ⟨x, hx, hl⟩ := TameTaylorWilesSystems.DoubleCosetRepresentatives₅.ul TameTaylorWilesSystems.finIdx hu
    exact ⟨x, hx, lower_conj ht hd ((TameTaylorWilesSystems.IwahoriSubgroup₃ v n).mul_mem ((TameTaylorWilesSystems.IwahoriSubgroup₃ v n).inv_mem (TameTaylorWilesSystems.DoubleCosetRepresentatives₅.Nn_le TameTaylorWilesSystems.finIdx hx)) hu) hl⟩

end LevelIdealQuotient
end ArithmeticGroupCohomology
end
end
section
open MonoidAlgebra IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LevelIdealQuotient
open TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂
variable {S : Type} [CommRing S] {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {n : ℕ} (L : Level S (TameTaylorWilesSystems.Gv v n)) {t s : TameTaylorWilesSystems.Gv v n}

theorem chi_of (e : Fin n → TameTaylorWilesSystems.Fv v → S) (he : ∀ k : L.K, (L.χ k : S) = ∏ i, e i (k.1.val i i))
    {x : TameTaylorWilesSystems.Gv v n} (hx : x ∈ L.K) : L.chi x = ∏ i, e i (x.val i i) := by
  rw [Level.chi, dif_pos hx]; exact he ⟨x, hx⟩

theorem chT_of_character_eq_prod_diag (e : Fin n → TameTaylorWilesSystems.Fv v → S) (he : ∀ k : L.K, (L.χ k : S) = ∏ i, e i (k.1.val i i)) (ht : IsDiagonalElement₅ t) :
    ChT L.K L.chi t := fun u hu h => by
  rw [chi_of L e he h, chi_of L e he hu]
  exact Finset.prod_congr rfl fun i _ => by rw [conj_diag ht]

theorem chi_eq_one (hχ : L.χ = 1) (g : TameTaylorWilesSystems.Gv v n) : L.chi g = 1 := by
  rw [Level.chi]
  split_ifs with h
  · rw [hχ]; simp
  · rfl

theorem chT_of_character_eq_one (hχ : L.χ = 1) (t : TameTaylorWilesSystems.Gv v n) : ChT L.K L.chi t := fun u _ _ => by
  rw [chi_eq_one L hχ, chi_eq_one L hχ]

theorem chT_of_isLocLev {e : Fin n → TameTaylorWilesSystems.Fv v → S} (h : IsLocLev L e) (ht : IsDiagonalElement₅ t) : ChT L.K L.chi t := by
  rcases h with ⟨-, h⟩ | ⟨-, -, he⟩
  · exact chT_of_character_eq_one L h t
  · exact chT_of_character_eq_prod_diag L e he ht

theorem mkQ_hecke_mul_hecke (hK : L.K = TameTaylorWilesSystems.IwahoriSubgroup₃ v n) (e : Fin n → TameTaylorWilesSystems.Fv v → S) (he1 : ∀ i, TameTaylorWilesSystems.IsTameChar v (e i))
    (he : ∀ k : L.K, (L.χ k : S) = ∏ i, e i (k.1.val i i)) (ht : IsDiagonalElement₅ t) (hd : HasIncreasingDiagonalValuation t) (ht' : IsDiagonalElement₅ s) (hd' : HasIncreasingDiagonalValuation s)
    [Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K t)] [Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K s)] [Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K (t * s))] :
    mkQ L (L.hk (MonoidHom.id _) L.K t * L.hk (MonoidHom.id _) L.K s) = mkQ L (L.hk (MonoidHom.id _) L.K (t * s)) := by
  have hN : (IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v n)) ≤ L.K := by rw [hK]; exact TameTaylorWilesSystems.DoubleCosetRepresentatives₅.Nn_le TameTaylorWilesSystems.finIdx
  have hψN : ∀ m ∈ (IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v n)), L.chi m = 1 := fun m hm => by
    rw [chi_of L e he (hN hm)]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hm.1.2.1 i]; exact (he1 i).1
  obtain ⟨X1, hX1, hN1⟩ : ∃ X, Reps L.K t X ∧ ∀ x ∈ X, x ∈ (IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v n)) := by
    rw [hK]; exact reps_N ht hd
  obtain ⟨X2, hX2, hN2⟩ : ∃ X, Reps L.K s X ∧ ∀ x ∈ X, x ∈ (IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v n)) := by
    rw [hK]; exact reps_N ht' hd'
  have e0 := TameTaylorWilesSystems.IwahoriCharacters.heckeOp_heckeOp_eq_heckeOp_mul (levelQuotientRep₄ L) (chiI L) hN hψN (chT_of_character_eq_prod_diag L e he ht) (chT_of_character_eq_prod_diag L e he ht')
    (chT_of_character_eq_prod_diag L e he (ht.mul ht')) (fun m hm => diagonal_conj_mem ht hd hm) (fun m hm => diagonal_conj_mem ht' hd' hm)
    (fun m hm h => conj_Nn (ht.mul ht') hm (by rw [← hK]; exact h)) hX1 hX2 hN1 hN2 (one_mem_iso L)
  rw [← hecke_levelQuotientRep_mk, mkQ_hecke_eq_hecke_mkQ_one L s, e0, ← mkQ_hecke_eq_hecke_mkQ_one]

theorem iwahori_hecke_commutator_mem_ideal (hK : L.K = TameTaylorWilesSystems.IwahoriSubgroup₃ v n) (e : Fin n → TameTaylorWilesSystems.Fv v → S) (he1 : ∀ i, TameTaylorWilesSystems.IsTameChar v (e i))
    (he : ∀ k : L.K, (L.χ k : S) = ∏ i, e i (k.1.val i i)) (ht : IsDiagonalElement₅ t) (hd : HasIncreasingDiagonalValuation t) (ht' : IsDiagonalElement₅ s) (hd' : HasIncreasingDiagonalValuation s)
    [Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K t)] [Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K s)] [Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K (t * s))]
    [Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K (s * t))] :
    L.hk (MonoidHom.id _) L.K t * L.hk (MonoidHom.id _) L.K s -
      L.hk (MonoidHom.id _) L.K s * L.hk (MonoidHom.id _) L.K t ∈ L.ideal := by
  rw [← mkQ_sub_eq_zero, mkQ_hecke_mul_hecke L hK e he1 he ht hd ht' hd', mkQ_hecke_mul_hecke L hK e he1 he ht' hd' ht hd, ht.comm ht']

theorem iwahori_ne_Kx (hn : 2 ≤ n) : TameTaylorWilesSystems.IwahoriSubgroup₃ v n ≠ TameTaylorWilesSystems.Kx v n := by
  intro h
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  let E : Matrix (Fin n) (Fin n) (TameTaylorWilesSystems.Fv v) := Matrix.single b a 1
  have hE : E * E = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hab _
  let u : TameTaylorWilesSystems.Gv v n := ⟨1 + E, 1 - E, by rw [add_mul, mul_sub, mul_sub, hE]; simp,
    by rw [sub_mul, mul_add, mul_add, hE]; simp⟩
  have hEi : ∀ i j, Valued.v (E i j) ≤ 1 := fun i j => by
    simp only [E, Matrix.single_apply]
    split_ifs <;> simp
  have h1i : ∀ i j, Valued.v ((1 : Matrix (Fin n) (Fin n) (TameTaylorWilesSystems.Fv v)) i j) ≤ 1 := fun i j => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have hKx : u ∈ TameTaylorWilesSystems.Kx v n := by
    rw [(TameTaylorWilesSystems.finIdx F v n (fun _ => 0) (fun _ => 0) 1).2.1 u]
    refine ⟨fun i j => ⟨?_, ?_⟩, fun i j h => absurd h (lt_irrefl _)⟩
    · exact Valuation.map_add_le _ (h1i i j) (hEi i j)
    · exact Valuation.map_sub_le _ (h1i i j) (hEi i j)
  have hI : u ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v n := h ▸ hKx
  have h2 := ((TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx).1 hI).2 b a (by simp [a, b, Fin.lt_def])
  have h3 : u.val b a = 1 := by
    show (1 + E) b a = 1
    simp [E, Matrix.add_apply, Matrix.one_apply_ne hab.symm]
  rw [h3, map_one] at h2
  exact lt_irrefl _ h2

theorem dm_of_isDom_of_eq_iwahori (hK : L.K = TameTaylorWilesSystems.IwahoriSubgroup₃ v n) {δ : TameTaylorWilesSystems.Gv v n} (hd : IsDom L δ) : HasIncreasingDiagonalValuation δ := by
  rcases hd.2 with h | h
  · by_cases hn : 2 ≤ n
    · exact absurd (hK.symm.trans h) (iwahori_ne_Kx hn)
    · intro i j _
      have : i = j := Fin.ext (by have := i.2; have := j.2; omega)
      rw [this]
  · exact h

end LevelIdealQuotient
end ArithmeticGroupCohomology
end
end
section
open MonoidAlgebra IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LevelIdealQuotient
open TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ MiddleDegreeVanishing.QuotientMapOrbitPush
variable {S : Type} [CommRing S] {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {n : ℕ} (L : Level S (TameTaylorWilesSystems.Gv v n))

theorem maximalCompact_eq_integralGL₄ : TameTaylorWilesSystems.Kx v n = SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  refine le_antisymm ((Subgroup.closure_le _).2 fun g hg => SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩) fun g hg => ?_
  · exact Valued.toNormedField.norm_le_one_iff.2 (hg.1 i j).1
  · exact Valued.toNormedField.norm_le_one_iff.2 (hg.1 i j).2
  · obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hg
    exact Subgroup.subset_closure ⟨fun i j => ⟨Valued.toNormedField.norm_le_one_iff.1 (h1 i j),
      Valued.toNormedField.norm_le_one_iff.1 (h2 i j)⟩, fun i j h => absurd h (lt_irrefl 0)⟩

theorem mkQ_single_mul (g h : TameTaylorWilesSystems.Gv v n) (c : S) (hh : h ∈ L.K) :
    mkQ L (single (g * h) c) = L.chi h • mkQ L (single g c) := by
  rw [← mkQ_smul, mkQ_sub_eq_zero]
  have e : single (g * h) c - L.chi h • single g c = single g c * (single h 1 - single 1 (L.chi h)) := by
    rw [mul_sub, single_mul_single, single_mul_single, mul_one, mul_one, smul_single', mul_comm c (L.chi h)]
  rw [e]; exact Ideal.mul_mem_left _ _ (gen_mem L hh)

theorem orbit_fin {δ : TameTaylorWilesSystems.Gv v n} {X : Finset (TameTaylorWilesSystems.Gv v n)} (hX : Reps L.K δ X) :
    (MulAction.orbit L.K (δ : TameTaylorWilesSystems.Gv v n ⧸ L.K)).Finite := by
  refine (X.finite_toSet.image (fun x => ((x * δ : TameTaylorWilesSystems.Gv v n) : TameTaylorWilesSystems.Gv v n ⧸ L.K))).subset ?_
  rintro _ ⟨k, rfl⟩
  obtain ⟨x, ⟨hxX, hx⟩, -⟩ := hX.2 k.1 k.2
  refine ⟨x, hxX, ?_⟩
  show ((x * δ : TameTaylorWilesSystems.Gv v n) : TameTaylorWilesSystems.Gv v n ⧸ L.K) = ((k.1 * δ : TameTaylorWilesSystems.Gv v n) : TameTaylorWilesSystems.Gv v n ⧸ L.K)
  rw [QuotientGroup.eq, show (x * δ)⁻¹ * (k.1 * δ) = δ⁻¹ * (x⁻¹ * k.1) * δ by group]
  exact hx

theorem hk_sub_dsum_mem_ideal (hχ : L.χ = 1) (δ : TameTaylorWilesSystems.Gv v n) [hf : Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ)]
    (hfin : (MulAction.orbit L.K (δ : TameTaylorWilesSystems.Gv v n ⧸ L.K)).Finite) :
    L.hk (MonoidHom.id _) L.K δ - cosetRepresentativeSum₂ S hfin.toFinset ∈ L.ideal := by
  obtain ⟨X, hX⟩ := reps_ex L.K δ hf
  rw [← mkQ_sub_eq_zero, mkQ_hecke_eq_hecke_mkQ_one, heckeOp_eq_sum_reps (levelQuotientRep₄ L) (chiI L) (chT_of_character_eq_one L hχ δ) hX (one_mem_iso L)]
  unfold cosetRepresentativeSum₂
  rw [mkQ_sum]
  refine Finset.sum_bij (fun x _ => ((x * δ : TameTaylorWilesSystems.Gv v n) : TameTaylorWilesSystems.Gv v n ⧸ L.K)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨x, hX.1 x hx⟩, rfl⟩
  · intro x1 h1 x2 h2 e
    have e' : δ⁻¹ * (x1⁻¹ * x2) * δ ∈ L.K := by
      have := QuotientGroup.eq.1 e
      rwa [show (x1 * δ)⁻¹ * (x2 * δ) = δ⁻¹ * (x1⁻¹ * x2) * δ by group] at this
    obtain ⟨y, -, hy⟩ := hX.2 x2 (hX.1 x2 h2)
    rw [hy x1 ⟨h1, e'⟩, hy x2 ⟨h2, by simp [L.K.one_mem]⟩]
  · intro c hc
    rw [Set.Finite.mem_toFinset] at hc
    obtain ⟨k, rfl⟩ := hc
    obtain ⟨x, ⟨hxX, hx⟩, -⟩ := hX.2 k.1 k.2
    refine ⟨x, hxX, ?_⟩
    show ((x * δ : TameTaylorWilesSystems.Gv v n) : TameTaylorWilesSystems.Gv v n ⧸ L.K) = ((k.1 * δ : TameTaylorWilesSystems.Gv v n) : TameTaylorWilesSystems.Gv v n ⧸ L.K)
    rw [QuotientGroup.eq, show (x * δ)⁻¹ * (k.1 * δ) = δ⁻¹ * (x⁻¹ * k.1) * δ by group]
    exact hx
  · intro x hx
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul L.K (x * δ)
    rw [chi_eq_one L hχ, one_smul, levelQuotientRep_mk₂, mul_one, e, mkQ_single_mul L _ _ _ h.2, chi_eq_one L hχ, one_smul]

theorem heckeFunction_indicator_orbit {G : Type} [Group G] {K : Subgroup G} {δ : G} (hfin : (MulAction.orbit K (δ : G ⧸ K)).Finite) :
    UnitarySimilitudeShimura.HFn K fun g => if (g : G ⧸ K) ∈ hfin.toFinset then (1 : ℤ) else 0 := by
  have hs := orbit_stable hfin
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · have e : ((a * g : G) : G ⧸ K) = a • (g : G ⧸ K) := rfl
    have e2 : a • (g : G ⧸ K) ∈ hfin.toFinset ↔ (g : G ⧸ K) ∈ hfin.toFinset :=
      ⟨fun h => by simpa using hs _ (inv_mem ha) _ h, fun h => hs _ ha _ h⟩
    simp only [e, e2]
  · simp only [QuotientGroup.mk_mul_of_mem g ha]
  · refine hfin.subset fun c hc => ?_
    have hc' : (if ((c.out : G) : G ⧸ K) ∈ hfin.toFinset then (1 : ℤ) else 0) ≠ 0 := hc
    rw [QuotientGroup.out_eq'] at hc'
    by_contra h
    exact hc' (if_neg fun h' => h (hfin.mem_toFinset.1 h'))

theorem spherical_hecke_commutator_mem_ideal (hK : L.K = UnitarySimilitudeShimura.KOs v n) (hχ : L.χ = 1) (δ δ' : TameTaylorWilesSystems.Gv v n)
    [hf : Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ)] [hf' : Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ')] :
    L.hk (MonoidHom.id _) L.K δ * L.hk (MonoidHom.id _) L.K δ' -
      L.hk (MonoidHom.id _) L.K δ' * L.hk (MonoidHom.id _) L.K δ ∈ L.ideal := by
  obtain ⟨X, hX⟩ := reps_ex L.K δ hf
  obtain ⟨X', hX'⟩ := reps_ex L.K δ' hf'
  have f1 := orbit_fin L hX
  have f2 := orbit_fin L hX'
  have h1 := hk_sub_dsum_mem_ideal L hχ δ f1
  have h2 := hk_sub_dsum_mem_ideal L hχ δ' f2
  have m1 := hk_id_mem_hecke L δ (chT_of_character_eq_one L hχ δ)
  have m2 := hk_id_mem_hecke L δ' (chT_of_character_eq_one L hχ δ')
  have hc : cosetRepresentativeSum₂ S f1.toFinset * cosetRepresentativeSum₂ S f2.toFinset - cosetRepresentativeSum₂ S f2.toFinset * cosetRepresentativeSum₂ S f1.toFinset ∈ L.ideal := by
    obtain ⟨K, χ⟩ := L
    obtain rfl : K = UnitarySimilitudeShimura.KOs v n := hK
    obtain rfl : χ = 1 := hχ
    exact dsum_commutator_mem_ideal (heckeFunction_indicator_orbit f1) (heckeFunction_indicator_orbit f2) (fun _ => rfl) (fun _ => rfl)
      (UnitarySimilitudeShimura.LocalHeckeLift.conv_comm (heckeFunction_indicator_orbit f1) (heckeFunction_indicator_orbit f2))
  have e : L.hk (MonoidHom.id _) L.K δ * L.hk (MonoidHom.id _) L.K δ' -
      L.hk (MonoidHom.id _) L.K δ' * L.hk (MonoidHom.id _) L.K δ =
      (L.hk (MonoidHom.id _) L.K δ - cosetRepresentativeSum₂ S f1.toFinset) * L.hk (MonoidHom.id _) L.K δ' +
      cosetRepresentativeSum₂ S f1.toFinset * (L.hk (MonoidHom.id _) L.K δ' - cosetRepresentativeSum₂ S f2.toFinset) +
      (cosetRepresentativeSum₂ S f1.toFinset * cosetRepresentativeSum₂ S f2.toFinset - cosetRepresentativeSum₂ S f2.toFinset * cosetRepresentativeSum₂ S f1.toFinset) -
      cosetRepresentativeSum₂ S f2.toFinset * (L.hk (MonoidHom.id _) L.K δ - cosetRepresentativeSum₂ S f1.toFinset) -
      (L.hk (MonoidHom.id _) L.K δ' - cosetRepresentativeSum₂ S f2.toFinset) * L.hk (MonoidHom.id _) L.K δ := by
    noncomm_ring
  rw [e]
  exact sub_mem (sub_mem (add_mem (add_mem (m2 _ h1) (Ideal.mul_mem_left _ _ h2)) hc)
    (Ideal.mul_mem_left _ _ h1)) (m1 _ h2)

theorem hecke_sub_doubleCoset_mem_ideal₂ (hK : L.K = SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (hχ : L.χ = 1) (δ : TameTaylorWilesSystems.Gv v n)
    [hf : Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ)] :
    L.hk (MonoidHom.id _) L.K δ - dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) δ ∈ L.ideal := by
  obtain ⟨X, hX⟩ := reps_ex L.K δ hf
  have f1 := orbit_fin L hX
  have h1 := hk_sub_dsum_mem_ideal L hχ δ f1
  obtain ⟨K, χ⟩ := L
  obtain rfl : K = SymplecticTransfer.IntegralGLSubgroup v (Fin n) := hK
  have e : dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) δ = cosetRepresentativeSum₂ S f1.toFinset := by
    rw [dbl_eq _ f1]; simp [cosetRepresentativeSum₂, map_sum]
  rw [e]; exact h1

end LevelIdealQuotient
end ArithmeticGroupCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
open LevelIdealQuotient

theorem locComm : LocComm := by
  intro F _ _ w n S _ L e hL δ δ' hd hd'
  have hKK : L.K = TameTaylorWilesSystems.Kx w n ∨ L.K = TameTaylorWilesSystems.IwahoriSubgroup₃ w n := hL.imp (·.1) (·.1)
  have fin : ∀ t : TameTaylorWilesSystems.Gv w n, Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K t) := fun t => by
    rcases hKK with h | h <;> rw [h]
    · exact (TameTaylorWilesSystems.finIdx F w n _ _ t).1
    · exact (TameTaylorWilesSystems.finIdx F w n _ _ t).1
  have g1 : IsDiagonalElement₅ δ := hd.1
  have g2 : IsDiagonalElement₅ δ' := hd'.1
  have c1 := chT_of_isLocLev L hL g1
  have i1 := fin δ
  have i2 := fin δ'
  have i3 := fin (δ * δ')
  have i4 := fin (δ' * δ)
  refine ⟨i1, hk_id_mem_hecke L δ c1, ?_, fun hm => hk_mul_sub_chi_smul_mem_ideal L δ δ' hm c1 (chT_of_isLocLev L hL (g1.mul g2)),
    fun hz => ⟨hk_sub_single_mem_ideal_of_mem_center L δ' hz, hk_mul_sub_mul_single_mem_ideal L δ δ' hz c1⟩,
    fun hK hχ => hecke_sub_doubleCoset_mem_ideal₂ L (hK.trans maximalCompact_eq_integralGL₄) hχ δ⟩
  rcases hL with ⟨hK, hχ⟩ | ⟨hK, he1, he⟩
  · exact spherical_hecke_commutator_mem_ideal L (hK.trans (maximalCompact_eq_integralGL₄.trans UnitarySimilitudeShimura.LocalHeckeLift.kos_eq.symm)) hχ δ δ'
  · exact iwahori_hecke_commutator_mem_ideal L hK e he1 he g1 (dm_of_isDom_of_eq_iwahori L hK hd) g2 (dm_of_isDom_of_eq_iwahori L hK hd')

end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
variable {F : Fld} [NumberField F] [IsCMField F]
theorem p4_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ϖ : ∀ w : Pl F, (Fv w)ˣ) (a : Pl F → A)
    (η : ∀ w : Pl F, Fv w → Aˣ) (w : Pl F) : (LocalGlobalTorsion.P4 ϖ a η w).map f =
      LocalGlobalTorsion.P4 ϖ (fun v => f (a v)) (fun v y => Units.map f.toMonoidHom (η v y)) w := by
  simp [LocalGlobalTorsion.P4, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow]
theorem subquotient_relation_submodule {T T' : Type} [CommRing T] [CommRing T'] (σ : T →+* T') (r : T) {H M' : Type} [AddCommGroup H] [Module T' H]
    [AddCommGroup M'] [Module T M'] (Nn : Submodule T' H)
    (h : letI : Module T H := Module.compHom _ σ; IsTorsionSubquotient T r H M') :
    letI : Module T Nn := Module.compHom _ σ; IsTorsionSubquotient T r Nn M' := by
  let _ : Module T H := Module.compHom _ σ
  let _ : Module T Nn := Module.compHom _ σ
  obtain ⟨P, f, c, hf, hk⟩ := h
  have hs : ∀ (t : T) (y : H), t • y = σ t • y := fun _ _ => rfl
  let P' : Submodule T M' :=
    { carrier := {x | ∃ h : x ∈ P, f ⟨x, h⟩ ∈ Nn}
      add_mem' := fun {x y} ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨P.add_mem hx hy, by
        have : f ⟨x + y, P.add_mem hx hy⟩ = f ⟨x, hx⟩ + f ⟨y, hy⟩ := by rw [← map_add]; rfl
        rw [this]; exact Nn.add_mem hx' hy'⟩
      zero_mem' := ⟨P.zero_mem, by
        have : f ⟨0, P.zero_mem⟩ = 0 := map_zero f
        rw [this]; exact Nn.zero_mem⟩
      smul_mem' := fun t x ⟨hx, hx'⟩ => ⟨P.smul_mem t hx, by
        have : f ⟨t • x, P.smul_mem t hx⟩ = σ t • f ⟨x, hx⟩ := by rw [← hs, ← map_smul]; rfl
        rw [this]; exact Nn.smul_mem _ hx'⟩ }
  refine ⟨P', { toFun := fun x => ⟨f ⟨x.1, x.2.1⟩, x.2.2⟩, map_add' := ?_, map_smul' := ?_ }, c, ?_, ?_⟩
  · intro x y
    apply Subtype.ext
    show f ⟨x.1 + y.1, _⟩ = f ⟨x.1, _⟩ + f ⟨y.1, _⟩
    rw [← map_add]; rfl
  · intro t x
    apply Subtype.ext
    show f ⟨t • x.1, _⟩ = σ t • f ⟨x.1, _⟩
    rw [← hs, ← map_smul]; rfl
  · intro y
    obtain ⟨x, hx⟩ := hf y.1
    refine ⟨⟨x.1, x.2, ?_⟩, Subtype.ext hx⟩
    show f ⟨x.1, x.2⟩ ∈ Nn
    have : (⟨x.1, x.2⟩ : P) = x := rfl
    rw [this, hx]; exact y.2
  · intro x hx
    exact hk x hx.1
theorem exists_pow_smul_primary_eq_zero {T H : Type} [CommRing T] [AddCommGroup H] [Module T H] {𝔪 : Ideal T} [Finite (DerivedPatching.PrimaryPart 𝔪 H)] {t : T}
    (ht : t ∈ 𝔪) : ∃ k : ℕ, ∀ y : DerivedPatching.PrimaryPart 𝔪 H, t ^ k • y = 0 := by
  have h1 : ∀ y : DerivedPatching.PrimaryPart 𝔪 H, ∃ k : ℕ, t ^ k • (y : H) = 0 := fun y => by
    have h2 : (y : H) ∈ ⨆ n : ℕ, Submodule.torsionBy T H (t ^ n) := by
      have := y.2
      simp only [DerivedPatching.PrimaryPart, Submodule.mem_iInf] at this
      exact this t ht
    have hd : Directed (· ≤ ·) fun n : ℕ => Submodule.torsionBy T H (t ^ n) := by
      refine directed_of_isDirected_le fun a b hab x hx => ?_
      rw [Submodule.mem_torsionBy_iff] at hx ⊢
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [add_comm, pow_add, mul_smul, hx, smul_zero]
    obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _ hd).1 h2
    exact ⟨k, (Submodule.mem_torsionBy_iff _ _).1 hk⟩
  choose k hk using h1
  have := Fintype.ofFinite (DerivedPatching.PrimaryPart 𝔪 H)
  refine ⟨∑ y, k y, fun y => Subtype.ext ?_⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
  show t ^ (∑ y, k y) • (y : H) = 0
  rw [hc, add_comm, pow_add, mul_smul, hk, smul_zero]
def rcMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (η : LocalGlobalTorsion.RC F A) : LocalGlobalTorsion.RC F B where
  η := (Units.map f.toMonoidHom).comp η.η
  op := Subgroup.isOpen_mono (fun a (h : a ∈ η.η.ker) => by
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply] at h ⊢; simp [h]) η.op
  triv a := by simp [η.triv a]
theorem rcMap_loc {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (η : LocalGlobalTorsion.RC F A) (w : Pl F) (y : Fv w) :
    (rcMap f η).loc w y = Units.map f.toMonoidHom (η.loc w y) := by
  by_cases h : y = 0
  · simp [LocalGlobalTorsion.RC.loc, h]
  · simp [LocalGlobalTorsion.RC.loc, h, rcMap]
def rcT {A : Type} [CommRing A] (ψ cyc : LocalGlobalTorsion.RC F A) : LocalGlobalTorsion.RC F A where
  η := ψ.η * (cyc.η ^ 2)⁻¹
  op := Subgroup.isOpen_mono (H₁ := ψ.η.ker ⊓ cyc.η.ker) (fun a h => by
    have h1 : ψ.η a = 1 := h.1
    have h2 : cyc.η a = 1 := h.2
    simp [MonoidHom.mem_ker, h1, h2]) (ψ.op.inter cyc.op)
  triv a := by simp [ψ.triv a, cyc.triv a]
theorem rcT_loc_eq_mul_inv_sq {A : Type} [CommRing A] (ψ cyc : LocalGlobalTorsion.RC F A) (w : Pl F) (y : Fv w) :
    (rcT ψ cyc).loc w y = ψ.loc w y * (cyc.loc w y ^ 2)⁻¹ := by
  by_cases h : y = 0
  · simp [LocalGlobalTorsion.RC.loc, h]
  · simp [LocalGlobalTorsion.RC.loc, h, rcT]
def CompatiblePairsSubring {l : ℕ} [Fact l.Prime] {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} {T M : Type} [CommRing T] [AddCommGroup M] [Module T M]
    (ρ : A.R →+* AddMonoid.End M) (res : T →+* kl l) : Subring (A.R × T) where
  carrier := {p | (∀ y, ρ p.1 y = p.2 • y) ∧ LocalLiftingRing.A.rr A p.1 = res p.2}
  mul_mem' := fun {a b} ha hb => ⟨fun y => by
    show ρ (a.1 * b.1) y = (a.2 * b.2) • y
    rw [map_mul]
    show ρ a.1 (ρ b.1 y) = _
    rw [hb.1, ha.1, mul_smul], by
    show LocalLiftingRing.A.rr A (a.1 * b.1) = res (a.2 * b.2)
    rw [map_mul, map_mul, ha.2, hb.2]⟩
  one_mem' := ⟨fun y => by simp, by simp⟩
  add_mem' := fun {a b} ha hb => ⟨fun y => by
    show ρ (a.1 + b.1) y = (a.2 + b.2) • y
    rw [map_add]
    show ρ a.1 y + ρ b.1 y = _
    rw [ha.1, hb.1, add_smul], by
    show LocalLiftingRing.A.rr A (a.1 + b.1) = res (a.2 + b.2)
    rw [map_add, map_add, ha.2, hb.2]⟩
  zero_mem' := ⟨fun y => by simp, by simp⟩
  neg_mem' := fun {a} ha => ⟨fun y => by
    show ρ (-a.1) y = (-a.2) • y
    rw [map_neg]
    show -(ρ a.1 y) = _
    rw [ha.1, neg_smul], by
    show LocalLiftingRing.A.rr A (-a.1) = res (-a.2)
    rw [map_neg, map_neg, ha.2]⟩
theorem rsd_iff_residue_eq {l : ℕ} [Fact l.Prime] {E : Cf l} {T : CompleteNoetherianLocalAlgebra E} {a : T.R} {x : kl l} : LocalGlobalTorsion.Rsd T a x ↔ LocalLiftingRing.A.rr T a = x := by
  constructor
  · rintro ⟨o, h1, h2⟩; rw [(LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 h1, h2]
  · intro h
    obtain ⟨o, ho⟩ := T.res a
    exact ⟨o, ho, ((LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 ho).symm.trans h⟩
end ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
structure PieceExistenceData (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] : Type 1 where
  E : Cf l
  E' : Cf l
  q : ℕ
  N : ℕ
  m : ℕ
  Y : Finset (Pl F)
  Yu : Finset (Pl F)
  B : Finset (Pl F)
  X : Finset (Pl F)
  Js : Finset (Pl F)
  c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N
  ϖ : ∀ w : Pl F, (Fv w)ˣ
  a : LocalGlobalTorsion.opI Yu B → OE E
  u : Pl F → OE E
  ρb : Rep 2 (kl l)
  w₀ : Pl F
  C : Coef E E' q N m
  J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)
  Z' : SiegelHeckeSystem C.L Y (fun w y => groupRingToCoefficients E' q N m C.L (C.g (c w y))) (LocalGlobalTorsion.opI Yu B) ϖ J
  ψ : LocalGlobalTorsion.RC F C.L
  cyc : LocalGlobalTorsion.RC F C.L
  n : ℕ
  b : ℕ
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F]
abbrev PieceExistenceData.D (P : PieceExistenceData l F) : LocalGlobalTorsion.PGL2HeckeData F P.E := LocalGlobalTorsion.heckeDataOfPGL2System _ (PolarisedDeformation.aug P.E P.q P.N) P.Y P.Yu P.B P.c P.ϖ P.u
abbrev PieceExistenceData.TT (P : PieceExistenceData l F) : Type := MvPolynomial (LocalGlobalTorsion.opI P.Yu P.B) P.C.L
abbrev PieceExistenceData.rd (P : PieceExistenceData l F) : PolarisedDeformation.DiamondGroupRing P.E' P.q P.N →+* P.C.L := groupRingToCoefficients P.E' P.q P.N P.m P.C.L
abbrev PieceExistenceData.res (P : PieceExistenceData l F) : P.TT →+* kl l :=
  eval₂Hom P.C.e fun w => P.C.e (groupRingToCoefficients P.E' P.q P.N P.m P.C.L (P.C.g (algebraMap _ _ (P.a w))))
abbrev PieceExistenceData.H (P : PieceExistenceData l F) : ModuleCat P.TT := coh P.Z'.a P.C.L (rationalToAdelicPGL F) P.n
abbrev PieceExistenceData.ResidualPrimaryPart (P : PieceExistenceData l F) : Submodule P.TT P.H := DerivedPatching.PrimaryPart (RingHom.ker P.res) P.H
abbrev PieceExistenceData.G₀ (P : PieceExistenceData l F) : Set (Pl F) := {w : Pl F | w ∉ P.B ∧ cP (E := F) w ≠ w}
abbrev PieceExistenceData.T' (P : PieceExistenceData l F) : Type := MvPolynomial P.G₀ (PolarisedDeformation.DiamondGroupRing P.E' P.q P.N)
def PieceExistenceData.inc (P : PieceExistenceData l F) : P.G₀ → LocalGlobalTorsion.opI P.Yu P.B := Set.inclusion Set.subset_union_left
def PieceExistenceData.i (P : PieceExistenceData l F) : P.T' →+* P.TT := (MvPolynomial.map P.rd).comp (rename P.inc).toRingHom
structure PieceExistenceData.Ok (P : PieceExistenceData l F) : Prop where
  l5 : 5 ≤ l
  spl : ∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w ∧ cP (E := F) w ≠ w
  dok : P.D.Ok
  aw : ∀ w : LocalGlobalTorsion.opI P.Yu P.B, if w.1 ∈ P.Yu then P.a w = P.u w else DerivedPatching.Trc P.ρb w.1 (P.a w)
  le : P.E ≤ P.E'
  fd : FiniteDimensional ℚ_[l] P.E'
  pos : 0 < P.m
  coefficientPieceHypotheses : P.C.Ok
  w0 : P.w₀ ∈ UnitaryTraceFormula.ovP F l
  xs : ∀ w ∈ P.X, cP (E := F) w ∈ P.X ∧ cP (E := F) w ≠ w ∧ w ∉ P.B
  lev : IsLev P.J ∧ (∀ w ∈ P.X, IsDet1 w (P.J w)) ∧
    (∀ w ∉ P.X, w ≠ P.w₀ → w ≠ cP (E := F) P.w₀ → P.J w = DerivedPatching.IwahoriLevelOn P.Y w)
  j0 : IsIwahoriCongruenceSubgroup P.w₀ P.m (P.J P.w₀)
  j1 : IsIwahoriCongruenceSubgroup (cP (E := F) P.w₀) P.m (P.J (cP (E := F) P.w₀))
  pieceCharValueIntegral : ∀ a, ∃ o : OE P.E', (P.ψ.η a : P.C.L) = P.rd (algebraMap _ _ o)
  cu : ∀ w ∉ UnitaryTraceFormula.ovP F l, P.cyc.Unr w ∧ ∀ ϖ', TameTaylorWilesSystems.Unif ϖ' → (P.cyc.loc w ϖ'.val : P.C.L) = LocalGlobalTorsion.qw w
  cl : ∀ w ∈ UnitaryTraceFormula.ovP F l, ∀ y (n : ℤ), Valued.v y = 1 → CongruentIntModPow w P.m y n → (P.cyc.loc w y : P.C.L) * n = 1
  pu : ∀ w ∉ P.X, (w ∉ UnitaryTraceFormula.ovP F l ∨ w ∈ P.Js) → P.ψ.Unr w
  px : ∀ w ∈ P.X, ∀ y, Valued.v (y - 1) < 1 → P.ψ.loc w y = 1
  pl : ∀ w ∈ UnitaryTraceFormula.ovP F l, w ∉ P.Js → ∀ y (n : ℤ), Valued.v y = 1 → CongruentIntModPow w P.m y n → (P.ψ.loc w y : P.C.L) * n ^ 2 = 1
  js : ∀ w ∈ P.Js, w ∈ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∈ P.Js ∧ w ≠ P.w₀
  fin : Finite P.H
  ne : P.ResidualPrimaryPart ≠ ⊥
variable {P : PieceExistenceData l F}
theorem residue_congr_of_coe_eq {E E' : Cf l} {o : OE E} {o' : OE E'} (h : (o : Ql l) = o') : rs E o = rs E' o' := by
  show residue _ _ = residue _ _
  congr 1
  exact Subtype.ext h
theorem emb {E E' : Cf l} (h : E ≤ E') (o : OE E) : ∃ o' : OE E', (o : Ql l) = o' :=
  ⟨⟨o.1, h o.2.1, o.2.2⟩, rfl⟩
theorem i_C (s : PolarisedDeformation.DiamondGroupRing P.E' P.q P.N) : P.i (C s) = C (P.rd s) := by simp [PieceExistenceData.i]
theorem i_X (w : P.G₀) : P.i (X w) = X (P.inc w) := by simp [PieceExistenceData.i]
theorem res_C (x : P.C.L) : P.res (C x) = P.C.e x := by simp
theorem e_reduction_eq_residue_aug (hP : P.Ok) (s : PolarisedDeformation.DiamondGroupRing P.E' P.q P.N) : P.C.e (P.rd s) = rs P.E' (PolarisedDeformation.aug P.E' P.q P.N s) := hP.coefficientPieceHypotheses.res s
theorem e_reduce_g_eq_residue_aug (hP : P.Ok) (s : PolarisedDeformation.DiamondGroupRing P.E P.q P.N) : P.C.e (P.rd (P.C.g s)) = rs P.E (PolarisedDeformation.aug P.E P.q P.N s) := by
  rw [e_reduction_eq_residue_aug hP]
  exact (residue_congr_of_coe_eq (hP.coefficientPieceHypotheses.aug s).symm).symm
theorem e_reduce_g_algebraMap (hP : P.Ok) (o : OE P.E) : P.C.e (P.rd (P.C.g (algebraMap _ _ o))) = rs P.E o := by
  rw [e_reduce_g_eq_residue_aug hP, AlgHom.commutes]; rfl
theorem res_X (hP : P.Ok) (w : LocalGlobalTorsion.opI P.Yu P.B) : P.res (X w) = rs P.E (P.a w) := by
  simpa using e_reduce_g_algebraMap hP (P.a w)
theorem res_i (hP : P.Ok) : P.res.comp P.i = (rs P.E').comp (eval₂Hom (PolarisedDeformation.aug P.E' P.q P.N).toRingHom
    fun w => PolarisedDeformation.aug P.E' P.q P.N (P.C.g (algebraMap _ _ (P.a (P.inc w))))) := by
  refine MvPolynomial.ringHom_ext (fun s => ?_) fun w => ?_
  · simp only [RingHom.comp_apply, i_C, res_C, e_reduction_eq_residue_aug hP, eval₂Hom_C]; rfl
  · simp only [RingHom.comp_apply, i_X, eval₂Hom_X']
    simp only [← e_reduction_eq_residue_aug hP]
end ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F]
structure Tq (P : PieceExistenceData l F) : Type 1 where
  A : CompleteNoetherianLocalAlgebra P.E'
  ev : P.T' →ₐ[OE P.E'] A.R
  ρ : A.R →+* AddMonoid.End P.ResidualPrimaryPart
  φ : P.C.L →+* A.R
structure Tq.Ok {P : PieceExistenceData l F} (Q : Tq P) : Prop where
  fin : Finite Q.A.R
  sur : Function.Surjective Q.ev
  inj : Function.Injective Q.ρ
  act : ∀ t y, Q.ρ (Q.ev t) y = P.i t • y
  residueDatum : ∀ t, LocalGlobalTorsion.Rsd Q.A (Q.ev t) (P.res (P.i t))
  φr : ∀ s, Q.φ (P.rd s) = Q.ev (C s)
variable {P : PieceExistenceData l F}
theorem res_i_algebraMap_eq_residue (hP : P.Ok) (o : OE P.E') : P.res (P.i (algebraMap _ _ o)) = rs P.E' o := by
  rw [MvPolynomial.algebraMap_apply, i_C, res_C, e_reduction_eq_residue_aug hP, AlgHom.commutes]; rfl
theorem exists_res_i_eq_residue (hP : P.Ok) (t : P.T') : ∃ o, P.res (P.i t) = rs P.E' o :=
  ⟨_, RingHom.congr_fun (res_i hP) t⟩
theorem exists_pow_smul_eq_zero_of_res_eq_zero₂ (hfin : Finite P.ResidualPrimaryPart) (t : P.TT) (ht : P.res t = 0) : ∃ k : ℕ, ∀ y : P.ResidualPrimaryPart, t ^ k • y = 0 :=
  exists_pow_smul_primary_eq_zero (H := P.H) (𝔪 := RingHom.ker P.res) (RingHom.mem_ker.2 ht)
theorem finite_module_of_ok₂ (hP : P.Ok) : Finite P.ResidualPrimaryPart := by
  have := hP.fin
  exact Subtype.finite
theorem exists_finite_faithful_quotient_of_module (hT : LocalHeckeRingExists) (hP : P.Ok) (M : Type) [AddCommGroup M] [Module P.TT M] (h1 : Finite M) (h2 : Nontrivial M)
    (h3 : ∀ t : P.TT, P.res t = 0 → ∃ k : ℕ, ∀ y : M, t ^ k • y = 0) :
    ∃ (A : CompleteNoetherianLocalAlgebra P.E') (ev : P.T' →ₐ[OE P.E'] A.R) (ρ : A.R →+* AddMonoid.End M),
    Finite A.R ∧ Function.Surjective ev ∧ Function.Injective ρ ∧ (∀ t y, ρ (ev t) y = P.i t • y) ∧
      ∀ t, LocalGlobalTorsion.Rsd A (ev t) (P.res (P.i t)) := by
  have a1 := hT l P.E' P.T' P.TT M P.i P.res h1 h2 (fun o => ?_) (fun t => ?_) h3
  rotate_left
  · rw [MvPolynomial.algebraMap_apply, i_C, res_C, e_reduction_eq_residue_aug hP, AlgHom.commutes]; rfl
  · exact exists_res_i_eq_residue hP t
  obtain ⟨A, ev, ρ, x1, x2, x3, x4, x5⟩ := a1
  exact ⟨A, ev, ρ, x1, x2, x3, x4, x5⟩
theorem exists_finite_faithful_quotient (hT : LocalHeckeRingExists) (hP : P.Ok) : ∃ (A : CompleteNoetherianLocalAlgebra P.E') (ev : P.T' →ₐ[OE P.E'] A.R) (ρ : A.R →+* AddMonoid.End P.ResidualPrimaryPart),
    Finite A.R ∧ Function.Surjective ev ∧ Function.Injective ρ ∧ (∀ t y, ρ (ev t) y = P.i t • y) ∧
      ∀ t, LocalGlobalTorsion.Rsd A (ev t) (P.res (P.i t)) := by
  have h1 := finite_module_of_ok₂ hP
  have h2 : Nontrivial P.ResidualPrimaryPart := Submodule.nontrivial_iff_ne_bot.2 hP.ne
  exact exists_finite_faithful_quotient_of_module hT hP P.ResidualPrimaryPart h1 h2 (exists_pow_smul_eq_zero_of_res_eq_zero₂ h1)
theorem exists_heckeQuotient_ok (hT : LocalHeckeRingExists) (hP : P.Ok) : ∃ Q : Tq P, Q.Ok := by
  obtain ⟨A, ev, ρ, f1, f2, f3, f4, f5⟩ := exists_finite_faithful_quotient hT hP
  have hs : Function.Surjective P.rd := hP.coefficientPieceHypotheses.onto
  have hk : RingHom.ker P.rd ≤ RingHom.ker (ev.toRingHom.comp (C : _ →+* P.T')) := fun s hs' => by
    have h0 : P.rd s = 0 := hs'
    show ev (C s) = 0
    apply f3
    rw [map_zero]
    refine AddMonoidHom.ext fun y => ?_
    have h1 := f4 (C s) y
    rw [i_C, h0, C_0, zero_smul] at h1
    exact h1
  exact ⟨⟨A, ev, ρ, RingHom.liftOfSurjective P.rd hs ⟨_, hk⟩⟩, f1, f2, f3, f4, f5, fun s =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
variable {Q : Tq P}
theorem φ_act (hP : P.Ok) (hQ : Q.Ok) (x : P.C.L) (y : P.ResidualPrimaryPart) : Q.ρ (Q.φ x) y = (C x : P.TT) • y := by
  obtain ⟨s, rfl⟩ := hP.coefficientPieceHypotheses.onto x
  show Q.ρ (Q.φ (P.rd s)) y = (C (P.rd s) : P.TT) • y
  rw [hQ.φr, hQ.act, i_C]
theorem φ_alg (hQ : Q.Ok) (o : OE P.E') : Q.φ (P.rd (algebraMap _ _ o)) = algebraMap _ Q.A.R o := by
  rw [hQ.φr, ← MvPolynomial.algebraMap_apply, AlgHom.commutes]
theorem φ_res (hP : P.Ok) (hQ : Q.Ok) (x : P.C.L) : LocalLiftingRing.A.rr Q.A (Q.φ x) = P.C.e x := by
  obtain ⟨s, rfl⟩ := hP.coefficientPieceHypotheses.onto x
  show LocalLiftingRing.A.rr Q.A (Q.φ (P.rd s)) = P.C.e (P.rd s)
  rw [hQ.φr, rsd_iff_residue_eq.1 (hQ.residueDatum (C s)), i_C, res_C]
def Tq.pc (Q : Tq P) : LocalGlobalTorsion.Pc P.D P.E' := ⟨Q.A, Q.ev.toRingHom.comp (MvPolynomial.map P.C.g), rcMap Q.φ P.ψ⟩
theorem t_eq (w : Pl F) (h : w ∉ P.B ∧ cP (E := F) w ≠ w) : P.D.t w = (X ⟨w, h⟩ : MvPolynomial _ _) := dif_pos h
theorem piece_heckeOperator_eq (w : Pl F) (h : w ∉ P.B ∧ cP (E := F) w ≠ w) : Q.pc.ev (P.D.t w) = Q.ev (X ⟨w, h⟩) := by
  rw [t_eq w h]
  show Q.ev (MvPolynomial.map P.C.g (X _)) = _
  rw [map_X]
theorem piece_ev_C (z : PolarisedDeformation.DiamondGroupRing P.E P.q P.N) : Q.pc.ev (C z : MvPolynomial _ _) = Q.ev (C (P.C.g z)) := by
  show Q.ev (MvPolynomial.map P.C.g (C z)) = _
  rw [map_C]
theorem v_nat_one {w : Pl F} (hw : DegOne l w) {n : ℕ} (hn : ¬ l ∣ n) : Valued.v (n : Fv w) = 1 := by
  have hl : Nat.Prime l := Fact.out
  have hc : IsCoprime (n : ℤ) (l : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hn).symm
  obtain ⟨a, b, hab⟩ := hc
  refine le_antisymm (EmbeddingValuationBounds.v_nat_le n) ?_
  have e : ((a : Fv w) * n) + (b : Fv w) * l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Fv w) hab
  have h1 : Valued.v ((b : Fv w) * l) < 1 := by
    rw [map_mul, hw.2.2]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' (EmbeddingValuationBounds.v_int_le b)) ?_
    rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.2 (by norm_num)
  by_contra hlt
  have h2 : Valued.v ((a : Fv w) * n) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (EmbeddingValuationBounds.v_int_le a)) (not_le.1 hlt)
  have h3 := Valuation.map_add_lt Valued.v h2 h1
  rw [e, map_one] at h3
  exact lt_irrefl _ h3
theorem ell_aux (w : Pl F) (x : Fv w) (n k : ℕ) (h : Q.φ (P.ψ.loc w x : P.C.L) * (n : Q.A.R) ^ k = 1) :
    ((Q.pc.ψ.loc w x : Q.pc.T.Rˣ) : Q.pc.T.R) * (n : Q.pc.T.R) ^ k = 1 := by
  have e : ((Q.pc.ψ.loc w x : Q.pc.T.Rˣ) : Q.pc.T.R) = Q.φ (P.ψ.loc w x : P.C.L) :=
    congrArg Units.val (rcMap_loc Q.φ P.ψ w x)
  rw [e]
  exact h
theorem piece_ok_of_ok (hP : P.Ok) (hQ : Q.Ok) : Q.pc.Ok P.ρb P.w₀ P.X := by
  have hdk := hP.dok
  refine ⟨hQ.fin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o o' h
    have e : (algebraMap (OE P.E) P.D.T₀ o) = (C (algebraMap _ _ o) : MvPolynomial _ _) := rfl
    rw [e, piece_ev_C, hP.coefficientPieceHypotheses.oo o o' h, ← MvPolynomial.algebraMap_apply, AlgHom.commutes]
    rfl
  · intro w hw hc Pp φ hov hfr
    have hB : w ∉ P.B := hw
    rw [piece_heckeOperator_eq w ⟨hB, hc⟩]
    have h1 := hQ.residueDatum (X ⟨w, hB, hc⟩)
    rw [i_X, res_X hP] at h1
    have hY : (P.inc ⟨w, hB, hc⟩).1 ∉ P.Yu := fun h => hB (hdk.sub.2.1 (hdk.sub.1 h))
    have h2 := hP.aw (P.inc ⟨w, hB, hc⟩)
    rw [if_neg hY] at h2
    rw [h2 Pp φ hov hfr] at h1
    exact h1
  · intro (z : PolarisedDeformation.DiamondGroupRing P.E P.q P.N)
    have h1 := hQ.residueDatum (C (P.C.g z))
    rw [i_C, res_C, e_reduce_g_eq_residue_aug hP] at h1
    show LocalGlobalTorsion.Rsd Q.A (Q.ev (MvPolynomial.map P.C.g (C z))) (rs P.E (PolarisedDeformation.aug P.E P.q P.N z))
    rw [map_C]
    exact h1
  · intro a
    obtain ⟨o, ho⟩ := hP.pieceCharValueIntegral a
    refine ⟨o, ?_⟩
    show Q.φ (P.ψ.η a : P.C.L) = _
    rw [ho, φ_alg hQ]
    rfl
  · intro w hX hl y hy
    show (rcMap Q.φ P.ψ).loc w y = 1
    rw [rcMap_loc, hP.pu w hX (Or.inl hl) y hy, map_one]
  · intro w hw _ _
    have hX : w ∉ P.X := fun h => (hP.xs w h).2.2 (hdk.sub.2.2 hw)
    have hD := (hP.spl w hw).1
    by_cases hJ : w ∈ P.Js
    · refine ⟨0, by norm_num, fun n hn => ell_aux w _ n 0 ?_⟩
      rw [hP.pu w hX (Or.inr hJ) _ (v_nat_one hD hn)]
      simp
    · refine ⟨2, by norm_num, fun n hn => ell_aux w _ n 2 ?_⟩
      have h1 := hP.pl w hw hJ (n : Fv w) (n : ℤ) (v_nat_one hD hn) (by simp [CongruentIntModPow])
      have h2 := congrArg Q.φ h1
      rw [map_mul, map_pow, map_intCast, map_one] at h2
      push_cast at h2
      exact h2
theorem smul_eq_zero_of_piece_ev_eq_zero (hQ : Q.Ok) (f : MvPolynomial P.G₀ (PolarisedDeformation.DiamondGroupRing P.E P.q P.N)) (hf : Q.pc.ev f = 0) (x : P.H) (hx : x ∈ P.ResidualPrimaryPart) :
    (MvPolynomial.map ((groupRingToCoefficients P.E' P.q P.N P.m P.C.L).comp P.C.g) (rename P.inc f) : P.TT) • x = 0 := by
  have h1 : Q.ev (MvPolynomial.map P.C.g f) = 0 := hf
  have h2 := hQ.act (MvPolynomial.map P.C.g f) ⟨x, hx⟩
  rw [h1, map_zero] at h2
  have h3 : P.i (MvPolynomial.map P.C.g f) = MvPolynomial.map ((groupRingToCoefficients P.E' P.q P.N P.m P.C.L).comp P.C.g) (rename P.inc f) := by
    show MvPolynomial.map P.rd (rename P.inc (MvPolynomial.map P.C.g f)) = _
    rw [← MvPolynomial.map_rename, MvPolynomial.map_map]
  rw [h3] at h2
  have h4 : (MvPolynomial.map ((groupRingToCoefficients P.E' P.q P.N P.m P.C.L).comp P.C.g) (rename P.inc f) : P.TT) • (⟨x, hx⟩ : P.ResidualPrimaryPart) = 0 := h2.symm
  exact congrArg Subtype.val h4
end ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : PieceExistenceData l F} {Q : Tq P}
def PieceExistenceData.U (P : PieceExistenceData l F) (θ : LocalGlobalTorsion.RC F (OE P.E')) (R : Finset (Pl F)) : PGLCohomologyData F P.E' P.q P.N P.m P.C.L where
  Y := P.Y
  Yu := P.Yu
  Xs := P.X
  Rs := R
  B := P.B
  Js := P.Js
  w₀ := P.w₀
  c := fun w y => P.C.g (P.c w y)
  ϖ := P.ϖ
  J := P.J
  Z := P.Z'
  ψ := rcT P.ψ P.cyc
  θ := θ
  res := P.res
theorem inv_sq_aux {A : Type} [CommRing A] (c : Aˣ) (n : A) (h : (c : A) * n = 1) : (((c ^ 2)⁻¹ : Aˣ) : A) = n ^ 2 := by
  apply Units.inv_eq_of_mul_eq_one_right
  push_cast
  rw [← mul_pow, h, one_pow]
theorem v_one_close {w : Pl F} {y : Fv w} (h : Valued.v (y - 1) < 1) : Valued.v y = 1 := by
  have := Valuation.map_one_add_of_lt Valued.v h
  simpa using this
theorem d0 {w : Pl F} (hw : w ∈ P.Y) : P.D.d w 0 = P.c w := by
  show (if w ∈ P.Y then ![P.c w, fun y => P.c w y⁻¹] else 1) 0 = _
  rw [if_pos hw]; rfl
theorem d1 {w : Pl F} (hw : w ∈ P.Y) : P.D.d w 1 = fun y => P.c w y⁻¹ := by
  show (if w ∈ P.Y then ![P.c w, fun y => P.c w y⁻¹] else 1) 1 = _
  rw [if_pos hw]; rfl
theorem u_psi (hP : P.Ok) (hRm : ResMap) {θ R} : (∀ w ∉ P.X, w ∉ P.Js → (P.U θ R).ψ.Unr w) ∧
    (∀ w ∈ P.X, ∀ y, Valued.v (y - 1) < 1 → (P.U θ R).ψ.loc w y = 1) ∧
    ∀ w ∈ P.Js, ∀ y (n : ℤ), Valued.v y = 1 → CongruentIntModPow w P.m y n → ((P.U θ R).ψ.loc w y : P.C.L) = (n : P.C.L) ^ 2 := by
  have hsub := hP.dok.sub
  have hl : Nat.Prime l := Fact.out
  refine ⟨fun w hX hJ y hy => ?_, fun w hX y hy => ?_, fun w hJ y n hy hc => ?_⟩
  · show (rcT P.ψ P.cyc).loc w y = 1
    rw [rcT_loc_eq_mul_inv_sq]
    by_cases ho : w ∈ UnitaryTraceFormula.ovP F l
    · obtain ⟨n, hn⟩ := (hRm F w l P.m hl (hP.spl w ho).1).1 y (le_of_eq hy)
      apply Units.ext
      rw [Units.val_mul, inv_sq_aux _ _ (hP.cl w ho y n hy hn)]
      simpa using hP.pl w ho hJ y n hy hn
    · rw [hP.pu w hX (Or.inl ho) y hy, (hP.cu w ho).1 y hy]
      simp
  · show (rcT P.ψ P.cyc).loc w y = 1
    have ho : w ∉ UnitaryTraceFormula.ovP F l := fun h => (hP.xs w hX).2.2 (hsub.2.2 h)
    rw [rcT_loc_eq_mul_inv_sq, hP.px w hX y hy, (hP.cu w ho).1 y (v_one_close hy)]
    simp
  · show (((rcT P.ψ P.cyc).loc w y : (P.C.L)ˣ) : P.C.L) = _
    have ho := (hP.js w hJ).1
    have hX : w ∉ P.X := fun h => (hP.xs w h).2.2 (hsub.2.2 ho)
    rw [rcT_loc_eq_mul_inv_sq, hP.pu w hX (Or.inr hJ) y hy, one_mul, inv_sq_aux _ _ (hP.cl w ho y n hy hc)]
theorem tame_g {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {w : Pl F} {χ : Fv w → A} (h : TameTaylorWilesSystems.IsTameChar w χ) :
    TameTaylorWilesSystems.IsTameChar w fun y => φ (χ y) :=
  ⟨show φ (χ 1) = 1 by rw [h.1, map_one], fun x y hx hy => show φ (χ (x * y)) = φ (χ x) * φ (χ y) by
    rw [h.2.1 x y hx hy, map_mul], fun x hx => show φ (χ x) = 1 by rw [h.2.2 x hx, map_one]⟩
theorem ok_of_admissible (hP : P.Ok) (hRm : ResMap) {c : LocalGlobalTorsion.Pc P.D P.E'} {θ R} (hA : LocalGlobalTorsion.Adm c P.X θ R) : (P.U θ R).Ok := by
  have hd := hP.dok
  refine ⟨⟨hP.pos, hP.l5⟩, hP.spl, hP.coefficientPieceHypotheses.root, hP.coefficientPieceHypotheses.onto, ⟨hd.sub.1, hd.sub.2.1, hd.sub.2.2, ?_, ?_⟩, ?_, hd.cj.1,
    ⟨fun w hw => ?_, hd.unif⟩, ⟨hP.w0, hP.j0, hP.j1⟩, hP.lev, hP.js, u_psi hP hRm, ⟨hA.tame, hA.unr⟩, ?_⟩
  · exact Finset.disjoint_left.2 fun w h => (hP.xs w h).2.2
  · exact Finset.disjoint_left.2 fun w h h' => (hA.cj w h').2.2.2 h
  · intro s hs w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · exact hd.cj.2 w hw
    · exact ⟨(hP.xs w hw).1, (hP.xs w hw).2.1, fun h => (hP.xs w hw).2.2 (hd.sub.2.2 h)⟩
    · exact ⟨(hA.cj w hw).1, (hA.cj w hw).2.1, (hA.cj w hw).2.2.1⟩
  · have h : TameTaylorWilesSystems.IsTameChar w (P.c w) := by
      have h0 := hd.tame w 0
      rw [d0 hw] at h0
      exact h0
    exact tame_g P.C.g h
  · intro w hw y hy
    show P.res (C (P.rd (P.C.g (P.c w y)))) = 1
    rw [res_C, e_reduce_g_eq_residue_aug hP]
    have h := hd.one w 0 y hy
    rw [d0 hw] at h
    exact h
def PieceExistenceData.eL (P : PieceExistenceData l F) (θ : LocalGlobalTorsion.RC F (OE P.E')) (v : Pl F) (y : Fv v) : (P.C.L)ˣ :=
  P.ψ.loc v y * Units.map ((groupRingToCoefficients P.E' P.q P.N P.m P.C.L).comp (algebraMap (OE P.E') _)).toMonoidHom (θ.loc v y)
theorem eta_q (hP : P.Ok) {θ R} {v : Pl F} (hv : v ∉ UnitaryTraceFormula.ovP F l) :
    (LocalGlobalTorsion.qw v : P.C.L) ^ 2 * ((P.U θ R).eta v (P.ϖ v) : (P.C.L)ˣ) = P.eL θ v (P.ϖ v) := by
  have hq := (hP.cu v hv).2 (P.ϖ v) (hP.dok.unif v)
  have h2 : (LocalGlobalTorsion.qw v : P.C.L) ^ 2 * (((P.cyc.loc v (P.ϖ v) ^ 2)⁻¹ : (P.C.L)ˣ) : P.C.L) = 1 := by
    rw [← hq, ← Units.val_pow_eq_pow_val, Units.mul_inv]
  show (LocalGlobalTorsion.qw v : P.C.L) ^ 2 * (((rcT P.ψ P.cyc).loc v (P.ϖ v) * Units.map _ (θ.loc v (P.ϖ v)) : (P.C.L)ˣ) : P.C.L) = _
  rw [rcT_loc_eq_mul_inv_sq]
  simp only [PieceExistenceData.eL, Units.val_mul]
  linear_combination ((P.ψ.loc v (P.ϖ v) : (P.C.L)ˣ) : P.C.L) * (Units.map ((groupRingToCoefficients P.E' P.q P.N P.m P.C.L).comp (algebraMap (OE P.E') _)).toMonoidHom (θ.loc v (P.ϖ v)) : (P.C.L)ˣ) * h2
theorem piece_eta_eq_units_map (hQ : Q.Ok) (θ : LocalGlobalTorsion.RC F (OE P.E')) (v : Pl F) (y : Fv v) :
    Q.pc.eta θ v y = Units.map Q.φ.toMonoidHom (P.eL θ v y) := by
  apply Units.ext
  show (((rcMap Q.φ P.ψ).loc v y * Units.map (algebraMap (OE P.E') Q.A.R).toMonoidHom (θ.loc v y) : Q.A.Rˣ) : Q.A.R) = _
  rw [rcMap_loc]
  show Q.φ (P.ψ.loc v y : P.C.L) * algebraMap _ Q.A.R (θ.loc v y : OE P.E') =
    Q.φ ((P.ψ.loc v y : P.C.L) * P.rd (algebraMap _ _ (θ.loc v y : OE P.E')))
  rw [map_mul, φ_alg hQ]
end ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : PieceExistenceData l F} {Q : Tq P}
theorem cc (w : Pl F) : cP (E := F) (cP (E := F) w) = w := AutomorphyLiftingStatement.cPl_cPl w
def Tq.iS (Q : Tq P) (hP : P.Ok) (hQ : Q.Ok) : P.C.L →+* CompatiblePairsSubring Q.ρ P.res :=
  (Q.φ.prod (C : P.C.L →+* P.TT)).codRestrict _ fun x => ⟨fun y => φ_act hP hQ x y, by
    show LocalLiftingRing.A.rr Q.A (Q.φ x) = P.res (C x)
    rw [φ_res hP hQ, res_C]⟩
def Tq.aS (Q : Tq P) (hQ : Q.Ok) (v : Pl F) : CompatiblePairsSubring Q.ρ P.res :=
  if h : v ∉ P.B ∧ cP (E := F) v ≠ v then ⟨(Q.ev (X ⟨v, h⟩), X (P.inc ⟨v, h⟩)), fun y => by
    show Q.ρ (Q.ev (X ⟨v, h⟩)) y = _
    rw [hQ.act, i_X], by
    show LocalLiftingRing.A.rr Q.A (Q.ev (X ⟨v, h⟩)) = _
    rw [rsd_iff_residue_eq.1 (hQ.residueDatum _), i_X]⟩ else 0
abbrev Tq.fS (Q : Tq P) : CompatiblePairsSubring Q.ρ P.res →+* Q.A.R := (RingHom.fst _ _).comp (CompatiblePairsSubring Q.ρ P.res).subtype
abbrev Tq.sS (Q : Tq P) : CompatiblePairsSubring Q.ρ P.res →+* P.TT := (RingHom.snd _ _).comp (CompatiblePairsSubring Q.ρ P.res).subtype
def Tq.PS (Q : Tq P) (hP : P.Ok) (hQ : Q.Ok) (θ : LocalGlobalTorsion.RC F (OE P.E')) (w : Pl F) : Polynomial (CompatiblePairsSubring Q.ρ P.res) :=
  LocalGlobalTorsion.P4 P.ϖ (Q.aS hQ) (fun v y => Units.map (Q.iS hP hQ).toMonoidHom (P.eL θ v y)) w
theorem ps_fst (hP : P.Ok) (hQ : Q.Ok) (θ : LocalGlobalTorsion.RC F (OE P.E')) (w : Pl F) :
    (Q.PS hP hQ θ w).map Q.fS = Q.pc.P4 θ w := by
  rw [Tq.PS, p4_map]
  have h1 : (fun v => Q.fS (Q.aS hQ v)) = fun v => Q.pc.ev (P.D.t v) := by
    funext v
    by_cases h : v ∉ P.B ∧ cP (E := F) v ≠ v
    · rw [piece_heckeOperator_eq v h, Tq.aS, dif_pos h]; rfl
    · have e : P.D.t v = 0 := dif_neg h
      rw [e, map_zero, Tq.aS, dif_neg h, map_zero]
      rfl
  have h2 : (fun (v : Pl F) (y : Fv v) => Units.map Q.fS.toMonoidHom (Units.map (Q.iS hP hQ).toMonoidHom (P.eL θ v y))) =
      Q.pc.eta θ := by
    funext v y
    rw [piece_eta_eq_units_map hQ]
    apply Units.ext
    rfl
  rw [h1, h2]
  rfl
theorem ps_snd (hP : P.Ok) (hQ : Q.Ok) (θ : LocalGlobalTorsion.RC F (OE P.E')) (R : Finset (Pl F)) (w : Pl F)
    (h : w ∉ P.B ∧ cP (E := F) w ≠ w) (h' : cP (E := F) w ∉ P.B ∧ cP (E := F) (cP (E := F) w) ≠ cP (E := F) w) :
    (Q.PS hP hQ θ w).map Q.sS = LocalGlobalTorsion.P4 P.ϖ (P.U θ R).var (fun v y => Units.map (C : P.C.L →+* P.TT).toMonoidHom (P.eL θ v y)) w := by
  have e : ∀ v (hv : v ∉ P.B ∧ cP (E := F) v ≠ v), Q.sS (Q.aS hQ v) = (P.U θ R).var v := fun v hv => by
    have hm : v ∈ LocalGlobalTorsion.opI (P.U θ R).Yu (P.U θ R).B := Or.inl hv
    have e1 : (P.U θ R).var v = X ⟨v, hm⟩ := dif_pos hm
    rw [e1, Tq.aS, dif_pos hv]
    rfl
  rw [Tq.PS, p4_map]
  simp only [LocalGlobalTorsion.P4, e w h, e _ h']
  rfl
theorem coeff_pair_mem_compatiblePairsSubring (p : Polynomial (CompatiblePairsSubring Q.ρ P.res)) (k : ℕ) :
    ((p.map Q.fS).coeff k, (p.map Q.sS).coeff k) ∈ CompatiblePairsSubring Q.ρ P.res := by
  rw [Polynomial.coeff_map, Polynomial.coeff_map]
  exact (p.coeff k).2
variable {θ : LocalGlobalTorsion.RC F (OE P.E')} {R : Finset (Pl F)} {Rn : UnitaryCohomologyData F P.E' P.q P.N P.m}
  {σ : Rn.T →+* P.TT}
theorem good (hP : P.Ok) (hRun : (P.U θ R).Run Rn σ) {w : Pl F} (hw : w ∉ Rn.B) :
    w ∉ P.B ∧ cP (E := F) w ∉ P.B ∧ w ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∉ UnitaryTraceFormula.ovP F l := by
  have h1 : w ∉ P.B := fun h => hw (by
    rw [hRun.eqs.2.2.1]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have h2 : cP (E := F) w ∉ P.B := fun h => h1 (by
    have := hP.dok.cj.1 _ h
    rwa [cc] at this)
  exact ⟨h1, h2, fun h => h1 (hP.dok.sub.2.2 h), fun h => h2 (hP.dok.sub.2.2 h)⟩
theorem pair (hP : P.Ok) (hQ : Q.Ok) (hRun : (P.U θ R).Run Rn σ) {w : Pl F} (hw : w ∉ Rn.B) (hc : cP (E := F) w ≠ w) (k : ℕ) :
    (∀ y, Q.ρ ((Q.pc.P4 θ w).coeff k) y = ((Rn.hp w).map σ).coeff k • y) ∧
      LocalLiftingRing.A.rr Q.A ((Q.pc.P4 θ w).coeff k) = P.res (((Rn.hp w).map σ).coeff k) := by
  obtain ⟨h1, h2, h3, h4⟩ := good hP hRun hw
  have hs := hRun.sph w hw hc (fun v y => Units.map (C : P.C.L →+* P.TT).toMonoidHom (P.eL θ v y)) (fun v hv => by
    have hvo : v ∉ UnitaryTraceFormula.ovP F l := by rcases hv with rfl | rfl <;> assumption
    show C (P.eL θ v (P.ϖ v) : P.C.L) = _
    rw [← eta_q hP hvo]
    rfl)
  have hcc : cP (E := F) (cP (E := F) w) ≠ cP (E := F) w := by
    rw [cc]; exact hc.symm
  have e2 : (Rn.hp w).map σ = (Q.PS hP hQ θ w).map Q.sS := hs.trans (ps_snd hP hQ θ R w ⟨h1, hc⟩ ⟨h2, hcc⟩).symm
  have e3 : (Q.pc.P4 θ w).coeff k = ((Q.PS hP hQ θ w).map Q.fS).coeff k :=
    congrArg (fun p => Polynomial.coeff p k) (ps_fst hP hQ θ w).symm
  have h := coeff_pair_mem_compatiblePairsSubring (Q := Q) (Q.PS hP hQ θ w) k
  rw [e2]
  exact ⟨fun y => (congrArg (fun a => Q.ρ a y) e3).trans (h.1 y), (congrArg (LocalLiftingRing.A.rr Q.A) e3).trans h.2⟩
theorem residual_heckePolynomial (hP : P.Ok) (hQ : Q.Ok) (hRun : (P.U θ R).Run Rn σ) {w : Pl F} (hw : w ∉ Rn.B) (hc : cP (E := F) w ≠ w) (k : ℕ) :
    LocalLiftingRing.A.rr Q.A ((Q.pc.P4 θ w).coeff k) = ((Rn.hp w).map Rn.res).coeff k := by
  have h := (pair hP hQ hRun hw hc k).2
  rw [Polynomial.coeff_map] at h ⊢
  rw [hRun.eqs.2.2.2.2.2]
  exact h
end ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : PieceExistenceData l F} {Q : Tq P}
variable {θ : LocalGlobalTorsion.RC F (OE P.E')} {R : Finset (Pl F)} {Rn : UnitaryCohomologyData F P.E' P.q P.N P.m}
  {σ : Rn.T →+* P.TT}
theorem res_sig (hRun : (P.U θ R).Run Rn σ) (t : Rn.T) : Rn.res t = P.res (σ t) := by
  rw [hRun.eqs.2.2.2.2.2]
  rfl
theorem sig_cS (hRun : (P.U θ R).Run Rn σ) (s : PolarisedDeformation.DiamondGroupRing P.E' P.q P.N) : σ (Rn.cS s) = C (P.rd s) :=
  hRun.con _
theorem res_cS (hP : P.Ok) (hRun : (P.U θ R).Run Rn σ) (s : PolarisedDeformation.DiamondGroupRing P.E' P.q P.N) :
    Rn.res (Rn.cS s) = rs P.E' (PolarisedDeformation.aug P.E' P.q P.N s) := by
  rw [res_sig hRun, sig_cS hRun, res_C, e_reduction_eq_residue_aug hP]
theorem run_hypotheses_of_admissible (hP : P.Ok) (hQ : Q.Ok) (hS : LargePrimeSplits) (hA : LocalGlobalTorsion.Adm Q.pc P.X θ R) (hRun : (P.U θ R).Run Rn σ) : Rn.Ok := by
  have hB : Rn.B = P.B ∪ P.X ∪ R := hRun.eqs.2.2.1
  have hϖ : Rn.D.ϖ = P.ϖ := hRun.eqs.2.2.2.1
  refine hRun.ok (res_cS hP hRun) (fun Bn => ?_) (fun V Z hV => ?_)
  · obtain ⟨p, hp, hpB, hD, hw⟩ := hA.gen Bn
    refine ⟨p, hp, hpB, hD, fun w hwo => ?_⟩
    obtain ⟨h1, α, hg, h2⟩ := hw w hwo
    have h1' : w ∉ Rn.B := by rw [hB]; exact h1
    have hc : cP (E := F) w ≠ w := (hS 0 p F hp ⟨hp.pos, hD⟩ w hwo).2
    refine ⟨h1', α, hg, Polynomial.ext fun i => ?_⟩
    rw [← residual_heckePolynomial hP hQ hRun h1' hc i]
    exact rsd_iff_residue_eq.1 (h2 i)
  · obtain ⟨w, h1, hc, ha, hq, H, hH, hne⟩ := hA.auxiliaryCondition₂ V Z hV
    have h1' : w ∉ Rn.B ∪ Z := by rw [hB]; exact h1
    have hnb : w ∉ Rn.B := fun h => h1' (Finset.mem_union_left _ h)
    have e : (Rn.hp w).map Rn.res = H := Polynomial.ext fun i => by
      rw [← residual_heckePolynomial hP hQ hRun hnb hc i]
      exact rsd_iff_residue_eq.1 (hH i)
    refine ⟨w, h1', hc, ?_, hq, by rw [e]; exact hne⟩
    rw [hϖ]
    exact ha
theorem res_var (hP : P.Ok) (hS₀ : ∀ S₀ : Subring (kl l), (∀ s, (P.U θ R).res (C s) ∈ S₀) →
    (∀ w, (P.U θ R).res ((P.U θ R).var w) ∈ S₀) → ∀ z, Rn.res (X z) ∈ S₀) (z : Rn.D.I) :
    ∃ o : OE P.E', Rn.res (X z) = rs P.E' o := by
  have h1 : ∀ s, (P.U θ R).res (C s) ∈ (rs P.E').range := fun s => by
    obtain ⟨t, rfl⟩ := hP.coefficientPieceHypotheses.onto s
    exact ⟨PolarisedDeformation.aug P.E' P.q P.N t, ((res_C _).trans (e_reduction_eq_residue_aug hP t)).symm⟩
  have h2 : ∀ w, (P.U θ R).res ((P.U θ R).var w) ∈ (rs P.E').range := fun w => by
    by_cases h : w ∈ LocalGlobalTorsion.opI P.Yu P.B
    · obtain ⟨o', ho'⟩ := emb hP.le (P.a ⟨w, h⟩)
      refine ⟨o', ?_⟩
      have e : (P.U θ R).var w = X ⟨w, h⟩ := dif_pos h
      rw [e]
      exact ((res_X hP ⟨w, h⟩).trans (residue_congr_of_coe_eq ho')).symm
    · have e : (P.U θ R).var w = 0 := dif_neg h
      rw [e, map_zero]
      exact zero_mem _
  obtain ⟨o, ho⟩ := hS₀ (rs P.E').range h1 h2 z
  exact ⟨o, ho.symm⟩
abbrev xx (Q : Tq P) (θ : LocalGlobalTorsion.RC F (OE P.E')) (Rn : UnitaryCohomologyData F P.E' P.q P.N P.m) :
    ({w : Pl F // w ∉ Rn.B ∧ cP (E := F) w ≠ w} × ℕ) ⊕ PolarisedDeformation.DiamondGroupRing P.E' P.q P.N → Q.A.R :=
  Sum.elim (fun x => (Q.pc.P4 θ x.1.1).coeff x.2) fun s => Q.ev (C s)
theorem mid (hM : SiegelMiddleDegreeResidue) (ι : Ql l ≃+* ℂ) (b1 : ModularityOverCMFields.IsAdmissibleCMField F) (b2 : UnitaryTraceFormula.IsLargeCMField F 5) (hL : PolarisedDeformation.Lrg hM.choose l F) (hP : P.Ok) (hQ : Q.Ok)
    (hok : Rn.Ok) (hres : ∀ z : Rn.D.I, ∃ o : OE P.E', Rn.res (X z) = rs P.E' o) (hRun : (P.U θ R).Run Rn σ)
    (hsub : letI : Module Rn.T P.H := Module.compHom _ σ
      IsTorsionSubquotient Rn.T (l : Rn.T) P.H (coh Rn.Y.a
        (RingHom.ker (algebraMap (Aco P.E' P.q P.N P.m) P.C.L)) ((unitaryRationalToAdelic F).comp (siegel F).subtype)
        (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)))) :
    ∃ (J : Type) (_ : Finite J) (θ' : J → Rn.T →+* Ol l) (Pi : J → AutomorphicRepresentationsGL.Cusp F (Fin 4)), (∀ j, Rn.Form ι (θ' j) (Pi j)) ∧
      LocalGlobalTorsion.SatisfiesPointRelations Q.A (xx Q θ Rn) fun j i => θ' j (Rn.relationCoordinates i) := by
  letI : Module Rn.T P.ResidualPrimaryPart := Module.compHom _ σ
  have hs : ∀ (t : Rn.T) (y : P.ResidualPrimaryPart), t • y = σ t • y := fun _ _ => rfl
  have hfin := finite_module_of_ok₂ hP
  refine hM.choose_spec l F ι P.E' P.q P.N P.m Rn P.C.L P.ResidualPrimaryPart Q.A Q.ρ (xx Q θ Rn) b1 b2 hL hP.fd hok hres hP.coefficientPieceHypotheses.fin ?_ hfin
    (subquotient_relation_submodule σ (l : Rn.T) (H := P.H) P.ResidualPrimaryPart hsub) ?_ hQ.inj ?_ ?_
  · intro x
    obtain ⟨s, rfl⟩ := hP.coefficientPieceHypotheses.onto x
    exact ⟨AdjoinRoot.of _ s, rfl⟩
  · intro t ht
    rw [res_sig hRun] at ht
    obtain ⟨k, hk⟩ := exists_pow_smul_primary_eq_zero (H := P.H) (𝔪 := RingHom.ker P.res) (RingHom.mem_ker.2 ht)
    refine ⟨k, fun y => ?_⟩
    rw [hs, map_pow]
    exact hk y
  · intro o y
    rw [hs, sig_cS hRun, ← i_C, ← hQ.act, ← MvPolynomial.algebraMap_apply, AlgHom.commutes]
  · rintro (⟨⟨w, hw, hc⟩, k⟩ | s) y
    · have h := (pair hP hQ hRun hw hc k).1 y
      rw [Polynomial.coeff_map] at h
      exact h
    · show Q.ρ (Q.ev (C s)) y = σ (Rn.cS s) • y
      rw [sig_cS hRun, ← i_C]
      exact hQ.act _ y
end ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
end
end
