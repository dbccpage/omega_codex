import Gln.Functoriality.SmallRank.Statements.MaassForms.HypothesisBundles
import Gln.Functoriality.SmallRank.PadicGroups.GeometricLemma.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.GodementConvergence
import Gln.Functoriality.SmallRank.Statements.MaassForms.HypothesesAndModel
import Gln.Functoriality.SmallRank.Statements.MaassForms.GL2Theorem
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.AdelicLift
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.GreenFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.LaplacianCalculus
import Gln.Functoriality.SmallRank.Statements.MaassForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.SphericalVectors
import Gln.Functoriality.SmallRank.Assembly.SymplecticTransfer.ReducedHypotheses02
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.ModerateGrowthDecay
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ResidualImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Main02
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LocalConditions
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CyclicCharacter
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.AlgebraicModularForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.ChangeOfTypes
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Teichmuller
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.InducedRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Adequacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CongruenceSubgroupCharacter
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.ReducedHypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
section
namespace MaassForm.ExplicitHypotheses
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison
theorem inputsA {W : AutomorphicData} {R : LLC W} {K n lam v₀} {G : Glob R K n lam v₀} (hn : 1 ≤ n)
    (P : CitedTransferHypotheses G) (O : ArguedTransferHypotheses G) : G.Inputs where
  ab := P.ab
  ext := P.ext
  lb := P.lb
  sym := P.sym
  xi := P.xi
  loc := ⟨P.alg.1, P.alg.2.1, P.alg.2.2, P.ck.1, P.ck.2, fun v =>
    have ⟨a, b, c, d, e, f, _, _, _, _, g⟩ := P.loc v
    ⟨a, ⟨SymplecticTransfer.tGeo, b, c, d, e, f⟩, fun 𝔣 => ⟨O.jac v 𝔣, g 𝔣⟩⟩⟩
  eis := ⟨P.eps, fun v => have ⟨_, _, _, _, _, _, a, b, c, d, _⟩ := P.loc v
    ⟨O.bern v, a, b, c, d⟩, P.gam, P.gl.1, P.gl.2.1, P.gl.2.2.1, P.gl.2.2.2, P.meas.1, O.whR, O.eis,
    P.rs, SymplecticTransfer.inGod hn G.l P.gl.1 P.meas.2.2, P.meas.2.1, P.meas.2.2⟩
theorem in9 {m : ℕ} {W : AutomorphyLiftingStatement.World m} {J Q} (p : CitedGaloisHypotheses W) (o : ArguedGaloisHypotheses W J Q) : GaloisComparison.GaloisComparisonHypotheses W J Q where
  ind := o.ind
  compat := p.compat
  loc := { p.loc, o with }
  printed := { p.printed, o with }
  p92 := o.p92
  p63 := o.p63
  lift := o.lift
theorem concl {X : Model} (P : CitedHypotheses X) (O : AssumedArguments X) :
    (C1 X.W ∧ WeakTensorProductTransfer X.W ∧ C2 X.W ∧ TemperedAECriterion X.W ∧ ArchimedeanTemperedOfTemperedAE X.W ∧ RamanujanRankLeFive₂ X.W ∧ SymmetricPowerIsobaricLift X.W ∧ RamanujanSelbergRankTwo X.W) ∧
    (AutomorphicComparison.SquareIntegrableParameterBounded X.D.R → AutomorphicComparison.RamanujanBoundLowRank) :=
  GaloisDictionaryForms.main X.W X.D (fun K n lam v₀ h1 h2 h3 => inputsA (by have := h1.two_le; omega)
      (P.A K n lam v₀ h1 h2 h3) (O.A K n lam v₀ h1 h2 h3))
    P.nt P.lf P.af P.gf P.serre O.l11 fun m hm h2 =>
    ⟨X.W9 m hm h2, X.J m, X.Q m, ⟨X.C9 m hm h2⟩, in9 (P.nine m hm h2) (O.nine m hm h2)⟩
theorem selbergRamanujanOfMaassDictionary_holds : SelbergRamanujanOfMaassDictionary := by
  intro X P O M
  have R := (concl P O).1.2.2.2.2.2.2.2
  constructor
  · intro Γ lam f hΓ hf
    obtain ⟨π, v, ε, ε', s₁, s₂, h2, hp, rfl⟩ := M.real Γ lam f hΓ hf
    exact (R RatAsTotallyRealField π h2).2 v ε ε' s₁ s₂ hp
  · intro N χ lam f p hp a hN hpN hf ha
    obtain ⟨π, v, h2, -, hu, e⟩ := M.fin N χ lam f p hp a hN hpN hf ha
    exact e ▸ (R RatAsTotallyRealField π h2).1 v hu
end MaassForm.ExplicitHypotheses
end
section
namespace MaassForm
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison
theorem inputsA {W : AutomorphicData} {R : LLC W} {K n lam v₀} {G : Glob R K n lam v₀} (P : CitedTransferInputs G)
    (O : ArguedTransferInputs G) : G.Inputs where
  ab := P.ab
  ext := P.ext
  lb := P.lb
  sym := P.sym
  xi := P.xi
  loc := ⟨P.alg.1, P.alg.2.1, P.alg.2.2, P.ck.1, P.ck.2, fun v =>
    have ⟨a, b, c, d, e, f, _, _, _, _, g⟩ := P.loc v
    ⟨a, ⟨O.geo, b, c, d, e, f⟩, fun 𝔣 => ⟨O.jac v 𝔣, g 𝔣⟩⟩⟩
  eis := ⟨P.eps, fun v => have ⟨_, _, _, _, _, _, a, b, c, d, _⟩ := P.loc v
    ⟨O.bern v, a, b, c, d⟩, P.gam, P.gl.1, P.gl.2.1, P.gl.2.2.1, P.gl.2.2.2, P.meas.1, O.whR, O.eis,
    P.rs, P.meas.2.1, P.meas.2.2.1, P.meas.2.2.2⟩
theorem concl {X : Model} (P : CitedTheorems X) (O : AssumedArguments X) :
    (C1 X.W ∧ WeakTensorProductTransfer X.W ∧ C2 X.W ∧ TemperedAECriterion X.W ∧ ArchimedeanTemperedOfTemperedAE X.W ∧ RamanujanRankLeFive₂ X.W ∧ SymmetricPowerIsobaricLift X.W ∧ RamanujanSelbergRankTwo X.W) ∧
    (AutomorphicComparison.SquareIntegrableParameterBounded X.D.R → AutomorphicComparison.RamanujanBoundLowRank) :=
  GaloisDictionaryForms.main X.W X.D (fun K n lam v₀ h1 h2 h3 => inputsA (P.A K n lam v₀ h1 h2 h3) (O.A K n lam v₀ h1 h2 h3))
    P.nt P.lf P.af P.gf P.serre O.l11 fun m hm h2 =>
    have p := P.nine m hm h2
    have o := O.nine m hm h2
    ⟨X.W9 m, X.J m, X.Q m, ⟨X.C9 m hm h2⟩,
      ⟨p.ind, p.compat, p.loc o.l71 o.p73 o.steinbergDeformation o.geom72, p.printed, o.p92, o.p63, o.lift⟩⟩
theorem selbergRamanujanOfDictionary_holds : SelbergRamanujanOfDictionary := by
  intro X P O M
  have R := (concl P O).1.2.2.2.2.2.2.2
  constructor
  · intro Γ lam f hΓ hf
    obtain ⟨π, v, ε, ε', s₁, s₂, h2, hp, rfl⟩ := M.real Γ lam f hΓ hf
    exact (R RatAsTotallyRealField π h2).2 v ε ε' s₁ s₂ hp
  · intro N χ lam f p hp a hN hpN hf ha
    obtain ⟨π, v, h2, -, hu, e⟩ := M.fin N χ lam f p hp a hN hpN hf ha
    exact e ▸ (R RatAsTotallyRealField π h2).1 v hu
end MaassForm
end
section
namespace MaassForm
theorem second_main_conclusion_holds : SelbergRamanujanOfGL2Inputs₂ := fun X P O G sq disc rd =>
  ⟨selOf X.W X.D disc rd (concl P O).1.2.2.2.2.2.2.2, ramOf G ((concl P O).2 sq)⟩
theorem ExplicitHypotheses.selbergRamanujanOfGL2Inputs_holds : ExplicitHypotheses.SelbergRamanujanOfGL2Inputs := fun X P G O =>
  ⟨selOf X.W X.D G.disc (realDictionaryOfVector_holds X.W X.D G.vol G.real) (ExplicitHypotheses.concl P O).1.2.2.2.2.2.2.2,
    ramOf G.fin ((ExplicitHypotheses.concl P O).2 G.sq)⟩
end MaassForm
end
section
namespace MaassForm.SelbergRamanujanHypotheses
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison
variable {W : AutomorphicData} {R : LLC W} {K n lam v₀} {G : Glob R K n lam v₀}
theorem five (P : PrintedTransferHypotheses G) (A : AuxiliaryAutomorphicHypotheses G) : WhittakerFunctionals.SymplecticTransferHypotheses G.ψ G.m G.σ0 G.ℒ G.M G.C G.l G.ε :=
  have ⟨r1, r2, r3, _⟩ := P.real
  have ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := P.glob
  have ⟨l1, l2, l4, l5⟩ := P.loc
  have ⟨f1, f2, f3, f4⟩ := A.flath
  { xi := r1, kFiniteness := r2, hccusp := r3, vol := g1, bdd := A.bdd.1, spec := g2, flath := f1, e2 := g3
    e4 := f2, e5 := g4, e6 := l1, e7 := l2, ck := A.ck.1, auxiliaryFact := A.ck.2, whD := l4
    loc := fun v => have ⟨a, b, c, e⟩ := l5 v; ⟨a, b, c, (A.bern v).1, (A.bern v).2, e⟩
    lbasic := P.fac.1, eps := g7, gam := P.fac.2, specL := g5, four := g6, flath_levi := f3
    bddL := A.bdd.2, whU := A.wh.1, flath_semilocal := f4, whR := A.wh.2, rs := A.rs, admL := g8 }
theorem inputsA (hn : 1 ≤ n) (P : PrintedTransferHypotheses G) (A : AuxiliaryAutomorphicHypotheses G) : G.Inputs :=
  have I := five P A
  ⟨I.ab, I.ext, I.localInputs_of_symplecticTransferHypotheses, I.lbasic, I.eis hn, A.sym, P.real.2.2.2⟩
theorem selbergRamanujanOfHypotheses_holds : SelbergRamanujanOfHypotheses := fun X P A O =>
  have c := GaloisDictionaryForms.main X.W X.D (fun K n lam v₀ h1 h2 h3 => inputsA (by have := h1.two_le; omega)
      (P.A K n lam v₀ h1 h2 h3) (A.A K n lam v₀ h1 h2 h3))
    P.nt P.lf P.af P.gf P.serre O.l11 fun m hm h2 =>
    ⟨X.W9 m hm h2, X.J m, X.Q m, ⟨X.C9 m hm h2⟩, ExplicitHypotheses.in9 (P.nine m hm h2) (O.nine m hm h2)⟩
  ⟨selOf X.W X.D A.gl2.2.1 (realDictionaryOfVector_holds X.W X.D P.gl2.1 A.gl2.2.2) c.1.2.2.2.2.2.2.2,
    ramOf' A.gl2.1 P.gl2.2.1 (c.2 P.gl2.2.2)⟩
end MaassForm.SelbergRamanujanHypotheses
end
section
namespace MaassForm
theorem final (X : ExplicitHypotheses.Model) (P : SelbergRamanujanHypotheses.CitedFacts X) (A : SelbergRamanujanHypotheses.Assembled X) (O : SelbergRamanujanHypotheses.AssumedArguments X) :
    (Selberg ∧ Ramanujan) ∧ SelbergMod ∧ RamanujanMod :=
  have h := SelbergRamanujanHypotheses.selbergRamanujanOfHypotheses_holds X P A O
  ⟨h, selbergMod h.1, ramanujanMod h.2⟩
end MaassForm
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World NumberField IntermediateField

namespace TensorProductLifting
variable {m J : ℕ} {Q : ℕ → ℕ} {W : World m}

structure In (W : World m) (J : ℕ) (Q : ℕ → ℕ) : Prop where
  cheb : Chebotarev
  chebDen : ChebDen
  classCheb : ClassCheb
  hermite : Hermite
  tower : Tower
  ind : IndLift m
  compat : W.GaloisRepCompatibility
  loc : W.Local Q
  printed : W.AutomorphyTheorems
  l12 : W.IrreducibleOverFiniteExtensions
  p92 : ResidualImageProposition W J
  p63 : TensorProductLifting.UnitaryHeckeAlgebraExistsOverRank W
  triv : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k → P.IsMaximal →
    (l : Zb) ∉ P → W.simB l k P ρ (fun _ => 1) → Unram k P (gen ρ)

def GoodnessAlongCongruences (W : World m) (J : ℕ) (Q : ℕ → ℕ) (X : Fld → Prop) : Prop :=
  ∀ (D : Data) (F K Kt : Fld), Ok m D → Bounds m J Q D F K Kt → X (K ⊔ D.F ⊔ D.E₀) →
    ∀ π π', IsSteinbergOfGivenTypes W D π → IsSteinbergOfGivenTypes W D π' →
    ∀ (l : ℕ) [Fact l.Prime] ι, Iso (Gal (D.F ⊔ D.E₀)) (red (W.r π l ι)) (red (W.r π' l ι)) →
    W.Good K D.F D.E₀ π' → W.Good K D.F D.E₀ π

lemma good_act (H : In W J Q) (σ : ℂ ≃+* ℂ) {K F E₀ : Fld} {π : W.Cusp} (hπ : W.RC F E₀ π)
    (h : W.Good K F E₀ π) : W.Good K F E₀ (W.act σ π) := by
  obtain ⟨l, _, ι, Pi, hPi, e⟩ := h
  obtain ⟨h1, h2, -⟩ := H.compat.act_rc σ _ _ _ hPi
  exact ⟨l, inferInstance, ι.trans σ, _, h1, ((((H.compat.act_rc σ _ _ _ hπ).2.1 l ι).symm.mono
    (Gal_anti (sup_le_sup_right le_sup_right _))).trans e).trans (h2 l ι)⟩

lemma isSteinbergOfGivenTypes_act (H : In W J Q) {D : Data} (hD : Ok m D) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (D.t 0 * D.t 1)) (σ : ℂ ≃ₐ[CellEstimates.HeckeCongruences.cyc ζ] ℂ) {π : W.Cusp}
    (h : IsSteinbergOfGivenTypes W D π) : IsSteinbergOfGivenTypes W D (W.act σ.toRingEquiv π) := by
  obtain ⟨h1, -, h2, h3⟩ := H.compat.act_rc σ.toRingEquiv _ _ _ h.1
  refine ⟨h1, h2 h.2.1, fun P hP hS => (h3 P).2.1 (h.2.2.1 P hP hS), fun i => ?_,
    fun P hP hS hw => (h3 P).1 (h.2.2.2.2 P hP hS hw)⟩
  have := (h3 _).2.2 _ _ (h.2.2.2.1 i)
  convert this using 2 with x
  have : NeZero (D.t 0 * D.t 1) := ⟨mul_ne_zero (hD.tp 0).ne_zero (hD.tp 1).ne_zero⟩
  have h4 : ((D.θ i x : ℂˣ) : ℂ) ^ D.t i = 1 := by
    rw [← Units.val_pow_eq_pow_val, (hD.tame i).2.1 x, Units.val_one]
  have h5 : ((D.θ i x : ℂˣ) : ℂ) ^ (D.t 0 * D.t 1) = 1 := by
    fin_cases i
    · rw [pow_mul]; exact (congrArg (· ^ _) h4).trans (one_pow _)
    · rw [pow_mul']; exact (congrArg (· ^ _) h4).trans (one_pow _)
  obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one h5
  have h6 : σ ζ = ζ := σ.commutes ⟨ζ, Algebra.self_mem_adjoin_singleton ℤ ζ⟩
  apply Units.ext
  change _ = σ _
  rw [← hk, map_pow, h6]

theorem cor64 (H : In W J Q) (hm : m.Prime) {X : Fld → Prop} (h93 : GoodnessAlongCongruences W J Q X)
    (D : Data) (F K Kt : Fld)
    (hD : Ok m D) (hB : Bounds m J Q D F K Kt) (hX : X (K ⊔ D.F ⊔ D.E₀))
    [NumberField ↥(D.F ⊔ D.E₀)]
    [IsCMField ↥(D.F ⊔ D.E₀)] (C : AdConj ↥(D.F ⊔ D.E₀)) (V : Finset (Pl ↥(D.F ⊔ D.E₀)))
    (hV0 : V.Nonempty)
    (hV : ∀ v ∈ V, conjPlace _ v ≠ v ∧ ∀ P : Ideal Zb, P.IsMaximal →
      P.under (𝓞 ↥(D.F ⊔ D.E₀)) = v.asIdeal → (m : Zb) ∉ P ∧ ∀ i, ¬ Same D.F (D.w i) P)
    (hG : Generates C V)
    (ht : ∀ i, m + 1 < D.t i ∧ ¬ (D.t i : ℤ) ∣ discr ↥(D.F ⊔ D.E₀) ∧ ∀ w ∈ V,
      (Ideal.absNorm w.asIdeal ^ m - 1) / (Ideal.absNorm w.asIdeal - 1) < D.t i) :
    ∀ πa πb, IsSteinbergOfGivenTypes W D πa → IsSteinbergOfGivenTypes W D πb → W.Good K D.F D.E₀ πb → W.Good K D.F D.E₀ πa := by
  classical
  have hζ := Complex.isPrimitiveRoot_exp (D.t 0 * D.t 1)
    (mul_ne_zero (hD.tp 0).ne_zero (hD.tp 1).ne_zero)
  obtain ⟨B, Γ, _, _, _, _, _, A, eig, hsur, hact, B₀, hB₀⟩ := H.p63 D C V _ hD hζ hV
  have hall := (heckeCosetCountCongruence_holds m _ _ _ _ C V B Γ A hm.pos (hD.tp 0) (hD.tp 1) hD.tne hζ (by
    rintro t (rfl | rfl)
    exacts [ht 0, ht 1]) hV0 (fun w hw => (hV w hw).1) hG).2.2.2.2
  have hfd : FiniteDimensional ℚ ↥(D.F ⊔ D.E₀) := inferInstance
  have key : ∀ π π', IsSteinbergOfGivenTypes W D π → IsSteinbergOfGivenTypes W D π' → CellEstimates.HeckeCongruences.Congr (eig π) (eig π') →
      W.Good K D.F D.E₀ π' → W.Good K D.F D.E₀ π := by
    rintro π π' h h' ⟨lam, hlam, hc⟩
    obtain ⟨l, hl, ι, hι⟩ := CellEstimates.HeckeCongruences.main_iotaInduces lam hlam
    have hrep : ∀ π, IsSteinbergOfGivenTypes W D π → IsRep (Gal (D.F ⊔ D.E₀)) (W.r π l ι) := fun π h =>
      h.1.2.2.1 ▸ H.compat.rep π (Or.inl ⟨_, _, h.1⟩) l ι
    have hirr : ∀ π, IsSteinbergOfGivenTypes W D π → Irr (Gal (D.F ⊔ D.E₀)) (red (W.r π l ι)) := fun π h =>
      (H.p92 D F K Kt hD hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.2.1 hB.2.2.2.2.2.1
        (fun i => (hB.2.2.2.2.2.2 i).1) π h l ι).1.mono
        (inf_le_left.trans (Gal_anti (sup_le_sup_right le_sup_right _)))
    refine h93 D F K Kt hD hB hX π π' h h' l ι (brauer_nesbitt hm.pos (hrep π h).1.red
      (hrep π' h').1.red (hirr π h) (hirr π' h') fun g hg => ?_)
    obtain ⟨N₁, _, h1⟩ := exists_ker hfd (hrep π h)
    obtain ⟨N₂, _, h2⟩ := exists_ker hfd (hrep π' h')
    have : FiniteDimensional ℚ ↥(N₁ ⊔ N₂) := finiteDimensional_sup _ _
    have : FiniteDimensional ℚ ↥(N₁ ⊔ N₂ ⊔ D.F) := by
      have := hD.base.tr.1; exact finiteDimensional_sup _ _
    obtain ⟨N, hN, hle, hn⟩ := exists_normal (N₁ ⊔ N₂ ⊔ D.F)
    obtain ⟨P, hP, hoff, -, φ, hφ, hφg⟩ := H.cheb D.F N hN
      ⟨le_sup_right.trans hle, fun g _ => hn g⟩ g⁻¹ (inv_mem (Gal_anti le_sup_left hg))
      (insert l (B₀.filter Nat.Prime)) (by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        exacts [hl.out, (Finset.mem_filter.1 hp).2])
    have e1 := h1 _ (Gal_anti (le_sup_left.trans (le_sup_left.trans hle)) hφg)
    have e2 := h2 _ (Gal_anti (le_sup_right.trans (le_sup_left.trans hle)) hφg)
    have e : φ⁻¹ = φ⁻¹ * g⁻¹ * g := by group
    have hφE : φ ∈ Gal D.E₀ := Gal_anti le_sup_right (inv_mem_iff.1
      (show φ⁻¹ ∈ Gal (D.F ⊔ D.E₀) by rw [e]; exact mul_mem e1.1 hg))
    obtain ⟨a, ha⟩ := hB₀ P φ hP (fun p hp hp' => hoff p (by simp [hp, hp'])) hφ hφE
    have hr : red (W.r π l ι) g = red (W.r π l ι) φ⁻¹ := by
      rw [e, (hrep π h).1.red _ e1.1 _ hg, e1.2, one_mul]
    have hr' : red (W.r π' l ι) g = red (W.r π' l ι) φ⁻¹ := by
      rw [e, (hrep π' h').1.red _ e1.1 _ hg, e2.2, one_mul]
    obtain ⟨z, hz, hz'⟩ := hc a
    have hlP := hoff l (by simp)
    rw [← ha π h l ι hlP, ← ha π' h' l ι hlP, ← map_sub] at hz'
    have h3 := (hι z).1 hz
    rw [hz', RingEquiv.symm_apply_apply] at h3
    have tr : ∀ {S : Type} [CommRing S] (f : Ol l →+* S) (X : GL (Fin m) (Ol l)),
        (Matrix.GeneralLinearGroup.map f X).val.trace = f X.val.trace := fun f X =>
      (AddMonoidHom.map_trace f X.val).symm
    rw [hr, hr', red, red, tr, tr, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff, ← ValuationSubring.mem_nonunits_iff,
      ← Valuation.isEquiv_valuation_valuationSubring _ |>.lt_one_iff_lt_one |>.trans
        (ValuationSubring.mem_nonunits_iff _).symm]
    rw [gen, gen, tr, tr, ← map_sub] at h3
    exact h3
  intro πa πb ha hb hg
  rcases hall (fun φ => ∃ π, IsSteinbergOfGivenTypes W D π ∧ eig π = φ ∧ W.Good K D.F D.E₀ π) (by
    rintro σ _ ⟨π, h, rfl, h'⟩
    exact ⟨_, isSteinbergOfGivenTypes_act H hD hζ σ h, hact σ π h, good_act H _ h.1 h'⟩) (by
    rintro φ _ hc ⟨π', h, rfl, h'⟩
    obtain ⟨π, h1, rfl⟩ := hsur φ
    exact ⟨π, h1, rfl, key π π' h1 h hc h'⟩) with h | h
  · obtain ⟨π, h1, h2, h3⟩ := h (eig πa)
    obtain ⟨lam, hlam⟩ := Ideal.exists_maximal (integralClosure ℤ ℂ)
    exact key πa π ha h1 ⟨lam, hlam, fun t => ⟨0, lam.zero_mem, by simp [h2]⟩⟩ h3
  · exact (h _ ⟨πb, hb, rfl, hg⟩).elim

lemma ne_tw (H : In W J Q) (hm : m.Prime) (hm2 : m ≠ 2) {F E₀ : Fld} {τ τ' : W.Cusp} (hF : TR F)
    (hE : ImaginaryQuadratic E₀) (hτ : W.fld τ = F) (h : τ' = τ ∨ τ' = W.dual τ) : τ' ≠ W.tw E₀ τ := by
  intro e
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  have h1 := H.printed.ω_tw F E₀ τ φ hF hE hτ
  rw [← e, (hm.odd_of_ne_two hm2).neg_one_pow] at h1
  have h2 : W.ω τ' φ (-1) = W.ω τ φ (-1) := by
    rcases h with rfl | rfl
    · rfl
    · rw [H.printed.ω_dual, MonoidHom.inv_apply, ← map_inv]; simp
  rw [h2, right_eq_mul] at h1
  have := congrArg Units.val h1
  norm_num at this

theorem exists_pi (H : In W J Q) (hm : m.Prime) (hm2 : m ≠ 2) {F E₀ : Fld} {τ : W.Cusp}
    (hτ : W.SD F τ) (hE : ImaginaryQuadratic E₀) : ∃ π, W.RC F E₀ π ∧ W.bc τ π := by
  obtain ⟨π, h1, h2, h3⟩ := H.printed.ac_up F E₀ τ hτ.1 hE hτ.2.1
    (ne_tw H hm hm2 hτ.1 hE hτ.2.1 (Or.inl rfl))
  refine ⟨π, ⟨hτ.1, hE, h1, h3.trans ?_⟩, h2⟩
  have := H.printed.baseChange_dual₂ τ π h2
  rw [← hτ.2.2] at this
  exact H.printed.baseChange_unique₃ τ _ _ h2 this (H.printed.fld_dual π).symm

theorem descend (H : In W J Q) (hm : m.Prime) (hm2 : m ≠ 2) {F K E₀ : Fld} {τ π : W.Cusp}
    (hFK : F ≤ K) (hK : TR K) (hτ : W.SD F τ)
    (hirr : ∃ B : Finset ℕ, ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), l ∉ B →
      Irr (Gal F) (gen (W.r τ l ι))) (hπ : W.RC F E₀ π) (hbc : W.bc τ π) (hg : W.Good K F E₀ π) :
    ∃ τK, W.SD K τK ∧ ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
      Iso (Gal K) (gen (W.r τ l ι)) (gen (W.r τK l ι)) := by
  obtain ⟨l₀, _, ι₀, Pi, hPi, h0⟩ := hg
  rw [sup_eq_left.2 hFK] at hPi h0
  have hE := hπ.2.1
  have hle : F ⊔ E₀ ≤ K ⊔ E₀ := sup_le_sup_right hFK _
  obtain ⟨B, hB⟩ := hirr
  obtain ⟨l, hl1, hl⟩ := Nat.exists_infinite_primes (B.sup id + 1)
  have := Fact.mk hl
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  have hlB : l ∉ B := fun h => by have := Finset.le_sup (f := id) h; simp at this; omega
  have h1 := H.compat.one_all π Pi (Or.inl ⟨_, _, hπ⟩) (Or.inl ⟨_, _, hPi⟩)
    (by rw [hπ.2.2.1, hPi.2.2.1]; exact hle) l₀ ι₀ (by rw [hPi.2.2.1]; exact h0) l ι
  rw [hPi.2.2.1] at h1
  have h2 := ((H.printed.baseChange_galoisRep F E₀ τ π hτ hπ hbc l ι).mono (Gal_anti hle)).trans h1
  have hhom : IsHom (Gal K) (gen (W.r τ l ι)) :=
    ((H.compat.rep τ (Or.inr ⟨_, hτ⟩) l ι).1.gen).mono (by rw [hτ.2.1]; exact Gal_anti hFK)
  obtain ⟨s, hs1, hs2⟩ := exists_cc hK hE
  have hc : W.cj Pi = Pi := by
    refine H.printed.smo K E₀ Pi l ι hPi s hs1 hs2 (h2.symm.trans ?_)
    obtain ⟨X, hX⟩ := h2
    refine ⟨X * gen (W.r τ l ι) s, fun g hg => ?_⟩
    rw [Gal_sup] at hg hX
    have h3 : s * g * s⁻¹ ∈ Gal E₀ := by simpa using conj_mem_gal_of_imaginaryQuadratic hE s⁻¹ hg.2
    beta_reduce
    rw [hX _ ⟨(Gal K).mul_mem ((Gal K).mul_mem hs1 hg.1) ((Gal K).inv_mem hs1), h3⟩,
      hhom _ ((Gal K).mul_mem hs1 hg.1) _ ((Gal K).inv_mem hs1),
      hhom _ hs1 _ hg.1, hhom.inv hs1]
    group
  obtain ⟨τ', h3, h4⟩ := H.printed.ac_down K E₀ Pi hK hE hPi.2.2.1 hc
  have h5 := H.printed.baseChange_dual₂ _ _ h4
  rw [← hPi.2.2.2, hc] at h5
  have hsd : W.SD K τ' := ⟨hK, h3, ((H.printed.ac_fibre K E₀ τ' _ Pi hK hE hPi.2.2.1 h3
    ((H.printed.fld_dual τ').trans h3) h4 h5).resolve_right
      (ne_tw H hm hm2 hK hE h3 (Or.inr rfl))).symm⟩
  have h6 := h2.trans (H.printed.baseChange_galoisRep K E₀ τ' Pi hsd hPi h4 l ι).symm
  have hfd : FiniteDimensional ℚ ↥(K ⊔ E₀) := by
    obtain ⟨d, δ, -, -, rfl⟩ := hE
    have := hK.1; have := fd_adjoin δ
    exact IntermediateField.finiteDimensional_sup _ _
  have h7 := H.l12 F τ l ι (K ⊔ E₀) hτ (hB l ι hlB) hfd (hFK.trans le_sup_left)
  rw [Gal_sup] at h6 h7
  have fin : ∀ τK, W.SD K τK → Iso (Gal K) (gen (W.r τ l ι)) (gen (W.r τK l ι)) →
      ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
        Iso (Gal K) (gen (W.r τ l ι)) (gen (W.r τK l ι)) := fun τK hK' e l' _ ι' => by
    have := H.compat.one_all τ τK (Or.inr ⟨_, hτ⟩) (Or.inr ⟨_, hK'⟩)
      (by rw [hτ.2.1, hK'.2.1]; exact hFK) l ι (by rw [hK'.2.1]; exact e) l' ι'
    rwa [hK'.2.1] at this
  rcases twist hm.pos hhom (h3 ▸ (H.compat.rep τ' (Or.inr ⟨_, hsd⟩) l ι).1.gen)
    (fun a _ b _ ha hb => inv_mul_mem_gal_of_imaginaryQuadratic hE ha hb) (fun a _ b hb => conj_mem_gal_of_imaginaryQuadratic hE a hb) h7 h6 with e | ⟨X, hX⟩
  · exact ⟨τ', hsd, fin τ' hsd e⟩
  · obtain ⟨h8, h9⟩ := H.printed.tw_sd K E₀ τ' hsd hE
    obtain ⟨Y, hY⟩ := h9 l ι
    refine ⟨_, h8, fin _ h8 ⟨Y * X, fun g hg => ?_⟩⟩
    by_cases h : g ∈ Gal E₀
    · rw [(hY g hg).1 h, (hX g hg).1 h]; group
    · rw [(hY g hg).2 h, (hX g hg).2 h, mul_neg, neg_mul, neg_neg]; group


theorem p93 (H : In W J Q) (hm : m.Prime) (h2 : m ≠ 2) (hT : TransferViaTensorProduct W)
    (T : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep m (Ol l)) π, l ≠ 2 →
    NoZeta l (F ⊔ E₀) → W.RC F E₀ π → W.w0 π → Adm F E₀ R →
    Iso (Gal (F ⊔ E₀)) (red R) (red (W.r π l ι)) →
    Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → W.st π P ∧
      ∃ χ, Flag (AutomorphyLiftingStatement.loc (F ⊔ E₀) P) R χ ∧ ∀ g ∈ Ine P ⊓ Gal (F ⊔ E₀), χ g = 1) → W.Auto F E₀ l ι R) :
    GoodnessAlongCongruences W J Q (NoZeta m) := by
  intro D F K Kt ok ⟨b1, b2, b3, b4, b5, b6, b7⟩ hz π π' a a' l _ ι e hg
  have C := H.compat; have L := H.loc
  have p := fun π a => H.p92 D F K Kt ok b1 b2 b3 b5 b6 (fun i => (b7 i).1) π a l ι
  by_cases hl : l = m
  swap
  · exact hT D K π π' l ι ok b4 a a' hl (p π a).2.2 (p π a).1 e hg
  obtain ⟨πK, hK, eK⟩ := C.good_all a'.1 ι hg
  have hle : D.F ⊔ D.E₀ ≤ K ⊔ D.F ⊔ D.E₀ := sup_le_sup_right le_sup_right _
  have eO := lattice hm.pos eK ((p π' a').1.mono inf_le_left)
  have e1 := (e.mono (Gal_anti hle)).trans eO.red
  have l2 : l ≠ 2 := hl ▸ h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι₂⟩ := CellEstimates.HeckeCongruences.exists_iota 2
  have e2 : Iso (Gal (K ⊔ D.F ⊔ D.E₀)) (gen (W.r π' 2 ι₂)) (gen (W.r πK 2 ι₂)) :=
    hK.fld ▸ C.one_all π' πK a'.1.pol hK.pol (by rw [a'.1.fld, hK.fld]; exact hle) l ι
      (hK.fld ▸ eK) 2 ι₂
  have lm : ∀ {P : Ideal Zb}, (l : Zb) ∈ P → (m : Zb) ∈ P := fun h => by rwa [← hl]
  refine ⟨l, inferInstance, ι, T _ _ l ι _ πK l2 (by rw [hl]; exact hz) hK
    ((C.w0 hK ι).2 fun P hP hl => L.stable_eta l _ _ P _ _ hle hK.fd (eK.mono loc_le)
      ((C.w0 a'.1 ι).1 a'.2.1 P hP hl)) ((C.adm a.1 ι).mono le_sup_right) e1 (p π a).2.1
    fun P hP hl => ⟨?_, L.lemma71 l _ P _ hK.fd hP
      ((C.isRep a.1 ι).mono (loc_le.trans (Gal_anti hle))) (L.stable_special₂ l _ _ P _ _ hle hK.fd
        (.refl _ _) (C.sp a.1 ι hP (a.2.2.1 P hP (lm hl)) fun _ => a.2.1))⟩⟩
  exact H.printed.sp_st πK hK.pol 2 ι₂ P hP
    (fun c => l2 (prime_unique hP.ne_top Fact.out Nat.prime_two hl c))
    (hK.fld ▸ L.stable_special₂ 2 _ _ P _ _ hle hK.fd (e2.mono loc_le)
      (C.sp a'.1 ι₂ hP (a'.2.2.1 P hP (lm hl)) fun _ => a'.2.1))

end TensorProductLifting
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World

namespace TensorProductLifting
variable {m : ℕ} {W : World m} {J : ℕ} {Q : ℕ → ℕ} {F K E₀ : Fld}

def Mid (W : World m) (F E₀ : Fld) (O : Finset (Ideal Zb)) (π : W.Cusp) : Prop :=
  W.RC F E₀ π ∧ W.w0 π ∧ (∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → W.st π P) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∉ P → (∀ P' ∈ O, ¬ Same F P' P) → W.unr π P

lemma sig_fin' (hm : m.Prime) :
    ∃ n : ℕ, ∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → ∃ p ∈ upTo n, (p : Zb) ∈ P :=
  ⟨m, fun _ _ c => ⟨m, mem_upTo.2 ⟨le_rfl, hm⟩, c⟩⟩

theorem step3 (H : In W J Q) (hm : m.Prime) (h2 : m ≠ 2) (hK : TR K) {S : Finset ℕ}
    (b : TensorProductLifting.Base m F E₀ S) (O : Finset (Ideal Zb))
    (hO : ∀ P ∈ O, P.IsMaximal ∧ (m : Zb) ∉ P ∧ Dec P ≤ Gal (F ⊔ E₀))
    (hOO : ∀ P ∈ O, ∀ P' ∈ O, Same F P P' → P = P') (π : Fin 2 → W.Cusp)
    (h : ∀ i, Mid W F E₀ O (π i)) {N₀ : Fld} (hN₀ : FiniteDimensional ℚ N₀) (n : ℕ) :
    ∃ (t q : ℕ) (w : Ideal Zb) (θ : G → ℂˣ), t.Prime ∧ q.Prime ∧ n < t ∧ Q t < q ∧ t * m ^ 2 < q ∧
      w.IsMaximal ∧ (q : Zb) ∈ w ∧ (m : Zb) ∉ w ∧ Dec w ≤ Gal (F ⊔ E₀) ∧ Dec w ≤ Gal N₀ ∧
      orderOf (q : ZMod t) = m ∧ Tame w t θ ∧ ∀ i, ∃ π', Mid W F E₀ (O ∪ {w}) π' ∧
        W.typ π' w q θ ∧ (W.Good K F E₀ (π i) ↔ W.Good K F E₀ π') ∧
        ∀ P ∈ O, ∀ q' t' θ', t'.Prime → orderOf (q' : ZMod t') = m → Tame P t' θ' →
          W.typ (π i) P q' θ' → W.typ π' P q' θ' := by
  classical
  have C := H.compat; have Lc := H.loc; have Pr := H.printed
  have m3 : 3 ≤ m := by have := hm.two_le; omega
  have fE := (h 0).1.fd
  have l0 : F ⊔ E₀ ≤ K ⊔ F ⊔ E₀ := sup_le_sup_right le_sup_right _
  have f0 : FiniteDimensional ℚ ↥(K ⊔ F ⊔ E₀) := fd_sup (fd_sup hK.1 b.tr.1) b.imaginaryQuadratic₂.fd
  obtain ⟨u, um, u2⟩ := AutomorphyLiftingStatement.exists_over hm
  have uS := u2
  choose 𝓛 d𝓛 h𝓛 using fun i => Pr.den F E₀ (π i) _ (h i).1 f0 l0
    ⟨{m}, fun l _ ι a => Lc.st_irr _ _ _ (h i).1 l ι u _ um (fun c => a (by
      simpa using prime_unique um.ne_top Fact.out hm c u2)) ((h i).2.2.1 u um uS) f0 l0⟩
  obtain ⟨N, fN, hN, nN⟩ := @exists_normal (F ⊔ E₀ ⊔ N₀) (fd_sup fE hN₀)
  have : (Gal N).Normal := ⟨fun x hx g => nN g x hx⟩
  have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N)
  obtain ⟨f, f1, hf⟩ := card_pow fE um hm u2
  have := nf (F ⊔ E₀)
  obtain ⟨g₀, hg₀⟩ := exists_frob (F ⊔ E₀) u
  obtain ⟨nS, hnS⟩ := sig_fin' hm
  obtain ⟨nE, hnE⟩ := ram_bound fE
  choose! pO pO1 pO2 using fun P (hP : P ∈ O) => @exists_prime_under P (hO P hP).1
  obtain ⟨t, tp, t0, t1, tl, tm, tx, ts⟩ := pick_t (p := m) H.chebDen b.imaginaryQuadratic₂ hm h2
    (s := padicValNat m (Nat.card (G ⧸ Gal N)) + 1 + padicValNat m f) (by omega) hm
    (d𝓛 0) (d𝓛 1) (n + nS + nE + O.sup pO + 2 * (m + 1) + Module.finrank ℚ ↥(K ⊔ F ⊔ E₀))
  have := Fact.mk tp
  have big : ∀ {p : ℕ} {P : Ideal Zb}, p.Prime → nS + O.sup pO < p → P.IsMaximal → (p : Zb) ∈ P →
      (m : Zb) ∉ P ∧ ∀ P' ∈ O, ¬ Same F P' P := fun {p P} a c d e => ⟨fun x => by
        obtain ⟨r, y, z⟩ := hnS P d x
        have := prime_unique d.ne_top a (mem_upTo.1 y).2 e z
        have := (mem_upTo.1 y).1; omega, fun P' x y => by
        have := prime_unique d.ne_top a (pO1 P' x) e (y.nat (pO2 P' x))
        have := Finset.le_sup (f := pO) x; omega⟩
  have tu : (t : Zb) ∉ u := fun a => (big tp (by omega) um a).1 uS
  obtain ⟨c, o, -, -, -, gN, go⟩ := ImprimitiveImage.residueCardOrderValuation_holds G (G ⧸ Gal N) m t m f (QuotientGroup.mk' _) (modCyclotomicCharacter t)
    g₀ hm tp f1 tm tx (.inl (by rw [modCyclotomicCharacter_frob um tu hg₀, hf]; simp))
  set g := g₀ ^ (Nat.card (G ⧸ Gal N) * o * m ^ (c - 1 - padicValNat m (Nat.card (G ⧸ Gal N))))
  have gN' : g ∈ Gal N := by simpa using gN
  have gl : g ∈ loc (F ⊔ E₀) u := (loc (F ⊔ E₀) u).pow_mem ⟨frob_Dec hg₀, hg₀.1⟩ _
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota t
  choose Nk fk hk using fun i => exists_ker fE (C.isRep (h i).1 ι)
  obtain ⟨N', fN', hN', nN'⟩ := @exists_normal (N ⊔ cyc t ⊔ Nk 0 ⊔ Nk 1)
    (fd_sup (fd_sup (fd_sup fN (fd_cyc tp.pos)) (fk 0)) (fk 1))
  simp only [sup_le_iff] at hN'
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hN'
  have a5 : ∀ i, Nk i ≤ N' := Fin.forall_fin_two.2 ⟨a3, a4⟩
  obtain ⟨q, qp, -, -, ql, qu, w, wm, qw, φ, φ1, φ2⟩ := pick H.chebDen fN' nN' g (d𝓛 0) (d𝓛 0)
    (Q t + t * m ^ 2 + t + nS + O.sup pO)
  have φN : φ ∈ Gal N := by simpa using (Gal N).mul_mem gN' (inv_mem (Gal_anti a1 φ2))
  have dw := dec_le fN wm ((qu w wm qw).trans (Gal_anti a1)) φ1 φN
  have dE : Dec w ≤ Gal (F ⊔ E₀) := dw.trans (Gal_anti (le_sup_left.trans hN))
  have tw : (t : Zb) ∉ w := fun a => by have := prime_unique wm.ne_top tp qp a qw; omega
  have eφ : modCyclotomicCharacter t φ = modCyclotomicCharacter t g := by
    have := modCyclotomicCharacter_one (Gal_anti a2 φ2)
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  have qo : orderOf (q : ZMod t) = m := by
    rw [← card_bot qp wm qw, ← modCyclotomicCharacter_frob wm tw φ1, orderOf_units, eφ, go]
  obtain ⟨θ, hθ⟩ := tameExists w q t wm qp tp (by omega) qw
  obtain ⟨wS, wO⟩ := big qp (by omega) wm qw
  refine ⟨t, q, w, θ, tp, qp, by omega, by omega, by omega, wm, qw, wS, dE,
    dw.trans (Gal_anti (le_sup_right.trans hN)), qo, hθ, fun i => ?_⟩
  obtain ⟨hr, hw, hs, hu⟩ := h i
  have atl : ∀ P : Ideal Zb, P.IsMaximal → (t : Zb) ∈ P →
      W.unr (π i) P ∧ W.pd t (F ⊔ E₀) P (W.r (π i) t ι) := fun P a c => by
    have u0 := hu P a (big tp (by omega) a c).1 (big tp (by omega) a c).2
    exact ⟨u0, hr.fld ▸ Lc.fontaineLaffaille_potDiagonalisable _ hr.pol t ι P a c (hr.fld ▸ hnE t tp (by omega) P a c) u0
      (by rw [C.w0_wt _ hw]; omega)⟩
  have tO : ∀ P ∈ O, (t : Zb) ∉ P := fun P a c => (big tp (by omega) (hO P a).1 c).2 P a (.refl _ _)
  obtain ⟨π₁, h₁, w₁, g₁, u₁, s₁, s₂⟩ := move (ι := ι) C Lc Pr hm.pos hr b.unram (by omega) ts
    (noZeta_large f0 tp (by omega)) atl
    (h𝓛 i t ι (Fin.forall_fin_two (p := fun i => t ∈ 𝓛 i) |>.2 ⟨t0, t1⟩ i))
    (fun P => P.IsMaximal ∧ ((m : Zb) ∈ P ∨ (t : Zb) ∈ P)) (insert t (upTo nS)) (O ∪ {w})
    (fun P ρ => (P = w → TypeAt (F ⊔ E₀) w ρ q (pull ι θ)) ∧ (P ≠ w → ρ = W.r (π i) t ι))
    (fun P ⟨a, b⟩ => ⟨a, fun o => b.elim (fun c => by
      obtain ⟨q, d, e⟩ := hnS P a c; exact o q (by simp [d]) (mem_upTo.1 d).2 e)
      (o t (by simp) tp)⟩) (fun P a b => ⟨a, .inr b⟩)
    (fun P a => by
      rcases Finset.mem_union.1 a with a | a
      · exact ⟨(hO P a).1, fun P' x y => y.2.elim (fun z => (hO P a).2.1 (x.symm.nat z))
          fun z => tO P a (x.symm.nat z)⟩
      · obtain rfl := Finset.mem_singleton.1 a
        exact ⟨wm, fun P' x y => y.2.elim (fun z => wS (x.symm.nat z)) fun z => tw (x.symm.nat z)⟩)
    (fun P a P' c x => by
      simp only [Finset.mem_union, Finset.mem_singleton] at a c
      rcases a with a | rfl <;> rcases c with c | rfl
      exacts [hOO P a P' c x, (wO P a x).elim, (wO P' c x.symm).elim, rfl])
    (fun P a c => by
      by_contra x
      push Not at x
      exact c (hu P a (fun y => (x.1 a).1 y) fun P' y => x.2 P' (Finset.mem_union_left _ y)))
    (fun P hP => by
      by_cases e : P = w
      · subst e
        obtain ⟨χ, hχ, -⟩ := Lc.lemma71 t _ u _ fE um ((C.isRep hr ι).mono loc_le)
          (C.sp hr ι um (hs u um uS) fun _ => hw)
        obtain ⟨β, z, x1, x2, x3⟩ := hχ.roots gl go hm.pos
        have eg : red (W.r (π i) t ι) φ = red (W.r (π i) t ι) g := by
          have y := hk i _ (Gal_anti (a5 i) φ2)
          have := (C.isRep hr ι).1.red φ (Gal_anti (le_sup_left.trans hN) φN) _ y.1
          rw [y.2, mul_one, mul_inv_cancel_left] at this
          exact this.symm
        obtain ⟨ρ, y1, y2, y3⟩ := H.ind t P q _ (pull ι θ) _ φ β z wm qp qw dE qo (hθ.pull ι)
          ((C.isRep hr ι).mono loc_le) ((C.unramified_iff_galoisRep_unramified hr ι wm tw).1 (hu P wm wS wO)).red φ1 x1 x2
          (eg ▸ x3)
        exact ⟨inf_le_left.trans (dE.trans Gal_sup_le_right), ρ, ⟨fun _ => y3, fun x => (x rfl).elim⟩,
          y1, y2, fun x => (tw x).elim⟩
      · refine ⟨?_, _, ⟨fun x => (e x).elim, fun _ => rfl⟩, (C.isRep hr ι).mono loc_le, .refl _ _,
          fun x => ?_⟩
        · rcases hP with ⟨a, c | c⟩ | a
          exacts [b.split P a (.inl c), inf_le_left.trans (ts P a c), inf_le_left.trans
            ((hO P ((Finset.mem_union.1 a).resolve_right (by simpa using e))).2.2.trans
              Gal_sup_le_right)]
        · have a : P.IsMaximal := hP.elim And.left fun a =>
            (hO P ((Finset.mem_union.1 a).resolve_right (by simpa using e))).1
          exact ⟨(atl P a x).2, (C.ueq hr ι a x).1 (atl P a x).1, (C.w0 hr ι).1 hw P a x⟩)
  refine ⟨π₁, ⟨h₁, w₁, fun P a c => ?_, fun P a c d => u₁ P a ?_⟩, ?_, g₁,
    fun P a q' t' θ' x1 x2 x3 x4 => ?_⟩
  · obtain ⟨P', ρ, x, d, e, y⟩ := s₁ P ⟨a, .inl c⟩
    have c' := d.symm.nat c
    have tP : (t : Zb) ∉ P' := fun z => (big tp (by omega) x.1 z).1 c'
    rw [e.2 fun z => wS (z ▸ c')] at y
    exact C.st_same _ _ _ _ _ h₁ d (Lc.st_of_simB _ _ _ h₁ t ι P' _ x.1 tP
      (C.sp hr ι x.1 (hs P' x.1 c') fun _ => hw) y)
  · by_cases x : (t : Zb) ∈ P
    · exact .inl x
    · exact .inr fun P' y e => y.elim (fun y => y.2.elim (fun z => c (e.nat z)) fun z => x (e.nat z))
        fun y => d P' y e
  · obtain ⟨ρ, x, y⟩ := s₂ w (by simp)
    exact (C.typeAwayFromL π₁ h₁.pol t ι w q t θ wm tw tp qo hθ (h₁.fld ▸ dE)).2 (h₁.fld ▸
      Lc.typeAt_of_connects t _ w _ _ q t _ wm tw tp qo (hθ.pull ι) dE y (x.1 rfl))
  · obtain ⟨ρ, x, y⟩ := s₂ P (Finset.mem_union_left _ a)
    obtain ⟨z1, -, z3⟩ := hO P a
    rw [x.2 fun z => wO P a (z ▸ .refl _ _)] at y
    exact (C.typeAwayFromL π₁ h₁.pol t ι P q' t' θ' z1 (tO P a) x1 x2 x3 (h₁.fld ▸ z3)).2 (h₁.fld ▸
      Lc.typeAt_of_connects t _ P _ _ q' t' _ z1 (tO P a) x1 x2 (x3.pull ι) z3 y (hr.fld ▸
        (C.typeAwayFromL _ hr.pol t ι P q' t' θ' z1 (tO P a) x1 x2 x3 (hr.fld ▸ z3)).1 x4))

end TensorProductLifting
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World

namespace TensorProductLifting
variable {m : ℕ} {W : World m} {J : ℕ} {Q : ℕ → ℕ} {F K E₀ : Fld}

theorem step1 (H : In W J Q) (hm : m.Prime) (hK : TR K) (π : Fin 2 → W.Cusp)
    (h : ∀ i, W.RC F E₀ (π i)) {N₀ : Fld} (hN₀ : FiniteDimensional ℚ N₀) {Z : Finset ℕ}
    (hZ : ∀ i, W.ZOk Z K F E₀ N₀ (π i))
    (hirr : ∃ B : Finset ℕ, ∀ i (l : ℕ) [Fact l.Prime] ι, l ∉ B → ∀ F', TR F' → F ≤ F' →
      LinearlyDisjointFromGalois F F' N₀ → Irr (Gal (K ⊔ F' ⊔ E₀)) (gen (W.r (π i) l ι))) :
    ∃ F' S, F ≤ F' ∧ TensorProductLifting.Base m F' E₀ S ∧ (∀ p ∈ Z, Spl p (K ⊔ F' ⊔ E₀)) ∧ ∀ i, ∃ π',
      Mid W F' E₀ ∅ π' ∧ (W.Good K F E₀ (π i) ↔ W.Good K F' E₀ π') := by
  classical
  have C := H.compat; have Lc := H.loc; have Pr := H.printed
  obtain ⟨B, hB⟩ := hirr
  have hF := (h 0).1; have hE := (h 0).2.1
  have l0 : F ⊔ E₀ ≤ K ⊔ F ⊔ E₀ := sup_le_sup_right le_sup_right _
  have f0 : FiniteDimensional ℚ ↥(K ⊔ F ⊔ E₀) := fd_sup (fd_sup hK.1 hF.1) hE.fd
  choose 𝓛 d𝓛 h𝓛 using fun i => Pr.den F E₀ (π i) _ (h i) f0 l0
    ⟨B, fun l _ ι a => hB i l ι a F hF le_rfl fun g hg => ⟨g, hg, by simp⟩⟩
  choose B' hB' using fun i => C.unr_ae (π i) (h i).pol
  set b := (B' 0).sup id + (B' 1).sup id with hb
  have bb : ∀ i, (B' i).sup id ≤ b := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  set c := W.wt (π 0) + W.wt (π 1) with hc
  have cc : ∀ i, W.wt (π i) ≤ c := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  obtain ⟨l, lp, l0', l1', ll, -, ls⟩ := pick_split H.chebDen f0 (d𝓛 0) (d𝓛 1)
    (2 * (m + 1) + c + 2 + Module.finrank ℚ ↥(K ⊔ F ⊔ E₀) + B.sup id + b + Z.sup id)
  have := Fact.mk lp
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  choose Nk fk hk using fun i => exists_ker' (h i).fd (C.isRep (h i) ι)
  set L := K ⊔ F ⊔ E₀ ⊔ N₀ ⊔ cyc l ⊔ Nk 0 ⊔ Nk 1 with hLd
  have fL : FiniteDimensional ℚ L :=
    fd_sup (fd_sup (fd_sup (fd_sup f0 hN₀) (fd_cyc lp.pos)) (fk 0)) (fk 1)
  have hL : K ⊔ F ⊔ E₀ ⊔ N₀ ⊔ cyc l ⊔ Nk 0 ⊔ Nk 1 ≤ L := le_rfl
  clear_value L
  simp only [sup_le_iff] at hL
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := hL
  have a8 : ∀ i, Nk i ≤ L := Fin.forall_fin_two.2 ⟨a6, a7⟩
  set T := upTo l \ Z with hT
  have mT : ∀ p, p ∈ T ↔ (p ≤ l ∧ p.Prime) ∧ p ∉ Z := fun p => by
    rw [hT, Finset.mem_sdiff, mem_upTo]
  have lT : l ∈ T := (mT l).2 ⟨⟨le_rfl, lp⟩, fun a =>
    absurd (Finset.le_sup (f := id) a) (by simp only [id]; omega)⟩
  have m1 := hm.pos
  have mT' : m ∈ T := (mT m).2 ⟨⟨by omega, hm⟩, fun a => by have := (hZ 0 m a).2.1; nlinarith⟩
  obtain ⟨F', t, hF', dj, sp, sZ, un, rs⟩ := H.tower F E₀ L L T Z hF hE fL fL
    (fun p a => ((mT p).1 a).1.2) fun p a => ⟨(hZ 0 p a).1, fun x => ((mT p).1 x).2 a,
      fun P x y => ((hZ 0 p a).2.2.1 P x y).trans Gal_sup_le_right⟩
  obtain ⟨n, hn⟩ := ram_bound (fd_sup hF'.1 hE.fd)
  have spE : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off T P → SplitAt P F' E₀ := fun P x y g hg =>
    Gal_anti a3 (sp P x y hg)
  refine ⟨F', upTo (n + m ^ 2 + 1), tower_le t, ⟨hF', hE, fun p a => (mem_upTo.1 a).2,
      fun p a x => mem_upTo.2 ⟨by omega, a⟩,
      fun p a x => mem_upTo.2 ⟨by_contra fun y => x (hn p a (by omega)), a⟩, un,
      fun P a x => x.elim (fun y => spE P a fun o => o m mT' hm y) (rs P a)⟩,
    fun z hz => spl_up (hZ 0 z hz).2.2.1 fun P x y => sZ P x fun o => o z hz (hZ 0 z hz).1 y,
    fun i => ?_⟩
  have lB : l ∉ B := fun a => absurd (Finset.le_sup (f := id) a) (by simp only [id]; omega)
  obtain ⟨π', h', g', k', i', z', -, p'⟩ := baseChange_with_local_properties C Lc Pr m1 hK (h i) t hF' dj
    (sup_le (sup_le a1 a2) a3) a5 (fun g hg => ((hk i g).1 (Gal_anti (a8 i) hg)).2)
    (h𝓛 i l ι (Fin.forall_fin_two (p := fun i => l ∈ 𝓛 i) |>.2 ⟨l0', l1'⟩ i))
    (noZeta_large f0 lp (by omega)) (hB i l ι lB F' hF' (tower_le t)
      fun g hg => (dj g hg).imp fun _ a => ⟨a.1, Gal_anti a4 a.2⟩)
  have atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      W.unr π' P ∧ W.pd l (F' ⊔ E₀) P (W.r π' l ι) := fun P a b => by
    have u0 := hB' i P a (off_of_lt a lp b (by have := bb i; omega))
    exact ⟨(p' P a).1 u0, (p' P a).2 ((h i).fld ▸ Lc.fontaineLaffaille_potDiagonalisable _ (h i).pol l ι P a b
      ((h i).fld ▸ ((Ine_le_Dec P).trans (ls P a b)).trans (Gal_anti l0)) u0
      (by have := cc i; omega))⟩
  have lm : ∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → (l : Zb) ∉ P := fun P a x y => by
    have := prime_unique a.ne_top hm lp x y; omega
  obtain ⟨π₁, h₁, w₁, g₁, u₁, s₁, -⟩ := move (ι := ι) C Lc Pr m1 h' un
    (by omega) (fun P a b => (ls P a b).trans Gal_sup_le_right) z' atl i'
    (fun P => P.IsMaximal ∧ ¬ Off T P) T ∅
    (fun P ρ => ((m : Zb) ∈ P → W.sp l (F' ⊔ E₀) P ρ) ∧
      ((m : Zb) ∉ P → (l : Zb) ∉ P → ρ = fun _ => 1))
    (fun P a => a) (fun P a b => ⟨a, fun o => o l lT lp b⟩) (by simp) (by simp)
    (fun P a b => .inl ⟨a, fun o => b ((p' P a).1 (hB' i P a fun q d e f => o q ((mT q).2
      ⟨⟨((Finset.le_sup (f := id) d).trans (bb i)).trans (by omega), e⟩,
        fun z => b ((p' P a).1 ((hZ i q z).2.2.2.2 P a f))⟩) e f))⟩)
    (fun P hP => by
      obtain ⟨a, b⟩ := hP.resolve_right (by simp)
      have hd : AutomorphyLiftingStatement.loc (F' ⊔ E₀) P ≤ Gal L := fun g hg => sp P a b ⟨hg.1, Gal_sup_le_left hg.2⟩
      refine ⟨spE P a b, ?_⟩
      by_cases x : (l : Zb) ∈ P
      · obtain ⟨ρ, c, d, e⟩ := Lc.ord_lift l _ P h'.fd a x (hd.trans (Gal_anti a5))
        exact ⟨ρ, ⟨fun y => (lm P a y x).elim, fun _ y => (y x).elim⟩, c,
          .of_triv d fun g hg => k' g ⟨hg.2, hd hg⟩, fun _ => e⟩
      by_cases y : (m : Zb) ∈ P
      · obtain ⟨ρ, c, d, e⟩ := Lc.st_lift l _ P h'.fd a x (hd.trans (Gal_anti a5))
        exact ⟨ρ, ⟨fun _ => e, fun z => (z y).elim⟩, c,
          .of_triv d fun g hg => k' g ⟨hg.2, hd hg⟩, fun z => (x z).elim⟩
      · exact ⟨fun _ => 1, ⟨fun z => (y z).elim, fun _ _ => rfl⟩,
          ⟨fun _ _ _ _ => (mul_one _).symm, continuousOn_const⟩,
          .of_triv (fun _ _ => map_one _) fun g hg => k' g ⟨hg.2, hd hg⟩, fun z => (x z).elim⟩)
  refine ⟨π₁, ⟨h₁, w₁, fun P a b => ?_, fun P a b _ => ?_⟩, g'.trans g₁⟩
  · obtain ⟨P', ρ, c, d, e, f⟩ := s₁ P ⟨a, fun o => o m mT' hm b⟩
    have b' := d.symm.nat b
    exact C.st_same _ _ _ _ _ h₁ d
      (Lc.st_of_simB _ _ _ h₁ l ι P' ρ c.1 (lm P' c.1 b') (e.1 b') f)
  · by_cases x : (l : Zb) ∈ P
    · exact u₁ P a (.inl x)
    by_cases o : Off T P
    · exact u₁ P a (.inr fun P' d e => (d.resolve_right (by simp)).2 fun q y z w => o q y z (e.nat w))
    · obtain ⟨P', ρ, c, d, e, f⟩ := s₁ P ⟨a, o⟩
      have x' : (l : Zb) ∉ P' := fun z => x (d.nat z)
      rw [e.2 (fun z => b (d.nat z)) x'] at f
      exact C.unr_same _ _ _ _ _ h₁ d ((C.unramified_iff_galoisRep_unramified h₁ ι c.1 x').2 (H.triv l _ P' _ h₁.fd c.1 x' f))

end TensorProductLifting
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World

namespace TensorProductLifting
variable {m : ℕ} {W : World m} {J : ℕ} {Q : ℕ → ℕ} {F F' K E₀ : Fld}

theorem step4 (H : In W J Q) (hm : m.Prime) (h2 : m ≠ 2) (hK : TR K) (hFK : F ≤ K) (hF : F ≤ F')
    {S : Finset ℕ} (b : TensorProductLifting.Base m F' E₀ S) (π : Fin 2 → W.Cusp) (h : ∀ i, Mid W F' E₀ ∅ (π i))
    {X : Fld → Prop} (h93 : GoodnessAlongCongruences W J Q X) (hX : X (K ⊔ F' ⊔ E₀))
    (hg : W.Good K F' E₀ (π 1)) : W.Good K F' E₀ (π 0) := by
  classical
  obtain ⟨Kt, fK, hKt, nK⟩ := @exists_normal K hK.1
  obtain ⟨fE, cm⟩ := isCMField_sup_of_totallyReal_imaginaryQuadratic b.tr b.imaginaryQuadratic₂
  have := nf (F' ⊔ E₀)
  obtain ⟨C⟩ := adConjExists ↥(F' ⊔ E₀)
  obtain ⟨nS, hnS⟩ := sig_fin' hm
  obtain ⟨B, hB⟩ := exists_places (F' ⊔ E₀) (upTo nS) fun p a => (mem_upTo.1 a).2
  obtain ⟨V, V0, V1, V2⟩ := lemma61 H.classCheb _ C B
  obtain ⟨n₁, k1, k2, k3, k4, k5, k6, k7, k8⟩ : ∃ n, m + 1 ≤ n ∧
      (NumberField.discr ↥(F' ⊔ E₀)).natAbs ≤ n ∧ J ≤ n ∧ F.relfinrank Kt ≤ n ∧ 23 ^ m ^ 2 ≤ n ∧
      V.sup (fun w => (Ideal.absNorm w.asIdeal ^ m - 1) / (Ideal.absNorm w.asIdeal - 1)) ≤ n ∧
      V.sup (fun w => Ideal.absNorm w.asIdeal) ≤ n ∧ S.sup id ≤ n := by
    simp only [← max_le_iff]; exact ⟨_, le_rfl⟩
  obtain ⟨N₁, f₁, hN₁⟩ := H.hermite _ S m.factorial fE
  obtain ⟨t₁, q₁, w₁, θ₁, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, hπ⟩ :=
    step3 H hm h2 hK b ∅ (by simp) (by simp) π h f₁ n₁
  choose π' m' y' g' _ using hπ
  obtain ⟨N₂, f₂, hN₂⟩ := H.hermite _ (insert q₁ S) m.factorial fE
  obtain ⟨t₂, q₂, w₂, θ₂, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, hπ⟩ :=
    step3 H hm h2 hK b (∅ ∪ {w₁}) (by simpa using ⟨a6, a8, a9⟩) (by simp) π' m' f₂ (n₁ + t₁ + q₁)
  choose π'' m'' y'' g'' z'' using hπ
  have mm : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm.pos
  have c1 : t₁ < q₁ := by nlinarith
  have c2 : t₂ < q₂ := by nlinarith
  let D : Data := ⟨F', E₀, S, ![t₁, t₂], ![q₁, q₂], ![w₁, w₂], ![θ₁, θ₂]⟩
  have nS' : ∀ p, n₁ < p → p ∉ S := fun p a c =>
    absurd (Finset.le_sup (f := id) c) (by simp only [id]; omega)
  have ok : Ok m D := ⟨b, Fin.forall_fin_two.2 ⟨a1, b1⟩, Fin.forall_fin_two.2 ⟨a2, b2⟩,
    by simp [D]; omega, by simp [D]; omega, by simp [D, Fin.forall_fin_two]; omega,
    Fin.forall_fin_two.2 ⟨a6, b6⟩, Fin.forall_fin_two.2 ⟨a7, b7⟩, 
    Fin.forall_fin_two.2 ⟨nS' t₁ a3, nS' t₂ (by omega)⟩,
    Fin.forall_fin_two.2 ⟨nS' q₁ (by omega), nS' q₂ (by omega)⟩,
    Fin.forall_fin_two.2 ⟨a9, b9⟩, Fin.forall_fin_two.2 ⟨a11, b11⟩, Fin.forall_fin_two.2 ⟨a5, b5⟩,
    Fin.forall_fin_two.2 ⟨a12, b12⟩, Fin.forall_fin_two.2
      ⟨fun Ω x y z u => a10.trans (Gal_anti (hN₁ Ω x y z fun P c d =>
        u P c d (by simp))),
      fun Ω x y z u => b10.trans (Gal_anti (hN₂ Ω x y z fun P c d =>
        u P c (fun p x => d p (Finset.mem_insert_of_mem x)) fun _ e => d q₁ (by simp) a2 (e.nat a7)))⟩⟩
  have tn : ∀ i, n₁ < D.t i := Fin.forall_fin_two.2 ⟨a3, by simp [D]; omega⟩
  have qn : ∀ i, n₁ < D.q i := Fin.forall_fin_two.2 ⟨by simp [D]; omega, by simp [D]; omega⟩
  have inA : ∀ i, IsSteinbergOfGivenTypes W D (π'' i) := fun i => ⟨(m'' i).1, (m'' i).2.1, (m'' i).2.2.1,
    Fin.forall_fin_two.2 ⟨z'' i w₁ (by simp) q₁ t₁ θ₁ a1 a11 a12 (y' i), y'' i⟩,
    fun P x y z => (m'' i).2.2.2 P x y (by simpa using ⟨z 0, z 1⟩)⟩
  have := cor64 H hm h93 D F K Kt ok ⟨hF, hFK, hKt, hK, fK, IsGaloisOverRat₂.over nK (hFK.trans hKt),
    fun i => ⟨by have := tn i; omega, Fin.forall_fin_two (p := fun i => Q (D.t i) < D.q i) |>.2
      ⟨a4, b4⟩ i⟩⟩ hX C V V0
    (fun v hv => ⟨(V1 v hv).1, fun P x y => ⟨fun c => by
      obtain ⟨p, d, e⟩ := hnS _ x c
      exact (V1 v hv).2.1 ((hB v).2 ⟨p, d, y ▸ (nat_mem_under _ P p).2 e⟩), fun i c => by
      have e1 := (nat_mem_under _ P _).1 (show ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ↥(F' ⊔ E₀)) ∈ _ by
        rw [y]; exact Ideal.absNorm_mem v.asIdeal)
      have e2 := (int_mem (ok.qp i) x (c.nat (ok.qw i)) (Ideal.absNorm v.asIdeal)).1 (by simpa using e1)
      have e3 := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)) (Int.natCast_dvd_natCast.1 e2)
      have := Finset.le_sup (f := fun w : Pl ↥(F' ⊔ E₀) => Ideal.absNorm w.asIdeal) hv
      have := qn i; omega⟩⟩) V2
    (fun i => ⟨by have := tn i; omega, fun c => by
      have := Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero _)) (Int.natCast_dvd.1 c)
      have := tn i; simp only [D] at *; omega, fun w hw => by
      have := Finset.le_sup (f := fun w : Pl ↥(F' ⊔ E₀) =>
        (Ideal.absNorm w.asIdeal ^ m - 1) / (Ideal.absNorm w.asIdeal - 1)) hw
      have := tn i; simp only [D] at *; omega⟩) _ _ (inA 0) (inA 1) ((g'' 1).1 ((g' 1).1 hg))
  exact (g' 0).2 ((g'' 0).2 this)

theorem thmB_of_goodnessAlongCongruences (H : In W J Q) (hm : m.Prime) (h2 : m ≠ 2) (h93 : GoodnessAlongCongruences W J Q (NoZeta m)) :
    W.SelfDualTotallyRealBaseChange := by
  intro F K τ hFK hK hτ hirr
  have C := H.compat; have Lc := H.loc; have Pr := H.printed
  obtain ⟨E₀, hE, hZ⟩ := exists_Z H.cheb hK
  obtain ⟨π, hπ, hbc⟩ := exists_pi H hm h2 hτ hE
  refine descend H hm h2 hFK hK hτ hirr hπ hbc ?_
  have l0 : ∀ F : Fld, F ⊔ E₀ ≤ K ⊔ F ⊔ E₀ := fun _ => sup_le_sup_right le_sup_right _
  have f0 : ∀ F, TR F → FiniteDimensional ℚ ↥(K ⊔ F ⊔ E₀) := fun F h =>
    fd_sup (fd_sup hK.1 h.1) hE.fd
  obtain ⟨M, π₀, fM, -, dM, h₀, w₀, s₀⟩ := Pr.seed F E₀ _ hτ.1 hE (f0 F hτ.1) (l0 F)
  have fN := fd_sup (f0 F hτ.1) fM
  obtain ⟨nN, hnN⟩ := ram_bound fN
  obtain ⟨B₁, hB₁⟩ := C.unr_ae π hπ.pol
  obtain ⟨B₀, hB₀⟩ := C.unr_ae π₀ h₀.pol
  obtain ⟨p₀, p₁, z0, z1, z2, z3, z4, z5, z6⟩ := hZ (m ^ 2 + 2 + nN + B₁.sup id + B₀.sup id)
  have zz : ∀ p ∈ ({p₀, p₁} : Finset ℕ), p.Prime ∧ m ^ 2 + 2 + nN + B₁.sup id + B₀.sup id < p ∧
      Spl p (K ⊔ F ⊔ E₀) := by
    rw [sup_eq_left.2 hFK]; simpa using ⟨⟨z0, z2, z5⟩, z1, by omega, z6⟩
  obtain ⟨B, hB⟩ := hirr
  have zok : ∀ {σ B₂}, B₂.sup id ≤ B₁.sup id + B₀.sup id →
      (∀ P : Ideal Zb, P.IsMaximal → Off B₂ P → W.unr σ P) →
      W.ZOk {p₀, p₁} K F E₀ (K ⊔ F ⊔ E₀ ⊔ M) σ := fun e u p a => by
    obtain ⟨x, y, z⟩ := zz p a
    exact ⟨x, by omega, z, hnN p x (by omega), fun P b c => u P b (off_of_lt b x c (by omega))⟩
  obtain ⟨F', S, le2, b, Z₂, hs⟩ := step1 H hm hK ![π, π₀] (Fin.forall_fin_two.2 ⟨hπ, h₀⟩) fN
    (Z := {p₀, p₁}) (Fin.forall_fin_two.2 ⟨zok (by omega) hB₁, zok (by omega) hB₀⟩)
    ⟨B, Fin.forall_fin_two.2 ⟨fun l _ ι a F' x y _ =>
      (H.l12 F τ l ι _ hτ (hB l ι a) (f0 F' x) (y.trans (le_sup_right.trans le_sup_left))).iso
        ((Pr.baseChange_galoisRep F E₀ τ π hτ hπ hbc l ι).mono (Gal_anti ((sup_le_sup_right y _).trans (l0 F')))),
      fun l _ ι _ F' x y z => (s₀ l ι).1 _ (f0 F' x) ((sup_le_sup_right y _).trans (l0 F'))
        (dM.seed z)⟩⟩
  choose π' m' g' using hs
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota 2
  exact (g' 0).2 (step4 H hm h2 hK hFK le2 b π' m' h93
    (zCond_of_split_primes z0 z1 z3 z4 (Z₂ _ (by simp)) (Z₂ _ (by simp)) m hm h2)
    ((g' 1).1 ⟨2, inferInstance, ι, (s₀ 2 ι).2 (K ⊔ F) (hK.sup hτ.1) le_sup_right dM⟩))

theorem chain : Chain := fun m W X J hm h2 nt tw P T O l12 hT =>
  have h3 : 3 ≤ m := by have := hm.two_le; omega
  have C := compat_baseWorld P.compat
  have H : In (W0 W) J (fun _ => 0) :=
    ⟨nt.cheb, nt.chebDen, nt.classCheb, nt.hermite, tw, O.ind, C, local_zero_of_liftingAssumptions hm.pos nt P O,
      citedInputs_baseWorld (inputs_of_liftingAssumptions P O), l12, l92 h3 (residualImageField_of_class C (residualImageClass_of_larsenPink h3 C O.p92)), O.p63, O.triv⟩
  (thmB_of_goodnessAlongCongruences (W := W0 W) H hm h2 (p93 (W := W0 W) H hm h2 hT T.tho12) : (W0 W).SelfDualTotallyRealBaseChange)

end TensorProductLifting
end
section
namespace TensorProductLifting
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison MaassForm

theorem literature_hypotheses_toModel {X : Model} (P : StandardTheorems X) (A : SelbergRamanujanHypotheses.Assembled X.toModel) : SelbergRamanujanHypotheses.CitedFacts X.toModel :=
  { P with
    A := fun K n lam v₀ h1 h2 h3 =>
      have p := P.A K n lam v₀ h1 h2 h3
      have ⟨g1, g2, g3, g4, g5, g6, g7⟩ := p.glob
      ⟨p.real, ⟨g1, g2, g3, g4, g5, g6, g7, EisensteinContinuation.N.inAdmL (by have := h1.two_le; omega)
        (WhittakerFunctionals.inSpecL_of _ g5) (A.A K n lam v₀ h1 h2 h3).bdd.2⟩, p.loc, p.fac⟩ }

theorem thmB_of_tensorProductTransfer (X : Model) (P : StandardTheorems X) (O : AssumedArguments X) (tw : Tower)
    (hT : ∀ m h h2, TransferViaTensorProduct (X.W9 m h h2)) : SymmetricPowerDeduction.SelfDualPrimeRankBaseChange X.W :=
  GaloisComparison.galoisComparisonImplication_holds X.W fun m hm h2 => ⟨X.W9 m hm h2, ⟨X.C9 m hm h2⟩,
    chain m _ (X.X m hm h2) (X.J m) hm h2 P.nt tw (P.nine m hm h2) (P.nineT m hm h2) (O.nine m hm h2)
      (GaloisComparison.lem12Nine X.W m _ hm h2 (X.C9 m hm h2) (GaloisComparison.galoisComparisonOfSerre_holds X.W P.gf P.serre)) (hT m hm h2)⟩

theorem final_of (X : Model) (P : StandardTheorems X) (A : SelbergRamanujanHypotheses.Assembled X.toModel) (O : AssumedArguments X)
    (tw : Tower) (hT : ∀ m h h2, TransferViaTensorProduct (X.W9 m h h2)) :
    (Selberg ∧ Ramanujan) ∧ SelbergMod ∧ RamanujanMod :=
  have P4 := literature_hypotheses_toModel P A
  have l11 := GaloisComparison.link11 X.W P.lf P.af O.l11
  have a := AutomorphicComparison.linkA X.W X.D (fun K n lam v₀ h1 h2 h3 => SelbergRamanujanHypotheses.inputsA (by have := h1.two_le; omega)
    (P4.A K n lam v₀ h1 h2 h3) (A.A K n lam v₀ h1 h2 h3)) P.lf P.af P.gf l11
  have H : SymmetricPowerDeduction.Hyp X.W := ⟨SymmetricPowerDeduction.main_FieldFacts, P.nt.brauer, P.lf, P.af, P.gf, a.2.1,
    thmB_of_tensorProductTransfer X P O tw hT, l11, GaloisComparison.galoisComparisonOfSerre_holds X.W P.gf P.serre, a.2.2.2⟩
  have h : Selberg ∧ Ramanujan :=
    ⟨selOf X.W X.D A.gl2.2.1 (realDictionaryOfVector_holds X.W X.D P.gl2.1 A.gl2.2.2) (SymmetricPowerDeduction.main_ramanujanSelbergRankTwo H),
      ramOf' A.gl2.1 P.gl2.2.1 (AutomorphicComparison.ramConc X.D P.gl2.2.2 (SymmetricPowerDeduction.main_C3 H))⟩
  ⟨h, selbergMod h.1, ramanujanMod h.2⟩

end TensorProductLifting
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
variable {m l : ℕ} [Fact l.Prime] {F E₀ : Fld} {W : World m} {X : Ext W} {J : ℕ}

open IsLocalRing in
theorem prop72_triv (h : TensorProductLifting.LiftingRingGeometryAwayFromEll W) (k : Fld) (P : Ideal Zb) (ρ ρ' : Rep m (Ol l))
    (a1 : FiniteDimensional ℚ k) (a2 : P.IsMaximal) (a3 : AutomorphyLiftingStatement.loc k P ≤ Gal (cyc l))
    (a4 : IsRep (AutomorphyLiftingStatement.loc k P) ρ) (a5 : IsRep (AutomorphyLiftingStatement.loc k P) ρ')
    (a6 : ∀ g ∈ AutomorphyLiftingStatement.loc k P, red ρ g = 1) (a7 : ∀ g ∈ AutomorphyLiftingStatement.loc k P, red ρ' g = 1)
    (a8 : Flag (AutomorphyLiftingStatement.loc k P) ρ 1) (a9 : Flag (AutomorphyLiftingStatement.loc k P) ρ' 1) (hl : (l : Zb) ∉ P) :
    W.simB l k P ρ ρ' := by
  obtain ⟨E, T, _, _, x₁, x₂, hE, hs⟩ := h l k P ρ ρ' a1 a2 hl a3 a4 a5 a6 a7 a8 a9
  refine hs (LiftingRingComputation.prop72Bar E (Ql l) T x₁ x₂ fun E' hE' => ?_)
  obtain ⟨O, _, _, _, j, ε, Z, _, _, S, _, π, f, z₁, z₂, -, -, b1, b2, b3, b4, b5, b6, b7, b8⟩ :=
    hE E' hE'
  obtain ⟨-, -, 𝔭, p1, p2, p3⟩ :=
    LiftingRingComputation.prop72 (AutomorphyLiftingStatement.loc k P) O m (l : O) ε Z S (RingHom.ker π) f b1 b2 b3 b4 b6
  exact ⟨𝔭.map π, Ideal.map_isPrime_of_surjective b5 p2, Ideal.map_le_iff_le_comap.2 (b7 ▸ p3 z₁),
    Ideal.map_le_iff_le_comap.2 (b8 ▸ p3 z₂)⟩

lemma exists_finite_extension_connects (O : LiftingAssumptions W X J) (hm : 1 ≤ m) {k : Fld} {P : Ideal Zb} (hk : FiniteDimensional ℚ k)
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {ρ : Fin 2 → Rep m (Ol l)}
    (r : ∀ i, IsRep (loc k P) (ρ i)) (s : ∀ i, W.sp l k P (ρ i)) (d : ∀ i, ∃ n : ℕ, 0 < n ∧
      ∀ g ∈ Gal k, ((gen (ρ i) g).val.det * eps l g ^ (∑ i : Fin m, i.val)) ^ n = 1) :
    ∃ k' : Fld, FiniteDimensional ℚ k' ∧ W.simB l k' P (ρ 0) (ρ 1) := by
  have : ∀ i, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ k', k ⊔ N ≤ k' →
      (∀ g ∈ loc k' P, red (ρ i) g = 1) ∧ Flag (loc k' P) (ρ i) 1 := fun i => by
    obtain ⟨χ, hχ, -⟩ := O.lemma71 l k P _ hk hP (r i) (s i)
    obtain ⟨n, hn, hd⟩ := d i
    obtain ⟨N₁, f₁, h₁⟩ := loc_ker (r i)
    obtain ⟨N₂, f₂, h₂⟩ := flag_ker hm (r i) hχ ⟨m * n, Nat.mul_pos hm hn, fun g hg => Units.ext (by
      have := hd g hg.2
      rw [hχ.det hg] at this
      simpa [pow_mul] using this)⟩
    refine ⟨N₁ ⊔ N₂, fd_sup f₁ f₂, fun k' h => ?_⟩
    have a := loc_mono (P := P) (le_sup_left.trans h)
    have b := fun g (hg : g ∈ loc k' P) => Gal_anti (le_sup_right.trans h) hg.2
    exact ⟨fun g hg => h₁ g (a hg) (Gal_sup_le_left (b g hg)),
      flag_one hχ a fun g hg => h₂ g (a hg) (Gal_sup_le_right (b g hg))⟩
  choose N f h using this
  have fk := fd_sup hk (fd_sup (fd_cyc (Fact.out : l.Prime).pos) (fd_sup (f 0) (f 1)))
  have a0 := h 0 (k ⊔ (cyc l ⊔ (N 0 ⊔ N 1))) (sup_le_sup_left (le_sup_left.trans le_sup_right) _)
  have a1 := h 1 (k ⊔ (cyc l ⊔ (N 0 ⊔ N 1))) (sup_le_sup_left (le_sup_right.trans le_sup_right) _)
  exact ⟨_, fk, TensorProductLifting.prop72_triv O.geom72 _ P _ _ fk hP
    (fun g hg => Gal_sup_le_left (Gal_sup_le_right hg.2)) ((r 0).mono (loc_mono le_sup_left))
    ((r 1).mono (loc_mono le_sup_left)) a0.1 a1.1 a0.2 a1.2 hl⟩

lemma IsCrystallineDiagonalizable.res (T : LiftingLiteratureInputs W X) {k k' : Fld} {P : Ideal Zb} {ρ : Rep m (Ol l)}
    (hk : FiniteDimensional ℚ k) (hk' : FiniteDimensional ℚ k') (h : loc k' P ≤ loc k P)
    (d : IsCrystallineDiagonalizable W l k P ρ) : IsCrystallineDiagonalizable W l k' P ρ := by
  obtain ⟨χ, a, b, c⟩ := d
  exact ⟨χ, a.mono h, T.cris_res l _ _ P _ hk hk' h b,
    T.sim_res l _ _ P _ _ _ _ hk hk' h (.refl _ _) (.refl _ _) c⟩

lemma IsPotentiallyCrystalline.mono (sc : Stable W.cris) {k k' : Fld} {P : Ideal Zb} {ρ : Rep m (Ol l)}
    (hk' : FiniteDimensional ℚ k') (d : IsPotentiallyCrystalline W l k P ρ) : IsPotentiallyCrystalline W l k' P ρ := by
  obtain ⟨N, -, b, c⟩ := d
  exact ⟨k' ⊔ N, le_sup_left, fd_sup hk' b,
    sc l _ _ P _ _ le_sup_right (fd_sup hk' b) (.refl _ _) c⟩

lemma diag_all (T : LiftingLiteratureInputs W X) (pd : PD W) (hF : TR F) (hE : ImaginaryQuadratic E₀) {ρ : Fin 2 → Rep m (Ol l)}
    (a : ∀ i, Adm F E₀ (ρ i)) (ir : ∀ i, Irr (Gal (F ⊔ E₀)) (red (ρ i)))
    (pc : ∀ i, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsPotentiallyCrystalline W l (F ⊔ E₀) P (ρ i)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ i, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      IsCrystallineDiagonalizable W l N P (ρ i) := by
  have fE := fd_sup hF.1 hE.fd
  obtain ⟨S, s1, -, s3⟩ := reps hF.1 (fun P => P.IsMaximal ∧ (l : Zb) ∈ P) {l}
    fun P ⟨a, b⟩ => ⟨a, fun o => o l (by simp) Fact.out b⟩
  choose! k _ k2 k3 using fun i (P : Ideal Zb) x y =>
    pd l _ P (ρ i) fE x y ((a i).1.mono loc_le) (pc i P x y)
  obtain ⟨N, f, n, b, c⟩ := big_normal S (fun P => k 0 P ⊔ k 1 P) (fun P x =>
    fd_sup (k2 0 P (s1 P x).1 (s1 P x).2) (k2 1 P (s1 P x).1 (s1 P x).2)) fE
  refine ⟨N, f, fun i P x y => ?_⟩
  obtain ⟨Q, q1, q2⟩ := s3 P ⟨x, y⟩
  obtain ⟨u, v⟩ := s1 Q q1
  have : k i Q ≤ N := (Fin.forall_fin_two (p := fun i => k i Q ≤ k 0 Q ⊔ k 1 Q) |>.2
    ⟨le_sup_left, le_sup_right⟩ i).trans (c Q q1)
  exact T.same_diag F E₀ N l Q P _ hF hE f n b (a i) (ir i) v q2
    ((k3 i Q u v).res T (k2 i Q u v) f (loc_mono this))

lemma types (C : W.GaloisRepCompatibility) {D : Data} (ok : Ok m D) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ i P, Same D.F (D.w i) P → ∃ θ, Tame P (D.t i) θ ∧ (∀ g ∈ Ine P ⊓ Gal N, θ g = 1) ∧
      ∀ π, IsSteinbergOfGivenTypes W D π → W.typ π P (D.q i) θ := by
  choose N f h using fun i => (ok.tame i).2.2.2
  obtain ⟨N', a, n, -, b⟩ := big_normal Finset.univ N (fun i _ => f i) (f 0)
  refine ⟨N', a, fun i P ⟨g, hg, e⟩ => ?_⟩
  subst e
  have k : ∀ x ∈ Ine (g • D.w i) ⊓ Gal N', D.θ i (g⁻¹ * x * g) = 1 := fun x hx =>
    h i _ ⟨mem_Ine_smul.1 hx.1, Gal_anti (b i (by simp)) (by simpa using n g⁻¹ x hx.2)⟩
  by_cases h0 : g ∈ Gal D.E₀
  · exact ⟨_, (ok.tame i).conj g, k,
      fun π a => (C.typeConjugate₂ _ _ _ _ _ _ g a.1 hg (a.2.2.2.1 i)).1 h0⟩
  · exact ⟨_, by simpa using ((ok.tame i).conj g).zpow (-1), fun x hx => by simp [k x hx],
      fun π a => (C.typeConjugate₂ _ _ _ _ _ _ g a.1 hg (a.2.2.2.1 i)).2 h0⟩

lemma lt_qq_of_splitAt_cyc {t : ℕ} (ht : t.Prime) (hF : FiniteDimensional ℚ F) {P : Ideal Zb} (hP : P.IsMaximal)
    (h : (t : Zb) ∉ P) (s : SplitAt P F (cyc t)) : t < qq F P := by
  have := Fact.mk ht
  have := nf F
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have a := modCyclotomicCharacter_frob hP h hφ
  rw [modCyclotomicCharacter_one (s ⟨frob_Dec hφ, hφ.1⟩)] at a
  have b := two_le_residueCard₄ hF hP
  have c : t ∣ qq F P - 1 := (Nat.modEq_iff_dvd' (by omega)).1
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa [qq] using a))
  have := Nat.le_of_dvd (by omega) c
  omega

theorem tensorProductTransferOfInputs_holds : TransferViaTensorProductOfInputs := by
  intro m W X J hm h2 nt hT hC hω hI hW hA Pb T O D K π π' l _ ι ok hK a a' hl bg ir e hg
  classical
  have lp : l.Prime := Fact.out
  have C := Pb.compat; have Lc := Pb.loc; have Pr := inputs_of_liftingAssumptions Pb O
  have hE := ok.base.imaginaryQuadratic₂
  have hF₀ := hK.sup ok.base.tr
  have f₀ := fd_sup hF₀.1 hE.fd
  have l0 : D.F ⊔ D.E₀ ≤ K ⊔ D.F ⊔ D.E₀ := sup_le_sup_right le_sup_right _
  have ar := (C.adm a.1 ι).mono (F' := K ⊔ D.F) le_sup_right
  have ar' := (C.adm a'.1 ι).mono (F' := K ⊔ D.F) le_sup_right
  refine ⟨l, inferInstance, ι, ?_⟩
  obtain ⟨Nt, ft, ty⟩ := types C ok
  obtain ⟨t, lt, tp⟩ := Nat.exists_infinite_primes (l + m + 1)
  obtain ⟨N₀, n0, -, k₀⟩ := exists_cut f₀ ar.1
  obtain ⟨F₁, t₁, tr₁, dj₁, sp₁, -, un₁, ra₁⟩ := hT (K ⊔ D.F) D.E₀ (D.E₀ ⊔ (Nt ⊔ cyc t)) N₀
    {l, m, D.q 0, D.q 1} ∅ hF₀ hE (fd_sup hE.fd (fd_sup ft (fd_cyc tp.pos))) n0
    (by simp [lp, hm, ok.qp]) (by simp)
  have le₁ := tower_le t₁
  have l1 : K ⊔ D.F ⊔ D.E₀ ≤ F₁ ⊔ D.E₀ := sup_le_sup_right le₁ _
  have f₁ := fd_sup tr₁.1 hE.fd
  have im₁ := img_eq le₁ dj₁ ar.1.1.red k₀
  have ir₁ := irr_img im₁ ir
  have ig₁ : Irr (Gal (F₁ ⊔ D.E₀)) (red (W.r π l ι)) := ir₁.mono inf_le_left
  have e₁ := e.mono (Gal_anti (l0.trans l1))
  have spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → SplitAt P F₁ (D.E₀ ⊔ (Nt ⊔ cyc t)) :=
    fun P x y => sp₁ P x fun o => o l (by simp) lp y
  have spm : ∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → SplitAt P F₁ (D.E₀ ⊔ (Nt ⊔ cyc t)) :=
    fun P x y => sp₁ P x fun o => o m (by simp) hm y
  have unr : ∀ π, IsSteinbergOfGivenTypes W D π → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (m : Zb) ∉ P →
      Unram (F₁ ⊔ D.E₀) P (gen (W.r π l ι)) := fun π a P x y z => by
    by_cases hv : ∃ i, Same D.F (D.w i) P
    · obtain ⟨i, hi⟩ := hv
      obtain ⟨θ, b, c, d⟩ := ty i P hi
      have u := TypeAt.unram (N := Nt) (a.1.fld ▸ (C.typeAwayFromL π a.1.pol l ι P _ _ θ x y (ok.tp i)
        (ok.ord i) b (a.1.fld ▸ hi.dec hE (ok.deg i))).1 (d π a)) fun g hg => by simp [pull, c g hg]
      refine fun g hg => u g ⟨hg.1, mem_Gal_sup.2 ⟨Gal_anti (l0.trans l1) hg.2,
        Gal_sup_le_left (Gal_sup_le_right (sp₁ P x (fun o => o (D.q i) ?_ (ok.qp i)
          (hi.nat (ok.qw i))) ⟨Ine_le_Dec P hg.1, Gal_sup_le_left hg.2⟩))⟩⟩
      fin_cases i <;> simp
    · push Not at hv
      exact ((C.unramified_iff_galoisRep_unramified a.1 ι x y).1 (a.2.2.2.2 P x z hv)).mono (l0.trans l1)
  have nlm : ∀ {P : Ideal Zb}, P.IsMaximal → (m : Zb) ∈ P → (l : Zb) ∉ P := fun x y z =>
    hl (prime_unique x.ne_top lp hm z y)
  have stb : ∀ π, IsSteinbergOfGivenTypes W D π → ∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P →
      W.sp l (D.F ⊔ D.E₀) P (W.r π l ι) := fun π a P x y =>
    C.sp a.1 ι x (a.2.2.1 P x y) fun _ => a.2.1
  obtain ⟨πL, hL, eL⟩ := (auto_tower Pr hE t₁ tr₁ ar' (irr_gen (ig₁.iso e₁))).1 (C.good_all a'.1 ι hg)
  have eO := e₁.trans (lattice hm.pos eL (ig₁.iso e₁)).red
  obtain ⟨n, hn⟩ := hm.odd_of_ne_two h2
  have n1 : (m - 1) / 2 = n := by omega
  have lr : ∀ j : Fin m, lam m j + lam m j.rev = 0 := fun j => by
    have := j.2
    simp only [lam, n1, Fin.val_rev, ← mul_add]
    rw [show ((m - (j.val + 1) : ℕ) : ℤ) = 2 * n - j.val by omega]; ring
  obtain ⟨π₁, h₁, w₁, c₁, s₁, u₁, p₁⟩ := O.w2 F₁ D.E₀ πL l ι (lam m) hL hl un₁
    (fun P x y => y.elim (fun y _ b => Gal_sup_le_left (spl P x y b)) fun y =>
      y.elim (fun y _ b => Gal_sup_le_left (spm P x y b)) (ra₁ P x))
    (fun P x y => le_of_lt (lt_trans (by omega) (lt_qq_of_splitAt_cyc tp tr₁.1 x
      (fun z => by have := prime_unique x.ne_top lp tp y z; omega)
      fun _ b => Gal_sup_le_right (Gal_sup_le_right (spl P x y b)))))
    ((C.w0 hL ι).2 fun P x y => Lc.stable_eta l _ _ P _ _ (l0.trans l1) f₁ (eL.mono loc_le)
      ((C.w0 a'.1 ι).1 a'.2.1 P x y))
    (fun P x y => Pr.sp_st πL hL.pol l ι P x (nlm x y) (hL.fld ▸ Lc.stable_special₂ l _ _ P _ _
      (l0.trans l1) f₁ (eL.mono loc_le) (stb π' a' P x y)))
    (fun P x y z => (C.unramified_iff_galoisRep_unramified hL ι x y).2 (eL.unram (unr π' a' P x y z))) (ig₁.iso eO)
    (fun i j h => by
      simp only [lam]
      exact mul_le_mul_of_nonneg_left (by have := Fin.le_def.1 h; omega) (by omega)) lr
  have sum0 : ∑ j, lam m j = 0 := by
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => lr j
    have y : ∑ j, lam m (Fin.rev j) = ∑ j, lam m j := Equiv.sum_comp Fin.revPerm (lam m)
    rw [Finset.sum_add_distrib, y, Finset.sum_const_zero] at this
    omega
  have e₂ := eO.trans c₁.symm
  have a₁ := ar.mono le₁
  have b₁ := C.adm h₁ ι
  obtain ⟨N₂, n2, dgN⟩ := diag_all T O.pd tr₁ hE (ρ := ![W.r π l ι, W.r π₁ l ι])
    (Fin.forall_fin_two.2 ⟨a₁, b₁⟩) (Fin.forall_fin_two.2 ⟨ig₁, ig₁.iso e₂⟩)
    (Fin.forall_fin_two.2 ⟨fun P x y => by
      refine IsPotentiallyCrystalline.mono Lc.stable_cris f₁ (k := D.F ⊔ D.E₀) ?_
      by_cases hv : ∃ i, Same D.F (D.w i) P
      · obtain ⟨i, hi⟩ := hv
        obtain ⟨θ, -, -, d⟩ := ty i P hi
        obtain ⟨s, hs⟩ := C.typeAtL l
        exact T.potentiallyCrystalline_of_type l _ _ _ _ _ a.1.fd (a.1.fld ▸ hs π a.1.pol ι P _ θ x y a.2.1 (d π a))
      · push Not at hv
        exact ⟨_, le_rfl, a.1.fd, (C.ueq a.1 ι x y).1 (a.2.2.2.2 P x (fun z => nlm x z y) hv)⟩, p₁⟩)
  obtain ⟨N₀', n0', -, k₀'⟩ := exists_cut f₁ a₁.1
  obtain ⟨F₂, t₂, tr₂, dj₂, sp₂, -⟩ := hT F₁ D.E₀ N₂ N₀' {l} ∅ tr₁ hE n2 n0' (by simp [lp]) (by simp)
  have le₂ := tower_le t₂
  have l2 : F₁ ⊔ D.E₀ ≤ F₂ ⊔ D.E₀ := sup_le_sup_right le₂ _
  have f₂ := fd_sup tr₂.1 hE.fd
  have im₂ := img_eq le₂ dj₂ a₁.1.1.red k₀'
  have ir₂ := irr_img im₂ ir₁
  have ig₂ : Irr (Gal (F₂ ⊔ D.E₀)) (red (W.r π l ι)) := ir₂.mono inf_le_left
  have e₃ := e₂.mono (Gal_anti l2)
  have l3 := l0.trans (l1.trans l2)
  refine (auto_tower Pr hE (t₁.trans t₂) tr₂ ar (irr_gen ig₂)).2 (core T Pr Lc.stable_cris nt.cheb
    hT hC hω hI hW hA hm h2 hl tr₂ hE (a₁.mono le₂) (b₁.mono le₂)
    ((auto_tower Pr hE t₂ tr₂ b₁ (irr_gen (ig₂.iso e₃))).1 ⟨π₁, h₁, .refl _ _⟩) e₃
    (by rw [im₂, im₁]; exact bg) ir₂ (fun P x y => ?_) (fun P x y => ?_) fun P x y z =>
      ⟨(unr π a P x y z).mono l2, ((C.unramified_iff_galoisRep_unramified h₁ ι x y).1 (u₁ P x y z)).mono l2⟩)
  · have s : loc (F₂ ⊔ D.E₀) P ≤ loc N₂ P := fun g hg =>
      ⟨hg.1, sp₂ P x (fun o => o l (by simp) lp y) ⟨hg.1, Gal_sup_le_left hg.2⟩⟩
    exact ⟨SplitAt.mono (fun _ b => Gal_sup_le_left (spl P x y b)) le₂, (dgN 0 P x y).res T n2 f₂ s,
      (dgN 1 P x y).res T n2 f₂ s, Lc.stable_eta l _ _ P _ _ l3 f₂ (.refl _ _)
        ((C.w0 a.1 ι).1 a.2.1 P x y), fun χ => T.hodge_tate_weights_eq F₁ D.E₀ π₁ _ l ι _ P χ h₁ w₁ l2 f₂ x y⟩
  · exact exists_finite_extension_connects O hm.pos f₁ x (nlm x y) (ρ := ![W.r π l ι, W.r π₁ l ι])
      (Fin.forall_fin_two.2 ⟨a₁.1.mono loc_le, b₁.1.mono loc_le⟩)
      (Fin.forall_fin_two.2 ⟨Lc.stable_special₂ l _ _ P _ _ (l0.trans l1) f₁ (.refl _ _) (stb π a P x y),
        C.sp h₁ ι x (s₁ P x y) fun z => (nlm x y z).elim⟩)
      (Fin.forall_fin_two.2 ⟨(C.det_fin _ _ _ a.1 a.2.1 l ι).imp fun _ h =>
        ⟨h.1, fun g hg => h.2 g (Gal_anti (l0.trans l1) hg)⟩, T.wl_det _ _ _ _ h₁ w₁ sum0 l ι⟩)
end TensorProductLifting
end
section

open scoped NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TensorProductLifting

lemma gens (hC : Chebotarev) {F N₀ : Fld} (hF : FiniteDimensional ℚ F) (hN : FiniteDimensional ℚ N₀)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) : ∃ Y : Finset ℕ, (∀ p ∈ Y, p.Prime ∧ p ∉ B) ∧
      ∀ F', (∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ Y, (p : Zb) ∈ P → SplitAt P F F') →
        LinearlyDisjointFromGalois F F' N₀ := by
  classical
  obtain ⟨L, fL, hL, nL⟩ := @exists_normal (F ⊔ N₀) (fd_sup hF hN)
  have : (Gal L).Normal := ⟨fun x hx g => nL g x hx⟩
  have : Finite (G ⧸ Gal L) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal L)
  have := Fintype.ofFinite (G ⧸ Gal L)
  have key : ∀ c : G ⧸ Gal L, ∃ (Q : Ideal Zb) (φ : G), Q.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ Q) ∧
      IsFrob F Q φ ∧ (c.out ∈ Gal F → φ⁻¹ * c.out ∈ Gal L) := fun c => by
    by_cases h : c.out ∈ Gal F
    · obtain ⟨Q, a, b, -, φ, d, e⟩ := hC F L fL (IsGaloisOverRat₂.over nL (le_sup_left.trans hL)) _ h B hB
      exact ⟨Q, φ, a, b, d, fun _ => e⟩
    · obtain ⟨Q, a, b, -, φ, d, -⟩ := hC F L fL (IsGaloisOverRat₂.over nL (le_sup_left.trans hL)) 1 (one_mem _) B hB
      exact ⟨Q, φ, a, b, d, fun x => (h x).elim⟩
  choose Q φ hQ hQB hφ hφg using key
  choose y hy hyQ using fun c => @exists_prime_under (Q c) (hQ c)
  refine ⟨Finset.univ.image y, fun p hp => ?_, fun F' h g hg => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨hy c, fun h => hQB c _ h (hyQ c)⟩
  · let c : G ⧸ Gal L := g
    have := hQ c
    have := nf F
    have h2 : (c.out : G)⁻¹ * g ∈ Gal L := QuotientGroup.eq.1 c.out_eq'
    have h3 : c.out ∈ Gal F := by
      simpa using mul_mem hg (inv_mem (Gal_anti (le_sup_left.trans hL) h2))
    refine ⟨φ c, h (Q c) (hQ c) (y c) (by simp) (hyQ c) ⟨frob_Dec (hφ c), (hφ c).1⟩, ?_⟩
    exact Gal_anti (le_sup_right.trans hL) (by simpa [mul_assoc] using mul_mem (hφg c h3) h2)

lemma not_off {B : Finset ℕ} {P : Ideal Zb} : ¬ Off B P ↔ ∃ p ∈ B, p.Prime ∧ (p : Zb) ∈ P := by
  simp [Off]

theorem existsAuxiliaryExtension_of_chebotarev_poitouTate (hC : Chebotarev) (hPT : PoitouTate) : ExistsAuxiliaryExtension := by
  classical
  intro F E₀ N₀ B hF hE hN hB h2 hr hs
  have := hF.1; have := hE.fd
  obtain ⟨n, hn⟩ := ram_bound hF.1
  obtain ⟨Y, hY, hd⟩ := gens hC hF.1 hN (upTo n) fun p a => (mem_upTo.1 a).2
  obtain ⟨F', s, t, a1, a2, a3⟩ := step hC (criterion_of_PT hPT) (F := ⊥) (k := F) (L := E₀)
    (IsGaloisOverRat₂.over hE.nml bot_le) bot_le hF.2 (B ∪ Y) (upTo n \ B)
    (fun p a => (Finset.mem_union.1 a).elim (hB p) fun b => (hY p b).1)
    (fun p a => (mem_upTo.1 (Finset.mem_sdiff.1 a).1).2)
    (Finset.disjoint_left.2 fun p a b => (Finset.mem_union.1 a).elim (Finset.mem_sdiff.1 b).2
      fun c => (hY p c).2 (Finset.mem_sdiff.1 b).1) (r := 2) (Finset.mem_union_left _ h2)
    (fun p a => by_contra fun c =>
      (Finset.mem_sdiff.1 a).2 (hr p (mem_upTo.1 (Finset.mem_sdiff.1 a).1).2 c))
  refine ⟨F', s, ⟨s.2.1, t⟩, hd F' fun P a p b => a1 P a p (Finset.mem_union_right _ b),
    fun P a b => ?_, fun P a b => ?_⟩
  · obtain ⟨p, x, -, y⟩ := not_off.1 b
    exact a1 P a p (Finset.mem_union_left _ x) y
  · rcases a2 P a with c | c
    · obtain ⟨p, pp, pP⟩ := exists_prime_under P
      by_cases x : p ∈ B
      · exact (hs P a (not_off.2 ⟨p, x, pp, pP⟩)).mono s.1
      · have y : p ≤ n := by_contra fun z =>
          b fun g hg => c ⟨hg, hn p pp (by omega) P a pP hg⟩
        intro g hg
        simpa using a3 P a p (Finset.mem_sdiff.2 ⟨mem_upTo.2 ⟨y, pp⟩, x⟩) pP 1 (fun g _ => by
          by_cases e : g ∈ Gal E₀
          · exact pow_mem e _
          · simpa [pow_two] using inv_mul_mem_gal_of_imaginaryQuadratic hE (a := g⁻¹) (by simpa using e) e) g hg
    · exact c.mono s.1

lemma exists_fields_with_prescribed_splitting (hA : ExtensionWithPrescribedCompletions) {F L : Fld} (hF : TR F) (hfd : FiniteDimensional ℚ L) (hL : GalOver F L)
    (S B : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hBS : ∀ p ∈ B, p.Prime ∧ p ∉ S) :
    ∃ E, SolStep F E ∧ TR E ∧
      (∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ B, (p : Zb) ∈ P → SplitAt P F E) ∧
      ∀ P : Ideal Zb, P.IsMaximal → ∀ p ∈ S, (p : Zb) ∈ P → SplitAt P E L := by
  classical
  have := hF.1
  have := nf F
  have hSB : ∀ p ∈ S ∪ B, p.Prime := fun p hp =>
    (Finset.mem_union.1 hp).elim (hS p) (fun h => (hBS p h).1)
  obtain ⟨T, hT⟩ := exists_places F (S ∪ B) hSB
  obtain ⟨E, hE, hEr, hEl⟩ := hA F hF.2 T (fun v => if ∃ p ∈ S, (p : 𝓞 F) ∈ v.asIdeal then L else F)
    (fun v _ => by
      by_cases h : ∃ p ∈ S, (p : 𝓞 F) ∈ v.asIdeal
      · rw [if_pos h]; exact ⟨hfd, hL⟩
      · rw [if_neg h]
        exact ⟨inferInstance, le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩)
  refine ⟨E, hE, ⟨hE.2.1, hEr⟩, fun P hP p hp h g hg => ?_, fun P hP p hp h g hg => ?_⟩
  · have := hEl (placeUnderMaximalIdeal₃ F P) ((hT _).2 ⟨p, Finset.mem_union_right _ hp, (nat_mem_under F P p).2 h⟩)
      P hP rfl
    rw [if_neg (fun ⟨q, hq, h'⟩ => (hBS p hp).2 (prime_unique hP.ne_top (hS q hq) (hBS p hp).1
      ((nat_mem_under F P q).1 h') h ▸ hq))] at this
    exact (this.ge hg).2
  · have := hEl (placeUnderMaximalIdeal₃ F P) ((hT _).2 ⟨p, Finset.mem_union_left _ hp, (nat_mem_under F P p).2 h⟩)
      P hP rfl
    rw [if_pos ⟨p, hp, (nat_mem_under F P p).2 h⟩] at this
    exact (this.le hg).2

theorem tower (hC : Chebotarev) (hA : ExtensionWithPrescribedCompletions) (hPT : PoitouTate) : Tower := by
  classical
  intro F E₀ N N₀ B Z hF hE hN hN₀ hB hZ
  obtain ⟨n, hn⟩ := ram_bound hE.fd
  obtain ⟨L, fL, hL, nL⟩ := @exists_normal (F ⊔ E₀ ⊔ N) (fd_sup (fd_sup hF.1 hE.fd) hN)
  simp only [sup_le_iff] at hL
  set S := (B ∪ upTo (n + 2)) \ Z with hS
  have mS : ∀ p, p ∈ S ↔ (p ∈ B ∨ p ≤ n + 2 ∧ p.Prime) ∧ p ∉ Z := fun p => by
    rw [hS, Finset.mem_sdiff, Finset.mem_union, mem_upTo]
  have pS : ∀ p ∈ S, p.Prime := fun p a => ((mS p).1 a).1.elim (hB p) And.right
  obtain ⟨Y, hY, hd⟩ := gens hC hF.1 hN₀ S pS
  obtain ⟨E, s, tE, b1, b2⟩ := exists_fields_with_prescribed_splitting hA hF fL (IsGaloisOverRat₂.over nL hL.1.1) S (Z ∪ Y) pS fun p a =>
    (Finset.mem_union.1 a).elim (fun b => ⟨(hZ p b).1, fun c => ((mS p).1 c).2 b⟩) (hY p)
  have sm : ∀ p : ℕ, p.Prime → p ≤ n + 2 → p ∈ S ∪ Z := fun p a b => by
    by_cases c : p ∈ Z
    · exact Finset.mem_union_right _ c
    · exact Finset.mem_union_left _ ((mS p).2 ⟨.inr ⟨b, a⟩, c⟩)
  have sp : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off (S ∪ Z) P → SplitAt P E E₀ := fun P a b => by
    obtain ⟨p, x, -, y⟩ := not_off.1 b
    rcases Finset.mem_union.1 x with x | x
    · exact fun g hg => Gal_anti hL.1.2 (b2 P a p x y hg)
    · exact fun g hg => (hZ p x).2.2 P a y hg.1
  obtain ⟨F', s', t', d', c1, c2⟩ := existsAuxiliaryExtension_of_chebotarev_poitouTate hC hPT E E₀ N₀ (S ∪ Z) tE hE hN₀
    (fun p a => (Finset.mem_union.1 a).elim (pS p) fun b => (hZ p b).1)
    (sm 2 Nat.prime_two (by omega))
    (fun p a b => sm p a (by_contra fun c => b (hn p a (by omega)))) sp
  refine ⟨F', (Relation.ReflTransGen.single s).tail s', t',
    (hd E fun P a p b => b1 P a p (Finset.mem_union_right _ b)).trans d', fun P a b => ?_,
    fun P a b g hg => ?_, fun P a g hg => ?_, c2⟩
  · obtain ⟨p, x, -, y⟩ := not_off.1 b
    exact fun g hg => Gal_anti hL.2 ((b2 P a p ((mS p).2 ⟨.inl x, fun c => (hZ p c).2.1 x⟩) y).mono
      s'.1 hg)
  · obtain ⟨p, x, z, y⟩ := not_off.1 b
    exact c1 P a (not_off.2 ⟨p, Finset.mem_union_right _ x, z, y⟩)
      ⟨hg.1, b1 P a p (Finset.mem_union_left _ x) y hg⟩
  · obtain ⟨p, pp, pP⟩ := exists_prime_under P
    by_cases c : p ≤ n + 2
    · exact sp P a (not_off.2 ⟨p, sm p pp c, pp, pP⟩) ⟨Ine_le_Dec P hg.1, Gal_anti s'.1 hg.2⟩
    · exact hn p pp (by omega) P a pP hg.1

end TensorProductLifting
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting.WeightTwoEigenformLifting
variable {m l : ℕ} [Fact l.Prime]

theorem deligne_serre {R : Type} [CommRing R] [Algebra (Ol l) R] [Algebra.IsIntegral (Ol l) R]
    (tf : ∀ (c : Ol l) (t : R), c ≠ 0 → c • t = 0 → t = 0) (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ ψ : R →ₐ[Ol l] Ql l, ∀ t ∈ I, ∃ c : Ol l, ψ t = c ∧ IsLocalRing.residue (Ol l) c = 0 := by
  obtain ⟨n, hn, hIn⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨p, hp, hpn⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := n) bot_le
  have pp : p.IsPrime := hp.1.1
  have inj : Function.Injective (algebraMap (Ol l) (R ⧸ p)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra c0
    refine Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp)
      (show algebraMap (Ol l) R c ∈ p from Ideal.Quotient.eq_zero_iff_mem.1 hc) ?_
    exact mem_nonZeroDivisors_iff_left.2 fun t ht => tf c t c0 (by rwa [Algebra.smul_def])
  have : FaithfulSMul (Ol l) (R ⧸ p) := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  let φ : (R ⧸ p) →ₐ[Ol l] Ql l := IsAlgClosed.lift
  have φi : RingHom.ker φ = ⊥ := Ideal.eq_bot_of_comap_eq_bot (R := Ol l) (eq_bot_iff.2 fun c hc => by
    have : φ (algebraMap _ _ c) = 0 := hc
    rw [φ.commutes] at this
    exact Subtype.ext this)
  refine ⟨φ.comp (Ideal.Quotient.mkₐ _ p), fun t ht => ?_⟩
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1
    ((Algebra.IsIntegral.isIntegral (R := Ol l) t).map (φ.comp (Ideal.Quotient.mkₐ _ p)))
  refine ⟨c, hc.symm, (IsLocalRing.residue_eq_zero_iff _).2 fun u => hn.ne_top ?_⟩
  have : Ideal.Quotient.mk p (t - algebraMap _ _ c) ∈ RingHom.ker φ := by
    show φ.comp (Ideal.Quotient.mkₐ _ p) (t - algebraMap _ _ c) = 0
    rw [map_sub, AlgHom.commutes, hc, sub_self]
  rw [φi, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
  exact n.eq_top_of_isUnit_mem (by simpa using n.sub_mem (hIn ht) (hpn this)) (u.map (algebraMap _ R))

lemma res_l : IsLocalRing.residue (Ol l) (l : Ol l) = 0 := by
  apply res_zero
  have : ((l : Ol l) : Ql l) = algebraMap ℚ_[l] (Ql l) l := by simp
  rw [this, norm_algebraMap']
  exact Padic.norm_p_lt_one

lemma unit_of {c : Ol l} (hc : IsLocalRing.residue _ c ≠ 0) (z : Matrix (Fin m) (Fin m) (Ol l)) :
    IsUnit (c • (1 : Matrix (Fin m) (Fin m) (Ol l)) + (l : Ol l) • z) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
  have : (IsLocalRing.residue (Ol l)).mapMatrix (c • 1 + (l : Ol l) • z) =
      IsLocalRing.residue _ c • (1 : Matrix (Fin m) (Fin m) (kl l)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul, res_l, Matrix.one_apply]
    split_ifs <;> simp
  rw [this]; simp [hc]

lemma pow_form (x : Matrix (Fin m) (Fin m) (Ol l)) (i : ℕ) : ∃ y, (1 + (2 * l : Ol l) • x) ^ i =
    1 + (2 * l * i : Ol l) • x + (l * l : Ol l) • y := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨y, h⟩ := ih
    refine ⟨y + (4 * i : Ol l) • (x * x) + (2 * l : Ol l) • (y * x), ?_⟩
    rw [pow_succ, h]
    simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
    push_cast; module

lemma no_prime (x : Matrix (Fin m) (Fin m) (Ol l)) {p : ℕ} (hp : p.Prime)
    (h : (1 + (2 * l : Ol l) • x) ^ p = 1) : (2 * l : Ol l) • x = 0 := by
  have s : ∀ n : ℕ, ∃ y, ∑ i ∈ Finset.range n, (1 + (2 * l : Ol l) • x) ^ i =
      (n : Ol l) • 1 + (l * (n * (n - 1)) : Ol l) • x + (l * l : Ol l) • y := fun n => by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨y, a⟩ := ih
      obtain ⟨z, b⟩ := pow_form x n
      refine ⟨y + z, ?_⟩
      rw [Finset.sum_range_succ, a, b]; push_cast; module
  obtain ⟨y, a⟩ := s p
  have g := geom_sum_mul (1 + (2 * l : Ol l) • x) p
  rw [h, sub_self, add_sub_cancel_left, a] at g
  by_cases e : p = l
  · subst e
    have u := unit_of (c := (1 : Ol p)) (by simp) (((p : Ol p) - 1) • x + y)
    have : (p : Ol p) • (((1 : Ol p) • 1 + (p : Ol p) • (((p : Ol p) - 1) • x + y)) *
        ((2 * p : Ol p) • x)) = 0 := by
      rw [← smul_mul_assoc, ← g]; congr 1; module
    have p0 : (p : Ol p) ≠ 0 := fun c => hp.ne_zero (by
      have : ((p : Ol p) : Ql p) = 0 := by rw [c]; rfl
      simpa using this)
    exact (u.mul_right_eq_zero).1 ((smul_eq_zero.1 this).resolve_left p0)
  · have : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simp)
    have u := unit_of (c := (p : Ol l)) (by
      rw [map_natCast, Ne, CharP.cast_eq_zero_iff (kl l) l,
        Nat.prime_dvd_prime_iff_eq Fact.out hp]; exact fun c => e c.symm)
      (((p : Ol l) * (p - 1)) • x + (l : Ol l) • y)
    refine (u.mul_right_eq_zero).1 ?_
    rw [← g]; congr 1; module

theorem stab_triv {A B : Type} [Group A] [Group B] (D : DefiniteUnitaryFormData m l A B) (x y : A × B) (h1 : y.1 ∈ D.U)
    (h2 : y.2 ∈ D.K) (h3 : x * y * x⁻¹ ∈ D.Δ) : y = 1 := by
  have cj : ∀ n : ℕ, x * y ^ n * x⁻¹ ∈ D.Δ := fun n => by rw [← conj_pow]; exact pow_mem h3 n
  have fo : IsOfFinOrder y := finite_powers.1 ((D.fin_stab x).subset (by
    rintro _ ⟨n, rfl⟩; exact ⟨pow_mem h1 n, pow_mem h2 n, cj n⟩))
  by_contra y1
  have o1 : orderOf y ≠ 1 := by simpa using y1
  have pp := Nat.minFac_prime o1
  obtain ⟨n, hn⟩ := Nat.minFac_dvd (orderOf y)
  have n0 : n ≠ 0 := fun c => fo.orderOf_pos.ne' (by rw [hn, c, mul_zero])
  obtain ⟨z, hz⟩ := D.small (y ^ n).2 (pow_mem h2 n)
  have a : (y ^ n) ^ (orderOf y).minFac = 1 := by rw [← pow_mul, mul_comm, ← hn, pow_orderOf_eq_one]
  have inj : Function.Injective ((algebraMap (Ol l) (Ql l)).mapMatrix (m := Fin m)) :=
    Matrix.map_injective Subtype.val_injective
  have b := no_prime z pp (inj (by
    rw [map_pow, map_one, RingHom.mapMatrix_apply, ← hz, ← Units.val_pow_eq_pow_val, ← map_pow,
      ← Prod.pow_snd, a]; simp))
  have c : D.e (y ^ n).2 = 1 := Units.ext (by
    rw [hz, b, add_zero]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have d := D.e_inj _ (cj n) (by simp only [Prod.snd_mul, map_mul, c]; simp)
  have e : y ^ n = 1 := by simpa [mul_inv_eq_one] using d
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero n0) (orderOf_dvd_of_pow_eq_one e)
  have := pp.two_le
  have := Nat.pos_of_ne_zero n0
  nlinarith

theorem irr_of_trace {A : Type} [Field A] [IsAlgClosed A] {H : Subgroup G} {r r' : Rep m A}
    (hm : 0 < m) (hr : IsHom H r) (hr' : IsHom H r') (h : Irr H r)
    (e : ∀ g ∈ H, (r g).val.trace = (r' g).val.trace) : Irr H r' := by
  classical
  let f : MonoidAlgebra A H →ₐ[A] Matrix (Fin m) (Fin m) A := MonoidAlgebra.lift A _ H
    ⟨⟨fun g => (r g).val, by simp [hr.one]⟩, fun a b => by simp [hr _ a.2 _ b.2]⟩
  let f' : MonoidAlgebra A H →ₐ[A] Matrix (Fin m) (Fin m) A := MonoidAlgebra.lift A _ H
    ⟨⟨fun g => (r' g).val, by simp [hr'.one]⟩, fun a b => by simp [hr' _ a.2 _ b.2]⟩
  have hf : ∀ g : H, f (MonoidAlgebra.of A H g) = (r g).val := fun g => by simp [f]
  have hf' : ∀ g : H, f' (MonoidAlgebra.of A H g) = (r' g).val := fun g => by simp [f']
  have sj : Function.Surjective f := fun X => by
    have : Submodule.span A ((fun g => (r g).val) '' H) ≤ LinearMap.range f.toLinearMap :=
      Submodule.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, hf ⟨g, hg⟩⟩)
    exact this (burnside hm hr h ▸ Submodule.mem_top)
  have tr : ∀ a, (f a).trace = (f' a).trace := fun a => by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [hf, hf', e g g.2]
    | add a b ha hb => simp [ha, hb]
    | smul c a ha => simp [ha]
  have kr : LinearMap.ker f'.toLinearMap.rangeRestrict ≤ LinearMap.ker f.toLinearMap := fun a ha => by
    have ha : f' a = 0 := by simpa using ha
    show f a = 0
    ext i j
    obtain ⟨b, hb⟩ := sj (Matrix.single j i 1)
    have := tr (a * b)
    rw [map_mul, map_mul, ha, hb] at this
    simpa [Matrix.trace_mul_single] using this
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f'.toLinearMap.rangeRestrict
    f'.toLinearMap.range_rangeRestrict
  have top : LinearMap.range f'.toLinearMap = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_surjective
      (f := f.toLinearMap ∘ₗ s) fun X => ?_)
    obtain ⟨a, rfl⟩ := sj X
    refine ⟨f'.toLinearMap.rangeRestrict a, ?_⟩
    have : s (f'.toLinearMap.rangeRestrict a) - a ∈ LinearMap.ker f'.toLinearMap.rangeRestrict := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact LinearMap.congr_fun hs _
    have := kr this
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  intro V hV
  have st : ∀ a, ∀ v ∈ V, f' a *ᵥ v ∈ V := fun a => by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [hf']; exact hV g g.2
    | add a b ha hb => intro v hv; rw [map_add, Matrix.add_mulVec]; exact add_mem (ha v hv) (hb v hv)
    | smul c a ha => intro v hv; rw [map_smul, Matrix.smul_mulVec]; exact V.smul_mem c (ha v hv)
  refine or_iff_not_imp_left.2 fun c => eq_top_iff.2 fun w _ => ?_
  obtain ⟨v, v1, v2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot c
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v2
  have hi : v i ≠ 0 := hi
  obtain ⟨a, ha⟩ : Matrix.of (fun j k => if k = i then w j * (v i)⁻¹ else 0) ∈
    LinearMap.range f'.toLinearMap := top ▸ Submodule.mem_top
  have := st a v v1
  rw [show f' a = _ from ha] at this
  convert this using 1
  ext j; simp [Matrix.mulVec, dotProduct, hi]

lemma not_irreducible_diagonalRep {A : Type} [Field A] {H : Subgroup G} (hm : 2 ≤ m) (χ : Fin m → G → Aˣ) :
    ¬ Irr H (dg χ) := fun h => by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have ij : j ≠ i := by simp [i, j]
  rcases h (LinearMap.ker (LinearMap.proj i)) (fun g _ v hv => by
    have : v i = 0 := hv
    simp [diagonalCharacters_val₂, Matrix.mulVec_diagonal, this]) with e | e
  · have : (Pi.single j 1 : Fin m → A) ∈ LinearMap.ker (LinearMap.proj (R := A) i) := by
      simp [Pi.single_eq_of_ne ij.symm]
    rw [e, Submodule.mem_bot] at this
    simpa using congrFun this j
  · have : (Pi.single i 1 : Fin m → A) ∈ LinearMap.ker (LinearMap.proj (R := A) i) :=
      e ▸ Submodule.mem_top
    simp at this
end TensorProductLifting.WeightTwoEigenformLifting
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting.WeightTwoEigenformLifting
variable {m l : ℕ} [Fact l.Prime] {A B : Type} [Group A] [Group B] (D : DefiniteUnitaryFormData m l A B)

def sd : Setoid (A × B) where
  r x x' := ∃ γ ∈ D.Δ, ∃ u ∈ D.U, ∃ k ∈ D.K, x = γ * x' * (u, k)
  iseqv := ⟨fun x => ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by simp [Prod.mk_one_one]⟩,
    fun ⟨γ, a, u, b, k, c, e⟩ => ⟨γ⁻¹, inv_mem a, u⁻¹, inv_mem b, k⁻¹, inv_mem c, by
      rw [e, ← Prod.inv_mk]; group⟩,
    fun ⟨γ, a, u, b, k, c, e⟩ ⟨γ', a', u', b', k', c', e'⟩ => ⟨γ * γ', mul_mem a a', u' * u,
      mul_mem b' b, k' * k, mul_mem c' c, by rw [e, e', ← Prod.mk_mul_mk]; group⟩⟩

lemma fin_q : Finite (Quotient (sd D)) := by
  obtain ⟨X, hX⟩ := D.fin_cosets
  refine Finite.of_surjective (fun a : X => Quotient.mk (sd D) a.1) fun q => ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨γ, a, b, c, u, d, k, e, f⟩ := hX x
  exact ⟨⟨b, c⟩, (Quotient.sound (s := sd D) ⟨γ, a, u, d, k, e, f⟩).symm⟩

lemma dec (x : A × B) : ∃ γ ∈ D.Δ, ∃ u ∈ D.U, ∃ k : D.K,
    x = γ * (Quotient.mk (sd D) x).out * (u, (k : B)) := by
  obtain ⟨γ, a, u, b, k, c, e⟩ := (sd D).symm (Quotient.mk_out (s := sd D) x)
  exact ⟨γ, a, u, b, ⟨k, c⟩, e⟩

lemma uniq {r γ γ' : A × B} {u u' : A} {k k' : D.K} (a : γ ∈ D.Δ) (a' : γ' ∈ D.Δ) (b : u ∈ D.U)
    (b' : u' ∈ D.U) (e : γ * r * (u, (k : B)) = γ' * r * (u', (k' : B))) : k = k' := by
  have := stab_triv D r ((u, (k : B)) * (u', (k' : B))⁻¹) (mul_mem b (inv_mem b'))
    (mul_mem k.2 (inv_mem k'.2)) (by
      have : r * ((u, (k : B)) * (u', (k' : B))⁻¹) * r⁻¹ = γ⁻¹ * (γ * r * (u, (k : B))) *
        (u', (k' : B))⁻¹ * r⁻¹ := by group
      rw [this, e]
      simpa [mul_assoc, -Prod.inv_mk] using mul_mem (inv_mem a) a')
  exact Subtype.ext (congrArg Prod.snd (mul_inv_eq_one.1 this))

lemma ext_form (c : Quotient (sd D) → Fin D.d → Ol l) : ∃ F : forms D.Δ D.U D.K D.ρ, ∀ x, ∃ k : D.K,
    F.1 x = (D.ρ k)⁻¹.val *ᵥ c (Quotient.mk (sd D) x) := by
  choose γ h1 u h2 k h3 using dec D
  refine ⟨⟨fun x => (D.ρ (k x))⁻¹.val *ᵥ c (Quotient.mk (sd D) x), fun g a x v b j => ?_⟩,
    fun x => ⟨k x, rfl⟩⟩
  have q : Quotient.mk (sd D) (g * x * (v, (j : B))) = Quotient.mk (sd D) x :=
    Quotient.sound (s := sd D) ⟨g, a, v, b, j, j.2, rfl⟩
  have e := h3 (g * x * (v, (j : B)))
  rw [q] at e
  have : k (g * x * (v, (j : B))) = k x * j := uniq D (h1 _) (mul_mem a (h1 x)) (h2 _)
    (mul_mem (h2 x) b) (by
      rw [← e, Subgroup.coe_mul, ← Prod.mk_mul_mk]
      conv_lhs => rw [h3 x]
      group)
  simp only [q, this, map_mul, mul_inv_rev, Units.val_mul, Matrix.mulVec_mulVec]

lemma fin_forms : Module.Finite (Ol l) (forms D.Δ D.U D.K D.ρ) := by
  have := fin_q D
  let ev : forms D.Δ D.U D.K D.ρ →ₗ[Ol l] (Quotient (sd D) → Fin D.d → Ol l) :=
    ⟨⟨fun F q => F.1 q.out, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine Module.Finite.equiv (LinearEquiv.ofBijective ev ⟨?_, fun c => ?_⟩).symm
  · rw [injective_iff_map_eq_zero]
    intro F hF
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨γ, a, u, b, k, e⟩ := dec D x
    rw [e, F.2 γ a _ u b k, show F.1 _ = 0 from congrFun hF _]; simp
  · choose γ h1 u h2 k h3 using dec D
    obtain ⟨F', hF'⟩ : ∃ F' : forms D.Δ D.U D.K D.ρ, ∀ q : Quotient (sd D), F'.1 q.out = c q := by
      refine ⟨⟨fun x => (D.ρ (k x))⁻¹.val *ᵥ c (Quotient.mk (sd D) x), fun g a x v b j => ?_⟩,
        fun q => ?_⟩
      · have q : Quotient.mk (sd D) (g * x * (v, (j : B))) = Quotient.mk (sd D) x :=
          Quotient.sound (s := sd D) ⟨g, a, v, b, j, j.2, rfl⟩
        have e := h3 (g * x * (v, (j : B)))
        rw [q] at e
        have : k (g * x * (v, (j : B))) = k x * j := uniq D (h1 _) (mul_mem a (h1 x)) (h2 _)
          (mul_mem (h2 x) b) (by
            rw [← e, Subgroup.coe_mul, ← Prod.mk_mul_mk]
            conv_lhs => rw [h3 x]
            group)
        simp only [q, this, map_mul, mul_inv_rev, Units.val_mul, Matrix.mulVec_mulVec]
      · have e := h3 q.out
        rw [Quotient.out_eq] at e
        have : k q.out = 1 := uniq D (h1 _) (one_mem _) (h2 _) (one_mem _)
          (by rw [← e]; simp [Prod.mk_one_one])
        simp [this]
    exact ⟨F', funext hF'⟩

lemma rho_red (k : D.K) (v : Fin D.d → Ol l) (j : Fin D.d) :
    IsLocalRing.residue _ (((D.ρ k)⁻¹.val *ᵥ v) j) = IsLocalRing.residue _ (v j) := by
  have : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simp)
  obtain ⟨n, hn⟩ := D.χ_pow k
  have a : IsLocalRing.residue _ (D.χ k : Ol l) = 1 := by
    have := congrArg (fun t : (Ol l)ˣ => IsLocalRing.residue _ (t : Ol l)) hn
    simp only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one] at this
    have b := sub_pow_char_pow (IsLocalRing.residue _ (D.χ k : Ol l)) 1 (p := l) n
    rw [this, one_pow, sub_self] at b
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos (Fact.out : l.Prime).pos n).ne' |>.1 b)
  have b : ∀ i j, IsLocalRing.residue _ ((D.μ k⁻¹).val i j) = (1 : Matrix _ _ (kl l)) i j :=
    fun i j => congrArg (fun t : GL (Fin D.d) (kl l) => t.val i j) (D.μ_red k⁻¹)
  have e : ∀ i j, (D.ρ k⁻¹).val i j = (D.χ k : Ol l) * (D.μ k⁻¹).val i j := fun i j => by
    rw [D.ρ_eq, map_inv D.χ, inv_inv]; rfl
  rw [← map_inv]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul (IsLocalRing.residue _), e, b, a]
  simp [Matrix.one_apply]

theorem deligne_serre_torsionFree_module {l : ℕ} [Fact l.Prime] {S : Type} [AddCommGroup S] [Module (Ol l) S]
    [Module.Finite (Ol l) S] (tf : ∀ (c : Ol l) (φ : S), c ≠ 0 → c • φ = 0 → φ = 0) (I : Type)
    (T : I → Module.End (Ol l) S) (comm : ∀ i j, T i * T j = T j * T i) (Z : S → Prop) (z0 : Z 0)
    (z1 : ∀ a b, Z a → Z b → Z (a + b)) (z2 : ∀ (c : Ol l) a, Z a → Z (c • a))
    (z3 : ∀ i a, Z a → Z (T i a)) (F : S) (hF : ¬ Z F) (b : I → Ol l)
    (hb : ∀ i, Z (T i F - b i • F)) :
    ∃ ψ : Algebra.adjoin (Ol l) (Set.range T) →ₐ[Ol l] Ql l, ∀ i, ∃ c : Ol l,
      IsLocalRing.residue _ c = 0 ∧ ψ ⟨T i, Algebra.subset_adjoin ⟨_, rfl⟩⟩ = b i + c := by
  have st : ∀ t ∈ Algebra.adjoin (Ol l) (Set.range T), ∀ φ, Z φ → Z (t φ) := fun t ht => by
    induction ht using Algebra.adjoin_induction with
    | mem t ht => obtain ⟨i, rfl⟩ := ht; exact z3 i
    | algebraMap c => exact fun φ h => z2 c φ h
    | add s t _ _ a b => exact fun φ h => z1 _ _ (a φ h) (b φ h)
    | mul s t _ _ a b => exact fun φ h => a _ (b φ h)
  have cm := Algebra.isMulCommutative_adjoin (Ol l) (s := Set.range T) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact comm i j)
  let _ : CommRing (Algebra.adjoin (Ol l) (Set.range T)) :=
    { (inferInstance : Ring (Algebra.adjoin (Ol l) (Set.range T))) with mul_comm := cm.is_comm.comm }
  have : Algebra.IsIntegral (Ol l) (Algebra.adjoin (Ol l) (Set.range T)) :=
    ⟨fun t => (isIntegral_algHom_iff (Algebra.adjoin (Ol l) (Set.range T)).val
      Subtype.val_injective).1 (LinearMap.exists_monic_and_aeval_eq_zero (Ol l) t.1)⟩
  let J : Ideal (Algebra.adjoin (Ol l) (Set.range T)) :=
    { carrier := {t | Z (t.1 F)}
      add_mem' := fun {s t} a b => z1 _ _ a b
      zero_mem' := z0
      smul_mem' := fun s t a => st s.1 s.2 _ a }
  obtain ⟨ψ, hψ⟩ := deligne_serre (l := l) (R := Algebra.adjoin (Ol l) (Set.range T))
    (fun c t c0 h => Subtype.ext (LinearMap.ext fun φ => tf c _ c0
      (congrArg (fun t : Algebra.adjoin (Ol l) (Set.range T) => t.1 φ) h))) J fun e =>
      hF (e ▸ Submodule.mem_top : (1 : Algebra.adjoin (Ol l) (Set.range T)) ∈ J)
  refine ⟨ψ, fun i => ?_⟩
  obtain ⟨c, c1, c2⟩ := hψ (⟨T i, Algebra.subset_adjoin ⟨_, rfl⟩⟩ - algebraMap _ _ (b i)) (hb i)
  rw [map_sub, AlgHom.commutes] at c1
  exact ⟨c, c2, by rw [← c1]; simp⟩

theorem lift_eig (f : A × B → Ql l) (a : D.I → Ql l) (f0 : f ≠ 0)
    (f1 : ∀ γ ∈ D.Δ, ∀ x, ∀ u ∈ D.U, ∀ k ∈ D.K, f (γ * x * (u, k)) = f x)
    (f2 : ∀ i x, ∑ y ∈ D.J i, f (x * (y, 1)) = a i * f x) :
    ∃ ψ : D.alg →ₐ[Ol l] Ql l, ∀ i, ∃ c : Ol l, IsLocalRing.residue _ c = 0 ∧
      ψ ⟨D.T i, Algebra.subset_adjoin ⟨_, rfl⟩⟩ = a i + c := by
  classical
  have := fin_q D
  have := fin_forms D
  have fq : ∀ x, f (Quotient.mk (sd D) x).out = f x := fun x => by
    obtain ⟨γ, a, u, b, k, e⟩ := dec D x
    conv_rhs => rw [e, f1 γ a _ u b k k.2]
  obtain ⟨n, ⟨E⟩⟩ := Finite.exists_equiv_fin (Quotient (sd D))
  obtain ⟨s, w, i₀, w1, w2⟩ := prim (v := fun j => f (E.symm j).out) fun e => f0 (funext fun x => by
    have := congrFun e (E (Quotient.mk (sd D) x))
    simpa [fq] using this)
  let g : A × B → Ol l := fun x => w (E (Quotient.mk (sd D) x))
  have g1 : ∀ x, (g x : Ql l) = s * f x := fun x => by simp [g, w2, fq]
  have g0 : g (E.symm i₀).out = 1 := by simp [g, w1]
  have g2 : ∀ i, ∃ b : Ol l, (b : Ql l) = a i ∧ ∀ x, ∑ y ∈ D.J i, g (x * (y, 1)) = b * g x := fun i => by
    have h : ∀ x, ((∑ y ∈ D.J i, g (x * (y, 1)) : Ol l) : Ql l) = a i * g x := fun x => by
      simp only [AddSubmonoidClass.coe_finsetSum, g1, ← Finset.mul_sum, f2]; ring
    have hb := h (E.symm i₀).out
    rw [g0, OneMemClass.coe_one, mul_one] at hb
    exact ⟨_, hb, fun x => Subtype.ext (by rw [h, MulMemClass.coe_mul, hb])⟩
  obtain ⟨F, hF⟩ := ext_form D fun q _ => w (E q)
  have F1 : ∀ x j, IsLocalRing.residue _ (F.1 x j) = IsLocalRing.residue _ (g x) := fun x j => by
    obtain ⟨k, e⟩ := hF x
    rw [e, rho_red]
  choose b b1 b2 using g2
  obtain ⟨ψ, hψ⟩ := @deligne_serre_torsionFree_module l _ (forms D.Δ D.U D.K D.ρ) (Submodule.addCommGroup _) (Submodule.module _)
    this (fun c φ c0 h => Subtype.ext (funext fun x => funext fun j => by
      have : c * φ.1 x j = 0 := congrArg (fun t : forms D.Δ D.U D.K D.ρ => t.1 x j) h
      exact (mul_eq_zero.1 this).resolve_left c0)) D.I D.T D.comm
    (fun φ => ∀ x j, IsLocalRing.residue _ (φ.1 x j) = 0) (fun x j => map_zero _)
    (fun φ φ' p q x j => by
      show IsLocalRing.residue _ (φ.1 x j + φ'.1 x j) = 0
      rw [map_add, p, q, add_zero])
    (fun c φ p x j => by
      show IsLocalRing.residue _ (c * φ.1 x j) = 0
      rw [map_mul, p, mul_zero])
    (fun i φ p x j => by rw [D.T_eq, Finset.sum_apply, map_sum]; simp only [p, Finset.sum_const_zero])
    F (fun h => by
      have := h (E.symm i₀).out ⟨0, D.d_pos⟩
      rw [F1, g0] at this; simp at this) b fun i x j => by
      show IsLocalRing.residue _ ((D.T i F).1 x j - b i * F.1 x j) = 0
      rw [D.T_eq, Finset.sum_apply, map_sub, map_sum, map_mul]
      simp only [F1]
      rw [← map_sum, b2, map_mul, sub_self]
  exact ⟨ψ, fun i => b1 i ▸ hψ i⟩

lemma trace_all (hc : Chebotarev) {F E₀ : Fld} (hE : FiniteDimensional ℚ ↥(F ⊔ E₀))
    {R R' : Rep m (Ol l)} (r : IsRep (Gal (F ⊔ E₀)) R) (r' : IsRep (Gal (F ⊔ E₀)) R') (B₀ : Finset ℕ)
    (h : ∀ (P : Ideal Zb) φ, P.IsMaximal → Off B₀ P → IsFrob F P φ → φ ∈ Gal E₀ → ∃ c : Ol l,
      IsLocalRing.residue _ c = 0 ∧ (gen R' φ⁻¹).val.trace = (gen R φ⁻¹).val.trace + c) :
    ∀ g ∈ Gal (F ⊔ E₀), (red R g).val.trace = (red R' g).val.trace := fun g hg => by
  classical
  obtain ⟨N, a1, a2⟩ := exists_ker hE r
  obtain ⟨N', b1, b2⟩ := exists_ker hE r'
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup hE (fd_sup a1 b1))
  have le := le_sup_left.trans c2
  obtain ⟨P, p1, p2, -, φ, p3, p4⟩ := hc F M c1 (c3.over (le_sup_left.trans le)) g⁻¹
    (inv_mem (Gal_sup_le_left hg)) (B₀.filter Nat.Prime) (by simp)
  have x := Gal_anti le p4
  have y : φ⁻¹ ∈ Gal (F ⊔ E₀) := by simpa using (Gal (F ⊔ E₀)).mul_mem x hg
  obtain ⟨c, d1, d2⟩ := h P φ p1 (fun p a b => p2 p (by simp [a, b])) p3
    (by simpa using Gal_sup_le_right (inv_mem y))
  have z := Gal_anti (le_sup_right.trans c2) p4
  have e := r.1.red _ x _ hg
  have e' := r'.1.red _ x _ hg
  rw [inv_mul_cancel_right, (a2 _ (Gal_sup_le_left z)).2, one_mul] at e
  rw [inv_mul_cancel_right, (b2 _ (Gal_sup_le_right z)).2, one_mul] at e'
  rw [← e, ← e']
  have d3 : (R' φ⁻¹).val.trace = (R φ⁻¹).val.trace + c := Subtype.ext (by
    simpa [gen, Matrix.trace] using d2)
  have := congrArg (IsLocalRing.residue _) d3
  rw [map_add, d1, add_zero] at this
  simpa [red, Matrix.trace] using this.symm
end TensorProductLifting.WeightTwoEigenformLifting

namespace TensorProductLifting
open WeightTwoEigenformLifting
theorem linkW2 : AlgebraicModularFormConclusion := by
  intro m W X spread n0 hm hc C I F E₀ π l _ ι lam h hl a1 a2 a3 a4 a5 a6 ir a7 a8
  obtain ⟨A, B, _, _, D, f, a, B₀, idx, f0, f1, f2, t1, t2⟩ :=
    I.clozel_harris_taylor F E₀ π l ι lam hm h hl a1 a2 a3 a4 a5 a6 a7 a8
  obtain ⟨ψ, hψ⟩ := lift_eig D f a f0 f1 f2
  obtain ⟨R, t3, hR⟩ := t2 ψ
  have r := C.isRep h ι
  have key : IsRep (Gal (F ⊔ E₀)) R → Irr (Gal (F ⊔ E₀)) (red R) ∧
      Iso (Gal (F ⊔ E₀)) (red R) (red (W.r π l ι)) := fun r' => by
    have e := trace_all hc h.fd r r' B₀ fun P φ x y z u => by
      rw [t1 P φ x y z u, t3 P φ x y z u]; exact hψ _
    have i := irr_of_trace hm.pos r.1.red r'.1.red ir e
    exact ⟨i, (brauer_nesbitt hm.pos r.1.red r'.1.red ir i e).symm⟩
  rcases hR with ⟨π₁, rfl, b1, b2, b3, b4, b5⟩ | ⟨χ, rfl, b⟩
  · exact ⟨π₁, b1, b2, (key (C.isRep b1 ι)).2, b3, b4, fun P x y =>
      I.pcr F E₀ π₁ l ι P b1 x y (I.w1 _ _ (b5 P x y))⟩
  · have := (key b).1
    rw [show red (dg χ) = _ from funext fun g => map_diagonalCharacters _ χ g] at this
    exact (not_irreducible_diagonalRep hm.two_le _ this).elim

theorem w2_of {m : ℕ} {W : World m} {X : Ext W} {spread n0 : W.Cusp → Ideal Zb → Prop} (hm : m.Prime)
    (hc : Chebotarev) (C : W.GaloisRepCompatibility) (I : AlgebraicModularFormInputs W X spread n0) : W2 W X :=
  linkW2 m W X spread n0 hm hc C I
end TensorProductLifting
end
section
namespace TensorProductLifting
open MaassForm

theorem tensorProductTransfer_of_odd_prime (X : Model) (P : StandardTheorems X) (O : AssumedArguments X) (m : ℕ) (h : m.Prime)
    (h2 : m ≠ 2) : TransferViaTensorProduct (X.W9 m h h2) :=
  tensorProductTransferOfInputs_holds m _ (X.X m h h2) (X.J m) h h2 P.nt (tower P.nt.cheb P.nt.a21 P.nt.pt)
    (cycEx P.nt.cheb P.nt.pt) teich indEx inducedCharacterAbsIrreducible_holds adequateIrreducibleImage_holds (P.nine m h h2) (P.nineT m h h2) (O.nine m h h2)

theorem final₀ (X : Model) (P : StandardTheorems X) (A : SelbergRamanujanHypotheses.Assembled X.toModel) (O : AssumedArguments X) :
    (Selberg ∧ Ramanujan) ∧ SelbergMod ∧ RamanujanMod :=
  final_of X P A O (tower P.nt.cheb P.nt.a21 P.nt.pt) (tensorProductTransfer_of_odd_prime X P O)

theorem final (X : Model) (P : StandardTheorems X) (A : SelbergRamanujanHypotheses.Assembled X.toModel) (O : RemainingModelAssumptions X) :
    (Selberg ∧ Ramanujan) ∧ SelbergMod ∧ RamanujanMod :=
  final₀ X P A ⟨O.l11, fun m h h2 =>
    have o := O.nine m h h2
    { o with w2 := o.w2.elim fun _ a => a.elim fun _ I => w2_of h P.nt.cheb (P.nine m h h2).compat I }⟩

end TensorProductLifting
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison TensorProductLifting

namespace LocalLiftingRing
variable {m l : ℕ} [Fact l.Prime] {F E₀ : Fld} {W : World m} {X : Ext W} {J : ℕ}

lemma exists_finite_extension_connects (O : PotentialDiagonalizabilityInputs W X J) (p72 : LocalLiftsConnectAwayFromEll W) (hm : 1 ≤ m) {k : Fld} {P : Ideal Zb} (hk : FiniteDimensional ℚ k)
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {ρ : Fin 2 → Rep m (Ol l)}
    (r : ∀ i, IsRep (loc k P) (ρ i)) (s : ∀ i, W.sp l k P (ρ i)) (d : ∀ i, ∃ n : ℕ, 0 < n ∧
      ∀ g ∈ Gal k, ((gen (ρ i) g).val.det * eps l g ^ (∑ i : Fin m, i.val)) ^ n = 1) :
    ∃ k' : Fld, FiniteDimensional ℚ k' ∧ W.simB l k' P (ρ 0) (ρ 1) := by
  have : ∀ i, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ k', k ⊔ N ≤ k' →
      (∀ g ∈ loc k' P, red (ρ i) g = 1) ∧ Flag (loc k' P) (ρ i) 1 := fun i => by
    obtain ⟨χ, hχ, -⟩ := O.lemma71 l k P _ hk hP (r i) (s i)
    obtain ⟨n, hn, hd⟩ := d i
    obtain ⟨N₁, f₁, h₁⟩ := loc_ker (r i)
    obtain ⟨N₂, f₂, h₂⟩ := flag_ker hm (r i) hχ ⟨m * n, Nat.mul_pos hm hn, fun g hg => Units.ext (by
      have := hd g hg.2
      rw [hχ.det hg] at this
      simpa [pow_mul] using this)⟩
    refine ⟨N₁ ⊔ N₂, fd_sup f₁ f₂, fun k' h => ?_⟩
    have a := loc_mono (P := P) (le_sup_left.trans h)
    have b := fun g (hg : g ∈ loc k' P) => Gal_anti (le_sup_right.trans h) hg.2
    exact ⟨fun g hg => h₁ g (a hg) (Gal_sup_le_left (b g hg)),
      flag_one hχ a fun g hg => h₂ g (a hg) (Gal_sup_le_right (b g hg))⟩
  choose N f h using this
  have fk := fd_sup hk (fd_sup (fd_cyc (Fact.out : l.Prime).pos) (fd_sup (f 0) (f 1)))
  have a0 := h 0 (k ⊔ (cyc l ⊔ (N 0 ⊔ N 1))) (sup_le_sup_left (le_sup_left.trans le_sup_right) _)
  have a1 := h 1 (k ⊔ (cyc l ⊔ (N 0 ⊔ N 1))) (sup_le_sup_left (le_sup_right.trans le_sup_right) _)
  exact ⟨_, fk, p72 l _ P _ _ fk hP hl
    (fun g hg => Gal_sup_le_left (Gal_sup_le_right hg.2)) ((r 0).mono (loc_mono le_sup_left))
    ((r 1).mono (loc_mono le_sup_left)) a0.1 a1.1 a0.2 a1.2⟩

theorem propT_of_localLiftsConnect (hm : m.Prime) (h2 : m ≠ 2) (nt : NumberTheoryFacts) (Pb : CompatibilityLocalInputs W) (T : LiftingLiteratureInputs W X) (O : PotentialDiagonalizabilityInputs W X J)
    (p72 : LocalLiftsConnectAwayFromEll W) : TransferViaTensorProduct W := by
  have hT := tower nt.cheb nt.a21 nt.pt
  have hC := cycEx nt.cheb nt.pt
  have hω := teich; have hI := indEx; have hW := inducedCharacterAbsIrreducible_holds; have hA := adequateIrreducibleImage_holds
  have w2 : W2 W X := O.w2.elim fun _ a => a.elim fun _ I => w2_of hm nt.cheb Pb.compat I
  intro D K π π' l _ ι ok hK a a' hl bg ir e hg
  classical
  have lp : l.Prime := Fact.out
  have C := Pb.compat; have Lc := Pb.loc; have Pr : W.AutomorphyTheorems := { Pb.printed with seed := O.seed }
  have hE := ok.base.imaginaryQuadratic₂
  have hF₀ := hK.sup ok.base.tr
  have f₀ := fd_sup hF₀.1 hE.fd
  have l0 : D.F ⊔ D.E₀ ≤ K ⊔ D.F ⊔ D.E₀ := sup_le_sup_right le_sup_right _
  have ar := (C.adm a.1 ι).mono (F' := K ⊔ D.F) le_sup_right
  have ar' := (C.adm a'.1 ι).mono (F' := K ⊔ D.F) le_sup_right
  refine ⟨l, inferInstance, ι, ?_⟩
  obtain ⟨Nt, ft, ty⟩ := types C ok
  obtain ⟨t, lt, tp⟩ := Nat.exists_infinite_primes (l + m + 1)
  obtain ⟨N₀, n0, -, k₀⟩ := exists_cut f₀ ar.1
  obtain ⟨F₁, t₁, tr₁, dj₁, sp₁, -, un₁, ra₁⟩ := hT (K ⊔ D.F) D.E₀ (D.E₀ ⊔ (Nt ⊔ cyc t)) N₀
    {l, m, D.q 0, D.q 1} ∅ hF₀ hE (fd_sup hE.fd (fd_sup ft (fd_cyc tp.pos))) n0
    (by simp [lp, hm, ok.qp]) (by simp)
  have le₁ := tower_le t₁
  have l1 : K ⊔ D.F ⊔ D.E₀ ≤ F₁ ⊔ D.E₀ := sup_le_sup_right le₁ _
  have f₁ := fd_sup tr₁.1 hE.fd
  have im₁ := img_eq le₁ dj₁ ar.1.1.red k₀
  have ir₁ := irr_img im₁ ir
  have ig₁ : Irr (Gal (F₁ ⊔ D.E₀)) (red (W.r π l ι)) := ir₁.mono inf_le_left
  have e₁ := e.mono (Gal_anti (l0.trans l1))
  have spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → SplitAt P F₁ (D.E₀ ⊔ (Nt ⊔ cyc t)) :=
    fun P x y => sp₁ P x fun o => o l (by simp) lp y
  have spm : ∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → SplitAt P F₁ (D.E₀ ⊔ (Nt ⊔ cyc t)) :=
    fun P x y => sp₁ P x fun o => o m (by simp) hm y
  have unr : ∀ π, TensorProductLifting.IsSteinbergOfGivenTypes W D π → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (m : Zb) ∉ P →
      Unram (F₁ ⊔ D.E₀) P (gen (W.r π l ι)) := fun π a P x y z => by
    by_cases hv : ∃ i, Same D.F (D.w i) P
    · obtain ⟨i, hi⟩ := hv
      obtain ⟨θ, b, c, d⟩ := ty i P hi
      have u := TypeAt.unram (N := Nt) (a.1.fld ▸ (C.typeAwayFromL π a.1.pol l ι P _ _ θ x y (ok.tp i)
        (ok.ord i) b (a.1.fld ▸ hi.dec hE (ok.deg i))).1 (d π a)) fun g hg => by simp [pull, c g hg]
      refine fun g hg => u g ⟨hg.1, mem_Gal_sup.2 ⟨Gal_anti (l0.trans l1) hg.2,
        Gal_sup_le_left (Gal_sup_le_right (sp₁ P x (fun o => o (D.q i) ?_ (ok.qp i)
          (hi.nat (ok.qw i))) ⟨Ine_le_Dec P hg.1, Gal_sup_le_left hg.2⟩))⟩⟩
      fin_cases i <;> simp
    · push Not at hv
      exact ((C.unramified_iff_galoisRep_unramified a.1 ι x y).1 (a.2.2.2.2 P x z hv)).mono (l0.trans l1)
  have nlm : ∀ {P : Ideal Zb}, P.IsMaximal → (m : Zb) ∈ P → (l : Zb) ∉ P := fun x y z =>
    hl (prime_unique x.ne_top lp hm z y)
  have stb : ∀ π, TensorProductLifting.IsSteinbergOfGivenTypes W D π → ∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P →
      W.sp l (D.F ⊔ D.E₀) P (W.r π l ι) := fun π a P x y =>
    C.sp a.1 ι x (a.2.2.1 P x y) fun _ => a.2.1
  obtain ⟨πL, hL, eL⟩ := (auto_tower Pr hE t₁ tr₁ ar' (irr_gen (ig₁.iso e₁))).1 (C.good_all a'.1 ι hg)
  have eO := e₁.trans (lattice hm.pos eL (ig₁.iso e₁)).red
  obtain ⟨n, hn⟩ := hm.odd_of_ne_two h2
  have n1 : (m - 1) / 2 = n := by omega
  have lr : ∀ j : Fin m, lam m j + lam m j.rev = 0 := fun j => by
    have := j.2
    simp only [lam, n1, Fin.val_rev, ← mul_add]
    rw [show ((m - (j.val + 1) : ℕ) : ℤ) = 2 * n - j.val by omega]; ring
  obtain ⟨π₁, h₁, w₁, c₁, s₁, u₁, p₁⟩ := w2 F₁ D.E₀ πL l ι (lam m) hL hl un₁
    (fun P x y => y.elim (fun y _ b => Gal_sup_le_left (spl P x y b)) fun y =>
      y.elim (fun y _ b => Gal_sup_le_left (spm P x y b)) (ra₁ P x))
    (fun P x y => le_of_lt (lt_trans (by omega) (lt_qq_of_splitAt_cyc tp tr₁.1 x
      (fun z => by have := prime_unique x.ne_top lp tp y z; omega)
      fun _ b => Gal_sup_le_right (Gal_sup_le_right (spl P x y b)))))
    ((C.w0 hL ι).2 fun P x y => Lc.stable_eta l _ _ P _ _ (l0.trans l1) f₁ (eL.mono loc_le)
      ((C.w0 a'.1 ι).1 a'.2.1 P x y))
    (fun P x y => Pr.sp_st πL hL.pol l ι P x (nlm x y) (hL.fld ▸ Lc.stable_special₂ l _ _ P _ _
      (l0.trans l1) f₁ (eL.mono loc_le) (stb π' a' P x y)))
    (fun P x y z => (C.unramified_iff_galoisRep_unramified hL ι x y).2 (eL.unram (unr π' a' P x y z))) (ig₁.iso eO)
    (fun i j h => by
      simp only [lam]
      exact mul_le_mul_of_nonneg_left (by have := Fin.le_def.1 h; omega) (by omega)) lr
  have sum0 : ∑ j, lam m j = 0 := by
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => lr j
    have y : ∑ j, lam m (Fin.rev j) = ∑ j, lam m j := Equiv.sum_comp Fin.revPerm (lam m)
    rw [Finset.sum_add_distrib, y, Finset.sum_const_zero] at this
    omega
  have e₂ := eO.trans c₁.symm
  have a₁ := ar.mono le₁
  have b₁ := C.adm h₁ ι
  obtain ⟨N₂, n2, dgN⟩ := diag_all T O.pd tr₁ hE (ρ := ![W.r π l ι, W.r π₁ l ι])
    (Fin.forall_fin_two.2 ⟨a₁, b₁⟩) (Fin.forall_fin_two.2 ⟨ig₁, ig₁.iso e₂⟩)
    (Fin.forall_fin_two.2 ⟨fun P x y => by
      refine IsPotentiallyCrystalline.mono Lc.stable_cris f₁ (k := D.F ⊔ D.E₀) ?_
      by_cases hv : ∃ i, Same D.F (D.w i) P
      · obtain ⟨i, hi⟩ := hv
        obtain ⟨θ, -, -, d⟩ := ty i P hi
        obtain ⟨s, hs⟩ := C.typeAtL l
        exact T.potentiallyCrystalline_of_type l _ _ _ _ _ a.1.fd (a.1.fld ▸ hs π a.1.pol ι P _ θ x y a.2.1 (d π a))
      · push Not at hv
        exact ⟨_, le_rfl, a.1.fd, (C.ueq a.1 ι x y).1 (a.2.2.2.2 P x (fun z => nlm x z y) hv)⟩, p₁⟩)
  obtain ⟨N₀', n0', -, k₀'⟩ := exists_cut f₁ a₁.1
  obtain ⟨F₂, t₂, tr₂, dj₂, sp₂, -⟩ := hT F₁ D.E₀ N₂ N₀' {l} ∅ tr₁ hE n2 n0' (by simp [lp]) (by simp)
  have le₂ := tower_le t₂
  have l2 : F₁ ⊔ D.E₀ ≤ F₂ ⊔ D.E₀ := sup_le_sup_right le₂ _
  have f₂ := fd_sup tr₂.1 hE.fd
  have im₂ := img_eq le₂ dj₂ a₁.1.1.red k₀'
  have ir₂ := irr_img im₂ ir₁
  have ig₂ : Irr (Gal (F₂ ⊔ D.E₀)) (red (W.r π l ι)) := ir₂.mono inf_le_left
  have e₃ := e₂.mono (Gal_anti l2)
  have l3 := l0.trans (l1.trans l2)
  refine (auto_tower Pr hE (t₁.trans t₂) tr₂ ar (irr_gen ig₂)).2 (core T Pr Lc.stable_cris nt.cheb
    hT hC hω hI hW hA hm h2 hl tr₂ hE (a₁.mono le₂) (b₁.mono le₂)
    ((auto_tower Pr hE t₂ tr₂ b₁ (irr_gen (ig₂.iso e₃))).1 ⟨π₁, h₁, .refl _ _⟩) e₃
    (by rw [im₂, im₁]; exact bg) ir₂ (fun P x y => ?_) (fun P x y => ?_) fun P x y z =>
      ⟨(unr π a P x y z).mono l2, ((C.unramified_iff_galoisRep_unramified h₁ ι x y).1 (u₁ P x y z)).mono l2⟩)
  · have s : loc (F₂ ⊔ D.E₀) P ≤ loc N₂ P := fun g hg =>
      ⟨hg.1, sp₂ P x (fun o => o l (by simp) lp y) ⟨hg.1, Gal_sup_le_left hg.2⟩⟩
    exact ⟨SplitAt.mono (fun _ b => Gal_sup_le_left (spl P x y b)) le₂, (dgN 0 P x y).res T n2 f₂ s,
      (dgN 1 P x y).res T n2 f₂ s, Lc.stable_eta l _ _ P _ _ l3 f₂ (.refl _ _)
        ((C.w0 a.1 ι).1 a.2.1 P x y), fun χ => T.hodge_tate_weights_eq F₁ D.E₀ π₁ _ l ι _ P χ h₁ w₁ l2 f₂ x y⟩
  · exact exists_finite_extension_connects O p72 hm.pos f₁ x (nlm x y) (ρ := ![W.r π l ι, W.r π₁ l ι])
      (Fin.forall_fin_two.2 ⟨a₁.1.mono loc_le, b₁.1.mono loc_le⟩)
      (Fin.forall_fin_two.2 ⟨Lc.stable_special₂ l _ _ P _ _ (l0.trans l1) f₁ (.refl _ _) (stb π a P x y),
        C.sp h₁ ι x (s₁ P x y) fun z => (nlm x y z).elim⟩)
      (Fin.forall_fin_two.2 ⟨(C.det_fin _ _ _ a.1 a.2.1 l ι).imp fun _ h =>
        ⟨h.1, fun g hg => h.2 g (Gal_anti (l0.trans l1) hg)⟩, T.wl_det _ _ _ _ h₁ w₁ sum0 l ι⟩)

theorem steinberg_of_simB (hm : 1 ≤ m) (C : W.GaloisRepCompatibility) (T : W.AutomorphyTheorems) (L : LocalConditionsStable W) (hG : SteinbergLiftStatement W) :
    ∀ F E₀ π, W.RC F E₀ π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb) ρ, P.IsMaximal →
    (l : Zb) ∉ P → W.sp l (F ⊔ E₀) P ρ → W.simB l (F ⊔ E₀) P (W.r π l ι) ρ → W.st π P := by
  intro F E₀ π h l _ ι P ρ hP hl hs hb
  have := h.fd
  have := nf (F ⊔ E₀)
  obtain ⟨φ, hφ⟩ := exists_frob (F ⊔ E₀) P
  have hq := ST.two_le_residueCard_of_isMaximal h.fd hP
  obtain ⟨cp, a, a0, cq⟩ := hG l _ P ρ _ φ h.fd hP hl hφ hs hb
  obtain ⟨N, t, w, nN, hI, ⟨σ₀, hσ₀, t0⟩, rel, pu⟩ := L.pure F E₀ π h l ι P φ hP hl hφ
  have nt : ∀ σ, IsNilpotent (t σ • N) := fun σ => nN.smul _
  have ex : ∀ σ ∈ Ine P ⊓ Gal (F ⊔ E₀), (gen (W.r π l ι) σ).val = IsNilpotent.exp (t σ • N) := by
    intro σ hσ
    obtain ⟨g, n, n0, g1, c, e⟩ := hI σ hσ
    have := cp σ hσ
    rw [e] at this
    rw [e, ResidualImage.steinberg_liftingRing_properties.2.2.2.2.2.1 (Ql l) m n g _ n0 g1 (ST.commute_exp (c.smul_right _))
      (IsNilpotent.isNilpotent_exp_sub_one (nt σ)) (by simpa using this), one_mul]
  have reg : N ^ (m - 1) ≠ 0 := by
    intro z
    refine (ResidualImage.steinberg_liftingRing_properties.2.2.2.2.1 _ m _ _ _ w (ι a) hq hm (by simpa using a0) ?_ ?_ pu).1 ?_
    · rw [Matrix.charpoly_toLin']
      refine (Matrix.charpoly_map _ ι.toRingHom).trans ?_
      rw [cq]
      simp [Polynomial.map_prod, mul_comm]
    · have := congrArg (fun M => Matrix.toLin' (M.map ι)) rel
      simp only [Matrix.map_mul] at this
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
        this, ← map_smul]
      congr 1
      ext i j; simp [Matrix.mul_apply]
    · rw [← Matrix.toLin'_pow]
      have : N.map ι ^ (m - 1) = 0 := by
        have := congrArg ι.toRingHom.mapMatrix z
        rwa [map_pow, map_zero] at this
      rw [this, map_zero]
  refine T.sp_st π h.pol l ι P hP hl ?_
  rw [h.fld]
  obtain ⟨k, hk⟩ := nt σ₀
  refine L.sp_of l _ P _ h.fd hP hl ((C.isRep h ι).mono loc_le)
    (fun σ hσ => ex σ hσ ▸ IsNilpotent.isNilpotent_exp_sub_one (nt σ)) ⟨σ₀, hσ₀, ?_⟩
  rw [ex σ₀ hσ₀]
  exact ST.exp_sub_one_pow hk (by rw [smul_pow]; exact smul_ne_zero (pow_ne_zero _ t0) reg)

end LocalLiftingRing
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison TensorProductLifting

namespace LocalLiftingRing
section
variable {m : ℕ} {W : World m} {X : Ext W} {J : ℕ} {D : PH} (Q : LiftingRingHypotheses D) (I : HasConcreteFields D W X)
include Q I

theorem liftingLiteratureInputs_of_liftingInputs (T : AutomorphyLiftingInputs W X) : LiftingLiteratureInputs W X :=
  { T with
    sim_symm := by rw [I.simB]; exact fun _ _ _ _ _ _ => Q.symm
    sim_res := by rw [I.simB]; exact fun _ _ _ _ _ _ _ _ _ _ => Q.res
    sim_resV := by rw [I.simV]; exact fun _ _ _ _ _ _ _ _ _ _ => Q.res
    sim_trans := by rw [I.simB]; exact fun _ _ _ _ _ _ _ => Q.trans
    sim_transV := by rw [I.simV]; exact fun _ _ _ _ _ _ _ => Q.trans
    sim_tens := by rw [I.simB, I.simV]; exact fun _ _ _ _ _ _ _ _ => Q.tens
    auxiliary_characterisation := by
      rw [I.simB, I.cris]
      exact fun _ _ _ _ a b fd hP ra rb e e' c _ => Q.dg a b fd hP ra rb e e' fun h => (c h).1
    sim_unrV := by rw [I.simV]; exact fun _ _ _ _ _ _ => Q.unr
    same_simV := by rw [I.simV]; exact fun _ _ _ _ _ _ _ _ _ _ _ => Q.same
    same_diag := fun F E₀ N l _ P P' R _ _ fN nN le a i hl ⟨g, hg, e⟩ d => by
      subst e
      simp only [IsCrystallineDiagonalizable, I.simB, I.cris] at d ⊢
      obtain ⟨θ, θ1, θ2⟩ := exists_theta (l := l) (m - 1)
      obtain ⟨⟨χ, x, y, z⟩, χ', x', y', z'⟩ :=
        Q.dgl_transport_data ⟨fN, d.choose_spec.2.2.2.1, hl⟩ nN g θ1 θ2 d
      have n : loc N (g • P) ≤ Gal (F ⊔ E₀) := loc_le.trans (Gal_anti le)
      by_cases c : g ∈ Gal E₀
      · exact ⟨χ, x, y, Q.res fN le_rfl (((polar_iso a hg θ1).1 c).symm.mono n) (.refl _ _) z⟩
      · exact ⟨χ', x', y', Q.res fN le_rfl ((lattice' ((polar_iso a hg θ1).2 c) i).symm.mono n)
          (.refl _ _) z'⟩ }

theorem stable_potentiallyDiagonalisable (l41 : T.LatticesConnectOverExtension D) : Stable W.pd := by
  rw [I.pd]; exact fun _ _ _ _ _ _ _ a b => Q.pd_of_iso_over_extension l41 a b

theorem simEqW : SimEqW W := by
  intro l _ k P ρ ρ' hl h
  rw [I.simB] at h
  rw [I.pd, I.cris]
  refine ⟨Q.potDiagonalizable_of_simB hl h, fun ⟨_, _, _, _, _, _, a, b⟩ => Q.cris_of hl h a b, ?_⟩
  obtain ⟨-, -, -, -, w, a, b, -⟩ := h.2.2.2.2.2 hl
  exact I.eta l k P ρ ρ' w ⟨h.1, h.2.1, hl⟩ h.2.2.1 h.2.2.2.1 a b

theorem typeAt_of_connects : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ' q t θ, P.IsMaximal →
    (l : Zb) ∉ P → t.Prime → orderOf (q : ZMod t) = m → Tame P t θ → Dec P ≤ Gal k →
    W.simB l k P ρ ρ' → TypeAt k P ρ' q θ → TypeAt k P ρ q θ := by
  intro l _ k P ρ ρ' q t θ hP hl ht ho hθ hD h ⟨Y, hY⟩
  rw [I.simB] at h
  obtain ⟨fd, -, Z, c, -⟩ := (Q.si m l k P _ _).1 h
  refine (typ Q.tm l m k P ρ _ fd hP hl (c hl)).2 q t θ ht ho hθ hD
    ⟨Y * (Matrix.GeneralLinearGroup.map (algebraMap _ _) Z)⁻¹, fun g hg => ?_⟩
  rw [← hY g hg]
  simp only [gen, cj, map_mul, map_inv]
  congr 1; group

theorem unramified_of_simB_trivial : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∉ P → W.simB l k P ρ (fun _ => 1) → Unram k P (gen ρ) := by
  intro l _ k P ρ fd hP hl h
  rw [I.simB] at h
  obtain ⟨-, -, Z, c, -⟩ := (Q.si m l k P _ _).1 h
  exact triv Q.tm l m k P ρ _ fd hP hl (by simp [cj]) (c hl)

theorem stW (L : LocalConditionsStable W) (O : PotentialDiagonalizabilityInputs W X J) : SteinbergLiftStatement W := by
  intro l _ k P ρ R φ fd hP hl hφ s h
  rw [I.simB] at h
  have r := h.2.2.2.1
  obtain ⟨-, -, Z, c, -⟩ := (Q.si m l k P _ _).1 h
  obtain ⟨χ, ⟨-, Y, hY⟩, hχ⟩ := O.lemma71 l k P ρ fd hP r s
  obtain ⟨σ, hσ, -, h2⟩ := L.special_regular l k P ρ fd hP hl r s
  let Z' := Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) Z
  have e : ∀ g, (gen (cj Z ρ) g).val - 1 = Z'.val * ((gen ρ g).val - 1) * Z'⁻¹.val := fun g => by
    simp only [gen, cj, map_mul, map_inv, Z', mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul]
  refine st Q.tm l m k P R _ φ fd hP hl hφ (c hl) (fun τ hτ => ⟨m, ?_⟩) ⟨σ, hσ, fun z => h2 ?_⟩
  · have c := Matrix.aeval_self_charpoly (gen (cj Z ρ) τ).val
    have : (gen (cj Z ρ) τ).val.charpoly = (Polynomial.X - 1) ^ m := by
      have := hY τ (mem_loc_of_mem_inertia_inf_gal hτ)
      rw [show gen (cj Z ρ) τ = Z' * gen ρ τ * Z'⁻¹ by simp [gen, cj, Z'], Units.val_mul, Units.val_mul,
        charpoly_conj, ← charpoly_conj Y, ← Units.val_mul, ← Units.val_mul,
        Matrix.charpoly_of_upperTriangular _ this.1]
      simp [this.2, hχ τ hτ, eps, ST.cyclotomicCharacter_eq_one_of_mem_inertia₃ hP hl hτ.1]
    simpa [this] using c
  · rw [e, Units.conj_pow] at z
    simpa [mul_assoc] using congrArg (fun M => Z'⁻¹.val * M * Z'.val) z

theorem localLiftsConnectAwayFromResidueChar_of (p : T.LiftsConnectAwayFromEll) : LocalLiftsConnectAwayFromEll W := by
  intro l _ k P ρ ρ' fd hP hl a b c d e f g
  rw [I.simB]
  exact Q.of_conn' (X := 1) fd hP hl (by rw [conjRep_one₂]; exact p l m k P ρ ρ' fd hP hl a b c d e f g)

theorem thorne_lifting_of_regular_weights
    (th : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R R' : Rep (m * m) (Ol l)), Odd (m * m) → TR F →
      ImaginaryQuadratic E₀ → Adm F E₀ R → Adm F E₀ R' → X.V.Auto F E₀ l ι R' →
      Iso (Gal (F ⊔ E₀)) (red R) (red R') → Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red R) →
      Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)) →
      (∀ P : Ideal Zb, P.IsMaximal → thorneRelation D (m * m) l (F ⊔ E₀) P R' R) → X.V.Auto F E₀ l ι R)
    (rg : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R' : Rep (m * m) (Ol l)) (P : Ideal Zb),
      Adm F E₀ R' → X.V.Auto F E₀ l ι R' → P.IsMaximal → (l : Zb) ∈ P →
      ∃ h, D.dR (m * m) l (F ⊔ E₀) P R' h ∧ Regular (m * m) P h) :
    ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R R' : Rep (m * m) (Ol l)), Odd (m * m) → TR F →
      ImaginaryQuadratic E₀ → Adm F E₀ R → Adm F E₀ R' → X.V.Auto F E₀ l ι R' →
      Iso (Gal (F ⊔ E₀)) (red R) (red R') → Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red R) →
      Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)) →
      (∀ P : Ideal Zb, P.IsMaximal → X.V.simB l (F ⊔ E₀) P R R') → X.V.Auto F E₀ l ι R := by
  intro F E₀ l _ ι R R' a b c d e f g h i j
  refine th F E₀ l ι R R' a b c d e f g h i fun P hP => ?_
  have s := j P hP
  rw [I.simV] at s
  refine (Q.thorne _ l _ P _ _).2 ⟨Q.symm s, fun hl => ?_⟩
  obtain ⟨w, w1, w2⟩ := rg F E₀ l ι R' P e f hP hl
  obtain ⟨-, -, -, -, v, v1, v2, -⟩ := s.2.2.2.2.2 hl
  have u := (Q.L.uniq _ l _ P _ w v ⟨s.1, hP, hl⟩ s.2.2.2.1 w1).1 v2
  exact ⟨v, v1, fun j x => u j x ▸ w2 j x⟩

omit Q I in
def W1 (W : World m) : World m := { W with
  sim := fun _ _ _ _ _ _ => True
  simB := fun l _ k P ρ ρ' => W.simB l k P ρ ρ' ∧ ((l : Zb) ∈ P → W.cris l k P ρ' → W.cris l k P ρ) }

theorem thmB_of_automorphyLiftingInputs (l41 : T.LatticesConnectOverExtension D) (p : T.LiftsConnectAwayFromEll) (hm : m.Prime) (h2 : m ≠ 2) (nt : NumberTheoryFacts) (Pb : CompatibilityLocalInputs W)
    (T : AutomorphyLiftingInputs W X) (O : PotentialDiagonalizabilityInputs W X J) (l12 : W.IrreducibleOverFiniteExtensions) : W.SelfDualTotallyRealBaseChange := by
  have h3 : 3 ≤ m := by have := hm.two_le; omega
  have T' := liftingLiteratureInputs_of_liftingInputs Q I T
  have se := simEqW Q I
  have C : (W1 W).GaloisRepCompatibility := { Pb.compat with }
  have Pr : W.AutomorphyTheorems := { Pb.printed with seed := O.seed }
  have PL : MaassForm.ExplicitHypotheses.CitedLocalFacts (W1 W) :=
    { Pb.loc with
      stable_potentiallyDiagonalisable := (stable_potentiallyDiagonalisable Q I l41 :)
      simB_eq := fun l _ k P ρ ρ' hl h => ⟨(se l k P ρ ρ' hl h.1).1, h.2 hl, (se l k P ρ ρ' hl h.1).2.2⟩
      typeAt_of_connects := fun l _ k P ρ ρ' q t θ a b c d e f h =>
        typeAt_of_connects Q I l k P ρ ρ' q t θ a b c d e f h.1 }
  have Pr1 : (W1 W).AutomorphyTheorems :=
    { Pr with
      lev := fun F E₀ l _ ι π T ρ a b c d e f g h i j k => by
        obtain ⟨π', x, y, z, w⟩ := Pr.lev F E₀ l ι π T ρ a b c d e f g h i j k
        exact ⟨π', x, y, z, fun P hP => ⟨w P hP, fun hl =>
          (se l _ P _ _ hl (w P hP)).2.1 ((k P hP).2.2 hl)⟩⟩ }
  have Lc : (W1 W).Local (fun _ => 0) :=
    { PL with
      lemma71 := O.lemma71
      prop72 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      prop73 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      sim_unr := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      connects_of_fontaineLaffaille := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      sim_res := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      st_lift := ST.st_lift (W := W1 W) hm.pos nt.kummer PL
      st_of_simB := fun F E₀ π a l _ ι P ρ b c d e =>
        steinberg_of_simB hm.pos Pb.compat Pr Pb.loc (stW Q I Pb.loc O) F E₀ π a l ι P ρ b c d e.1
      st_irr := ST.st_irr (W := W1 W) C PL }
  have H : In (W1 W) J (fun _ => 0) :=
    ⟨nt.cheb, nt.chebDen, nt.classCheb, nt.hermite, tower nt.cheb nt.a21 nt.pt, O.ind, C, Lc, Pr1, l12,
      l92 h3 (residualImageField_of_class C (residualImageClass_of_larsenPink h3 C O.p92)), O.p63, fun l _ k P ρ a b c d => unramified_of_simB_trivial Q I l k P ρ a b c d.1⟩
  exact (TensorProductLifting.thmB_of_goodnessAlongCongruences (W := W1 W) H hm h2 (p93 (W := W1 W) H hm h2
    (LocalLiftingRing.propT_of_localLiftsConnect (W := W) hm h2 nt Pb T' O (localLiftsConnectAwayFromResidueChar_of Q I p) :) T.tho12) : (W1 W).SelfDualTotallyRealBaseChange)
end

open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison MaassForm in
theorem final_of {D : PH} (Q : LiftingRingHypotheses D) (l41 : T.LatticesConnectOverExtension D) (p : T.LiftsConnectAwayFromEll) (X : TensorProductLifting.Model)
    (I : ∀ m h h2, HasConcreteFields D (X.W9 m h h2) (X.X m h h2)) (P : LiteratureHypotheses X)
    (A : SelbergRamanujanHypotheses.Assembled X.toModel) (O : AuxiliaryHypotheses X) :
    (Selberg ∧ Ramanujan) ∧ SelbergMod ∧ RamanujanMod :=
  have l11 := GaloisComparison.link11 X.W P.lf P.af O.l11
  have a := AutomorphicComparison.linkA X.W X.D (fun K n lam v₀ h1 h2 h3 => SelbergRamanujanHypotheses.inputsA (by have := h1.two_le; omega)
    (have p := P.A K n lam v₀ h1 h2 h3
      have ⟨g1, g2, g3, g4, g5, g6, g7⟩ := p.glob
      ⟨p.real, ⟨g1, g2, g3, g4, g5, g6, g7, EisensteinContinuation.N.inAdmL (by have := h1.two_le; omega)
        (WhittakerFunctionals.inSpecL_of _ g5) (A.A K n lam v₀ h1 h2 h3).bdd.2⟩, p.loc, p.fac⟩)
    (A.A K n lam v₀ h1 h2 h3)) P.lf P.af P.gf l11
  have B : SymmetricPowerDeduction.SelfDualPrimeRankBaseChange X.W := GaloisComparison.galoisComparisonImplication_holds X.W fun m hm h2 => ⟨X.W9 m hm h2, ⟨X.C9 m hm h2⟩,
    thmB_of_automorphyLiftingInputs Q (I m hm h2) l41 p hm h2 P.nt (P.nine m hm h2) (P.nineT m hm h2) (O.nine m hm h2)
      (GaloisComparison.lem12Nine X.W m _ hm h2 (X.C9 m hm h2) (GaloisComparison.galoisComparisonOfSerre_holds X.W P.gf P.serre))⟩
  have H : SymmetricPowerDeduction.Hyp X.W := ⟨SymmetricPowerDeduction.main_FieldFacts, P.nt.brauer, P.lf, P.af, P.gf, a.2.1, B, l11,
    GaloisComparison.galoisComparisonOfSerre_holds X.W P.gf P.serre, a.2.2.2⟩
  have h : Selberg ∧ Ramanujan :=
    ⟨selOf X.W X.D A.gl2.2.1 (realDictionaryOfVector_holds X.W X.D P.gl2.1 A.gl2.2.2) (SymmetricPowerDeduction.main_ramanujanSelbergRankTwo H),
      ramOf' A.gl2.1 P.gl2.2.1 (AutomorphicComparison.ramConc X.D P.gl2.2.2 (SymmetricPowerDeduction.main_C3 H))⟩
  ⟨h, selbergMod h.1, ramanujanMod h.2⟩

end LocalLiftingRing
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World TensorProductLifting

namespace LocalLiftingRing
variable {m : ℕ} {W : World m} {X : Ext W} {D : PH}

theorem eta_of (L : Laws D) (η : ∀ (l : ℕ) [Fact l.Prime], HodgeTateWeightFamily l)
    (e : ∀ (l : ℕ) [Fact l.Prime] k P ρ, W.eta l k P ρ ↔ D.dR m l k P ρ (η l)) :
    ∀ (l : ℕ) [Fact l.Prime] k P ρ ρ' h, At l k P → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
      D.dR m l k P ρ h → D.dR m l k P ρ' h → W.eta l k P ρ' → W.eta l k P ρ :=
  fun l _ k P ρ ρ' h t r r' d d' x => (e l k P ρ).2
    ((L.uniq m l k P ρ h _ t r d).2 ((L.uniq m l k P ρ' h _ t r' d').1 ((e l k P ρ').1 x)))

theorem deRham_of_simB (L : Laws D) {n l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb} {ρ ρ' : Rep n (Ol l)}
    (hl : (l : Zb) ∈ P) (s : simB D n l k P ρ ρ') {h} (d : D.dR n l k P ρ h) : D.dR n l k P ρ' h := by
  obtain ⟨-, -, -, -, v, v1, v2, -⟩ := s.2.2.2.2.2 hl
  exact (L.uniq n l k P ρ' v h ⟨s.1, s.2.1, hl⟩ s.2.2.2.1 v2).2
    ((L.uniq n l k P ρ v h ⟨s.1, s.2.1, hl⟩ s.2.2.1 v1).1 d)

theorem pd_of_potentially_crystalline_regular (Q : LiftingRingHypotheses D) (I : HasConcreteFields D W X) (pd : PD W) {l : ℕ} [Fact l.Prime] {k : Fld}
    {P : Ideal Zb} {ρ : Rep m (Ol l)} (t : At l k P) (r : IsRep (loc k P) ρ) (c : IsPotentiallyCrystalline W l k P ρ) {h}
    (d : D.dR m l k P ρ h) (g : Regular m P h) : W.pd l k P ρ := by
  obtain ⟨k', le, f, χ, x, y, z⟩ := pd l k P ρ t.1 t.2.1 t.2.2 r c
  rw [I.simB] at z
  rw [I.cris] at y
  rw [I.pd]
  obtain ⟨-, -, ⟨k₁, l₁, f₁, c₁⟩, -⟩ := z.2.2.2.2.2 t.2.2
  have n : loc k₁ P ≤ loc k' P := loc_mono l₁
  exact ⟨t.1, t.2.1, t.2.2, r, ⟨k₁, le.trans l₁, f₁, c₁, χ, x.mono n,
    (Q.L.res m l k' k₁ P _ _ ⟨f, t.2⟩ ⟨f₁, t.2⟩ n x (x.mono n) (.refl _ _)).1 y,
    Q.res f₁ n (.refl _ _) (.refl _ _) z⟩, h, d, g⟩

end LocalLiftingRing
end
