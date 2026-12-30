import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.CochainStatements
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.Statements
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.FiniteVectorsSmooth
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.HarmonicIndexSign
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.MatrixFrames
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.AdelicSplitting
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.BoundedDomain
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.UnitaryCasimir
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.EllipticElements
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.UnitaryCartanBases
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GelfandInvariants
import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.Statement
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
section
open scoped Matrix Topology Matrix.Norms.Operator
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace ArchimedeanProductCochain
open LocalHarmonicAnalysis SP
def IsHarmonicCochain₂ {G A ι κ δ : Type} [Group G] [TopologicalSpace G] [NormedRing A] [NormedAlgebra ℝ A] [Fintype ι] [LinearOrder ι]
    [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ) (π : UnitaryContinuousRep G)
    (c : Finset ι × δ → π.E) : Prop :=
  c ∈ w.RelativeLieCochains π ∧ ∀ p, S.SmV π (c p) ∧
    ∑ j, S.DL π (S.Y j) (S.DL π (S.Y j) (c p)) - ∑ a, S.DL π (S.X a) (S.DL π (S.X a) (c p)) = (w.cas : ℂ) • c p
def Iso {G : Type} [Group G] [TopologicalSpace G] (Y : SymplecticTransfer.URep G) (π : UnitaryContinuousRep G) : Prop :=
  (⨆ T ∈ BoundedIntertwiners Y π (MonoidHom.id _), LinearMap.range T.toLinearMap).topologicalClosure = ⊤
theorem irr {G : Type} [Group G] [TopologicalSpace G] (X : SymplecticTransfer.URep G) : (ur X).IrrSub ⊤ :=
  ⟨⟨isClosed_univ, fun _ _ _ => trivial⟩, by have := X.nontriv; exact top_ne_bot (α := Submodule ℂ X.E),
    fun W _ h => X.irr W h.1 h.2⟩
section gen
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i)) (s : ℝ) (hs : s = 1 ∨ s = -1) (hS : ∀ i, (S i).s = s)
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (S i).CoefficientSystem (δ i)) (π : UnitaryContinuousRep (∀ i, G i))
theorem deg (hK : KugaInequality) (c0 : I → ℝ) (hc : ∀ i, (S i).CasimirActsByScalar (πi π i) (c0 i))
    (hV : ∀ i, c0 i = (w i).cas → ∀ c ∈ (w i).RelativeLieCochains (πi π i), ∀ p, 2 * p.1.card ≠ Fintype.card (ι i) → c p = 0)
    (c) (h : IsHarmonicCochain₂ (Sym.CoefficientSystem.pi S s hs hS w) π c) (p) (hp : p.1.card ≠ ∑ i, Fintype.card (ι i) / 2) : c p = 0 := by
  by_contra h0
  obtain ⟨P, e⟩ := p
  have hsl := (Sym.CoefficientSystem.pi_mem_Co S s hs hS w π c).1 h.1
  have hle : ∀ i, c0 i ≤ (w i).cas := fun i => hK _ _ _ _ (S i) _ (w i) _ _ (hc i)
    ⟨slc c (fe P) e i, hsl i _ _, fun z => h0 (by rw [← SP.slc_fe_self c P e i, z]; rfl),
      fun q => Sym.smoothVector_factor_of_pi S s hs hS π (h.2 _).1 i⟩
  have hsum : ∑ i, c0 i = ∑ i, (w i).cas := by
    have h1 := Sym.pi_casimirActsByScalar S s hs hS π c0 hc _ (h.2 (P, e)).1
    rw [(h.2 (P, e)).2] at h1
    have h2 := smul_left_injective ℂ h0 h1
    rw [Sym.CoefficientSystem.pi_casimir_eq_sum] at h2
    exact_mod_cast h2.symm
  have heq := (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 hsum
  apply hp
  show P.card = _
  rw [card_eq_sum_card_sigmaFinsetEquiv]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_contra hne
  refine h0 ?_
  rw [← SP.slc_fe_self c P e i]
  refine hV i (heq i hi) _ (hsl i _ _) _ fun h2 => hne ?_
  simp only at h2
  omega
end gen
theorem prod (hK : KugaInequality) (hI : IsotypicCasimirEigenvalue) (hN : ProductCochainNonvanishing) (hCS : UnitaryFactorCohomology.CasimirScalarOnIrreducible) {N : ℕ} (hS : UnitarySymmetricSpaceOneFactor N) {I : Type} [Fintype I]
    [dec : DecidableEq I] (k : I → ℕ) (hV : ∀ i, UnitaryFactorCohomology.V2 N (k i)) (hNV : ∀ i, UnitaryFactorCohomology.NonvanishingOneFactor N (k i)) (sg : I → Fin N → ℤˣ)
    {d : I → ℕ} (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ) (a : I → Fin N → ℤ) (hw : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a i) (ξ i))
    (hAP : ∀ i, IsArithmeticProgressionArrangement (k i) fun t => -((a i t : ℂ) + AutomorphicRepresentationsGL.rhoB N t)) :
    ∃ (ι κ δ : Type) (_ : Fintype ι) (_ : LinearOrder ι) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Fintype δ)
      (_ : DecidableEq δ) (S : Sym (∀ i, UnitaryWhittaker.UC (sgM (sg i))) (I → Matrix (Fin N) (Fin N) ℂ) ι κ) (w : S.CoefficientSystem δ) (D : ℕ),
      UnitarySymmetricSpaceAlgebraic sg ξ S w ∧ (∀ x i, S.r x i = (x i).1.val) ∧
      ∀ (X : SymplecticTransfer.URep (∀ i, UnitaryWhittaker.UC (sgM (sg i)))) (Y : ∀ i, SymplecticTransfer.URep (UnitaryWhittaker.UC (sgM (sg i)))),
        (∀ j, Iso (Y j) ((ur X).comp (MonoidHom.mulSingle (fun i => UnitaryWhittaker.UC (sgM (sg i))) j)
          (continuous_mulSingle (A := fun i => UnitaryWhittaker.UC (sgM (sg i))) j))) →
        (∀ c, IsHarmonicCochain₂ w (ur X) c → ∀ p, p.1.card ≠ D → c p = 0) ∧
        ((∀ j, UnitaryWhittaker.InfChar (Y j) fun t => -((a j t : ℂ) + AutomorphicRepresentationsGL.rhoB N t)) → ∃ c, IsHarmonicCochain₂ w (ur X) c ∧ c ≠ 0) := by
  letI lo : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  obtain rfl : dec = lo.toDecidableEq := Subsingleton.elim _ _
  choose ι κ f1 f2 f3 f4 S w sb B C hC hθ hs hell htr hI1 using fun i => hS (sg i) (d i) (ξ i) (a i) (hw i)
  letI : ∀ i, MeasurableSpace (UnitaryWhittaker.UC (sgM (sg i))) := fun i => borel _
  haveI : ∀ i, BorelSpace (UnitaryWhittaker.UC (sgM (sg i))) := fun i => ⟨rfl⟩
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Sym.pi S 1 (Or.inl rfl) hs, Sym.CoefficientSystem.pi S 1 (Or.inl rfl) hs w, ∑ i, Fintype.card (ι i) / 2,
    ⟨fun x => ?_, fun x => funext fun i => hθ i (x i), rfl, fun x hx h => ?_, fun x => ?_, ?_⟩,
    fun x i => (hC i).r_eq (x i), fun X Y hY => ⟨fun c hc p hp => ?_, fun hY' => ?_⟩⟩
  · rw [Sym.pi_mem_K]; exact forall_congr' fun i => (hC i).K_iff (x i)
  · exact Sym.pi_ell S 1 _ hs x fun i => hell i _ ((Sym.pi_mem_K S 1 _ hs).1 hx i) (h i)
  · rw [Sym.CoefficientSystem.pi_trace]; exact Finset.prod_congr rfl fun i _ => by rw [hI1, one_mul, htr]
  · rw [Sym.CoefficientSystem.pi_I]; exact pm_eq_one_of_forall_eq_one _ hI1
  · choose c0 hc0 using fun i => hCS N (sg i) _ _ (S i) (hC i).r_eq (hC i).K_iff (Y i)
    exact deg S 1 _ hs w (ur X) hK c0 (fun i => hI _ _ _ _ (S i) (Y i) _ _ (hc0 i) (hY i))
      (fun i e => hV i _ _ _ _ _ _ (S i) (w i) (B i) (C i) (hC i) (hAP i) (Y i) _ (e ▸ hc0 i) (hY i)) c hc p hp
  · have h1 := fun i => hNV i _ _ _ _ _ _ (S i) (w i) (B i) (C i) (hC i) (hAP i) (Y i) (hY' i)
    obtain ⟨x, hx, hx0, hsm⟩ := hN I _ _ ι κ S 1 (Or.inl rfl) hs _ w X Y (irr X) (fun i => irr (Y i)) hY fun i => by
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (h1 i).1
      exact ⟨x, hx, hx0, KFiniteVectorsSmooth.smV_of_mem_chevalleyEilenbergAlgebra (hC i).r_eq (KFiniteVectorsSmooth.mem_K_of_mem_KC (hC i)) (Y i) hx⟩
    exact ⟨x, ⟨hx, fun p => ⟨hsm p, Sym.pi_casimirActsByScalar S 1 _ hs (ur X) (fun i => (w i).cas)
      (fun i => hI _ _ _ _ (S i) (Y i) _ _ (h1 i).2 (hY i)) _ (hsm p)⟩⟩, hx0⟩
end ArchimedeanProductCochain
end UnitaryBaseChange
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory
open UnitaryLift (ixE)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open SimpleTraceFormula LocalHarmonicAnalysis
section abs
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ]
  {g : Glob G Gf} {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
theorem HarmonicCochainDegreeSign.of_span {M i I} (H : IsHarm g w (1 : G) M i I) (p)
    (h : ∀ Zs, g.π.IrrSub Zs → ∀ y, (∀ p, i y p ∈ Zs) → i y p = 0) (y) : i y p = 0 := by
  have : (⊤ : Submodule ℂ M.Y) ≤ LinearMap.ker ((LinearMap.proj (R := ℂ) (φ := fun _ => g.π.E) p).comp i) := by
    rw [← H.span]
    exact iSup₂_le fun Zs hZ y hy => h Zs hZ y fun p => hy p trivial
  exact this (Submodule.mem_top (x := y))
theorem HarmonicCochainDegreeSign.exN (hF : FlathDecompositionAt g w) (lg : HasCompactOpenSubgroupBasis Gf) (II : w.I * w.I = 1) (th : g.Th S 1 id) (hθ : ∀ x, g.θ x = x) {M i I}
    (H : IsHarm g w (1 : G) M i I) {Zs X} (hZ : g.π.IrrSub Zs) (hO : IsArchComponent g X Zs) (hne : part g i Zs ≠ ⊥) :
    ∃ N, IsIrreducibleSubrepresentation M N ∧ ∃ e : Module.End ℂ M.Y, ∀ y ∈ N, e y ∈ part g i Zs ∧ (e y = 0 → y = 0) ∧
      ∀ x, e (M.π x y) = M.π x (e y) := by
  obtain ⟨mm, s, -, -, h3⟩ := (hF lg II 1 id th M i I H).2.2 X
  obtain ⟨h4, h5⟩ := h3 Zs hZ hO fun I₀ h0 z hz => by rwa [HarmonicCochainDegreeSign.I0_eq g hθ h0]
  have hm : 0 < mm := Nat.pos_of_ne_zero fun h => hne (h4 h)
  obtain ⟨N, kk, e, hN', -, heq, hind, -, hpart⟩ := h5 hm
  refine ⟨N, hN', e ⟨0, hm⟩, fun y hy => ⟨?_, fun h0 => ?_, fun x => heq _ x y hy⟩⟩
  · rw [hpart]; exact le_iSup (fun j => N.map (e j)) _ ⟨y, hy, rfl⟩
  · have := hind (Pi.single ⟨0, hm⟩ y) (fun j => by
      by_cases h : j = ⟨0, hm⟩
      · subst h; simpa using hy
      · simp [Pi.single_eq_of_ne h]) (by
      rw [Finset.sum_eq_single ⟨0, hm⟩ (fun j _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]; simpa using h0)
    simpa using congrFun this ⟨0, hm⟩
end abs
set_option maxHeartbeats 800000 in
theorem unitaryGroupSideStatement_of_factorCohomology (hA : HarmonicModuleStatement) (e1 : EulerPoincareExists) (e2 : EulerPoincareCasimirEigenvalue) (e3 : EulerPoincareHomotopicToIdentity) (e4 : EulerPoincareDecomposition) (e5 : EulerPoincareLefschetz) (hGeo : Geo) (hP : EllipticOrbitsProper)
    (hR : RegularVanishing) (hF : FiniteLevelHarmonicStatement) (hS : Soft) (hAM : AdelicMatchingOfLocalMatching) (hLM : InertPointwiseMatching) (hSCO : SimpleTraceFormula.SupercuspidalCoefficients) (hAP : SimpleTraceFormula.AdelicToriProperties) (hSO : SimpleTraceFormula.AdelicGroupProperties)
    (hM : UnitaryWhittaker.UnitaryMeasureAll) (hD : UnitaryWhittaker.TDec) (hG : UnitaryWhittaker.EndGlob) (hAd : UnitaryWhittaker.StAdm)
    (hGl : UnitaryLatticeDatum₂) (hK : KugaInequality) (hI : IsotypicCasimirEigenvalue) (hN : ProductCochainNonvanishing) (hCS : UnitaryFactorCohomology.CasimirScalarOnIrreducible) (hY : ∀ N, UnitarySymmetricSpaceOneFactor N)
    (hV : ∀ N, ∃ k0, ∀ k ≥ k0, UnitaryFactorCohomology.V2 N k) (hNV : ∀ N, ∃ k0, ∀ k ≥ k0, UnitaryFactorCohomology.NonvanishingOneFactor N k) : UnitaryGroupSideStatement := by
  intro n hn
  obtain ⟨k1, h1⟩ := hV (2 * n + 1)
  obtain ⟨k2, h2⟩ := hNV (2 * n + 1)
  refine ⟨k1 + k2 + 1, fun E _ _ hE m a k hk => ?_⟩
  have so := hSO E (2 * n + 1)
  have hk1 : ∀ w, 1 ≤ k w := fun w => by have := hk w; omega
  let A := MatrixAlgebraFrames.matrixArchimedeanData (E := E) n
  let Z := MatrixAlgebraFrames.frM n so
  let q : MatFr A Z := MatrixAlgebraFrames.matM n so
  let l : AlgebraicWeight A := UnitaryCoefficientWeight.unitaryWeightPackage A a k hk1
  have hl : ∀ j : A.I, (fun t => -((l.a (A.φ j) t : ℂ) + AutomorphicRepresentationsGL.rhoB _ t)) = UnitaryLift.apL n (a j) (k j) := fun j => UnitaryCoefficientWeight.neg_wv_embedding_add_rho_eq_apL a k j
  have hpl : ∀ j : A.I, UnitaryCoefficientWeight.pl (A.φ j) = j := fun j => UnitaryCoefficientWeight.place_embedding_eq j
  obtain ⟨lH, lG, hg⟩ := hGl hS hSO hSCO hAP hM hD hG hAd hF adelicUnitary_split E n m A Z q l hE hn (fun b => rfl)
    (fun i => by rw [hpl]; rfl) (fun i => MatrixAlgebraFrames.matrixArchimedeanData_S i) (fun v hv x => rfl)
  obtain ⟨ι, κ, δ, _, _, _, _, _, _, S, w, D, hU, hr, hX⟩ := ArchimedeanProductCochain.prod hK hI hN hCS (hY _) (I := A.I) k
    (fun i => h1 _ (by have := hk i; omega)) (fun i => h2 _ (by have := hk i; omega)) A.sg l.ξ (fun i => l.a (A.φ i)) l.hw
    (fun i => by rw [hl]; exact ⟨a i, finCongr (Fintype.card_fin _).symm, fun t => by simp [UnitaryLift.apL]⟩)
  obtain ⟨g, G⟩ := hg ι κ δ S w hU hr
  obtain ⟨-, -, lgH, lgG, -⟩ := hS E (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1) A (by omega)
  have II : w.I * w.I = 1 := by rw [hU.I1, one_mul]
  obtain ⟨M, i, I, H, -, -, htr⟩ := hA e1 e2 e3 e4 A.ArchimedeanUnitaryProduct _ ι κ (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E)) δ g S w G.finiteAdelicGroupCondition G.smoothnessCondition II 1 id G.set.th
  have hdeg : ∀ y p, p.1.card ≠ D → i y p = 0 := fun y p hp => HarmonicCochainDegreeSign.of_span H p (fun Zs hZ y hy => by
    obtain ⟨X, hXi, hO, hYs⟩ := G.comp Zs hZ
    choose Y hYi hYo using hYs
    exact G.dg M i I H Zs X hZ hXi hO D (hX X Y hYo).1 y hy p hp) y
  have hε : ((-1 : ℂ) ^ D) * (-1) ^ D = 1 := by rw [← mul_pow]; simp
  refine ⟨MatrixAlgebraWithInvolution₂ n E, _, _, _, inferInstance, inferInstance, A, Z, q, l, M, (-1) ^ D, hε, fun w => congrArg AutomorphicRepresentationsGL.ms (hl w),
    fun c hc => UnitaryTraceIdentity.unitary_traceIdentity_of_kernel_trace Z hGeo e5 hS hP hR hAM hLM hSCO hE hn l q c hc g S w G.set G.cusp M I H.hm _ hε
      (HarmonicCochainDegreeSign.I_eq g w G.θ hU.s hU.I1 H D hdeg) htr, fun κ' ψ σ0 hinf σ 𝒲 z hT => ?_⟩
  obtain ⟨Zs, hZ, hic, hloc⟩ := G.int M i I H κ' ψ σ0 σ 𝒲 z hT
  obtain ⟨X, hXi, hO, hYs⟩ := G.comp Zs hZ
  choose Y hYi hYo using hYs
  have hne := G.nv M i I H Zs X hZ hXi hO ((hX X Y hYo).2 fun j => by
    rw [hl]; exact hic X hXi hO j (Y j) (hYi j) (hYo j) _ (by rw [hpl]; exact hinf j))
  obtain ⟨N, hN', he⟩ := HarmonicCochainDegreeSign.exN (hF A.ArchimedeanUnitaryProduct _ ι κ (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E)) δ g S w) G.finiteAdelicGroupCondition II G.set.th G.θ H hZ hO hne
  exact ⟨N, hN', hloc N hN' he⟩
end UnitaryBaseChange
end
end
section
open Matrix UnitaryWhittaker
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
abbrev unitarySymmetricSpace : Sym (UC (Sg sg)) (ComplexFinMatrix N) (NoncompactBasisIndex sg) (IK sg) := symUOf sg (loc sg) (maximalCompact_mem_closure_exp sg) (indefiniteUnitary_mem_closure_exp sg)
theorem unitarySymmetricSpace_maximalCompact : (unitarySymmetricSpace sg).K = RealUnitaryMaximalCompact (Sg sg) := rfl
theorem unitarySymmetricSpace_matrix (x) : (unitarySymmetricSpace sg).r x = mat x := rfl
theorem unitarySymmetricSpace_involution (x) : (unitarySymmetricSpace sg).θ x = x := rfl
theorem unitarySymmetricSpace_sign : (unitarySymmetricSpace sg).s = 1 := rfl
theorem unitarySymmetricSpace_elliptic_of_separable {k : UC (Sg sg)} (hk : k ∈ RealUnitaryMaximalCompact (Sg sg)) (hs : (mat k).charpoly.Separable) : (unitarySymmetricSpace sg).Ell k :=
  ⟨hk, det_one_sub_unitaryAdjointP_ne_zero sg hk hs, fun x hx => ell_uniq sg hk hs x hx, fun _ hQ => ell_prop sg hk hs hQ⟩
theorem unitaryCartanBases_X_eq : (unitaryCartanBases sg).X = fun a => ((unitarySymmetricSpace sg).X a).1 := rfl
theorem unitaryCartanBases_Y_eq : (unitaryCartanBases sg).Y = fun i => ((unitarySymmetricSpace sg).Y i).1 := rfl
theorem unitaryCartanBases_c_eq : (unitaryCartanBases sg).c = (unitarySymmetricSpace sg).c := rfl
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix UnitaryWhittaker Filter Topology
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
open UnitaryBaseChange.Wt
variable {N d : ℕ} (sg : Fin N → ℤˣ) {a : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ}

def RestrictToUnitary (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) : UC (Sg sg) →* Matrix (Fin d) (Fin d) ℂ := ξ.comp (UC (Sg sg)).subtype
theorem WU_apply₂ (x : UC (Sg sg)) : RestrictToUnitary sg ξ x = ξ x.1 := rfl

theorem exU_val (Z : gU sg) (t : ℝ) : (exU sg Z t).1 = AutomorphicRepresentationsGL.matrixExpGL Z.1 t := Units.ext (by
  rw [AutomorphicRepresentationsGL.Loc.expG_val, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl)

theorem restrictToUnitary_locally_contDiff (hA : Alg ξ) (p q) (x : UC (Sg sg)) : ∃ F : ComplexFinMatrix N → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ᶠ y in 𝓝 x, RestrictToUnitary sg ξ y p q = F (mat y) := by
  obtain ⟨F₁, a1, a2, -⟩ := exists_contDiffOn_alg_entry hA p q
  have op : IsOpen {X : ComplexFinMatrix N | IsUnit X} := Units.isOpen
  obtain ⟨F, f1, f2⟩ := loc_ext op a1 (x := mat x) x.1.isUnit
  exact ⟨F, f1, ((continuous_unitary_mat (S := Sg sg)).tendsto x).eventually f2 |>.mono fun y hy => (a2 y.1).trans hy⟩

theorem der_W (hA : Alg ξ) (Z : gU sg) (p q) :
    HasDerivAt (fun t => RestrictToUnitary sg ξ (exU sg Z t) p q) (dX ξ Z.1 p q) 0 := by
  refine (hA.has Z.1 p q).congr_of_eventuallyEq (.of_forall fun t => ?_)
  show ξ (exU sg Z t).1 p q = _
  rw [exU_val]

theorem casimir_unitary_eq_smul_one (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : ∑ i, dX ξ (Y sg i) * dX ξ (Y sg i) - ∑ b, dX ξ (X sg b) * dX ξ (X sg b) =
    (((casimirEigenvalue a).re / 2 : ℝ) : ℂ) • 1 := by
  obtain ⟨L, hL⟩ := (hwA h).lin
  have v := val_self h 2
  rw [tr2] at v
  have c := casimir_indefiniteUnitary_eq sg L
  simp only [hL] at c
  rw [c]
  have e : ∑ x, ∑ y, fE L x y = UnitaryWhittaker.pp (fun i => (a i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) 2 • 1 := by
    simp only [fE, hL]; exact v
  rw [e, Complex.ofReal_div, casimirEigenvalue_real, casimirEigenvalue, smul_smul]
  congr 1
  push_cast; ring

def cfU {l gk gg} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : (symUOf sg l gk gg).CoefficientSystem (Fin d) where
  W := RestrictToUnitary sg (xiU h)
  sm p q x := restrictToUnitary_locally_contDiff sg (hwA (isHW_xiU h)) p q x
  dW Z := dX (xiU h) Z.1
  hasDerivAtCoefficient Z p q := der_W sg (hwA (isHW_xiU h)) Z p q
  herm i := by
    show (dX (xiU h) (Y sg i))ᴴ = dX (xiU h) (Y sg i)
    rw [conjTranspose_dX (hwA (isHW_xiU h)) (xiU_unitary h), (noncompactBasis_mem sg i).1]
  unit k hk := xiU_unitary h k.1 (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (conjTranspose_mul_self_of_mem_KC sg hk))
  cas := (casimirEigenvalue a).re / 2
  casimirEq := casimir_unitary_eq_smul_one sg (isHW_xiU h)
  I := 1
  I_eq x := by rw [Matrix.one_mul, Matrix.mul_one]; rfl
variable {l : ∀ V ∈ 𝓝 (0 : gU sg), {x | ∃ Z ∈ V, x = exU sg Z 1} ∈ 𝓝 (1 : UC (Sg sg))}
  {gk : ∀ k ∈ RealUnitaryMaximalCompact (Sg sg), k ∈ Subgroup.closure {x | ∃ (Z : gU sg) (t : ℝ) (y : IK sg → ℝ),
      Z.1 = ∑ a, y a • X sg a ∧ x = exU sg Z t}}
  {gg : ∀ x, x ∈ Subgroup.closure {g | ∃ Z t, g = exU sg Z t}}
theorem unitaryCoefficientSystem_I (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : (cfU sg (l := l) (gk := gk) (gg := gg) h).I = 1 := rfl
theorem unitaryCoefficientSystem_W (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (x) : (cfU sg (l := l) (gk := gk) (gg := gg) h).W x = xiU h x.1 := rfl
theorem unitaryCoefficientSystem_dW (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (Z) : (cfU sg (l := l) (gk := gk) (gg := gg) h).dW Z = dX (xiU h) Z.1 := rfl
theorem cfU_casimir (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : (cfU sg (l := l) (gk := gk) (gg := gg) h).cas = (casimirEigenvalue a).re / 2 := rfl
theorem unitaryCoefficientSystem_trace (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (x) : ((cfU sg (l := l) (gk := gk) (gg := gg) h).W x).trace = (ξ x.1).trace := trace_xiU h x.1

def dL (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ := (hwA (isHW_xiU h)).lin.choose
theorem highestWeightDerivative_apply (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (Z) : dL h Z = dX (xiU h) Z := (hwA (isHW_xiU h)).lin.choose_spec Z

def unitaryInfinitesimalData (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : UnitaryBaseChange.Coef (ι := Fin N) (Fin d) (fun i => -((a i : ℂ) + AutomorphicRepresentationsGL.rhoB N i)) where
  ξ := dL h
  br Z W := by simp only [highestWeightDerivative_apply]; exact lie_dX_commutator (hwA (isHW_xiU h)) Z W
  adj p q := by
    rw [highestWeightDerivative_apply, highestWeightDerivative_apply, conjTranspose_dX (hwA (isHW_xiU h)) (xiU_unitary h), conjTranspose_single, star_one]
  int p v z hv he := int_of (hwA (isHW_xiU h)) p hv (by rw [← highestWeightDerivative_apply]; exact he)
  inf m := by simp only [highestWeightDerivative_apply]; exact trace_pow_dual_gelfand_invariant (isHW_xiU h) m
  ne := by
    obtain ⟨-, -, v, v0, -⟩ := isHW_xiU h
    by_contra hn
    exact v0 (funext fun i => absurd ⟨i⟩ hn)
theorem unitaryInfinitesimalData_apply (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (Z) : (unitaryInfinitesimalData h).ξ Z = dX (xiU h) Z := highestWeightDerivative_apply h Z

end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
end
end
section
open Matrix UnitaryWhittaker
open scoped Matrix.Norms.Operator
noncomputable section
namespace UnitaryBaseChange
open IndefiniteUnitarySymmetricSpace
theorem unitarySymmetricSpace_one_factor (N : ℕ) : UnitarySymmetricSpaceOneFactor N := fun s d ξ a h =>
  ⟨NoncompactBasisIndex s, IK s, inferInstance, inferInstance, inferInstance, inferInstance, unitarySymmetricSpace s, cfU s h, sb s, unitaryCartanBases s, unitaryInfinitesimalData h,
    ⟨signBool_eq_iff s, fun _ => rfl, fun k => (mem_realUnitaryMaximalCompact (S := IndefiniteUnitarySymmetricSpace.Sg s) (g := k)).trans mul_eq_one_comm, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun Z => (unitaryInfinitesimalData_apply h Z.1).symm, 2, two_pos, casimir_tensor_entry s⟩,
    fun _ => rfl, rfl, fun _ hk hs => unitarySymmetricSpace_elliptic_of_separable s hk hs, unitaryCoefficientSystem_trace s h, rfl⟩
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.KugaCasimir
open SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
section
variable (L : LG G A) (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
theorem int_t' {a : A → ℂ} (ha : L.Test a) {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {f : G → Z}
    (hf : Continuous f) : Integrable (fun g => a (L.r g) • f g) ν :=
  (ha.cont.smul hf).integrable_of_hasCompactSupport ha.2.smul_right
theorem approx1 {U} (hU : U ∈ 𝓝 (1 : G)) : ∃ a : A → ℝ, L.Test (fun M => a M) ∧ (∀ M, 0 ≤ a M) ∧
    ∫ g, a (L.r g) ∂ν = 1 ∧ ∀ g, a (L.r g) ≠ 0 → g ∈ U := by
  obtain ⟨K, k1, k2⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V, hV, s⟩ := mem_comap.1 (L.emb.isInducing.nhds_eq_comap 1 ▸ inter_mem hU k2)
  obtain ⟨δ, d0, hδ⟩ := Metric.mem_nhds_iff.1 hV
  let b : ContDiffBump (L.r 1) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have sp : ∀ g, b (L.r g) ≠ 0 → g ∈ U ∩ K := fun g hg => s (hδ (b.support_eq ▸ hg))
  have cs : HasCompactSupport fun g => b (L.r g) := HasCompactSupport.intro k1 fun g hg => by
    by_contra e; exact hg (sp g e).2
  have p : 0 < ∫ g, b (L.r g) ∂ν := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    (b.continuous.comp L.emb.continuous) cs (fun _ => b.nonneg) (by
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]; simp)
  refine ⟨fun M => (∫ g, b (L.r g) ∂ν)⁻¹ * b M, ⟨Complex.ofRealCLM.contDiff.comp (contDiff_const.mul b.contDiff),
    (cs.mul_left (f := fun _ => (∫ g, b (L.r g) ∂ν)⁻¹)).comp_left (g := Complex.ofReal) rfl⟩,
    fun M => mul_nonneg (inv_pos.2 p).le b.nonneg, by rw [integral_const_mul, inv_mul_cancel₀ p.ne'],
    fun g hg => (sp g (right_ne_zero_of_mul hg)).1⟩
theorem approx2 {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {f : G → B} (hf : Continuous f)
    {δ : ℝ} (hδ : 0 < δ) : ∃ a, L.Test a ∧ ‖∫ g, a (L.r g) • f g ∂ν - f 1‖ ≤ δ := by
  obtain ⟨a, a1, a2, a3, a4⟩ := approx1 L ν (U := {g | ‖f g - f 1‖ ≤ δ})
    (((hf.sub continuous_const).norm.tendsto' 1 0 (by simp)).eventually_le_const hδ)
  have ia : Integrable (fun g => a (L.r g)) ν := by simpa using (a1.cont.integrable_of_hasCompactSupport (μ := ν) a1.2).re
  refine ⟨_, a1, ?_⟩
  have : ∫ g, ((a (L.r g) : ℝ) : ℂ) • f g ∂ν - f 1 = ∫ g, ((a (L.r g) : ℝ) : ℂ) • (f g - f 1) ∂ν := by
    simp only [smul_sub]
    rw [integral_sub (int_t' L ν a1 hf) (int_t' L ν a1 continuous_const), integral_smul_const, integral_complex_ofReal, a3]
    simp
  rw [this]
  refine (norm_integral_le_of_norm_le (ia.mul_const δ) (.of_forall fun g => ?_)).trans_eq (by
    rw [integral_mul_const, a3, one_mul])
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (a2 _)]
  by_cases e : a (L.r g) = 0
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (a4 g e) (a2 _)
variable {L}
theorem gard' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {a}
    (ha : L.Test a) {f : G → E} (hf : Continuous f) : IsLocallySmooth L fun y => ∫ g, a (L.r (g * y)) • f g ∂ν := fun x => by
  obtain ⟨N, n1, n2⟩ := exists_compact_mem_nhds x
  have hC := IsCompact.mul ha.2 n1.inv
  refine ⟨fun M => ∫ g in tsupport (fun g => a (L.r g)) * N⁻¹, (fun p : A × A × E => a (p.2.1 * p.1) • p.2.2) (M, (L.r g, f g)) ∂ν,
    contDiff_infty.2 fun n => EisensteinContinuation.M.contDiff_parametric_setIntegral ν hC (L.emb.continuous.prodMk hf) n _
      (fun p : A × A × E => a (p.2.1 * p.1) • p.2.2) (contDiff_infty.1 ?_ n),
    mem_of_superset n2 fun y hy => ?_⟩
  · exact (ha.1.comp (contDiff_snd.fst.mul contDiff_fst)).smul contDiff_snd.snd
  · simp only [mem_setOf, ← map_mul]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport (f := fun g => a (L.r g)), zero_smul]
    exact fun e => hg ⟨_, e, y⁻¹, inv_mem_inv.2 hy, by simp⟩
end
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ}
theorem exists_gardingVector_near (π : UnitaryContinuousRep G) (v : π.E) {ε : ℝ} (h : 0 < ε) : ∃ u ∈ SmoothVectors₄ S π, ‖u - v‖ ≤ ε := by
  let ν : Measure G := (Measure.haar : Measure G).inv
  have cf : Continuous fun g : G => π.ρ g⁻¹ v := (π.cont v).comp continuous_inv
  obtain ⟨a, a1, a2⟩ := approx2 S.toLG ν cf h
  refine ⟨_, ?_, by simpa only [inv_one, π.one] using a2⟩
  have : (fun y => π.ρ y (∫ g, a (S.r g) • π.ρ g⁻¹ v ∂ν)) = fun y => ∫ g, a (S.r (g * y)) • π.ρ g⁻¹ v ∂ν := funext fun y => by
    rw [← π.L_apply, ← (π.L y).integral_comp_comm (int_t' S.toLG ν a1 cf), ← integral_mul_right_eq_self _ y]
    simp [UnitaryContinuousRep.L_apply, ← π.mul]
  show IsLocallySmooth _ _
  rw [this]; exact gard' ν a1 cf
theorem dense_smoothVectors (π : UnitaryContinuousRep G) : Dense (SmoothVectors₄ S π : Set π.E) := Metric.dense_iff.2 fun v ε h => by
  obtain ⟨u, u1, u2⟩ := exists_gardingVector_near (S := S) π v (half_pos h)
  exact ⟨u, by rw [Metric.mem_ball, dist_eq_norm]; exact u2.trans_lt (half_lt_self h), u1⟩
theorem T_mem {σ π : UnitaryContinuousRep G} {T : σ.E →L[ℂ] π.E} (hT : ∀ g u, T (σ.ρ g u) = π.ρ g (T u)) {y} (hy : y ∈ SmoothVectors₄ S σ) :
    T y ∈ SmoothVectors₄ S π := by
  have := IsLocallySmooth.comp (L := S.toLG) hy (T.restrictScalars ℝ).contDiff
  show IsLocallySmooth S.toLG fun g => π.ρ g (T y)
  simpa only [ContinuousLinearMap.coe_restrictScalars', hT] using this
theorem intertwiner_lieDerivative_comm {σ π : UnitaryContinuousRep G} {T : σ.E →L[ℂ] π.E} (hT : ∀ g u, T (σ.ρ g u) = π.ρ g (T u)) {y} (hy : y ∈ SmoothVectors₄ S σ) (Z) :
    S.DL π Z (T y) = T (S.DL σ Z y) := by
  have := cL T (hD0 hy Z)
  simp only [hT] at this
  exact this.deriv
theorem T_Cas {σ π : UnitaryContinuousRep G} {T : σ.E →L[ℂ] π.E} (hT : ∀ g u, T (σ.ρ g u) = π.ρ g (T u)) {c : ℝ} (hc : S.CasimirActsByScalar σ c)
    {y} (hy : y ∈ SmoothVectors₄ S σ) : ∑ i, S.DL π (S.Y i) (S.DL π (S.Y i) (T y)) - ∑ a, S.DL π (S.X a) (S.DL π (S.X a) (T y)) =
      (c : ℂ) • T y := by
  have e : ∀ Z, S.DL π Z (S.DL π Z (T y)) = T (S.DL σ Z (S.DL σ Z y)) := fun Z => by
    rw [intertwiner_lieDerivative_comm hT hy, intertwiner_lieDerivative_comm hT (DL_mem_smooth hy Z)]
  simp only [e, ← map_sum, ← map_sub]
  rw [hc y hy, map_smul]
end UnitaryBaseChange.KugaCasimir
namespace UnitaryBaseChange
open SmoothVectorEstimates KugaCasimir
theorem kuga_inequality : KugaInequality := by
  intro G A ι κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S δ _ _ w π c hc ⟨x, hx, h0, hs⟩
  let y : Finset ι × δ → SmoothVectors₄ S π := fun p => ⟨x p, hs p⟩
  have hy : y ∈ SmoothInvariantCochains π w := hx
  have en : ∑ p, ‖ds π w y p‖ ^ 2 + ∑ p, ‖dd π w y p‖ ^ 2 = (w.cas - c) * ∑ p, ‖y p‖ ^ 2 := by
    have := congrArg (ip y) (kuga w hc hy)
    rw [map_add, ip_dd_eq_ip_ds, ip_conj_symm₂ (ds π w (dd π w y)) y, ← ip_dd_eq_ip_ds w (dd π w y), ← ip_conj_symm₂] at this
    simp only [map_smul, ip_self_eq_sum_norm_sq, smul_eq_mul] at this
    exact_mod_cast this
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
  have pos : 0 < ∑ p, ‖y p‖ ^ 2 := Finset.sum_pos' (fun _ _ => by positivity) ⟨p, Finset.mem_univ _, by
    have : ‖y p‖ ≠ 0 := norm_ne_zero_iff.2 fun e => hp (congrArg Subtype.val e)
    positivity⟩
  have n1 : 0 ≤ ∑ p, ‖ds π w y p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have n2 : 0 ≤ ∑ p, ‖dd π w y p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  by_contra e
  nlinarith [mul_pos (sub_pos.2 (not_le.1 e)) pos]
theorem isotypic_casimir_eigenvalue : IsotypicCasimirEigenvalue := by
  intro G A ι κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S Y π c hY hW v hv
  set e : π.E := (∑ i, S.DL π (S.Y i) (S.DL π (S.Y i) v) - ∑ a, S.DL π (S.X a) (S.DL π (S.X a) v)) - (c : ℂ) • v with he
  have perp : ∀ T ∈ BoundedIntertwiners Y π (MonoidHom.id _), ∀ u, ⟪e, T u⟫_ℂ = 0 := fun T hT => by
    have hT' : ∀ g u, T ((ur Y).ρ g u) = π.ρ g (T u) := hT
    have key := congrFun (Continuous.ext_on (dense_smoothVectors (S := S) (ur Y))
      (f := fun u => ⟪e, T u⟫_ℂ) (g := fun _ => 0) (by fun_prop) continuous_const fun u hu => ?_)
    · exact key
    · have h1 : ⟪(CasimirOnSmoothVectors S π ⟨v, hv⟩).1, T u⟫_ℂ = ⟪v, (CasimirOnSmoothVectors S π ⟨T u, T_mem hT' hu⟩).1⟫_ℂ :=
        Cas_sym (S := S) (π := π) ⟨v, hv⟩ ⟨T u, T_mem hT' hu⟩
      rw [Cas_coe, Cas_coe] at h1
      simp only at h1
      rw [T_Cas hT' hY hu] at h1
      show ⟪e, T u⟫_ℂ = 0
      rw [he, inner_sub_left, h1, inner_smul_left, inner_smul_right]
      simp
  have hle : (⨆ T ∈ BoundedIntertwiners Y π (MonoidHom.id _), LinearMap.range T.toLinearMap) ≤ (ℂ ∙ e)ᗮ :=
    iSup₂_le fun T hT => by
      rintro _ ⟨u, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (perp T hT u)
  have hm : e ∈ (ℂ ∙ e)ᗮ := by
    have := Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
    rw [hW] at this
    exact this trivial
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 hm))
end UnitaryBaseChange
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace TensorCochainNonvanishing
open LocalHarmonicAnalysis SymplecticTransfer
variable {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]

theorem exL (A : URep G) (π : UnitaryContinuousRep H) (j : G →* H) {a : A.E} (a1 : ‖a‖ = 1) :
    ∃ L : A.E →ₗ[ℂ] (π.E →L[ℂ] π.E),
      (∀ g u y, L (A.ρ g u) y = π.ρ (j g) (L u y)) ∧
      (∀ h, (∀ g, h * j g = j g * h) → ∀ u y, L u (π.ρ h y) = π.ρ h (L u y)) ∧
      (∀ u u', ∀ y ∈ MEv A π j a, ∀ y' ∈ MEv A π j a, ⟪L u y, L u' y'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪y, y'⟫_ℂ) := by
  have a0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [a1]; simp)
  have aa : ⟪a, a⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, a1]; simp
  obtain ⟨Φ, hΦ, hu⟩ := exists_intertwinerValues_equiv_intertwiners A π j a0
  have := (isClosed_intertwinerValues (A := A) (π := π) (j := j) a0).completeSpace_coe
  have key : ∀ (m m' : MEv A π j a) u u', ⟪(Φ m).1 u, (Φ m').1 u'⟫_ℂ = ⟪m, m'⟫_ℂ * ⟪u, u'⟫_ℂ := fun m m' u u' => by
    obtain ⟨c, -, hc⟩ := hom_inner (Φ m).2 (Φ m').2
    have e := hc a a
    rw [hΦ, hΦ, aa, mul_one] at e
    rw [hc, ← e]; rfl
  have nrm : ∀ (m : MEv A π j a) u, ‖(Φ m).1 u‖ = ‖m‖ * ‖u‖ := fun m u => by
    have e := key m m u u
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
    have e' : ‖(Φ m).1 u‖ ^ 2 = (‖m‖ * ‖u‖) ^ 2 := by
      rw [mul_pow]; exact_mod_cast e
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 e'
  let P := (MEv A π j a).orthogonalProjection
  let L0 : A.E → π.E →ₗ[ℂ] π.E := fun u =>
    { toFun := fun y => (Φ (P y)).1 u
      map_add' := fun y y' => by simp
      map_smul' := fun c y => by simp }
  have bd : ∀ u y, ‖L0 u y‖ ≤ ‖u‖ * ‖y‖ := fun u y => by
    show ‖(Φ (P y)).1 u‖ ≤ _
    rw [nrm, mul_comm]
    exact mul_le_mul_of_nonneg_left ((MEv A π j a).norm_orthogonalProjection_apply_le y) (norm_nonneg _)
  let L : A.E →ₗ[ℂ] (π.E →L[ℂ] π.E) :=
    { toFun := fun u => (L0 u).mkContinuous ‖u‖ (bd u)
      map_add' := fun u u' => by ext y; simp [L0]
      map_smul' := fun c u => by ext y; simp [L0] }
  have Lap : ∀ u y, L u y = (Φ (P y)).1 u := fun u y => rfl
  have Pm : ∀ y ∈ MEv A π j a, ((P y : MEv A π j a) : π.E) = y := fun y hy => by
    show (MEv A π j a).starProjection y = y
    exact Submodule.starProjection_eq_self_iff.2 hy
  refine ⟨L, fun g u y => ?_, fun h c u y => ?_, fun u u' y hy y' hy' => ?_⟩
  · rw [Lap, Lap]; exact (Φ (P y)).2 g u
  · have m : π.L h ∘L (Φ (P y)).1 ∈ BoundedIntertwiners A π j := fun g u => by
      show π.ρ _ ((Φ (P y)).1 _) = π.ρ _ (π.ρ _ ((Φ (P y)).1 u))
      rw [(Φ (P y)).2, ← π.mul, ← π.mul, c]
    have e : (⟨π.L h ∘L (Φ (P y)).1, m⟩ : BoundedIntertwiners A π j).1 a = (P (π.ρ h y)).1 := by
      show π.ρ h ((Φ (P y)).1 a) = _
      rw [hΦ]
      exact (intertwinerValues_starProjection_comm c y).symm
    rw [Lap, Lap, hu _ _ e]; rfl
  · rw [Lap, Lap, key]
    rw [Submodule.coe_inner, Pm y hy, Pm y' hy', mul_comm]
end TensorCochainNonvanishing
end UnitaryBaseChange
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace TensorCochainNonvanishing
open LocalHarmonicAnalysis SymplecticTransfer
variable {I : Type} [Fintype I] [dI : DecidableEq I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

theorem mulSingle_mul_comm_of_ne {i k : I} (ne : i ≠ k) (a : G i) (b : G k) :
    (Pi.mulSingle i a : ∀ i, G i) * Pi.mulSingle k b = Pi.mulSingle k b * Pi.mulSingle i a :=
  mul_mulSingle_comm_of_eq_one (Pi.mulSingle_eq_of_ne ne.symm _) b

structure Dat (X : URep (∀ i, G i)) (Y : ∀ i, URep (G i)) where
  a : ∀ i, (Y i).E
  L : ∀ i, (Y i).E →ₗ[ℂ] (X.E →L[ℂ] X.E)
  x : X.E
  xx : ⟪x, x⟫_ℂ = 1
  mem : ∀ i, x ∈ MEv (Y i) (ur X) (MonoidHom.mulSingle G i) (a i)
  hom : ∀ i g u y, L i ((Y i).ρ g u) y = X.ρ (Pi.mulSingle i g) (L i u y)
  cm : ∀ i (h : ∀ i, G i), (∀ g, h * Pi.mulSingle i g = Pi.mulSingle i g * h) →
    ∀ u y, L i u (X.ρ h y) = X.ρ h (L i u y)
  inn : ∀ i u u', ∀ y ∈ MEv (Y i) (ur X) (MonoidHom.mulSingle G i) (a i),
    ∀ y' ∈ MEv (Y i) (ur X) (MonoidHom.mulSingle G i) (a i), ⟪L i u y, L i u' y'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪y, y'⟫_ℂ

theorem exDat (X : URep (∀ i, G i)) (Y : ∀ i, URep (G i))
    (h : ∀ i, ∃ T ∈ BoundedIntertwiners (Y i) (ur X) (MonoidHom.mulSingle G i), T ≠ 0) : Nonempty (Dat X Y) := by
  have ea : ∀ i, ∃ a : (Y i).E, ‖a‖ = 1 := fun i => by
    have := (Y i).nontriv
    exact exists_norm_eq (Y i).E zero_le_one
  choose a a1 using ea
  have a0 : ∀ i, a i ≠ 0 := fun i => norm_ne_zero_iff.1 (by rw [a1]; simp)
  have aa : ∀ i, ⟪a i, a i⟫_ℂ = 1 := fun i => by rw [inner_self_eq_norm_sq_to_K, a1]; simp
  have hp : ∀ i, ∃ x : X.E, ∀ g, X.co x x (MonoidHom.id _ (Pi.mulSingle i g)) = (Y i).co (a i) (a i) g := fun i => by
    obtain ⟨T, hT, T0⟩ := h i
    have t0 : T (a i) ≠ 0 := fun e => T0 (hom_zero hT (a0 i) e)
    obtain ⟨c, -, hc⟩ := hom_inner hT hT
    have r0 : (‖T (a i)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 t0
    have hcc : c = (‖T (a i)‖ : ℂ) ^ 2 := by
      have := hc (a i) (a i)
      rw [aa, mul_one, inner_self_eq_norm_sq_to_K] at this
      simpa using this.symm
    refine ⟨((‖T (a i)‖ : ℂ))⁻¹ • T (a i), fun g => ?_⟩
    have e := hT g (a i)
    simp only [URep.co, MonoidHom.id_apply, map_smul, inner_smul_left, inner_smul_right]
    have e2 : X.ρ (Pi.mulSingle i g) (T (a i)) = T ((Y i).ρ g (a i)) := e.symm
    rw [e2, hc, hcc]
    simp only [map_inv₀, Complex.conj_ofReal]
    field_simp
  obtain ⟨x, x0, hx⟩ := prod_co (MonoidHom.id _) Function.surjective_id Y a a0 X hp
  have co1 : ∀ i, (Y i).co (a i) (a i) 1 = 1 := fun i => by
    simp only [URep.co, map_one]; exact aa i
  have xx : ⟪x, x⟫_ℂ = 1 := by
    have := hx 1
    simp only [URep.co, map_one, Pi.one_apply] at this
    refine Eq.trans this (Finset.prod_eq_one fun i _ => aa i)
  have mem : ∀ i, x ∈ MEv (Y i) (ur X) (MonoidHom.mulSingle G i) (a i) := fun i => by
    have : ∀ g, ⟪x, (ur X).ρ (MonoidHom.mulSingle G i g) x⟫_ℂ = (Y i).co (a i) (a i) g := fun g => by
      have e := hx (Pi.mulSingle i g)
      rw [Finset.prod_eq_single i (fun k _ hk => by rw [Pi.mulSingle_eq_of_ne hk]; exact co1 k)
        (fun n => absurd (Finset.mem_univ i) n), Pi.mulSingle_eq_same] at e
      exact e
    obtain ⟨T, Ta, hT⟩ := gns (Y i) (ur X) (MonoidHom.mulSingle G i) (a i) x (a0 i) this
    exact ⟨⟨T.toContinuousLinearMap, hT⟩, Ta⟩
  choose L l1 l2 l3 using fun i => exL (Y i) (ur X) (MonoidHom.mulSingle G i) (a1 i)
  exact ⟨⟨a, L, x, xx, mem, l1, fun i h c => l2 i h c, l3⟩⟩

namespace Dat
variable {X : URep (∀ i, G i)} {Y : ∀ i, URep (G i)} (D : Dat X Y)

def F (l : List I) (u : ∀ i, (Y i).E) : X.E := l.foldr (fun i y => D.L i (u i) y) D.x

theorem F_nil (u : ∀ i, (Y i).E) : D.F [] u = D.x := rfl
theorem F_cons (i : I) (l : List I) (u : ∀ i, (Y i).E) : D.F (i :: l) u = D.L i (u i) (D.F l u) := rfl

theorem F_mem (k : I) (u : ∀ i, (Y i).E) (l : List I) (h : k ∉ l) :
    D.F l u ∈ MEv (Y k) (ur X) (MonoidHom.mulSingle G k) (D.a k) := by
  induction l with
  | nil => exact D.mem k
  | cons i t ih =>
    have ne : k ≠ i := fun e => h (e ▸ List.mem_cons_self)
    exact intertwinerValues_map_mem (D.L i (u i)) (fun g y => D.cm i _ (fun g' => mulSingle_mul_comm_of_ne ne g g') _ y) _
      (ih fun e => h (List.mem_cons_of_mem _ e))

theorem F_indep (k : I) (v : (Y k).E) (u : ∀ i, (Y i).E) (l : List I) (h : k ∉ l) :
    D.F l (Function.update u k v) = D.F l u := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    have ne : i ≠ k := fun e => h (e ▸ List.mem_cons_self)
    rw [F_cons, F_cons, Function.update_of_ne ne, ih fun e => h (List.mem_cons_of_mem _ e)]

theorem F_inner (u u' : ∀ i, (Y i).E) (l : List I) (h : l.Nodup) :
    ⟪D.F l u, D.F l u'⟫_ℂ = (l.map fun i => ⟪u i, u' i⟫_ℂ).prod := by
  induction l with
  | nil => simpa [F_nil] using D.xx
  | cons i t ih =>
    have h' := List.nodup_cons.1 h
    rw [F_cons, F_cons, D.inn _ _ _ _ (D.F_mem i u t h'.1) _ (D.F_mem i u' t h'.1), ih h'.2]; simp

theorem F_add (k : I) (v v' : (Y k).E) (u : ∀ i, (Y i).E) (l : List I) (h : l.Nodup) (hk : k ∈ l) :
    D.F l (Function.update u k (v + v')) = D.F l (Function.update u k v) + D.F l (Function.update u k v') := by
  induction l with
  | nil => cases hk
  | cons i t ih =>
    have h' := List.nodup_cons.1 h
    by_cases e : i = k
    · subst e
      simp only [F_cons, Function.update_self, D.F_indep i _ u t h'.1, map_add, add_apply]
    · have : k ∈ t := (List.mem_cons.1 hk).resolve_left (Ne.symm e)
      simp only [F_cons, Function.update_of_ne e, ih h'.2 this, map_add]

theorem F_smul (k : I) (c : ℂ) (v : (Y k).E) (u : ∀ i, (Y i).E) (l : List I) (h : l.Nodup) (hk : k ∈ l) :
    D.F l (Function.update u k (c • v)) = c • D.F l (Function.update u k v) := by
  induction l with
  | nil => cases hk
  | cons i t ih =>
    have h' := List.nodup_cons.1 h
    by_cases e : i = k
    · subst e
      simp only [F_cons, Function.update_self, D.F_indep i _ u t h'.1, map_smul, smul_apply]
    · have : k ∈ t := (List.mem_cons.1 hk).resolve_left (Ne.symm e)
      simp only [F_cons, Function.update_of_ne e, ih h'.2 this, map_smul]

theorem F_hom (k : I) (g : G k) (v : (Y k).E) (u : ∀ i, (Y i).E) (l : List I) (h : l.Nodup) (hk : k ∈ l) :
    D.F l (Function.update u k ((Y k).ρ g v)) = X.ρ (Pi.mulSingle k g) (D.F l (Function.update u k v)) := by
  induction l with
  | nil => cases hk
  | cons i t ih =>
    have h' := List.nodup_cons.1 h
    by_cases e : i = k
    · subst e
      simp only [F_cons, Function.update_self, D.F_indep i _ u t h'.1]
      exact D.hom i g v _
    · have : k ∈ t := (List.mem_cons.1 hk).resolve_left (Ne.symm e)
      simp only [F_cons, Function.update_of_ne e, ih h'.2 this]
      exact D.cm i _ (fun g' => mulSingle_mul_comm_of_ne (Ne.symm e) g g') _ _

def M : MultilinearMap ℂ (fun i => (Y i).E) X.E where
  toFun := D.F Finset.univ.toList
  map_update_add' := fun {inst} u k v v' => by
    have e : inst = dI := Subsingleton.elim _ _
    subst e
    exact D.F_add k v v' u _ (Finset.nodup_toList _) (by simp)
  map_update_smul' := fun {inst} u k c v => by
    have e : inst = dI := Subsingleton.elim _ _
    subst e
    exact D.F_smul k c v u _ (Finset.nodup_toList _) (by simp)

theorem M_inner (u u' : ∀ i, (Y i).E) : ⟪D.M u, D.M u'⟫_ℂ = ∏ i, ⟪u i, u' i⟫_ℂ := by
  show ⟪D.F _ u, D.F _ u'⟫_ℂ = _
  rw [D.F_inner _ _ _ (Finset.nodup_toList _), Finset.prod_map_toList]

theorem M_norm (u : ∀ i, (Y i).E) : ‖D.M u‖ = ∏ i, ‖u i‖ := by
  have e := D.M_inner u u
  simp only [inner_self_eq_norm_sq_to_K] at e
  have e' : ‖D.M u‖ ^ 2 = (∏ i, ‖u i‖) ^ 2 := by
    rw [← Finset.prod_pow]; exact_mod_cast e
  exact (pow_left_inj₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _) two_ne_zero).1 e'

def T : ContinuousMultilinearMap ℂ (fun i => (Y i).E) X.E :=
  D.M.mkContinuous 1 fun u => by rw [one_mul, D.M_norm]

theorem T_apply (u : ∀ i, (Y i).E) : D.T u = D.M u := rfl
theorem T_inner (u u' : ∀ i, (Y i).E) : ⟪D.T u, D.T u'⟫_ℂ = ∏ i, ⟪u i, u' i⟫_ℂ := D.M_inner u u'
theorem T_norm (u : ∀ i, (Y i).E) : ‖D.T u‖ = ∏ i, ‖u i‖ := D.M_norm u
theorem T_hom (k : I) (g : G k) (v : (Y k).E) (u : ∀ i, (Y i).E) :
    D.T (Function.update u k ((Y k).ρ g v)) = X.ρ (Pi.mulSingle k g) (D.T (Function.update u k v)) :=
  D.F_hom k g v u _ (Finset.nodup_toList _) (by simp)

theorem T_prod (g : ∀ i, G i) (u : ∀ i, (Y i).E) : D.T (fun i => (Y i).ρ (g i) (u i)) = X.ρ g (D.T u) := by
  have key : ∀ s : Finset I, D.T (fun i => if i ∈ s then (Y i).ρ (g i) (u i) else u i) =
      X.ρ (s.piecewise g 1) (D.T u) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, if_false, Finset.piecewise_empty]
      exact ((ur X).one _).symm
    | insert k s hk ih =>
      have e1 : (fun i => if i ∈ insert k s then (Y i).ρ (g i) (u i) else u i) =
          Function.update (fun i => if i ∈ s then (Y i).ρ (g i) (u i) else u i) k ((Y k).ρ (g k) (u k)) := funext fun i => by
        by_cases e : i = k
        · subst e; simp
        · simp [e, Function.update_of_ne e]
      have e2 : Function.update (fun i => if i ∈ s then (Y i).ρ (g i) (u i) else u i) k (u k) =
          fun i => if i ∈ s then (Y i).ρ (g i) (u i) else u i := funext fun i => by
        by_cases e : i = k
        · subst e; simp [hk]
        · simp [Function.update_of_ne e]
      have e3 : (insert k s).piecewise g 1 = Pi.mulSingle k (g k) * s.piecewise g 1 := funext fun i => by
        by_cases e : i = k
        · subst e; simp [hk]
        · simp [e, Finset.piecewise_insert_of_ne]
      rw [e1, D.T_hom, e2, ih, e3]
      exact ((ur X).mul _ _ _).symm
  have := key Finset.univ
  simpa only [Finset.mem_univ, if_true, Finset.piecewise_univ] using this
end Dat
end TensorCochainNonvanishing
end UnitaryBaseChange
end
end
section
open scoped InnerProductSpace Kronecker
open MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open LocalHarmonicAnalysis SymplecticTransfer UnitaryBaseChange.SP SmoothVectorEstimates

theorem TensorCochainNonvanishing.Co_map {G A ι κ δ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ}
    [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ) {π π' : UnitaryContinuousRep G} (R : π.E →ₗ[ℂ] π'.E)
    (hR : ∀ k ∈ S.K, ∀ u, R (π.ρ k u) = π'.ρ k (R u)) {c : Finset ι × δ → π.E} (hc : c ∈ w.RelativeLieCochains π) :
    (fun p => R (c p)) ∈ w.RelativeLieCochains π' := by
  rw [mem_Co] at hc ⊢
  intro k hk
  funext p
  have e := congrFun (hc k hk) p
  conv_rhs => rw [← e]
  show ∑ q, _ • rE π' k (R (c q)) = R (∑ q, _ • rE π k (c q))
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul]
  exact congrArg _ (hR k hk _).symm

theorem nvp : ProductCochainNonvanishing := by
  intro I _ _ G A ι κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S s hs hS δ _ _ w X Y hX hY hH hc
  have h0 : ∀ i, ∃ T ∈ BoundedIntertwiners (Y i) (ur X) (MonoidHom.mulSingle G i), T ≠ 0 := fun i => by
    by_contra hn
    push Not at hn
    have e := hH i
    have z : (⨆ T ∈ BoundedIntertwiners (Y i) ((ur X).comp (MonoidHom.mulSingle G i) (continuous_mulSingle (A := G) i))
        (MonoidHom.id _), LinearMap.range T.toLinearMap) = ⊥ := by
      refine iSup₂_eq_bot.2 fun T hT => ?_
      have : T = 0 := hn T (fun g u => hT g u)
      subst this
      simp
    have b : (⊥ : Submodule ℂ X.E).topologicalClosure = ⊥ :=
      IsClosed.submodule_topologicalClosure_eq (by simp)
    have := X.nontriv
    rw [z] at e
    exact bot_ne_top (b.symm.trans e)
  let D := (TensorCochainNonvanishing.exDat X Y h0).some
  choose c cCo c0 cS using hc
  let u : (∀ i, Finset (ι i)) → (∀ i, δ i) → ∀ i, (Y i).E := fun F d i => c i (F i, d i)
  refine ⟨fun p => D.T (u (fe p.1) p.2), ?_, ?_, ?_⟩
  · rw [Sym.CoefficientSystem.pi_mem_Co]
    intro i0 F d
    have e : slc (fun p : Finset (Σₗ i, ι i) × (∀ i, δ i) => D.T (u (fe p.1) p.2)) F d i0 =
        fun q => D.T.toMultilinearMap.toLinearMap (u F d) i0 (c i0 q) := funext fun q => by
      show D.T _ = D.T _
      congr 1
      funext i
      by_cases h : i = i0
      · subst h; simp [u]
      · simp [u, Function.update_of_ne h]
    rw [e]
    refine TensorCochainNonvanishing.Co_map (w i0) (π := ur (Y i0)) (π' := πi (ur X) i0) _ (fun k _ v => ?_) (cCo i0)
    exact D.T_hom i0 k v (u F d)
  · intro e
    have : ∀ i, ∃ p, c i p ≠ 0 := fun i => by
      by_contra hn
      push Not at hn
      exact c0 i (funext hn)
    choose p hp using this
    have e1 := congrFun e (fe.symm fun i => (p i).1, fun i => (p i).2)
    have e2 : ‖D.T (u (fe (fe.symm fun i => (p i).1)) fun i => (p i).2)‖ = 0 := by
      rw [show D.T (u (fe (fe.symm fun i => (p i).1)) fun i => (p i).2) = 0 from e1]; simp
    rw [D.T_norm, Finset.prod_eq_zero_iff] at e2
    obtain ⟨i, -, hi⟩ := e2
    refine hp i (norm_eq_zero.1 ?_)
    simpa [u] using hi
  · intro p g0
    choose f hf hev using fun i => cS i (fe p.1 i, p.2 i) (g0 i)
    refine ⟨fun a => D.T fun i => f i (a i), ?_, ?_⟩
    · exact ((D.T.restrictScalars ℝ).contDiff).comp
        (contDiff_pi.2 fun i => (hf i).comp (contDiff_pi.1 contDiff_id i))
    · have := eventually_all.2 fun i => ((continuous_apply i).tendsto g0).eventually (hev i)
      filter_upwards [this] with y hy
      refine (D.T_prod y _).symm.trans ?_
      congr 1
      funext i
      exact hy i
end UnitaryBaseChange
end
end
section
namespace UnitaryBaseChange
theorem unitaryGroupSideStatement_of_latticeDatum (hA : HarmonicModuleStatement) (e1 : EulerPoincareExists) (e2 : EulerPoincareCasimirEigenvalue) (e3 : EulerPoincareHomotopicToIdentity) (e4 : EulerPoincareDecomposition) (e5 : EulerPoincareLefschetz) (hGeo : Geo) (hP : EllipticOrbitsProper)
    (hR : RegularVanishing) (hF : FiniteLevelHarmonicStatement) (hS : Soft) (hAM : AdelicMatchingOfLocalMatching) (hLM : InertPointwiseMatching) (hV : StV) (hNV : ExistsInvariantCochain) (hSCO : SimpleTraceFormula.SupercuspidalCoefficients) (hAP : SimpleTraceFormula.AdelicToriProperties)
    (hSO : SimpleTraceFormula.AdelicGroupProperties) (hM : UnitaryWhittaker.UnitaryMeasureAll) (hD : UnitaryWhittaker.TDec) (hG : UnitaryWhittaker.EndGlob) (hAd : UnitaryWhittaker.StAdm) (hGl : UnitaryLatticeDatum₂) : UnitaryGroupSideStatement :=
  unitaryGroupSideStatement_of_factorCohomology hA e1 e2 e3 e4 e5 hGeo hP hR hF hS hAM hLM hSCO hAP hSO hM hD hG hAd hGl kuga_inequality isotypic_casimir_eigenvalue nvp UnitaryFactorCohomology.casimirScalarOnIrreducible_holds unitarySymmetricSpace_one_factor
    (fun N => (UnitaryFactorCohomology.V1_of hV N).imp fun _ h k hk => UnitaryFactorCohomology.V2_of (h k hk)) (UnitaryFactorCohomology.eventually_nonvanishingOneFactor hNV)
end UnitaryBaseChange
end
