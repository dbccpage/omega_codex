import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.UnitaryCentraliser
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.InertAndSplitPlaces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryClasses.GramDeterminants
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace DefiniteSpectralSide

theorem cS_top (N a : ℕ) : cS N a N = 1 := by
  unfold cS
  have : Finset.powersetCard N (Finset.univ : Finset (Fin N)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin N))
  rw [this]; simp

theorem A0_p {E : Type} [Field E] [NumberField E] [IsCMField E] (n : ℕ) (i : (A0 E n).I) : (A0 E n).p i = n + 1 := by
  simp [Arc.p, A0]

theorem gap {N a : ℕ} (s : Fin a ↪o Fin N) (k : ℕ) : ∀ i j : Fin a, i.val + k = j.val → (s i).val + k ≤ (s j).val := by
  induction k with
  | zero => intro i j h; have : i = j := Fin.ext (by omega); subst this; simp
  | succ k ih =>
    intro i j h
    have hj : j.val - 1 < a := by have := j.2; omega
    have h1 := ih i ⟨j.val - 1, hj⟩ (by simp; omega)
    have h2 : (⟨j.val - 1, hj⟩ : Fin a) < j := by
      rw [Fin.lt_def]; simp; omega
    have h3 := s.strictMono h2
    rw [Fin.lt_def] at h3
    omega

theorem sub_anti {N a : ℕ} (l : Fin N → ℤ) (hl : Antitone l) (S : Finset (Fin N)) (h : S.card = a) :
    Antitone (sub l S a) := by
  intro i j hij
  simp only [sub, dif_pos h]
  have h1 : l (S.orderEmbOfFin h j) ≤ l (S.orderEmbOfFin h i) := hl ((S.orderEmbOfFin h).monotone hij)
  have h2 := gap (S.orderEmbOfFin h) (j.val - i.val) i j (by have : i.val ≤ j.val := hij; omega)
  have h3 : i.val ≤ j.val := hij
  omega

section ok
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E} {R R' : Finset (Pl E)} {X : SpectralExpansionFamily E N}

theorem expansion_mono_places (h : X.Ok W R) (h' : R ⊆ R') : X.Ok W R' where
  lin := h.lin
  nsp := fun i w hw hR => h.nsp i w hw fun e => hR (h' e)
  sph := fun i w hw hR => h.sph i w hw fun e => hR (h' e)
  ae := h.ae
  fin := h.fin

theorem cj0 {w : Pl E} : IsCompactConjugationInvariant (0 : GLv (Fin N) w → ℂ) :=
  ⟨⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩, fun _ _ _ => rfl⟩

theorem th0 (h : X.Ok W R) (i : X.ι) {w : Pl E} (hw : w ∈ W.W) : X.θ i w 0 = 0 := by
  have := h.lin i w hw 0 0 (-1) cj0 cj0
  simpa using this
end ok

section reg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N} (q : HermitianMatrixFrame A)

theorem reg_of (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) (u : Pl E)
    (h : (cp u (q.e (x⁻¹ * rationalUnitaryInclusion b * x).1)).val.charpoly.Separable) : IsRegularSemisimpleUnit (E := E) N b.1 := by
  set P : E[X] := (UnitaryOrbitalIntegral.g0 q b.1).val.charpoly with hP
  have c1 : (q.e (rat b.1)).val.charpoly = P.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    have e := UnitaryOrbitalIntegral.Fi_ratU_eq_gA q b
    rw [UnitaryOrbitalIntegral.conjugatedFrameEmbedding_apply, UnitaryOrbitalIntegral.val_rationalUnitary] at e
    rw [← UnitaryOrbitalIntegral.char_conj q.x₀ (q.e (rat b.1)), e]
    show ((UnitaryOrbitalIntegral.g0 q b.1).val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).charpoly = _
    rw [Matrix.charpoly_map]
  have c2 : (q.e (x⁻¹ * rationalUnitaryInclusion b * x).1).val.charpoly = P.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    have e : (q.e (x⁻¹ * rationalUnitaryInclusion b * x).1) = (q.e x.1)⁻¹ * q.e (rat b.1) * q.e x.1 := by
      simp [map_mul, map_inv, UnitaryOrbitalIntegral.val_rationalUnitary]
    rw [e, UnitaryOrbitalIntegral.char_conj, c1]
  rw [TwistedConjugacyHermitianForms.charpoly_cp u _ c2] at h
  have sP : P.Separable := (Polynomial.separable_map _).1 h
  have mp : minpoly E b.1.val = P := by
    rw [← minpoly.algEquiv_eq q.α b.1.val]
    exact TwistedConjugacyHermitianForms.mp_eq _ sP
  refine ⟨mp ▸ sP, ?_⟩
  rw [mp, hP]
  show (q.α b.1.val).charpoly.natDegree = N
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem local_ne_zero_of_productTestFunction_ne_zero₂ {W : UnitaryTraceComparison.Half E} {τ : ProductTestFunction₅ E N} (hS : SimpleTraceFormula.Soft E N) {g : SimpleTraceFormula.GF E N} {u : Pl E} (hu : u ∈ W.W) (h : fG W τ g ≠ 0) :
    τ.f u (cp u g) ≠ 0 := by
  intro e
  apply h
  unfold fG
  split_ifs with hI
  · rw [finprod_mem_def]
    refine finprod_eq_zero _ u (by rw [Set.mulIndicator_of_mem hu, e]) ?_
    refine Filter.eventually_cofinite.1 ?_
    filter_upwards [OrbitalEulerProduct.f_ae hS τ g] with w hw
    by_cases h' : w ∈ W.W
    · rw [Set.mulIndicator_of_mem h', hw]
    · exact Set.mulIndicator_of_notMem h' _
  · rfl
end reg

section val
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {W : UnitaryTraceComparison.Half E}

theorem val_eq (h0 : LocalInputs₃) (hC : UnitaryEllipticCount₂) (hFR : StandardFrameExistence) (hU : UnitaryLift.Unr E) {l : AlgebraicWeight₂ (A0 E n)} (D : DefiniteUnitaryForms₂ l) {ι : Type} {c : ι → ℕ}
    {Y : ι → Submodule ℂ D.M.Y} {σ : ι → ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)} (g : UnitaryTraceExpansion D.q D.M W ι c Y σ) (τ : ProductTestFunction₅ E (n + 1))
    (hτ : ∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) :
    (auxiliaryDatum ι (fun i => (c i : ℂ)) σ).val W τ = ∑ a ∈ Finset.range (n + 2), EndoscopicKappaSum W a (wt l) τ := by
  have S : SoftAt (A0 E n) := h0.2.2.2.2.1 E (StandardMatrixAlgebra E (n + 1)) (n + 1) (A0 E n) (Nat.succ_pos n)
  have hS : SimpleTraceFormula.Soft E (n + 1) := h0.2.2.2.1 E (n + 1)
  have hLG : SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1))) := S.2.2.2.1
  obtain ⟨u, huW, hur⟩ := hτ
  let μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1))) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨hr, hT⟩ := D.tr.2 μ hμ
  obtain ⟨hl, t1⟩ := g.tr μ hμ hr τ
  have t2 := hT (fun x => fG W τ (D.q.e x)) hl (fun b x h => by
    have h1 := local_ne_zero_of_productTestFunction_ne_zero₂ hS huW h
    exact reg_of D.q b x u (hur _ h1))
  have t3 := hC E (n + 1) (StandardMatrixAlgebra E (n + 1)) (A0 E n) D.q (Nat.succ_pos n) hU (hFR.1 E n).1 l μ hμ hr W τ
  have hV : μ.real {g | D.q.e g.1 ∈ EverywhereIntegralSet E (n + 1)} ≠ 0 := by
    have e : {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) | D.q.e g.1 ∈ EverywhereIntegralSet E (n + 1)} = (UnitaryOrbitalIntegral.U1 D.q : Set _) :=
      Set.ext fun _ => (UnitaryOrbitalIntegral.mem_U1 D.q).symm
    rw [e]
    have o := UnitaryOrbitalIntegral.U1_open D.q S
    have k := UnitaryOrbitalIntegral.U1_cpt D.q S
    have p : 0 < μ (UnitaryOrbitalIntegral.U1 D.q : Set _) := o.measure_pos μ ⟨1, one_mem _⟩
    exact (ENNReal.toReal_pos p.ne' k.measure_lt_top.ne).ne'
  have e := t1.symm.trans (t2.trans t3)
  have hc : ((μ.real {g | D.q.e g.1 ∈ EverywhereIntegralSet E (n + 1)} : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hV
  have e2 := mul_left_cancel₀ hc e
  rw [e2]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [A0_p, cS_top]
end val
end DefiniteSpectralSide
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace DefiniteSpectralSide

section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {W : UnitaryTraceComparison.Half E} {R : Finset (Pl E)}

def Sta (W : UnitaryTraceComparison.Half E) (R : Finset (Pl E)) (n : ℕ) (lw : Wt E (n + 1)) : Prop :=
  ∃ X : SpectralExpansionFamily E (n + 1), X.Ok W R ∧ X.Rep W (St W lw) ∧ ∀ S u lam τ, R ⊆ S → u ∈ S → u ∈ W.W → IsRegularUnitOutside W S u τ →
    X.part W S lam τ ≠ 0 → ∃ B, IsIsobaricOfWeightAndSatakeSystem W lw lam B

theorem card_pos_of {N : ℕ} (hN : 0 < N) {A : AutomorphicTensorProduct.Isob E} (h : AutomorphicTensorProduct.rank A = N) : 1 ≤ Multiset.card A := by
  by_contra c
  have : A = 0 := Multiset.card_eq_zero.1 (by omega)
  subst this
  simp [AutomorphicTensorProduct.rank] at h
  omega

theorem card_tw (χ : AutomorphicRepresentationsGL.Hecke E) (A : AutomorphicTensorProduct.Isob E) : Multiset.card (AutomorphicTensorProduct.twI χ A) = Multiset.card A := by
  simp [AutomorphicTensorProduct.twI]

theorem part_zero {N : ℕ} {X : SpectralExpansionFamily E N} (ok : X.Ok W R) {S : Finset (Pl E)} {lam : Pl E → Multiset ℂ} {τ : ProductTestFunction₅ E N}
    {w : Pl E} (hw : w ∈ W.W) (h : ∀ i, X.θ i w (τ.f w) = 0) : X.part W S lam τ = 0 := by
  unfold SpectralExpansionFamily.part
  refine finsum_mem_of_eqOn_zero fun i _ => ?_
  show X.c i * X.tm W i τ = 0
  rw [ExpansionSeparation.expansionTerm_eq_zero_of_local_eq_zero ok i τ w hw (h i), mul_zero]

theorem box_step (h0 : LocalInputs₃) (hHL : HeckePreservesSpherical) (hHCT : HeckeConstantTerms) (hTRF : TestFunctionTransfer) (hSEP : SatakeSystemSeparation) (hEU : OrbitalEulerProduct₂) (hBOX : BoxProductProperties) (hTwi : CuspFormTwists₂)
    {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ) (hR : UnrOff μ R) (hU : UnitaryLift.Unr E) (a b : ℕ) (l : Wt E (a + 1 + (b + 1)))
    (S : AutomorphicRepresentationsGL.CP E → Finset (Fin (a + 1 + (b + 1)))) (hS : ∀ i, (S i).card = a + 1)
    (h1 : Sta W R a fun i => sub (l i) (S i) (a + 1)) (h2 : Sta W R b fun i => sub (l i) (S i)ᶜ (b + 1)) :
    ∃ Y : SpectralExpansionFamily E (a + 1 + (b + 1)), Y.Ok W R ∧ Y.Rep W (StableBoxProduct W μ (fun i => sub (l i) (S i) (a + 1)) fun i => sub (l i) (S i)ᶜ (b + 1)) ∧
      ∀ S₀ u lam τ, R ⊆ S₀ → u ∈ S₀ → u ∈ W.W → IsRegularUnitOutside W S₀ u τ → (Y.part W S₀ lam τ ≠ 0 → IsNoncuspidalSystem W l lam) ∧
        ((∃ w ∈ S₀, w ∈ W.W ∧ CuspLoc (τ.f w)) → Y.part W S₀ lam τ = 0) := by
  obtain ⟨X₁, ok₁, rp₁, is₁⟩ := h1
  obtain ⟨X₂, ok₂, rp₂, is₂⟩ := h2
  obtain ⟨hvalidY, rpY, sy⟩ := hBOX h0 hHL hHCT hTRF hSEP hEU E hU (a + 1) (b + 1) W R μ X₁ X₂ hR ok₁ ok₂
  refine ⟨_, hvalidY, rpY _ _ rp₁ rp₂, fun S₀ u lam τ hRS hu huW hG => ⟨fun hne => ?_, ?_⟩⟩
  · obtain ⟨lA, lB, g, k, hg, hk, n₁, n₂, hl⟩ := (sy S₀ u lam τ hRS hu hG).1 hne
    obtain ⟨A, iA⟩ := is₁ S₀ u lA g hRS hu huW hg n₁
    obtain ⟨B, iB⟩ := is₂ S₀ u lB k hRS hu huW hk n₂
    have ev : ∀ᶠ w in cofinite, w ∈ W.W → lam w = twistedParameterSum μ (a + 1) (b + 1) w (lA w) (lB w) := by
      filter_upwards [S₀.finite_toSet.eventually_cofinite_notMem] with w hw hwW
      exact hl w hwW (by simpa using hw)
    obtain ⟨χ, χ', -, iso⟩ := (hTwi E W).2 (a + 1) (b + 1) μ l S lA lB lam A B hμ hS iA iB ev
    refine ⟨_, ?_, iso⟩
    rw [Multiset.card_add, card_tw, card_tw]
    have := card_pos_of (Nat.succ_pos a) iA.1
    have := card_pos_of (Nat.succ_pos b) iB.1
    omega
  · rintro ⟨w, -, hwW, hc⟩
    have e := (hTRF h0.2.2.1 E w (a + 1) (b + 1) μ).2.2.2.1 (Nat.succ_pos a) (Nat.succ_pos b) (τ.f w) (τ.cj w).1 hc
    refine part_zero hvalidY hwW fun p => ?_
    show X₁.θ p.1 w (fun x => X₂.θ p.2 w fun y => leviTransfer μ (τ.f w) x y) = 0
    rw [e]
    have e1 : (fun x => X₂.θ p.2 w fun y => (0 : GLv (Fin (a + 1)) w → GLv (Fin (b + 1)) w → ℂ) x y) = 0 := by
      funext x
      exact DefiniteSpectralSide.th0 ok₂ p.2 hwW
    rw [e1]
    exact DefiniteSpectralSide.th0 ok₁ p.1 hwW

theorem iso_of (hHp : HpAll) (hSys : Sys) (hTwi : CuspFormTwists₂) {n : ℕ} (bs : IsLargeCMField E (n + 1)) (l : AlgebraicWeight₂ (A0 E n)) {X : SpectralExpansionFamily E (n + 1)}
    (ok : X.Ok W R) (rp : X.Rep W (St W (wt l))) {S : Finset (Pl E)} {u : Pl E} {lam : Pl E → Multiset ℂ} {τ : ProductTestFunction₅ E (n + 1)}
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (hG : IsRegularUnitOutside W S u τ) (hX : X.part W S lam τ ≠ 0) (hNC : ¬ IsNoncuspidalSystem W (wt l) lam) :
    ∃ B, IsIsobaricOfWeightAndSatakeSystem W (wt l) lam B := by
  obtain ⟨μ', M, I, sp, hx⟩ := hHp E n bs l
  obtain ⟨c, hc⟩ := hx W
  have e := (hSys E n bs l μ' M I W c sp hc X R ok rp S u lam τ hRS hu huW hG).1 hNC
  have hp : (hex c).part W S lam τ ≠ 0 := by
    rw [← e]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hX
  have : ∃ Pi, (hex c).In W S lam Pi ∧ c Pi ≠ 0 := by
    by_contra hn
    apply hp
    unfold SpectralExpansionFamily.part
    refine finsum_mem_of_eqOn_zero fun i hi => ?_
    have : c i = 0 := by
      by_contra h'
      exact hn ⟨i, hi, h'⟩
    show c i * _ = 0
    rw [this, zero_mul]
  obtain ⟨Pi, hin, hcP⟩ := this
  have co := (hc.coh Pi hcP).1
  obtain ⟨i1, i2, i3⟩ := ((hTwi E W).1 (n + 1) (Nat.succ_pos n) (wt l) l.a Pi (fun _ => rfl) l.cj co).1
  refine ⟨_, i1, i2, ?_⟩
  filter_upwards [i3, S.finite_toSet.eventually_cofinite_notMem] with w h1 hw hwW
  have hs := hin w hwW (by simpa using hw)
  have e2 : AutomorphicTensorProduct.sat (Pi.loc w) = lam w := by
    have hs' : (if (Pi.loc w).Sph then some (AutomorphicTensorProduct.sat (Pi.loc w)) else none) = some (lam w) := hs
    split_ifs at hs' with h'
    exact Option.some.inj hs'
  have := h1 hwW
  rw [e2] at this
  exact this

theorem asm (h0 : LocalInputs₃) (hHL : HeckePreservesSpherical) (hSEP : SatakeSystemSeparation) {n : ℕ} {J : Type} [Fintype J] (ξ : J → ℂ) (Yb : J → SpectralExpansionFamily E (n + 1))
    (G : SpectralExpansionFamily E (n + 1)) (lw : Wt E (n + 1)) (okG : G.Ok W R) (hvalidY : ∀ j, (Yb j).Ok W R)
    (Gv : ∀ τ : ProductTestFunction₅ E (n + 1), (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → G.val W τ = 2 * St W lw τ + ∑ j, ξ j * (Yb j).val W τ) :
    ∃ X : SpectralExpansionFamily E (n + 1), X.Ok W R ∧ X.Rep W (St W lw) ∧ ∀ S lam τ,
      2 * X.part W S lam τ = G.part W S lam τ - ∑ j, ξ j * (Yb j).part W S lam τ := by
  let z : Option J → ℂ := fun o => o.elim (1 / 2) fun j => -(1 / 2) * ξ j
  let Y : Option J → SpectralExpansionFamily E (n + 1) := fun o => o.elim G Yb
  have okA : ∀ o, (Y o).Ok W R := fun o => by cases o with
    | none => exact okG
    | some j => exact hvalidY j
  obtain ⟨ok, hv⟩ := (hSEP h0.2.2.1 hHL E (n + 1) W R).2 (Option J) z Y okA
  refine ⟨_, ok, fun τ hτ => ?_, fun S lam τ => ?_⟩
  · rw [(hv τ).1, Fintype.sum_option]
    show _ = 1 / 2 * G.val W τ + ∑ j, -(1 / 2) * ξ j * (Yb j).val W τ
    rw [Gv τ hτ]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  · rw [((hv τ).2 S lam), Fintype.sum_option]
    show 2 * (1 / 2 * G.part W S lam τ + ∑ j, -(1 / 2) * ξ j * (Yb j).part W S lam τ) = _
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
end
end DefiniteSpectralSide
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula

namespace DefiniteSpectralSide
section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {W : UnitaryTraceComparison.Half E} {R : Finset (Pl E)}

def KeyAt (W : UnitaryTraceComparison.Half E) (R : Finset (Pl E)) (n : ℕ) : Prop := IsLargeCMField E (n + 1) → ∀ (l : AlgebraicWeight₂ (A0 E n)) (D : DefiniteUnitaryForms₂ l) (ι : Type) (c : ι → ℕ)
  (Y : ι → Submodule ℂ D.M.Y) (σ : ι → ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)),
  UnitaryTraceExpansion D.q D.M W ι c Y σ → ∃ X : SpectralExpansionFamily E (n + 1), X.Ok W R ∧ X.Rep W (St W (wt l)) ∧
  ∀ S u lam τ, R ⊆ S → u ∈ S → u ∈ W.W → IsRegularUnitOutside W S u τ → (X.part W S lam τ ≠ 0 → ∃ B, IsIsobaricOfWeightAndSatakeSystem W (wt l) lam B) ∧
    ((¬ IsNoncuspidalSystem W (wt l) lam ∨ ∃ w ∈ S, w ∈ W.W ∧ CuspLoc (τ.f w)) →
      (auxiliaryDatum ι (fun i => c i) σ).part W S lam τ = 2 * X.part W S lam τ)

theorem isLargeCMField_mono {a b : ℕ} (h : a ≤ b) (bs : IsLargeCMField E b) : IsLargeCMField E a :=
  ⟨⟨bs.1.1, fun w hw => le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 h) 2) (bs.1.2 w hw)⟩,
    le_trans (Nat.add_le_add_right (Nat.div_le_div_right h) 1) bs.2.1, bs.2.2⟩

theorem sta_of_keyAt (h0 : LocalInputs₃) (hHL : HeckePreservesSpherical) (hLocalTraceProperties : LocalTraceProperties) (hFR : StandardFrameExistence) (hGPK : UnitarySpectralExpansion) (hGD : DefiniteGroupStatement) {m : ℕ} (K : KeyAt W R m)
    (bs : IsLargeCMField E (m + 1)) (lw : Wt E (m + 1)) (ha : ∀ i, Antitone (lw i)) : Sta W R m lw := by
  obtain ⟨l', rfl⟩ := hFR.2 E (StandardMatrixAlgebra E (m + 1)) (m + 1) (A0 E m) (Nat.succ_pos m) lw ha
  obtain ⟨q, hq, -, -⟩ := (hFR.1 E m).2
  obtain ⟨M, i, af, tr⟩ := hGD h0 E (m + 1) (StandardMatrixAlgebra E (m + 1)) (A0 E m) q (Nat.succ_pos m) (fun _ _ => rfl) l'
  let D : DefiniteUnitaryForms₂ l' := ⟨q, hq, M, i, af, tr⟩
  obtain ⟨ι, c, Y, σ, g⟩ := hGPK h0 hHL hLocalTraceProperties E (m + 1) (StandardMatrixAlgebra E (m + 1)) (A0 E m) q (Nat.succ_pos m) M tr.1 W
  obtain ⟨X, ok, rp, sy⟩ := K bs l' D ι c Y σ g
  exact ⟨X, ok, rp, fun S u lam τ a b c' d => (sy S u lam τ a b c' d).1⟩

abbrev TT (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (N a : ℕ) : Finset (AutomorphicRepresentationsGL.CP E → Finset (Fin N)) :=
  Fintype.piFinset fun _ : AutomorphicRepresentationsGL.CP E => Finset.powersetCard a (Finset.univ : Finset (Fin N))

def IsKappaSumBox (W : UnitaryTraceComparison.Half E) (R : Finset (Pl E)) {N : ℕ} (lw : Wt E N) (Y : SpectralExpansionFamily E N) : Prop :=
  Y.Ok W R ∧ ∀ S₀ u lam τ, R ⊆ S₀ → u ∈ S₀ → u ∈ W.W → IsRegularUnitOutside W S₀ u τ → (Y.part W S₀ lam τ ≠ 0 → IsNoncuspidalSystem W lw lam) ∧
    ((∃ w ∈ S₀, w ∈ W.W ∧ CuspLoc (τ.f w)) → Y.part W S₀ lam τ = 0)

theorem box_at' (h0 : LocalInputs₃) (hHL : HeckePreservesSpherical) (hHCT : HeckeConstantTerms) (hTRF : TestFunctionTransfer) (hSEP : SatakeSystemSeparation) (hEU : OrbitalEulerProduct₂) (hBOX : BoxProductProperties) (hTwi : CuspFormTwists₂)
    (hTr : Trans) {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ) (hR : UnrOff μ R) (a b : ℕ) (hB : Big E (a + 1 + (b + 1)))
    (l : Wt E (a + 1 + (b + 1))) (ha : ∀ i, Antitone (l i))
    (s₁ : ∀ lw : Wt E (a + 1), (∀ i, Antitone (lw i)) → Sta W R a lw)
    (s₂ : ∀ lw : Wt E (b + 1), (∀ i, Antitone (lw i)) → Sta W R b lw) :
    ∃ Yf : (TT E (a + 1 + (b + 1)) (a + 1)) → SpectralExpansionFamily E (a + 1 + (b + 1)), (∀ S, IsKappaSumBox W R l (Yf S)) ∧
      ∀ τ : ProductTestFunction₅ E (a + 1 + (b + 1)), (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → EndoscopicKappaSum W (a + 1) l τ =
        ∑ S : (TT E (a + 1 + (b + 1)) (a + 1)), (centralSignProduct W μ (a + 1) (b + 1) * ∏ i, (sgS (S.1 i) : ℂ)) * (Yf S).val W τ := by
  have hU := hB.1
  have key : ∀ S : (TT E (a + 1 + (b + 1)) (a + 1)), ∃ Y : SpectralExpansionFamily E (a + 1 + (b + 1)), IsKappaSumBox W R l Y ∧
      Y.Rep W (StableBoxProduct W μ (fun i => sub (l i) (S.1 i) (a + 1)) fun i => sub (l i) (S.1 i)ᶜ (b + 1)) := by
    intro S
    have hS : ∀ i, (S.1 i).card = a + 1 := fun i =>
      (Finset.mem_powersetCard.1 (Fintype.mem_piFinset.1 S.2 i)).2
    have hC : ∀ i, (S.1 i)ᶜ.card = b + 1 := fun i => by
      rw [Finset.card_compl, Fintype.card_fin, hS]; omega
    obtain ⟨Y, ok, rp, sy⟩ := box_step h0 hHL hHCT hTRF hSEP hEU hBOX hTwi hμ hR hU a b l S.1 hS
      (s₁ _ fun i => sub_anti _ (ha i) _ (hS i)) (s₂ _ fun i => sub_anti _ (ha i) _ (hC i))
    exact ⟨Y, ⟨ok, sy⟩, rp⟩
  choose Yf hP hV using key
  refine ⟨Yf, hP, fun τ hτ => ?_⟩
  rw [((hTr E W).2 (a + 1) (b + 1) μ hB hμ (Nat.succ_pos a) (Nat.succ_pos b) l τ hτ)]
  rw [← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hV S τ hτ, mul_assoc]

theorem box_at (h0 : LocalInputs₃) (hHL : HeckePreservesSpherical) (hHCT : HeckeConstantTerms) (hTRF : TestFunctionTransfer) (hSEP : SatakeSystemSeparation) (hEU : OrbitalEulerProduct₂) (hBOX : BoxProductProperties) (hTwi : CuspFormTwists₂)
    (hTr : Trans) (hLocalTraceProperties : LocalTraceProperties) (hFR : StandardFrameExistence) (hGPK : UnitarySpectralExpansion) (hGD : DefiniteGroupStatement) {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ) (hR : UnrOff μ R) {n : ℕ}
    (IH : ∀ m < n, KeyAt W R m) (bs : IsLargeCMField E (n + 1)) (lw : Wt E (n + 1)) (ha : ∀ i, Antitone (lw i)) (a : ℕ) (h1 : 0 < a)
    (h2 : a < n + 1) : ∃ Yf : (TT E (n + 1) a) → SpectralExpansionFamily E (n + 1), (∀ S, IsKappaSumBox W R lw (Yf S)) ∧
      ∀ τ : ProductTestFunction₅ E (n + 1), (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → EndoscopicKappaSum W a lw τ =
        ∑ S : (TT E (n + 1) a), (centralSignProduct W μ a (n + 1 - a) * ∏ i, (sgS (S.1 i) : ℂ)) * (Yf S).val W τ := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + 1 + b := ⟨n - (a + 1), by omega⟩
  have hb : a + 1 + b + 1 - (a + 1) = b + 1 := by omega
  rw [hb]
  exact box_at' h0 hHL hHCT hTRF hSEP hEU hBOX hTwi hTr hμ hR a b bs.1 lw ha
    (fun l' hl => sta_of_keyAt h0 hHL hLocalTraceProperties hFR hGPK hGD (IH a (by omega)) (isLargeCMField_mono (by omega) bs) l' hl)
    (fun l' hl => sta_of_keyAt h0 hHL hLocalTraceProperties hFR hGPK hGD (IH b (by omega)) (isLargeCMField_mono (by omega) bs) l' hl)

theorem sum_split (f : ℕ → ℂ) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 2), f a = f 0 + (f (n + 1) + ∑ a ∈ Finset.Ioo 0 (n + 1), f a) := by
  have h0 : 0 ∈ Finset.range (n + 2) := by simp
  have h1 : n + 1 ∈ (Finset.range (n + 2)).erase 0 := by simp
  rw [← Finset.add_sum_erase _ f h0, ← Finset.add_sum_erase _ f h1]
  congr 3
  ext x
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]
  omega

theorem step (h : SpectralInputs) {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : IsSplittingCharacter μ) (hR : UnrOff μ R) {n : ℕ} (IH : ∀ m < n, KeyAt W R m) : KeyAt W R n := by
  obtain ⟨h0, hHL, hTRF, hSEP, hBOX, hHCT, hEU, hLocalTraceProperties, hIND, hPOS, hFR, hGPK, hGD, hMU, hCnt, hTr, hHp, hSys, hStrongMultiplicityOneSplit, hTwi, -, -⟩ := h
  intro bs l D ι c Y σ g
  have hU := bs.1.1
  have ha : ∀ i, Antitone (wt l i) := fun i => l.anti _
  have hb : ∀ a : (Finset.Ioo 0 (n + 1)), ∃ Yf : (TT E (n + 1) a.1) → SpectralExpansionFamily E (n + 1), (∀ S, IsKappaSumBox W R (wt l) (Yf S)) ∧
      ∀ τ : ProductTestFunction₅ E (n + 1), (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → EndoscopicKappaSum W a.1 (wt l) τ =
        ∑ S : (TT E (n + 1) a.1), (centralSignProduct W μ a.1 (n + 1 - a.1) * ∏ i, (sgS (S.1 i) : ℂ)) * (Yf S).val W τ := fun a =>
    box_at h0 hHL hHCT hTRF hSEP hEU hBOX hTwi hTr hLocalTraceProperties hFR hGPK hGD hμ hR IH bs _ ha a.1
      (Finset.mem_Ioo.1 a.2).1 (Finset.mem_Ioo.1 a.2).2
  choose Yf hP hV using hb
  let ξ : (Σ a : (Finset.Ioo 0 (n + 1)), (TT E (n + 1) a.1)) → ℂ := fun j =>
    centralSignProduct W μ j.1.1 (n + 1 - j.1.1) * ∏ i, (sgS (j.2.1 i) : ℂ)
  let Yb : (Σ a : (Finset.Ioo 0 (n + 1)), (TT E (n + 1) a.1)) → SpectralExpansionFamily E (n + 1) := fun j => Yf j.1 j.2
  have Gv : ∀ τ : ProductTestFunction₅ E (n + 1), (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → (auxiliaryDatum ι (fun i => (c i : ℂ)) σ).val W τ =
      2 * St W (wt l) τ + ∑ j, ξ j * (Yb j).val W τ := fun τ hτ => by
    rw [DefiniteSpectralSide.val_eq h0 hCnt hFR hU D g τ hτ, sum_split]
    obtain ⟨e0, e1⟩ := (hTr E W).1 (n + 1) hU (wt l) τ
    rw [e0, e1, Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.Ioo 0 (n + 1))]
    rw [show ∑ i : (Finset.Ioo 0 (n + 1)), EndoscopicKappaSum W i.1 (wt l) τ = ∑ a, ∑ S, ξ ⟨a, S⟩ * (Yb ⟨a, S⟩).val W τ from
      Finset.sum_congr rfl fun a _ => hV a τ hτ]
    ring
  obtain ⟨X, ok, rp, pt⟩ := asm h0 hHL hSEP ξ Yb (auxiliaryDatum ι (fun i => (c i : ℂ)) σ) (wt l)
    (expansion_mono_places g.ok (Finset.empty_subset R)) (fun j => (hP j.1 j.2).1) Gv
  refine ⟨X, ok, rp, fun S u lam τ hRS hu huW hG => ⟨fun hne => ?_, fun hor => ?_⟩⟩
  · by_cases hNC : IsNoncuspidalSystem W (wt l) lam
    · obtain ⟨B, -, hB⟩ := hNC
      exact ⟨B, hB⟩
    · exact iso_of hHp hSys hTwi bs l ok rp hRS hu huW hG hne hNC
  · have hz : ∀ j, (Yb j).part W S lam τ = 0 := fun j => by
      have sy := (hP j.1 j.2).2 S u lam τ hRS hu huW hG
      rcases hor with h | h
      · by_contra hj
        exact h (sy.1 hj)
      · exact sy.2 h
    rw [pt]
    simp [hz]
end
end DefiniteSpectralSide

theorem kEY : KeyOfSpectralInputs := by
  intro h E _ _ W μ R hμ hR n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact DefiniteSpectralSide.step h hμ hR fun m hm => ih m hm
end UnitaryTraceFormula
end
end
