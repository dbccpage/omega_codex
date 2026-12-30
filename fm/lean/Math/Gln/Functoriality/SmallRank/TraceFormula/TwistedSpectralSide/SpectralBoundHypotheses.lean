import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.TraceIdentity
import Gln.Functoriality.SmallRank.Analysis.SpectralTheory.CommutingNormalOperators
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
abbrev dl (l : AlgebraicWeight₂ (A0 E n)) : (A0 E n).I → Type := fun i => Fin (l.d i) × Fin (l.d i)
def NoncuspidalInvariantCochains (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) : Set (GlobalCochainSpace d (dl l)) :=
  KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) ∩ LevelInvariantGlobalCochains d (dl l) J ∩ ((cuspidalCochains d (dl l))ᗮ : Set (GlobalCochainSpace d (dl l)))
def Th (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
    (p : V × Fin (n + 1)) : GlobalCochainSpace d (dl l) →L[ℂ] GlobalCochainSpace d (dl l) :=
  opFin d (dl l) (hkP d J V (MvPolynomial.X p))
end
def HeckeN : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)),
  UnitaryLift.Unr E → ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ (p q : V × Fin (n + 1)), ∀ x ∈ NoncuspidalInvariantCochains d l J, Th d l J V p x ∈ NoncuspidalInvariantCochains d l J ∧ star (Th d l J V p) x ∈ NoncuspidalInvariantCochains d l J ∧
    Th d l J V p (Th d l J V q x) = Th d l J V q (Th d l J V p x) ∧
    Th d l J V p (star (Th d l J V q) x) = star (Th d l J V q) (Th d l J V p x)
def HeckeP : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)),
  UnitaryLift.Unr E → ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ (P Q : MvPolynomial (V × Fin (n + 1)) ℂ), ∀ x ∈ NoncuspidalInvariantCochains d l J,
    opFin d (dl l) (hkP d J V (P * Q)) x = opFin d (dl l) (hkP d J V P) (opFin d (dl l) (hkP d J V Q) x) ∧
    opFin d (dl l) (hkP d J V (P + Q)) x = opFin d (dl l) (hkP d J V P) x + opFin d (dl l) (hkP d J V Q) x ∧
    ∀ a : ℂ, opFin d (dl l) (hkP d J V (MvPolynomial.C a)) x = a • x
def ArchGlue : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∃ R : (A0 E n).I → GlobalCochainSpace d (dl l) →L[ℂ] GlobalCochainSpace d (dl l), (∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i)) ∧
    (∀ i, IsSelfAdjoint (R i)) ∧ (∀ i, ∀ x ∈ NoncuspidalInvariantCochains d l J, R i x ∈ NoncuspidalInvariantCochains d l J) ∧
    (∀ i j, ∀ x ∈ NoncuspidalInvariantCochains d l J, R i (R j x) = R j (R i x)) ∧
    (∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
      ∀ i p, ∀ x ∈ NoncuspidalInvariantCochains d l J, R i (Th d l J V p x) = Th d l J V p (R i x) ∧
        R i (star (Th d l J V p) x) = star (Th d l J V p) (R i x)) ∧
    ∀ (c : ℝ) (S : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (dl l i)) (ηS : (A0 E n).I → ℝ),
      (∀ i, SpK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ c (S i) (ηS i)) → ∀ i, ∃ L : GlobalCochainSpace d (dl l) →L[ℂ] GlobalCochainSpace d (dl l),
      (∀ x ∈ NoncuspidalInvariantCochains d l J, placeKernelOperator d μ i (S i) x = L x) ∧ (∀ x ∈ NoncuspidalInvariantCochains d l J, L x ∈ NoncuspidalInvariantCochains d l J) ∧
      (∀ j, ∀ x ∈ NoncuspidalInvariantCochains d l J, L (R j x) = R j (L x)) ∧
      (∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
        ∀ p, ∀ x ∈ NoncuspidalInvariantCochains d l J, L (Th d l J V p x) = Th d l J V p (L x) ∧
          L (star (Th d l J V p) x) = star (Th d l J V p) (L x)) ∧
      (∀ x ∈ NoncuspidalInvariantCochains d l J, ‖L x‖ ≤ ‖x‖) ∧
      ∀ g : ℝ → ℝ, Continuous g → (∀ t, g t ≠ 0 → t ≤ 1 / (1 + c)) →
        ∀ x ∈ NoncuspidalInvariantCochains d l J, ‖L (cfc g (R i) x)‖ ≤ (1 - ηS i) * ‖cfc g (R i) x‖
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}

def NoncuspidalCochainSubmodule (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) :
    Submodule ℂ (GlobalCochainSpace d (dl l)) where
  carrier := NoncuspidalInvariantCochains d l J
  add_mem' {a b} ha hb := by
    refine ⟨⟨fun i g hg p => ?_, fun j hj p => ?_⟩, (cuspidalCochains d (dl l))ᗮ.add_mem ha.2 hb.2⟩
    · simp only [PiLp.add_apply, map_add, smul_add, Finset.sum_add_distrib, ha.1.1 i g hg p, hb.1.1 i g hg p]
    · exact (((L2f d).ρ _).map_add (a p) (b p)).trans (congrArg₂ (· + ·) (ha.1.2 j hj p) (hb.1.2 j hj p))
  zero_mem' := ⟨⟨fun i g hg p => by simp, fun j hj p => ((L2f d).ρ _).map_zero⟩, (cuspidalCochains d (dl l))ᗮ.zero_mem⟩
  smul_mem' z a ha := by
    refine ⟨⟨fun i g hg p => ?_, fun j hj p => ?_⟩, (cuspidalCochains d (dl l))ᗮ.smul_mem z ha.2⟩
    · simp only [PiLp.smul_apply, map_smul, smul_comm _ z, ← Finset.smul_sum, ha.1.1 i g hg p]
    · exact (((L2f d).ρ _).map_smul z (a p)).trans (congrArg (z • ·) (ha.1.2 j hj p))

theorem mem_noncuspidalCochainSubmodule {d : LatticeDatumChoices E n} {l : AlgebraicWeight₂ (A0 E n)} {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {x : GlobalCochainSpace d (dl l)} :
    x ∈ NoncuspidalCochainSubmodule d l J ↔ x ∈ NoncuspidalInvariantCochains d l J := Iff.rfl

theorem isClosed_noncuspidalCochainSubmodule (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) :
    IsClosed (NoncuspidalCochainSubmodule d l J : Set (GlobalCochainSpace d (dl l))) := by
  have hK : IsClosed (KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i))) := by
    have : KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) = ⋂ i, ⋂ g ∈ (SymmetricComplexGL (n + 1)).K, ⋂ p, {c : GlobalCochainSpace d (dl l) |
        ∑ q : CochainIndex (n + 1) (dl l i), kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) g (p i) q •
          (L2A d).ρ (jP d i g) (c (Function.update p i q)) = c p} := by
      ext c; simp only [KInvariantGlobalCochains, Set.mem_iInter, Set.mem_setOf_eq]
    rw [this]
    refine isClosed_iInter fun i => isClosed_biInter fun g _ => isClosed_iInter fun p => ?_
    refine isClosed_eq (continuous_finset_sum _ fun q _ => ?_) (PiLp.continuous_apply _ _ p)
    exact (((L2A d).ρ (jP d i g)).continuous.comp
      (PiLp.continuous_apply 2 (fun _ : IxC E n (dl l) => (L2A d).E) (Function.update p i q))).const_smul
      (kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) g (p i) q : ℂ)
  have hJ : IsClosed (LevelInvariantGlobalCochains d (dl l) J) := by
    have : LevelInvariantGlobalCochains d (dl l) J = ⋂ j : SimpleTraceFormula.GF E (n + 1), ⋂ (_ : ∀ w, SimpleTraceFormula.cp w j ∈ J w), ⋂ p, {c : GlobalCochainSpace d (dl l) |
        (L2f d).ρ ((e0 E (n + 1)).symm j) (c p) = c p} := by
      ext c; simp only [LevelInvariantGlobalCochains, Set.mem_iInter, Set.mem_setOf_eq]
    rw [this]
    refine isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun p => ?_
    exact isClosed_eq ((LinearIsometryEquiv.continuous _).comp (PiLp.continuous_apply _ _ p))
      (PiLp.continuous_apply _ _ p)
  exact (hK.inter hJ).inter (Submodule.isClosed_orthogonal _)

instance (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) :
    CompleteSpace (NoncuspidalCochainSubmodule d l J) := (isClosed_noncuspidalCochainSubmodule d l J).completeSpace_coe
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder

theorem exists_pos_le {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 < f a) :
    ∃ e > 0, ∀ a ∈ s, e ≤ f a := by
  rcases s.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · exact ⟨s.inf' h f, (Finset.lt_inf'_iff h).2 hf, fun a ha => Finset.inf'_le f ha⟩

theorem iter_eq {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {K : Submodule ℂ X} (f : X → X)
    (A : X →L[ℂ] X) (hA : ∀ x ∈ K, A x ∈ K) (hf : ∀ x ∈ K, f x = A x) (a : ℕ) :
    ∀ x ∈ K, f^[a] x = (A ^ a) x := by
  induction a with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', ih x hx, pow_succ', ContinuousLinearMap.mul_apply]
    exact hf _ (OperatorRestriction.pow_mem hA k x hx)

theorem foldr_eq {X I : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {K : Submodule ℂ X}
    (f : I → X → X) (L : I → X →L[ℂ] X) (hL : ∀ i, ∀ x ∈ K, L i x ∈ K) (hf : ∀ i, ∀ x ∈ K, f i x = L i x)
    (a : ℕ) (l : List I) : ∀ x ∈ K, l.foldr (fun i y => (f i)^[a] y) x = (l.map fun i => L i ^ a).prod x := by
  induction l with
  | nil => intro x _; simp
  | cons j l ih =>
    intro x hx
    rw [List.foldr_cons, ih x hx, List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]
    exact iter_eq (f j) (L j) (hL j) (hf j) a _ (OperatorRestriction.prod_mem hL a l x hx)

theorem iter_bound {X : Type} [NormedAddCommGroup X] {K : Set X} (U : X → X) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ y ∈ K, U y ∈ K ∧ ‖U y‖ ≤ η * ‖y‖) : ∀ k, ∀ x ∈ K, U^[k] x ∈ K ∧ ‖U^[k] x‖ ≤ η ^ k * ‖x‖ := by
  intro k
  induction k with
  | zero => intro x hx; exact ⟨hx, by simp⟩
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih x hx
    obtain ⟨h3, h4⟩ := h _ h1
    refine ⟨h3, h4.trans ?_⟩
    rw [pow_succ, mul_comm (η ^ k) η, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hη

set_option maxHeartbeats 1000000 in
theorem specBd_of2' (hHN : HeckeN) (hHP : HeckeP) (hAG : ArchGlue) : SpecBdOf2 := by
  intro hJ hPB _ _ _ hSL E _ _ n d l μ hμ hU J hJl
  obtain ⟨R, hRg, hRsa, hRK, hRR, hRT, hS⟩ := hAG E n d l μ hμ hU J hJl
  obtain ⟨𝒟, hAdm, hloc⟩ := hSL E n d l μ hμ hU J hJl
  refine ⟨𝒟, hAdm, fun V hV hVJ P hP η hη => ?_⟩
  let z : AutomorphicTensorProduct.Isob E → (V × Fin (n + 1) → ℂ) := fun B p => ev p.1.1 (n + 1) (p.2 + 1) (AutomorphicTensorProduct.satI B p.1.1)
  have hcont : ∀ B, ∃ εB > 0, ∀ t : V × Fin (n + 1) → ℂ, (∀ p, ‖t p - z B p‖ ≤ εB) →
      ‖MvPolynomial.eval t P - MvPolynomial.eval (z B) P‖ < η := by
    intro B
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 (MvPolynomial.continuous_eval P) (z B) η hη
    refine ⟨δ / 2, by positivity, fun t ht => ?_⟩
    have h0 : dist t (z B) ≤ δ / 2 := (dist_pi_le_iff (r := δ / 2) (by positivity)).2 fun p => by
      rw [dist_eq_norm]; exact ht p
    have h1 : dist t (z B) < δ := lt_of_le_of_lt h0 (by linarith)
    have := hδ' t h1
    rwa [dist_eq_norm] at this
  choose εf hεf0 hεf using hcont
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le 𝒟 εf (fun B _ => hεf0 B)
  obtain ⟨r₁, δ₀, hr₁, hδ₀, hSLk⟩ := hloc V hV hVJ R hRg ε hε
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (1 + max r₁ 0) / 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by have := le_max_right r₁ 0; rw [hθdef]; linarith
  have hθ1 : θ < 1 := by have : max r₁ 0 < 1 := max_lt hr₁ one_pos; rw [hθdef]; linarith
  have hrθ : r₁ < θ := by have := le_max_left r₁ 0; rw [hθdef]; linarith
  refine ⟨1 / θ - 1, by rw [sub_pos, lt_div_iff₀ hθ0]; linarith, fun S ηS hSpK => ?_⟩
  have hθc : 1 / (1 + (1 / θ - 1)) = θ := by rw [add_sub_cancel, one_div_one_div]
  obtain ⟨η', hη'0, hη'⟩ := exists_pos_le Finset.univ ηS (fun i _ => (hSpK i).1)
  choose L hL using hS (1 / θ - 1) S ηS hSpK
  have hRK' : ∀ i, ∀ x ∈ NoncuspidalCochainSubmodule d l J, R i x ∈ NoncuspidalCochainSubmodule d l J := hRK
  have hTN := hHN E n d l hU J hJl V hV hVJ
  have hTP := hHP E n d l hU J hJl V hV hVJ
  have hloc' : ∀ u ∈ NoncuspidalCochainSubmodule d l J, ‖u‖ = 1 → ∀ (r : (A0 E n).I → ℝ) (t : V × Fin (n + 1) → ℂ), (∀ i, r₁ ≤ r i) →
      ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ q, ‖Th d l J V q u - t q • u‖ ≤ δ₀ → ‖MvPolynomial.eval t P‖ < η := by
    intro u hu hu1 r t hr hs
    obtain ⟨B, hB, hBt⟩ := hSLk u r t hu.1.1 hu.1.2 hu.2 hu1 hr hs
    have := hεf B t (fun p => (hBt p).trans (hεle B hB))
    have hz : MvPolynomial.eval (z B) P = 0 := hP B hB
    rwa [hz, sub_zero] at this
  obtain ⟨a, hTK, ha⟩ := OperatorRestriction.absMain hJ hPB (NoncuspidalCochainSubmodule d l J) R (Th d l J V) hRsa hRK' (fun q x hx => (hTN q q x hx).1)
    (fun q x hx => (hTN q q x hx).2.1) hRR (hRT V hV hVJ) (fun p q x hx => (hTN p q x hx).2.2)
    (fun P => opFin d (dl l) (hkP d J V P)) (fun q => rfl) (fun P Q x hx => (hTP P Q x hx).1)
    (fun P Q x hx => (hTP P Q x hx).2.1) (fun a x hx => (hTP 0 0 x hx).2.2 a) P hδ₀ hη hrθ
    (le_max_left 0 (1 - η')) (max_lt one_pos (by linarith)) hloc' L (fun i => (hL i).2.1)
    (fun i => (hL i).2.2.1) (fun i => (hL i).2.2.2.1 V hV hVJ) (fun i => (hL i).2.2.2.2.1)
    (fun i g hg hgθ x hx => by
      have h1 := (hL i).2.2.2.2.2 g hg (by rw [hθc]; exact hgθ) x hx
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have := hη' i (Finset.mem_univ i)
      exact (by linarith : 1 - ηS i ≤ 1 - η').trans (le_max_right _ _))
  refine ⟨a, 1, fun m x hx1 hx2 hx3 => ?_⟩
  have hxK : x ∈ NoncuspidalCochainSubmodule d l J := ⟨⟨hx1, hx2⟩, hx3⟩
  have hl : ∀ i : (A0 E n).I, i ∈ (Finset.univ : Finset (A0 E n).I).sort (· ≤ ·) := fun i =>
    (Finset.mem_sort _).2 (Finset.mem_univ i)
  have hU1 : ∀ y ∈ NoncuspidalCochainSubmodule d l J, Uop d μ S a (opFin d _ (hkP d J V P)) y =
      ((Finset.univ.sort (· ≤ ·)).map fun i => L i ^ a).prod (opFin d (dl l) (hkP d J V P) y) := by
    intro y hy
    unfold Uop
    exact foldr_eq (fun i => placeKernelOperator d μ i (S i)) L (fun i => (hL i).2.1) (fun i => (hL i).1) a _ _ (hTK y hy)
  have hstep : ∀ y ∈ (NoncuspidalCochainSubmodule d l J : Set (GlobalCochainSpace d (dl l))), Uop d μ S a (opFin d _ (hkP d J V P)) y ∈ NoncuspidalCochainSubmodule d l J ∧
      ‖Uop d μ S a (opFin d _ (hkP d J V P)) y‖ ≤ η * ‖y‖ := fun y hy => by
    rw [hU1 y hy]; exact ha _ hl y hy
  rw [one_mul]
  exact (iter_bound _ hη.le hstep m x hxK).2
end S
end TwistedTraceFormula
end
end
