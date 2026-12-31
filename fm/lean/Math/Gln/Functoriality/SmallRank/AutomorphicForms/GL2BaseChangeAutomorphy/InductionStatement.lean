import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.VoronoiTateStatement
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section
variable {k L : Fld} [NumberField k] [NumberField L]
def ovS (h : k ≤ L) (S : Finset (AutomorphicTensorProduct.Pl k)) : Finset (AutomorphicTensorProduct.Pl L) := S.biUnion (ov h)
def Cmp (h : k ≤ L) (S : Finset (AutomorphicTensorProduct.Pl k)) (η : ∀ v : AutomorphicTensorProduct.Pl k, (Fv k v)ˣ →* ℂˣ) (ξ : ∀ w : AutomorphicTensorProduct.Pl L, (Fv L w)ˣ →* ℂˣ) : Prop :=
  ∀ v ∈ S, ∀ w ∈ ov h v, ξ w = cN h w (η v)
def Opp (S : Finset (AutomorphicTensorProduct.Pl L)) (ξ : ∀ w : AutomorphicTensorProduct.Pl L, (Fv L w)ˣ →* ℂˣ) (α : IdeleGroup₃ L →* ℂˣ) : Prop :=
  ∀ w ∈ S, ∀ u : (Fv L w)ˣ, ‖u.val‖ = 1 → α (localIdeleEmbedding₂ w u) * ξ w u = 1
def VoronoiFormulaOfType (h : k ≤ L) (C : UnitaryIdeleCharacterPair k) (S : Finset (AutomorphicTensorProduct.Pl k)) : Prop := ∀ C' η ξ Φ, IsNormPullbackCharacters h C C' → (∀ v ∈ S, Ram (η v)) → Cmp h S η ξ →
  IsAdelicSchwartzBruhat Φ → (∀ w ∈ ovS h S, Iso w (ξ w) Φ) → D0 C' Φ
def TwistedFunctionalEquations (h : k ≤ L) (C : UnitaryIdeleCharacterPair k) (S : Finset (AutomorphicTensorProduct.Pl k)) : Prop := ∀ C' η ξ (ν : Hecke L), IsNormPullbackCharacters h C C' → (∀ v ∈ S, Ram (η v)) →
  Cmp h S η ξ → UH ν → Opp (ovS h S) ξ ν.χ → IsNiceCharacterPair (C'.χ₁ * ν.χ) (C'.χ₂ * ν.χ)
def TopLevelIdentityConsequence (h : k ≤ L) (C : UnitaryIdeleCharacterPair k) (S : Finset (AutomorphicTensorProduct.Pl k)) : Prop := ∀ C' η (B : Finset (AutomorphicTensorProduct.Pl k)), IsNormPullbackCharacters h C C' → (∀ v ∈ S, Ram (η v)) →
  ∃ R : Finset (AutomorphicTensorProduct.Pl k), Disjoint R (B ∪ S) ∧
  (∃ ξ c, Cmp h S η ξ ∧ (∀ w ∈ ovS h (S ∪ R), Ram (ξ w)) ∧ c ≠ 0 ∧ ∀ Φ, Away (ovS h (S ∪ R)) Φ → PuI Φ →
    ∀ t, D0 C' (tr1 t (shellTestFunction (ovS h (S ∪ R)) ξ c * Φ))) ∧
  ∀ ξ (ν : Hecke L), Cmp h S η ξ → UH ν → Opp (ovS h S) ξ ν.χ → (∀ w ∈ ovS h R, ν.Unr w) → ∃ Ψ, IsAdelicSchwartzBruhat Ψ ∧ (∀ t, D0 C' (tr1 t Ψ)) ∧
    ∀ m : Measure (IdeleGroup₃ L), m.IsHaarMeasure → ∃ s : ℂ, 1 < s.re ∧ DoubleTateIntegral Set.univ m (C'.χ₁ * ν.χ) (C'.χ₂ * ν.χ) Ψ s ≠ 0
def Mat (C' : UnitaryIdeleCharacterPair L) (S : Finset (AutomorphicTensorProduct.Pl L)) (A : Isob L) : Prop := AutomorphicTensorProduct.Unit A ∧ rank A = 2 ∧ ∀ w ∉ S, SphI A w ∧
  satI A w = {(C'.χ₁ (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) : ℂ), (C'.χ₂ (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) : ℂ)}
end
def Ext (P : ∀ (k L : Fld) [NumberField k] [NumberField L] [IsTotallyComplex k], k ≤ L → Prop) : Prop :=
  ∀ (k L : Fld) [NumberField k] [NumberField L] [IsTotallyComplex k] (h : k ≤ L), P k L h
def FieldsToEtaleAlgebras : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (C : UnitaryIdeleCharacterPair k) (S : Finset (AutomorphicTensorProduct.Pl k)) (j : ℕ), S.Nonempty →
  (∀ (L : Fld) [NumberField L] (h : k ≤ L), k.relfinrank L ≤ j → (∀ v ∈ S, SplitIn h v) → VoronoiFormulaOfType h C S) → VoronoiFormula C S j
def InductionTopLevelStatement : Prop := GeometricSide → SpectralSidesAgree₂ → TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (D : Dat k) (L : Fld) [NumberField L] (h : k ≤ L) (S : Finset (AutomorphicTensorProduct.Pl k)),
  2 ≤ k.relfinrank L → D.Sig ⊆ S → (∃ u ∈ S, u ∉ D.Sig) → (∀ v ∈ S, SplitIn h v) →
  (∀ j < k.relfinrank L, VoronoiFormula D.C S j ∧ VoronoiFormula D.C.dual S j) → TopLevelIdentityConsequence h D.C S
def ConverseTheoremAutomorphy : Prop := Ext fun k L _ _ _ h => ∀ (C : UnitaryIdeleCharacterPair k) C' l t (S : Finset (AutomorphicTensorProduct.Pl L)) ξ c, IsNormPullbackCharacters h C C' → ArC C' l t → S.Nonempty →
  (∀ w ∈ S, Ram (ξ w)) → c ≠ 0 → (∀ Φ, Away S Φ → PuI Φ → ∀ t, D0 C' (tr1 t (shellTestFunction S ξ c * Φ))) → ∃ A, Mat C' S A
def Mov : Prop := ∀ (L : Fld) [NumberField L] (C' : UnitaryIdeleCharacterPair L) (S : Finset (AutomorphicTensorProduct.Pl L)),
  (∀ w ∉ S, ∃ S' A, w ∉ S' ∧ Mat C' S' A) → (∃ S' A, Mat C' S' A) → ∃ A, Mat C' S A
def EntirePartialLFunctions : Prop := ∀ (L : Fld) [NumberField L] (C' : UnitaryIdeleCharacterPair L) (S : Finset (AutomorphicTensorProduct.Pl L)) A (ν : Hecke L), Mat C' S A → UH ν →
  (∃ w ∉ S, ¬ ν.Unr w) → ∀ᶠ T in atTop, ∃ E E', UnC T ν.χ ∧ ContinuesPartialLProduct T (C'.χ₁ * ν.χ) (C'.χ₂ * ν.χ) E ∧ ContinuesPartialLProduct T (C'.χ₂ * ν.χ)⁻¹ (C'.χ₁ * ν.χ)⁻¹ E'
def DegreeOneBaseCase : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (D : Dat k) (ν : Hecke k), UH ν → (∀ v ∈ D.Sig, ¬ ν.Unr v) →
  IsNiceCharacterPair (D.C.χ₁ * ν.χ) (D.C.χ₂ * ν.χ)
def InfinitesimalCharacterDetermination : Prop := ∀ (L : Fld) [NumberField L] [IsTotallyComplex L] (C' : UnitaryIdeleCharacterPair L) l t (S : Finset (AutomorphicTensorProduct.Pl L)) ξ A, ArC C' l t → Mat C' S A →
  (∀ w ∈ S, Ram (ξ w)) → (∀ ν : Hecke L, UH ν → Opp S ξ ν.χ → IsNiceCharacterPair (C'.χ₁ * ν.χ) (C'.χ₂ * ν.χ)) → ∀ (φ : L →+* ℂ) (w : CP L),
    (φ = w.1.embedding → isobaricInfinitesimalCharacter A φ = pz {(l 0 w, (t 0 w * Complex.I : ℂ)), (l 1 w, (t 1 w * Complex.I : ℂ))}) ∧
    (φ = ComplexEmbedding.conjugate w.1.embedding → isobaricInfinitesimalCharacter A φ = antiholomorphicExponents {(l 0 w, (t 0 w * Complex.I : ℂ)), (l 1 w, (t 1 w * Complex.I : ℂ))})
def Asm : Prop := SchwartzTwoVariableClosure → M1 → M2 → OneTestFunctionSuffices → TateIntegralCharacterIsolation → NEx → FieldsToEtaleAlgebras → InductionTopLevelStatement → ConverseTheoremAutomorphy → Mov → EntirePartialLFunctions → DegreeOneBaseCase → InfinitesimalCharacterDetermination → GeometricSide → SpectralSidesAgree₂ → DualDatumExists → BaseChangeToSplittingField
end CyclicBaseChange.E
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TwistedEulerPolynomials
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {L : Fld} [NumberField L]
def eM (M : Multiset ℂ) (b x : ℂ) : ℂ := (M.map fun a => 1 - a * b * x).prod
theorem eM_add (M N : Multiset ℂ) (b x : ℂ) : eM (M + N) b x = eM M b x * eM N b x := by simp [eM]
theorem eM_pair (a a' b x : ℂ) : eM {a, a'} b x = (1 - a * b * x) * (1 - a' * b * x) := by
  simp [eM, Multiset.insert_eq_cons]
theorem eM_dual (a a' c x : ℂ) : eM (({a, a'} : Multiset ℂ).map (·⁻¹)) c⁻¹ x = (1 - (a' * c)⁻¹ * x) * (1 - (a * c)⁻¹ * x) := by
  simp only [eM, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, mul_inv]
  exact mul_comm _ _
theorem eulerFactor_multiset_eq {n : ℕ} (α : Fin n → ℂ) (b x : ℂ) : eM (ms α) b x = RankinSelbergTheory.eul α (fun _ : Fin 1 => b) x := by
  simp [eM, ms, RankinSelbergTheory.eul, Finset.prod]
  rfl
theorem poly_one : RankinSelbergTheory.Poly (fun _ => (1 : ℂ)) := fun a b => ⟨1, 0, fun s _ _ => by simp⟩
theorem poly_mul {f g : ℂ → ℂ} (hf : RankinSelbergTheory.Poly f) (hg : RankinSelbergTheory.Poly g) : RankinSelbergTheory.Poly fun s => f s * g s := fun a b => by
  obtain ⟨C, N, h⟩ := hf a b
  obtain ⟨C', N', h'⟩ := hg a b
  refine ⟨C * C', N + N', fun s h1 h2 => ?_⟩
  have e := h s h1 h2
  have e' := h' s h1 h2
  calc ‖f s * g s‖ = ‖f s‖ * ‖g s‖ := norm_mul _ _
    _ ≤ (C * (1 + |s.im|) ^ N) * (C' * (1 + |s.im|) ^ N') :=
      mul_le_mul e e' (norm_nonneg _) ((norm_nonneg _).trans e)
    _ = C * C' * (1 + |s.im|) ^ (N + N') := by rw [pow_add]; ring
theorem sph_unr (ν : Hecke L) {v : AutomorphicTensorProduct.Pl L} : (ν.cusp.loc v).Sph ↔ ν.Unr v := (LocalCoefficients.BaseChangeRankOne.one_loc ν v).sph
theorem not_dual_twist_of_spherical_of_ramified (I : AutomorphicTensorProduct.In) {n : ℕ} (hn : 0 < n) (f : Cusp L (Fin n)) (u : f.Unitary) {w : AutomorphicTensorProduct.Pl L} (s : (f.loc w).Sph)
    (ν : Hecke L) (hw : ¬ ν.Unr w) (t : ℝ) : ¬ RankinSelbergTheory.Du f ν.cusp t := by
  rintro ⟨rfl, e⟩
  have d := (AutomorphicTensorProduct.sat_dual I.glob I.exp hn u s).1
  have e' : ν.cusp.twAbs (t * Complex.I) = f.dual := e
  rw [← e', Cusp.twAbs_eq, Hecke.cusp_tw, sph_unr] at d
  refine hw fun x hx => ?_
  have a := d x hx
  have b : (Hecke.abs L (t * Complex.I)).loc w x = 1 := Units.ext (by
    rw [Hecke.loc_apply]
    show ((abI (localIdeleEmbedding₂ w x) : ℝ) : ℂ) ^ (t * Complex.I) = 1
    rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, hx]; simp)
  rw [Hecke.loc_apply] at a b
  rw [Hecke.loc_apply]
  have c : (ν.hmul (Hecke.abs L (t * Complex.I))).χ (localIdeleEmbedding₂ w x) = ν.χ (localIdeleEmbedding₂ w x) * (Hecke.abs L (t * Complex.I)).χ (localIdeleEmbedding₂ w x) := rfl
  rwa [c, b, mul_one] at a
theorem member (I : AutomorphicTensorProduct.In) (π : CF L) (u : π.f.Unitary) (ν : Hecke L) (hν : UH ν) (T : Finset (AutomorphicTensorProduct.Pl L))
    (hs : ∀ v ∉ T, (π.f.loc v).Sph) (hu : ∀ v ∉ T, ν.Unr v) {w : AutomorphicTensorProduct.Pl L} (sw : (π.f.loc w).Sph) (hw : ¬ ν.Unr w) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ T} =>
      (eM (sat (π.f.loc v.1)) (ν.loc v.1 (SymplecticTransfer.unif v.1)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (E s) := by
  have su : ν.cusp.Unitary := ν.unitary_iff.2 hν
  have sA : RankinSelbergTheory.Sat π.f T (UnitarityOfLifts.sa I.glob π) := fun v hv => (UnitarityOfLifts.sa_spec I.glob π v (hs v hv)).1
  have sB : RankinSelbergTheory.Sat ν.cusp T (fun v _ => (ν.loc v (SymplecticTransfer.unif v) : ℂ)) := fun v hv =>
    ((LocalCoefficients.BaseChangeRankOne.one_loc ν v).hecke (Hecke.loc_cont ν v) _).2 ⟨hu v hv, rfl⟩
  obtain ⟨E, d, p, h, -⟩ := (I.part L π.rk 1 π.f ν.cusp T _ _ π.2 one_pos u su sA sB).1
    fun t => not_dual_twist_of_spherical_of_ramified I π.2 π.f u sw ν hw t
  refine ⟨E, d, p, fun s h1 => ?_⟩
  have e : (fun v : {v // v ∉ T} => (eM (sat (π.f.loc v.1)) (ν.loc v.1 (SymplecticTransfer.unif v.1)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) =
      fun v : {v // v ∉ T} => (RankinSelbergTheory.eul (UnitarityOfLifts.sa I.glob π v.1) (fun _ : Fin 1 => (ν.loc v.1 (SymplecticTransfer.unif v.1) : ℂ)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ :=
    funext fun v => by rw [(UnitarityOfLifts.sa_spec I.glob π v.1 (hs v.1 v.2)).2, eulerFactor_multiset_eq]
  rw [e]; exact h s h1
theorem partialLFunction_isobaric_twist (I : AutomorphicTensorProduct.In) (A : AutomorphicTensorProduct.Isob L) (ν : Hecke L) (hν : UH ν) (T : Finset (AutomorphicTensorProduct.Pl L)) (hU : AutomorphicTensorProduct.Unit A)
    (hs : ∀ v ∉ T, SphI A v) (hu : ∀ v ∉ T, ν.Unr v) {w : AutomorphicTensorProduct.Pl L} (sw : SphI A w) (hw : ¬ ν.Unr w) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ T} =>
      (eM (satI A v.1) (ν.loc v.1 (SymplecticTransfer.unif v.1)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (E s) := by
  induction A using Multiset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, differentiable_const _, poly_one, fun s _ => ?_⟩
    simp [satI, eM]
  | cons π A ih =>
    obtain ⟨E₂, d₂, p₂, h₂⟩ := ih (fun a m => hU a (Multiset.mem_cons_of_mem m))
      (fun v hv a m => hs v hv a (Multiset.mem_cons_of_mem m)) (fun a m => sw a (Multiset.mem_cons_of_mem m))
    obtain ⟨E₁, d₁, p₁, h₁⟩ := member I π (hU π (Multiset.mem_cons_self _ _)) ν hν T
      (fun v hv => hs v hv π (Multiset.mem_cons_self _ _)) hu (sw π (Multiset.mem_cons_self _ _)) hw
    refine ⟨fun s => E₁ s * E₂ s, d₁.mul d₂, poly_mul p₁ p₂, fun s h1 => ?_⟩
    have e : ∀ v : AutomorphicTensorProduct.Pl L, satI (π ::ₘ A) v = sat (π.f.loc v) + satI A v := fun v => by simp [satI]
    simp only [e, eM_add, mul_inv]
    exact (h₁ s h1).mul (h₂ s h1)
theorem satakeParameter_isobaric_dual (I : AutomorphicTensorProduct.In) {A : AutomorphicTensorProduct.Isob L} (hU : AutomorphicTensorProduct.Unit A) {v : AutomorphicTensorProduct.Pl L} (s : SphI A v) :
    satI (dualI A) v = (satI A v).map (·⁻¹) := by
  simp only [satI, dualI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π m => (AutomorphicTensorProduct.sat_dual I.glob I.exp π.2 (hU π m) (s π m)).2
theorem spherical_isobaric_dual (I : AutomorphicTensorProduct.In) {A : AutomorphicTensorProduct.Isob L} (hU : AutomorphicTensorProduct.Unit A) {v : AutomorphicTensorProduct.Pl L} (s : SphI A v) : SphI (dualI A) v := by
  intro π m
  obtain ⟨ρ, mρ, rfl⟩ := Multiset.mem_map.1 m
  exact (AutomorphicTensorProduct.sat_dual I.glob I.exp ρ.2 (hU ρ mρ) (s ρ mρ)).1
theorem unit_dual {A : AutomorphicTensorProduct.Isob L} (hU : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (dualI A) := by
  intro π m
  obtain ⟨ρ, mρ, rfl⟩ := Multiset.mem_map.1 m
  exact (hU ρ mρ).dual
theorem loc_inv (ν : Hecke L) (v : AutomorphicTensorProduct.Pl L) (x : (Fv L v)ˣ) : (ν.pow (-1)).loc v x = (ν.loc v x)⁻¹ := by
  rw [Hecke.loc_apply, Hecke.loc_apply]
  show (ν.χ ^ (-1 : ℤ)) (localIdeleEmbedding₂ v x) = _
  simp
theorem unr_inv (ν : Hecke L) (v : AutomorphicTensorProduct.Pl L) : (ν.pow (-1)).Unr v ↔ ν.Unr v :=
  forall_congr' fun x => imp_congr_right fun _ => by rw [loc_inv, inv_eq_one]
theorem UH_pow_neg_one {ν : Hecke L} (h : UH ν) : UH (ν.pow (-1)) := fun a => by
  show ‖(((ν.χ ^ (-1 : ℤ)) a : ℂˣ) : ℂ)‖ = 1
  simp [h a]
end CyclicBaseChange.E.TwistedEulerPolynomials
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open TwistedEulerPolynomials
theorem induction_auxiliary_statement (I : AutomorphicTensorProduct.In) : Mov := by
  intro L _ C' S H ⟨S₀, A, hA⟩
  refine ⟨A, hA.1, hA.2.1, fun w hw => ?_⟩
  obtain ⟨S', B, hwS, hB⟩ := H w hw
  have e : B = A := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I L B A (by
    have f : ((↑(S' ∪ S₀) : Set (AutomorphicTensorProduct.Pl L))ᶜ) ∈ cofinite (α := AutomorphicTensorProduct.Pl L) := by
      simp
    filter_upwards [f] with v hv
    have h1 : v ∉ S' := fun m => hv (by simp [m])
    have h2 : v ∉ S₀ := fun m => hv (by simp [m])
    rw [(hB.2.2 v h1).2, (hA.2.2 v h2).2])
  exact e ▸ hB.2.2 w hwS
theorem entirePartialLFunctions_holds (I : AutomorphicTensorProduct.In) : EntirePartialLFunctions := by
  intro L _ C' S A ν hM hν ⟨w, hwS, hw⟩
  obtain ⟨hU, -, hS⟩ := hM
  have ram : {v : AutomorphicTensorProduct.Pl L | ¬ ν.Unr v}.Finite := by
    have := UnitarityOfLifts.glob_sph I.glob (cf ν.cusp one_pos)
    refine (Filter.eventually_cofinite.1 this).subset fun v hv h => hv ((sph_unr ν).1 h)
  filter_upwards [eventually_ge_atTop (S ∪ ram.toFinset)] with T hT
  have nS : ∀ v ∉ T, v ∉ S := fun v hv m => hv (hT (Finset.mem_union_left _ m))
  have nR : ∀ v ∉ T, ν.Unr v := fun v hv => by
    by_contra h
    exact hv (hT (Finset.mem_union_right _ (ram.mem_toFinset.2 h)))
  obtain ⟨E, d, p, h⟩ := partialLFunction_isobaric_twist I A ν hν T hU (fun v hv => (hS v (nS v hv)).1) nR (hS w hwS).1 hw
  obtain ⟨E', d', p', h'⟩ := partialLFunction_isobaric_twist I (dualI A) (ν.pow (-1)) (UH_pow_neg_one hν) T (unit_dual hU)
    (fun v hv => spherical_isobaric_dual I hU (hS v (nS v hv)).1) (fun v hv => (unr_inv ν v).2 (nR v hv))
    (spherical_isobaric_dual I hU (hS w hwS).1) (fun q => hw ((unr_inv ν w).1 q))
  refine ⟨E, E', ⟨ν.cont, hν, fun v hv x hx => ?_⟩, ⟨d, p, fun s h1 => ?_⟩, ⟨d', p', fun s h1 => ?_⟩⟩
  · have := nR v hv x hx
    rwa [Hecke.loc_apply] at this
  · convert h s h1 using 2 with v
    rw [(hS v.1 (nS v.1 v.2)).2, eM_pair, Hecke.loc_apply]
    simp [mul_assoc]
  · convert h' s h1 using 2 with v
    rw [satakeParameter_isobaric_dual I hU (hS v.1 (nS v.1 v.2)).1, (hS v.1 (nS v.1 v.2)).2, loc_inv, Hecke.loc_apply]
    simp only [Units.val_inv_eq_inv_val]
    rw [eM_dual]
    simp only [MonoidHom.inv_apply, MonoidHom.mul_apply, Units.val_inv_eq_inv_val, Units.val_mul]
end CyclicBaseChange.E
end
end
