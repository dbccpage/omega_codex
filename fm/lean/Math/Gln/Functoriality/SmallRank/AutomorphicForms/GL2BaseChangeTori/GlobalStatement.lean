import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.Statement
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MinimalVectorMajorants
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
def GeometricOrbitSumConvergence : Prop := ∀ (K : Type) [Field K] [NumberField K] (j : ℕ) (μ : Measure (G K j)) (L : ℕ), μ.IsHaarMeasure → 0 < L → ∃ N : ℕ,
  ∑' o : Orb K j, ∫⁻ x, ENNReal.ofReal (_root_.RankinSelbergTheory.wt L N (act (jG x) (toA o.out.1))) ∂μ < ⊤
def GeometricExtensionExists : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (C : UnitaryIdeleCharacterPair K) (T : Top K k) (μ : Measure (G K k)), μ.IsHaarMeasure →
  ∃ Φ, IsAdelicSchwartzBruhat Φ ∧ IsRed C μ T.S' T.f Φ
section gen
open AdelicSymplecticBasics (Pl)
variable {L : Type} [Field L] [NumberField L]
def IdelesSupportedAt (S : Finset (Pl L)) : Subgroup (IdeleGroup₃ L) where
  carrier := {x | x.1 = 1 ∧ ∀ w ∉ S, ev w x.2.val = 1}
  mul_mem' {a b} h h' := ⟨by rw [Prod.fst_mul, h.1, h'.1, mul_one], fun w hw => by
    rw [Prod.snd_mul, Units.val_mul, map_mul, h.2 w hw, h'.2 w hw, mul_one]⟩
  one_mem' := ⟨rfl, fun w _ => map_one _⟩
  inv_mem' {a} h := ⟨by rw [Prod.fst_inv, h.1, inv_one], fun w hw => by
    have := congrArg (ev w) a.2.inv_mul
    rwa [map_mul, map_one, h.2 w hw, mul_one] at this⟩
def SIdeleUnits (S : Finset (Pl L)) : Set (IdelesSupportedAt S) := {x | ∀ w ∈ S, ‖ev w x.1.2.val‖ = 1}
def cu (w : Pl L) (x : IdeleGroup₃ L) : (Fv L w)ˣ := Units.map (ev w).toMonoidHom x.2
def IsPairTestFunctionAtPlaces (S : Finset (Pl L)) (Φ₀ : V2 L → ℂ) : Prop := ∃ g : (∀ w : S, Fin 2 → Fv L w.1) → ℂ, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g ∧ ∀ p, Φ₀ p = g fun w => cv w.1 p
def WL (C : UnitaryIdeleCharacterPair L) (S : Finset (Pl L)) (m : Measure (IdelesSupportedAt S)) (Φ₀ : V2 L → ℂ) (a : IdeleGroup₃ L) : ℂ :=
  ∫ t : IdelesSupportedAt S, Φ₀ ![ideleToAdele (a * t.1), ideleToAdele t.1⁻¹] * (C.χ₁ t.1 / C.χ₂ t.1 : ℂ) ∂m
def P0 (C : UnitaryIdeleCharacterPair L) (S : Finset (Pl L)) (Φ₀ : V2 L → ℂ) : Prop := ∀ Φ, Away S Φ → PuI Φ → D0 C (Φ₀ * Φ)
def P1 (C : UnitaryIdeleCharacterPair L) (S : Finset (Pl L)) (Φ₀ : V2 L → ℂ) : Prop := ∀ Φ, Away S Φ → PuI Φ → ∀ t, D0 C (tr1 t (Φ₀ * Φ))
def NzM (C : UnitaryIdeleCharacterPair L) (S : Finset (Pl L)) (Φ₀ : V2 L → ℂ) (a₀ : IdelesSupportedAt S) (ξ : IdeleGroup₃ L → ℂ) : Prop := ∀ m : Measure (IdelesSupportedAt S), m.IsHaarMeasure →
  ∫ u in SIdeleUnits S, WL C S m Φ₀ (a₀.1 * u.1) * ξ u.1 ∂m ≠ 0
variable {v : Pl L} {n : ℕ}
def orbitalTestFunction (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (b : Bool) (p : X (Fv L v) n) : ℂ := if h : (mt p).det ≠ 0 ∧ ‖rw p‖ ≤ 1 ∧ ‖cl p‖ ≤ 1 then
  t.f 0 (if b then GeneralLinearGroup.mkOfDetNeZero _ h.1 else (GeneralLinearGroup.mkOfDetNeZero _ h.1)⁻¹) else 0
def IsLocalReduction (C : UnitaryIdeleCharacterPair L) (F : YL v n → ℂ) (g : X (Fv L v) n → ℂ) : Prop := SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g ∧ (∀ p, g p ≠ 0 → (mt p).det ≠ 0) ∧
  ∀ [MeasurableSpace (GLv (Fin n) v)] [BorelSpace (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)), μ.IsHaarMeasure → ∃ c ≠ 0,
    ∀ (a : GLv (Fin n) v) x y, ∫ B, F (a * B, B, x, (B⁻¹).val *ᵥ y) *
      (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det B)) * √‖B.val.det‖ : ℂ)⁻¹ ∂μ = c * g (mk a.val x y)
def Low (C : UnitaryIdeleCharacterPair L) (g : X (Fv L v) n → ℂ) (l : Fin n → Fv L v) : Prop := ∃ (r : Fin n → (Fv L v)ˣ) (U : Subgroup (Fin n → (Fv L v)ˣ)),
  IsOpen (U : Set (Fin n → (Fv L v)ˣ)) ∧ (∀ u ∈ U, ∀ i j, ‖(u i).val‖ = 1 ∧ ‖(u i).val - (u j).val‖ < 1) ∧
  ∀ [MeasurableSpace (GLv (Fin n) v)] [BorelSpace (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)), μ.IsHaarMeasure → ∃ c ≠ 0,
    ∀ a : Fin n → (Fv L v)ˣ, (localOrbitalIntegral C μ g (mk (diagonal l) (fun i => a i) 1) ≠ 0 → ∀ i, ‖(a i).val‖ ≤ ‖(r i).val‖) ∧
      ((∀ i, ‖(a i).val‖ = ‖(r i).val‖) → localOrbitalIntegral C μ g (mk (diagonal l) (fun i => a i) 1) = if a / r ∈ U then c else 0)
end gen
def PairTestFunctionTranslation : Prop := AllL fun L _ _ => ∀ (C : UnitaryIdeleCharacterPair L) S Φ₀, IsPairTestFunctionAtPlaces S Φ₀ → P0 C S Φ₀ → P1 C S Φ₀
def RamifiedCharacterProjection : Prop := AllL fun L _ _ => ∀ (C : UnitaryIdeleCharacterPair L) S Φ₀ a₀ (ξ : ∀ w : AdelicSymplecticBasics.Pl L, (Fv L w)ˣ →* ℂˣ), IsPairTestFunctionAtPlaces S Φ₀ → P0 C S Φ₀ →
  (∀ w ∈ S, Ram (ξ w)) → NzM C S Φ₀ a₀ (fun u => ∏ w ∈ S, ((ξ w (cu w u))⁻¹ : ℂˣ)) → ∃ c ≠ 0, P1 C S (shellTestFunction S ξ c)
def LowestTermStatement : Prop := AllL fun L _ _ => ∀ (C : UnitaryIdeleCharacterPair L) S Φ₀ (a₀ : IdelesSupportedAt S) (ν : Hecke L), IsPairTestFunctionAtPlaces S Φ₀ → IsUnitaryHeckeCharacter₄ ν →
  (∀ (m : Measure (IdelesSupportedAt S)) (a : IdelesSupportedAt S), m.IsHaarMeasure → WL C S m Φ₀ a.1 ≠ 0 → ∀ w ∈ S, ‖(cu w a.1).val‖ ≤ ‖(cu w a₀.1).val‖) →
  NzM C S Φ₀ a₀ (fun u => ν.χ u) → ∃ Φ, Away S Φ ∧ PuI Φ ∧ IsAdelicSchwartzBruhat (Φ₀ * Φ) ∧ ∀ m : Measure (IdeleGroup₃ L), m.IsHaarMeasure →
    ∃ s : ℂ, 1 < s.re ∧ DoubleTateIntegral Set.univ m (C.χ₁ * ν.χ) (C.χ₂ * ν.χ) (Φ₀ * Φ) s ≠ 0
def LocalCuspidalDataExists : Prop := AllL fun K _ _ => ∀ (C : UnitaryIdeleCharacterPair K) (v : AdelicSymplecticBasics.Pl K) (n : ℕ), 2 ≤ n → ∃ t : SimpleTraceFormula.SimpleSupercuspidalType v n,
  (∃ F, IsLocalReduction C F (orbitalTestFunction t true) ∧ ∀ j ∈ t.J, ∀ a b x y, F (a * j, b, x, y) = conj (t.χ j) * F (a, b, x, y)) ∧
  (∃ F, IsLocalReduction C F (orbitalTestFunction t false) ∧ ∀ j ∈ t.J, ∀ a b x y, F (a, b * j, x, y) = conj (t.χ j) * F (a, b, x, y)) ∧
  ∀ b (l : Fin n → Fv K v), Function.Injective l → (∀ i, ‖l i - 1‖ < 1) → Low C (orbitalTestFunction t b) l
def LocalLiftExists : Prop := AllL fun K _ _ => ∀ (C : UnitaryIdeleCharacterPair K) (v : AdelicSymplecticBasics.Pl K) (n : ℕ) (g : X (Fv K v) n → ℂ), SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g →
  (∀ p, g p ≠ 0 → (mt p).det ≠ 0) → IsLocalReduction C (lift g) g
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
def Theta : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (h : k ≤ L) (n : ℕ), k.relfinrank L = n → 0 < n →
  (∀ (B : Finset (AutomorphicTensorProduct.Pl k)) (N : ℝ), ∃ v ∉ B, SplitIn h v ∧ N < SymplecticTransfer.qv v) ∧ (∀ v, SplitIn h v → Nonempty (Fin n ≃ ov h v)) ∧
  ∀ (S : Finset (AutomorphicTensorProduct.Pl k)) (e : ∀ v : S, Fin n ≃ ov h v.1) (O : ∀ v : AutomorphicTensorProduct.Pl k, Set (Fin n → Fv k v)), S.Nonempty →
    (∀ v ∈ S, SplitIn h v ∧ IsOpen (O v) ∧ (O v).Nonempty ∧ ∀ l ∈ O v, Function.Injective l) → ∃ (θ : Lˣ) (γ : SquareMatrix₅ k n),
      Irreducible γ.charpoly ∧ γ.charpoly.eval₂ (incl h) θ.val = 0 ∧ γ.det ≠ 0 ∧
      ∀ v : S, (fun i => (nP h v.1 (e v i) (Units.map (algebraMap L (Fv L (e v i).1)).toMonoidHom θ)).val) ∈ O v.1
def GlobalIdentityWithComponentsAt {k : Fld} [NumberField k] {n : ℕ} (C : UnitaryIdeleCharacterPair k) (S : Finset (AutomorphicTensorProduct.Pl k)) (F : ∀ v : AutomorphicTensorProduct.Pl k, YL v n → ℂ) (v₂ v₃ : AutomorphicTensorProduct.Pl k)
    (t₂ : SimpleTraceFormula.SimpleSupercuspidalType v₂ n) (t₃ : SimpleTraceFormula.SimpleSupercuspidalType v₃ n) : Prop := v₂ ∈ S ∧ v₃ ∈ S ∧
  (∀ j ∈ t₂.J, ∀ a b x y, F v₂ (a * j, b, x, y) = conj (t₂.χ j) * F v₂ (a, b, x, y)) ∧
  (∀ j ∈ t₃.J, ∀ a b x y, F v₃ (a, b * j, x, y) = conj (t₃.χ j) * F v₃ (a, b, x, y)) ∧
  ∀ (T : Top k n) (μ : Measure (G k n)), T.v₂ = v₂ → T.v₃ = v₃ → S ⊆ T.S' → (∀ v ∈ S, T.F v = F v) → μ.IsHaarMeasure →
    SR C μ (Red C μ T.f) = SR C μ (VectorPairFourier (Red C μ T.f))
def Glob : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] [IsTotallyComplex k] (h : k ≤ L) (n : ℕ) (θ : L) (γ : SquareMatrix₅ k n)
  (Fm : Fr h θ γ) (C : UnitaryIdeleCharacterPair k) C' (S : Finset (AutomorphicTensorProduct.Pl k)) F (g : ∀ v : AutomorphicTensorProduct.Pl k, X (Fv k v) n → ℂ) v₂ v₃ t₂ t₃, 0 < n → Irreducible γ.charpoly →
  γ.det ≠ 0 → IsNormPullbackCharacters h C C' → (∀ v ∈ S, IsLocalReduction C (F v) (g v)) → GlobalIdentityWithComponentsAt C S F v₂ v₃ t₂ t₃ → ∃ Φ₀, IsPairTestFunctionAtPlaces (ovS h S) Φ₀ ∧ P0 C' (ovS h S) Φ₀ ∧
    ∀ (m : Measure (IdelesSupportedAt (ovS h S))) (μ : ∀ v : AutomorphicTensorProduct.Pl k, @Measure (GLv (Fin n) v) (borel _)), m.IsHaarMeasure →
      (∀ v, @Measure.IsHaarMeasure _ _ _ (borel _) (μ v)) → ∃ c ≠ 0, ∀ a : IdeleGroup₃ L, WL C' (ovS h S) m Φ₀ a =
        c * ∏ v ∈ S, @localOrbitalIntegral _ _ _ _ v C (borel _) (μ v) (g v) (mk (gL v γ) (cv v (Fm.R.symm (ideleToAdele a))) (cv v (rv Fm.w₀)))
def TorusVoronoiImplication : Prop := HVa → VTi → IrreducibleTorusStatement → FieldsToEtaleAlgebras
def TopLevelImplication : Prop := FrEx → Theta → LocalCuspidalDataExists → LocalLiftExists → Glob → PairTestFunctionTranslation → RamifiedCharacterProjection → LowestTermStatement → InductionTopLevelStatement
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.SplitPlaceNorm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
variable {L : Type} [Field L] [NumberField L]

def cuH (w : Pl L) : IdeleGroup₃ L →* (Fv L w)ˣ := (Units.map (ev w).toMonoidHom).comp (MonoidHom.snd _ _)
theorem ideleComponent_eq_ideleComponentHom (w : Pl L) (x : IdeleGroup₃ L) : cu w x = cuH w x := rfl
theorem idele_component_mul (w : Pl L) (x y : IdeleGroup₃ L) : cu w (x * y) = cu w x * cu w y := map_mul (cuH w) x y
theorem idele_component_one (w : Pl L) : cu w (1 : IdeleGroup₃ L) = 1 := map_one (cuH w)
theorem idele_component_continuous (w : Pl L) : Continuous (cu w : IdeleGroup₃ L → _) :=
  (Continuous.units_map _ (ev_cont w)).comp continuous_snd
theorem idele_component_localInclusion_self (w : Pl L) (x : (Fv L w)ˣ) : cu w (localIdeleEmbedding₂ w x) = x :=
  Units.ext (ev_update_self w 1 x.val)
theorem idele_component_localInclusion_of_ne {w w' : Pl L} (h : w' ≠ w) (x : (Fv L w)ˣ) : cu w' (localIdeleEmbedding₂ w x) = 1 :=
  Units.ext ((ev_update_ne h 1 x.val).trans (map_one (ev w')))
def sj (S : Finset (Pl L)) (x : ∀ w, (Fv L w)ˣ) : IdeleGroup₃ L := ∏ w ∈ S, localIdeleEmbedding₂ w (x w)
theorem cu_sj_eq_ite (S : Finset (Pl L)) (x : ∀ w, (Fv L w)ˣ) (w : Pl L) : cu w (sj S x) = if w ∈ S then x w else 1 := by
  rw [ideleComponent_eq_ideleComponentHom, sj, map_prod]
  split_ifs with h
  · have t : ∀ b ∈ S, b ≠ w → cuH w (localIdeleEmbedding₂ b (x b)) = 1 := fun b _ hb => idele_component_localInclusion_of_ne hb.symm _
    rw [Finset.prod_eq_single w t (fun n => absurd h n)]
    exact idele_component_localInclusion_self w _
  · exact Finset.prod_eq_one fun b hb => idele_component_localInclusion_of_ne (fun e : w = b => h (e ▸ hb)) _
theorem sj_fst_eq_one (S : Finset (Pl L)) (x : ∀ w, (Fv L w)ˣ) : (sj S x).1 = 1 := by
  rw [sj, Prod.fst_prod]
  exact Finset.prod_eq_one fun _ _ => rfl
theorem prod_localInclusion_mem_sIdeles (S : Finset (Pl L)) (x : ∀ w, (Fv L w)ˣ) : sj S x ∈ IdelesSupportedAt S :=
  ⟨sj_fst_eq_one S x, fun w hw => by
    have := congrArg Units.val (cu_sj_eq_ite S x w)
    rw [if_neg hw] at this
    exact this⟩
theorem idele_eq_of_components_eq {a b : IdeleGroup₃ L} (h1 : a.1 = b.1) (h2 : ∀ w, cu w a = cu w b) : a = b :=
  Prod.ext h1 (Units.ext (ext_ev fun w => congrArg Units.val (h2 w)))
theorem IS_eq {S : Finset (Pl L)} {a : IdeleGroup₃ L} (h : a ∈ IdelesSupportedAt S) : a = sj S fun w => cu w a := by
  refine idele_eq_of_components_eq (h.1.trans (sj_fst_eq_one S _).symm) fun w => ?_
  rw [cu_sj_eq_ite]
  split_ifs with hw
  · rfl
  · exact Units.ext (h.2 w hw)
theorem chi_IS {G : Type} [CommGroup G] (χ : IdeleGroup₃ L →* G) {S : Finset (Pl L)} {a : IdeleGroup₃ L} (h : a ∈ IdelesSupportedAt S) :
    χ a = ∏ w ∈ S, χ (localIdeleEmbedding₂ w (cu w a)) := by
  conv_lhs => rw [IS_eq h, sj, map_prod]

theorem IS_closed (S : Finset (Pl L)) : IsClosed ((IdelesSupportedAt S : Subgroup (IdeleGroup₃ L)) : Set (IdeleGroup₃ L)) := by
  have e : ((IdelesSupportedAt S : Subgroup (IdeleGroup₃ L)) : Set (IdeleGroup₃ L)) = {x | x.1 = 1} ∩ ⋂ w : {w // w ∉ S}, {x | cu w.1 x = 1} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h => ⟨h.1, fun w => Units.ext (h.2 w.1 w.2)⟩, fun h => ⟨h.1, fun w hw => congrArg Units.val (h.2 ⟨w, hw⟩)⟩⟩
  rw [e]
  exact (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_iInter fun w => isClosed_eq (idele_component_continuous w.1) continuous_const)

theorem sIdeleUnits_eq_setOf_mem_integralUnits (S : Finset (Pl L)) : SIdeleUnits S = {u : IdelesSupportedAt S | u.1.2 ∈ IntegralFiniteAdeleUnits L} := by
  ext u
  refine ⟨fun h => mem_integralFiniteAdeleUnits_iff.2 fun w => ?_, fun h w _ => mem_integralFiniteAdeleUnits_iff.1 h w⟩
  by_cases hw : w ∈ S
  · exact h w hw
  · rw [u.2.2 w hw]; simp
theorem sIdeleUnits_isOpen (S : Finset (Pl L)) : IsOpen (SIdeleUnits S) := by
  rw [sIdeleUnits_eq_setOf_mem_integralUnits]
  exact isOpen_integralFiniteAdeleUnits.preimage (continuous_snd.comp continuous_subtype_val)
theorem sIdeleUnits_isCompact (S : Finset (Pl L)) : IsCompact (SIdeleUnits S) := by
  have hK : IsCompact (({1} : Set ((RP L → ℝˣ) × (CP L → ℂˣ))) ×ˢ (IntegralFiniteAdeleUnits L : Set (FiniteAdeles₄ L)ˣ)) :=
    isCompact_singleton.prod isCompact_UO
  have := (IS_closed S).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have e : SIdeleUnits S = Subtype.val ⁻¹' (({1} : Set ((RP L → ℝˣ) × (CP L → ℂˣ))) ×ˢ (IntegralFiniteAdeleUnits L : Set (FiniteAdeles₄ L)ˣ)) := by
    rw [sIdeleUnits_eq_setOf_mem_integralUnits]
    ext u
    exact ⟨fun h => ⟨u.2.1, h⟩, fun h => h.2⟩
  rw [e]
  exact this

theorem nz_of {S : Finset (Pl L)} (m : Measure (IdelesSupportedAt S)) [m.IsHaarMeasure] (f : IdelesSupportedAt S → ℂ) (V : Set (IdelesSupportedAt S)) (K : ℂ)
    (hK : K ≠ 0) (hV : IsOpen V) (hne : V.Nonempty) (hVU : V ⊆ SIdeleUnits S) (hf : ∀ u ∈ SIdeleUnits S, f u = if u ∈ V then K else 0) :
    ∫ u in SIdeleUnits S, f u ∂m ≠ 0 := by
  have mU : MeasurableSet (SIdeleUnits S) := (sIdeleUnits_isOpen S).measurableSet
  have e : ∫ u in SIdeleUnits S, f u ∂m = ∫ u in SIdeleUnits S, V.indicator (fun _ => K) u ∂m :=
    setIntegral_congr_fun mU fun u hu => by
      simp only [hf u hu, Set.indicator_apply]
  rw [e, setIntegral_indicator hV.measurableSet, Set.inter_eq_self_of_subset_right hVU, setIntegral_const]
  have p : 0 < m V := hV.measure_pos m hne
  have t : m V < ⊤ := (measure_mono hVU).trans_lt (sIdeleUnits_isCompact S).measure_lt_top
  refine smul_ne_zero ?_ hK
  exact (ENNReal.toReal_pos p.ne' t.ne).ne'

end CyclicBaseChange.E.SplitPlaceNorm
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace VoronoiConjugation
theorem torusVoronoiImplication_holds : TorusVoronoiImplication := fun ha hi h1 k _ _ C S j hS hL =>
  ha k j C S hS fun γ hs hsp => hi k j C S (fun m hm γ hγ hp => h1 k C S m γ hγ hp fun L _ h hr hs =>
    hL L h (hr.le.trans hm) hs) γ hs hsp
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem matrix_rational_eq_map (a : GL (Fin n) K) : adelicMatrixHom₂ (rationalToAdelicGL₄ K _ a) = a.val.map (φK K) := by
  have := congrArg Units.val (LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map a); exact this
theorem rationalVector_vecMul (v : Fin n → K) (a : Matrix (Fin n) (Fin n) K) : rv (v ᵥ* a) = rv v ᵥ* a.map (φK K) := by
  funext i; exact RingHom.map_vecMul (φK K) a v i
theorem rationalVector_mulVec₂ (v : Fin n → K) (a : Matrix (Fin n) (Fin n) K) : rv (a *ᵥ v) = a.map (φK K) *ᵥ rv v := by
  funext i; exact RingHom.map_mulVec (φK K) a v i
theorem rationalCharValue_det (χ : IdeleGroup₃ K →* ℂˣ) (g : GL (Fin n) K) : rv1 χ g.val.det = χ (adelicDet (rationalToAdelicGL₄ K _ g)) := by
  have h : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det g.val).1 (Units.isUnit g)).ne_zero
  have e : Units.mk0 g.val.det h = GeneralLinearGroup.det g := Units.val_injective rfl
  rw [rv1, dif_neg h, adelicDet_rational, e]
end gen
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n}
theorem mu_τ (F : Fr h θ γ) {C : UnitaryIdeleCharacterPair k} {C' : UnitaryIdeleCharacterPair L} (hN : IsNormPullbackCharacters h C C') (t : IdeleGroup₃ L) :
    C.mu (F.τ t).1 = (C'.χ₁ t / C'.χ₂ t : ℂ) := by
  unfold UnitaryIdeleCharacterPair.mu; rw [F.det]; rw [(hN t).1, (hN t).2]
theorem R_sym (F : Fr h θ γ) (a : RationalCentraliser γ) (r s : IdeleGroup₃ L) (hr : rationalToAdelicGL₄ k _ a.1 = (F.τ r).1) :
    F.R.symm (ideleToAdele (r * s)) = rv (F.v₀ ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ (F.τ s).1 := by
  have e : F.R (rv (F.v₀ ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ (F.τ s).1) = ideleToAdele (r * s) := by
    rw [F.Rτ, rationalVector_vecMul, ← matrix_rational_eq_map, hr, F.Rτ, F.R1, one_mul, map_mul]
  rw [← e, ContinuousAddEquiv.symm_apply_apply]
theorem C_sym (F : Fr h θ γ) (s : IdeleGroup₃ L) : F.Cc.symm (ideleToAdele s⁻¹) = adelicMatrixHom₂ (F.τ s).1⁻¹ *ᵥ rv F.w₀ := by
  have e : F.Cc (adelicMatrixHom₂ (F.τ s).1⁻¹ *ᵥ rv F.w₀) = ideleToAdele s⁻¹ := by
    have : (F.τ s).1⁻¹ = (F.τ s⁻¹).1 := by rw [map_inv]; rfl
    rw [this, F.Cτ, F.C1, one_mul]
  rw [← e, ContinuousAddEquiv.symm_apply_apply]
def hE (F : Fr h θ γ) : AdelicRowColumn k n ≃ₜ V2 L where
  toFun p := ![F.R (p ∘ .inl), F.Cc (p ∘ .inr)]
  invFun q := Sum.elim (F.R.symm (q 0)) (F.Cc.symm (q 1))
  left_inv p := by simp [ContinuousAddEquiv.symm_apply_apply]
  right_inv q := by
    funext i; fin_cases i <;> simp [ContinuousAddEquiv.apply_symm_apply]
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact F.R.continuous.comp (continuous_pi fun j => continuous_apply _)
    · exact F.Cc.continuous.comp (continuous_pi fun j => continuous_apply _)
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    rcases i with i | i
    · exact (continuous_apply i).comp (F.R.symm.continuous.comp (continuous_apply 0))
    · exact (continuous_apply i).comp (F.Cc.symm.continuous.comp (continuous_apply 1))
theorem pull_rowColumnPairFourier_one (F : Fr h θ γ) (Ψ : AdelicRowColumn k n → ℂ) : F.pull (RowColumnPairFourier 1 Ψ) = swappedFourierTransform (F.pull Ψ) := by
  funext p
  have mp : MeasurePreserving (hE F) (μV k _) (μV L _) := F.mp
  show _ = ∫ q, F.pull Ψ q * χK L (p 0 * q 1 + q 0 * p 1) ∂μV L _
  rw [← mp.integral_comp (hE F).measurableEmbedding]
  show (∫ q, _ ∂_) = _
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have e1 : F.pull Ψ (hE F q) = Ψ q := by
    show Ψ _ = _; congr 1; exact (hE F).left_inv q
  simp only [e1]
  congr 1
  have e2 : (hE F q) 0 = F.R (q ∘ .inl) := rfl
  have e3 : (hE F q) 1 = F.Cc (q ∘ .inr) := rfl
  rw [e2, e3, map_one, one_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  congr 1
  · have := F.pair (F.R.symm (p 0)) (q ∘ .inr)
    rw [ContinuousAddEquiv.apply_symm_apply] at this; exact this
  · have := F.pair (q ∘ .inl) (F.Cc.symm (p 1))
    rw [ContinuousAddEquiv.apply_symm_apply] at this; exact this
theorem torusSum_eq_tsum_voronoiWhittakerFunction (F : Fr h θ γ) {C : UnitaryIdeleCharacterPair k} {C' : UnitaryIdeleCharacterPair L} (m : Measure (IdeleGroup₃ L)) (Ψ : AdelicRowColumn k n → ℂ) (hN : IsNormPullbackCharacters h C C') :
    TorusSum C γ (m.map F.τ) F.v₀ F.w₀ Ψ = ∑' a : Lˣ, VoronoiWhittakerFunction C' m (F.pull Ψ) (principalIdele₂ L a) := by
  obtain ⟨e, he⟩ := F.rat
  unfold TorusSum
  rw [← e.tsum_eq]
  refine tsum_congr fun a => ?_
  have hemb : MeasurableEmbedding F.τ := F.τ.toHomeomorph.measurableEmbedding
  rw [hemb.integral_map]
  unfold VoronoiWhittakerFunction
  rw [ideleNorm_principal_eq_one, Real.sqrt_one, Complex.ofReal_one, mul_one, rationalCharValue_det, he, F.det, (hN _).1]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  show Ψ _ * C.mu (F.τ s).1 = Ψ _ * _
  rw [mu_τ F hN]
  have e1 := R_sym F (e a) _ s (he a)
  have e2 := C_sym F s
  show Ψ _ * _ = Ψ (Sum.elim (F.R.symm (ideleToAdele (principalIdele₂ L a * s))) (F.Cc.symm (ideleToAdele s⁻¹))) * _
  rw [e1, e2]
theorem wF : TorusSumEqVoronoiSum := fun k L _ _ h n θ γ F C C' m Ψ hN => ⟨torusSum_eq_tsum_voronoiWhittakerFunction F m Ψ hN, pull_rowColumnPairFourier_one F Ψ⟩
end fr
end VoronoiConjugation
end CyclicBaseChange.E
end
end
section
open Matrix Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.VoronoiConjugation
variable {F : Type} [Field F] {n : ℕ}
def CyclicRowMatrix (v : Fin n → F) (γ : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F := of fun i => v ᵥ* γ ^ i.val
def CompanionMatrixOf (n : ℕ) (P : F[X]) : Matrix (Fin n) (Fin n) F :=
  of fun i => if h : i.val + 1 < n then Pi.single ⟨i.val + 1, h⟩ 1 else fun j => -P.coeff j
theorem cH (γ : Matrix (Fin n) (Fin n) F) : γ ^ n = -∑ j : Fin n, γ.charpoly.coeff j • γ ^ j.val := by
  have h := Matrix.aeval_self_charpoly γ
  rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Finset.sum_range_succ] at h
  have e : γ.charpoly.coeff n = 1 := by
    have := γ.charpoly_monic.coeff_natDegree
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  rw [e, one_smul] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => γ.charpoly.coeff j • γ ^ j) n]
  exact eq_neg_of_add_eq_zero_right h
theorem cyclicRowMatrix_mul_eq_companion_mul (v : Fin n → F) (γ : Matrix (Fin n) (Fin n) F) : CyclicRowMatrix v γ * γ = CompanionMatrixOf n γ.charpoly * CyclicRowMatrix v γ := by
  refine Matrix.ext fun i j => ?_
  have l : (CyclicRowMatrix v γ * γ) i = v ᵥ* γ ^ (i.val + 1) := by
    funext c
    rw [Matrix.mul_apply_eq_vecMul, pow_succ, ← Matrix.vecMul_vecMul]; rfl
  have r : (CompanionMatrixOf n γ.charpoly * CyclicRowMatrix v γ) i = v ᵥ* γ ^ (i.val + 1) := by
    rw [Matrix.mul_apply_eq_vecMul]
    by_cases h : i.val + 1 < n
    · have : CompanionMatrixOf n γ.charpoly i = Pi.single ⟨i.val + 1, h⟩ 1 := dif_pos h
      rw [this, Matrix.single_one_vecMul]; rfl
    · have hn : i.val + 1 = n := by omega
      have : CompanionMatrixOf n γ.charpoly i = fun j : Fin n => -γ.charpoly.coeff j := dif_neg h
      rw [this, hn, cH, Matrix.vecMul_neg, Matrix.vecMul_sum, Matrix.vecMul_eq_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_smul, Matrix.vecMul_smul]; rfl
  exact congrFun (l.trans r.symm) j
theorem cyclicRowMatrix_row_zero (v : Fin n → F) (γ : Matrix (Fin n) (Fin n) F) (i : Fin n) (h : i.val = 0) : CyclicRowMatrix v γ i = v := by
  show v ᵥ* γ ^ i.val = v
  rw [h, pow_zero, Matrix.vecMul_one]
theorem cyc_row {v v' : Fin n → F} {γ : Matrix (Fin n) (Fin n) F} (h : IsUnit (CyclicRowMatrix v γ).det) (h' : IsUnit (CyclicRowMatrix v' γ).det) :
    ∃ a : GL (Fin n) F, Commute a.val γ ∧ v' = v ᵥ* a.val := by
  set B := CyclicRowMatrix v γ
  set B' := CyclicRowMatrix v' γ
  have hu : IsUnit (B⁻¹ * B').det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact (h.ringInverse).mul h'
  refine ⟨Matrix.GeneralLinearGroup.mk'' _ hu, ?_, ?_⟩
  · show (B⁻¹ * B') * γ = γ * (B⁻¹ * B')
    have e1 : B * γ = CompanionMatrixOf n γ.charpoly * B := cyclicRowMatrix_mul_eq_companion_mul v γ
    have e2 : B' * γ = CompanionMatrixOf n γ.charpoly * B' := cyclicRowMatrix_mul_eq_companion_mul v' γ
    have e3 : γ * B⁻¹ = B⁻¹ * CompanionMatrixOf n γ.charpoly := by
      calc γ * B⁻¹ = B⁻¹ * (B * γ) * B⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ h]
        _ = B⁻¹ * CompanionMatrixOf n γ.charpoly := by rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.mul_one]
    rw [Matrix.mul_assoc, e2, ← Matrix.mul_assoc γ, e3, Matrix.mul_assoc]
  · show v' = v ᵥ* (B⁻¹ * B')
    rcases n with _ | n
    · exact Subsingleton.elim _ _
    · have : B * (B⁻¹ * B') = B' := Matrix.mul_nonsing_inv_cancel_left _ _ h
      have e := congrFun this 0
      rw [Matrix.mul_apply_eq_vecMul] at e
      rw [show B 0 = v from cyclicRowMatrix_row_zero v γ 0 rfl, show B' 0 = v' from cyclicRowMatrix_row_zero v' γ 0 rfl] at e
      exact e.symm
theorem D2_eq (γ : Matrix (Fin n) (Fin n) F) (w : Fin n → F) :
    (of fun i : Fin n => γ ^ i.val *ᵥ w) = CyclicRowMatrix w γᵀ := by
  refine Matrix.ext fun i j => ?_
  show (γ ^ i.val *ᵥ w) j = (w ᵥ* γᵀ ^ i.val) j
  rw [← Matrix.transpose_pow, Matrix.vecMul_transpose]
theorem cyc_col {w w' : Fin n → F} {γ : Matrix (Fin n) (Fin n) F} (h : IsUnit (CyclicRowMatrix w γᵀ).det) (h' : IsUnit (CyclicRowMatrix w' γᵀ).det) :
    ∃ b : GL (Fin n) F, Commute b.val γ ∧ w' = b.val *ᵥ w := by
  obtain ⟨a, ha, e⟩ := cyc_row h h'
  have hu : IsUnit a.val.transpose.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit a)
  refine ⟨Matrix.GeneralLinearGroup.mk'' _ hu, ?_, ?_⟩
  · show a.valᵀ * γ = γ * a.valᵀ
    have := congrArg Matrix.transpose ha.eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this
    exact this.symm
  · show w' = a.valᵀ *ᵥ w
    rw [e, Matrix.mulVec_transpose]
theorem cyc_conj {v v' : Fin n → F} {γ δ : Matrix (Fin n) (Fin n) F} (h : IsUnit (CyclicRowMatrix v γ).det) (h' : IsUnit (CyclicRowMatrix v' δ).det)
    (e : γ.charpoly = δ.charpoly) : ∃ x : GL (Fin n) F, γ = (x⁻¹).val * δ * x.val := by
  set B := CyclicRowMatrix v γ
  set B' := CyclicRowMatrix v' δ
  have e1 : B * γ = CompanionMatrixOf n γ.charpoly * B := cyclicRowMatrix_mul_eq_companion_mul v γ
  have e2 : B' * δ = CompanionMatrixOf n γ.charpoly * B' := by rw [e]; exact cyclicRowMatrix_mul_eq_companion_mul v' δ
  have hu : IsUnit (B'⁻¹ * B).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact (h'.ringInverse).mul h
  have hi : IsUnit (B⁻¹ * B').det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact (h.ringInverse).mul h'
  refine ⟨Matrix.GeneralLinearGroup.mk'' _ hu, ?_⟩
  have hv : ((Matrix.GeneralLinearGroup.mk'' _ hu : GL (Fin n) F)⁻¹).val = B⁻¹ * B' := by
    have : (Matrix.GeneralLinearGroup.mk'' _ hu : GL (Fin n) F)⁻¹ = Matrix.GeneralLinearGroup.mk'' _ hi := by
      rw [inv_eq_iff_mul_eq_one]
      refine Units.ext ?_
      show (B'⁻¹ * B) * (B⁻¹ * B') = 1
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ h, Matrix.nonsing_inv_mul _ h']
    rw [this]; rfl
  rw [hv]
  show γ = B⁻¹ * B' * δ * (B'⁻¹ * B)
  rw [Matrix.mul_assoc B⁻¹, e2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ h', ← e1,
    Matrix.nonsing_inv_mul_cancel_left _ _ h]
end CyclicBaseChange.E.VoronoiConjugation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace VoronoiConjugation
section W
variable {L : Type} [Field L] [NumberField L]
theorem Wf_sc (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (Φ : V2 L → ℂ) (d a : Lˣ) :
    VoronoiWhittakerFunction C m (fun p => Φ ![φK L d * p 0, φK L d * p 1]) (principalIdele₂ L a) = VoronoiWhittakerFunction C m Φ (principalIdele₂ L (d ^ 2 * a)) := by
  unfold VoronoiWhittakerFunction
  rw [ideleNorm_principal_eq_one, ideleNorm_principal_eq_one, Real.sqrt_one, Complex.ofReal_one, mul_one, mul_one]
  set D := principalIdele₂ L d with hD
  have hA : ((C.χ₁ D : ℂˣ) : ℂ) * (C.χ₂ D : ℂˣ) = 1 := by
    have := congrArg Units.val (C.rat d); simpa using this
  set A : ℂ := ((C.χ₁ D : ℂˣ) : ℂ)
  set B : ℂ := ((C.χ₂ D : ℂˣ) : ℂ)
  have hA0 : A ≠ 0 := Units.ne_zero _
  have hB0 : B ≠ 0 := Units.ne_zero _
  rw [← integral_mul_left_eq_self (fun t => Φ ![ideleToAdele (principalIdele₂ L (d ^ 2 * a) * t), ideleToAdele t⁻¹] * ((C.χ₁ t : ℂ) / C.χ₂ t)) D⁻¹ (μ := m)]
  have key : ∀ t : IdeleGroup₃ L, Φ ![ideleToAdele (principalIdele₂ L (d ^ 2 * a) * (D⁻¹ * t)), ideleToAdele (D⁻¹ * t)⁻¹] * ((C.χ₁ (D⁻¹ * t) : ℂ) / C.χ₂ (D⁻¹ * t)) =
      (B / A) * (Φ ![φK L d * ideleToAdele (principalIdele₂ L a * t), φK L d * ideleToAdele t⁻¹] * ((C.χ₁ t : ℂ) / C.χ₂ t)) := by
    intro t
    have e1 : principalIdele₂ L (d ^ 2 * a) * (D⁻¹ * t) = D * (principalIdele₂ L a * t) := by
      rw [map_mul, map_pow, ← hD, pow_two]
      have : D * D * principalIdele₂ L a * (D⁻¹ * t) = D * principalIdele₂ L a * t * (D * D⁻¹) := by ac_rfl
      rw [this, mul_inv_cancel, mul_one, mul_assoc]
    have e2 : (D⁻¹ * t)⁻¹ = D * t⁻¹ := by rw [_root_.mul_inv_rev, inv_inv, mul_comm]
    have e3 : ideleToAdele D = φK L d := LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq d
    rw [e1, e2, map_mul, map_mul ideleToAdele D t⁻¹, e3]
    have e4 : ((C.χ₁ (D⁻¹ * t) : ℂˣ) : ℂ) = A⁻¹ * C.χ₁ t := by simp [A]
    have e5 : ((C.χ₂ (D⁻¹ * t) : ℂˣ) : ℂ) = B⁻¹ * C.χ₂ t := by simp [B]
    rw [e4, e5]
    have := Units.ne_zero (C.χ₂ t)
    field_simp
  simp only [key]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  have e6 : ((C.χ₁ (principalIdele₂ L (d ^ 2 * a)) : ℂˣ) : ℂ) = A ^ 2 * C.χ₁ (principalIdele₂ L a) := by
    rw [map_mul, map_pow, ← hD]; simp [A]
  have hBA : B = A⁻¹ := eq_inv_of_mul_eq_one_right hA
  rw [e6, hBA]
  field_simp
end W
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n}
theorem pull_rowColumnPairFourier_eq_scale (F : Fr h θ γ) (c : k) (Ψ : AdelicRowColumn k n → ℂ) : F.pull (RowColumnPairFourier c Ψ) =
    fun p => F.pull (RowColumnPairFourier 1 Ψ) ![φK L (incl h c) * p 0, φK L (incl h c) * p 1] := by
  funext p
  have e1 : F.R.symm (φK L (incl h c) * p 0) = φK k c • F.R.symm (p 0) := by
    have := (F.RowColumnMapSmul c (F.R.symm (p 0))).1
    rw [ContinuousAddEquiv.apply_symm_apply] at this
    rw [← this, ContinuousAddEquiv.symm_apply_apply]
  have e2 : F.Cc.symm (φK L (incl h c) * p 1) = φK k c • F.Cc.symm (p 1) := by
    have := (F.RowColumnMapSmul c (F.Cc.symm (p 1))).2
    rw [ContinuousAddEquiv.apply_symm_apply] at this
    rw [← this, ContinuousAddEquiv.symm_apply_apply]
  show RowColumnPairFourier c Ψ _ = RowColumnPairFourier 1 Ψ (Sum.elim (F.R.symm (φK L (incl h c) * p 0)) (F.Cc.symm (φK L (incl h c) * p 1)))
  rw [e1, e2]
  unfold RowColumnPairFourier
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, map_one, one_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_add]
theorem tsum_voronoiWhittaker_pull_rowColumnPairFourier (F : Fr h θ γ) {C' : UnitaryIdeleCharacterPair L} (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {c : k} (hc : c ≠ 0) (Ψ : AdelicRowColumn k n → ℂ) :
    ∑' a : Lˣ, VoronoiWhittakerFunction C' m (F.pull (RowColumnPairFourier c Ψ)) (principalIdele₂ L a) = ∑' a : Lˣ, VoronoiWhittakerFunction C' m (swappedFourierTransform (F.pull Ψ)) (principalIdele₂ L a) := by
  have hd : incl h c ≠ 0 := (map_ne_zero _).2 hc
  rw [pull_rowColumnPairFourier_eq_scale, pull_rowColumnPairFourier_one]
  set d : Lˣ := Units.mk0 _ hd
  have := fun a => Wf_sc C' m (swappedFourierTransform (F.pull Ψ)) d a
  simp only [Units.val_mk0, d] at this
  simp only [this]
  exact (Equiv.mulLeft (d ^ 2)).tsum_eq (fun a => VoronoiWhittakerFunction C' m (swappedFourierTransform (F.pull Ψ)) (principalIdele₂ L a))
theorem R_sym2 (F : Fr h θ γ) (a₀ a : RationalCentraliser γ) (r₀ r s : IdeleGroup₃ L) (h0 : rationalToAdelicGL₄ k _ a₀.1 = (F.τ r₀).1) (hr : rationalToAdelicGL₄ k _ a.1 = (F.τ r).1) :
    F.R.symm (ideleToAdele (r₀ * r * s)) = rv ((F.v₀ ᵥ* a₀.1.val) ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ (F.τ s).1 := by
  have e : F.R (rv ((F.v₀ ᵥ* a₀.1.val) ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ (F.τ s).1) = ideleToAdele (r₀ * r * s) := by
    rw [F.Rτ, rationalVector_vecMul, ← matrix_rational_eq_map, hr, F.Rτ, rationalVector_vecMul, ← matrix_rational_eq_map, h0, F.Rτ, F.R1, one_mul, map_mul, map_mul]
  rw [← e, ContinuousAddEquiv.symm_apply_apply]
theorem C_sym2 (F : Fr h θ γ) (b₀ : RationalCentraliser γ) (s₀ s : IdeleGroup₃ L) (h0 : rationalToAdelicGL₄ k _ b₀.1 = (F.τ s₀).1) :
    F.Cc.symm (ideleToAdele (s₀ * s⁻¹)) = adelicMatrixHom₂ (F.τ s).1⁻¹ *ᵥ rv (b₀.1.val *ᵥ F.w₀) := by
  have e : F.Cc (adelicMatrixHom₂ (F.τ s).1⁻¹ *ᵥ rv (b₀.1.val *ᵥ F.w₀)) = ideleToAdele (s₀ * s⁻¹) := by
    have : (F.τ s).1⁻¹ = (F.τ s⁻¹).1 := by rw [map_inv]; rfl
    rw [rationalVector_mulVec₂, ← matrix_rational_eq_map, h0, this, F.Cτ, F.Cτ, F.C1, one_mul, map_mul]
  rw [← e, ContinuousAddEquiv.symm_apply_apply]
theorem torusSum_translate_eq_mul_tsum_voronoiWhittaker (F : Fr h θ γ) {C : UnitaryIdeleCharacterPair k} {C' : UnitaryIdeleCharacterPair L} (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (hN : IsNormPullbackCharacters h C C') (a₀ b₀ : RationalCentraliser γ) :
    ∃ κ : ℂ, ∀ Ψ : AdelicRowColumn k n → ℂ, TorusSum C γ (m.map F.τ) (F.v₀ ᵥ* a₀.1.val) (b₀.1.val *ᵥ F.w₀) Ψ =
      κ * ∑' a : Lˣ, VoronoiWhittakerFunction C' m (F.pull Ψ) (principalIdele₂ L a) := by
  obtain ⟨e, he⟩ := F.rat
  set r₀ := e.symm a₀
  set s₀ := e.symm b₀
  have h0 : rationalToAdelicGL₄ k _ a₀.1 = (F.τ (principalIdele₂ L r₀)).1 := by rw [← he, Equiv.apply_symm_apply]
  have h1 : rationalToAdelicGL₄ k _ b₀.1 = (F.τ (principalIdele₂ L s₀)).1 := by rw [← he, Equiv.apply_symm_apply]
  set R₀ := principalIdele₂ L r₀ with hR
  set S₀ := principalIdele₂ L s₀ with hS
  refine ⟨((C'.χ₁ S₀ : ℂ) / C'.χ₂ S₀) * (C'.χ₁ (R₀ * S₀) : ℂ)⁻¹, fun Ψ => ?_⟩
  unfold TorusSum
  rw [← tsum_mul_left]
  conv_rhs => rw [← ((Equiv.mulLeft r₀).trans (Equiv.mulRight s₀)).tsum_eq]
  rw [← e.tsum_eq]
  refine tsum_congr fun a => ?_
  have hemb : MeasurableEmbedding F.τ := F.τ.toHomeomorph.measurableEmbedding
  rw [hemb.integral_map]
  show _ = _ * VoronoiWhittakerFunction C' m (F.pull Ψ) (principalIdele₂ L (r₀ * a * s₀))
  unfold VoronoiWhittakerFunction
  rw [ideleNorm_principal_eq_one, Real.sqrt_one, Complex.ofReal_one, mul_one, rationalCharValue_det, he, F.det, ← (hN (principalIdele₂ L a)).1]
  rw [← integral_mul_left_eq_self _ S₀ (μ := m)]
  have key : ∀ t : IdeleGroup₃ L, Ψ (Sum.elim (rv ((F.v₀ ᵥ* a₀.1.val) ᵥ* (e a).1.val) ᵥ* adelicMatrixHom₂ (F.τ (S₀ * t)).1)
      (adelicMatrixHom₂ (F.τ (S₀ * t)).1⁻¹ *ᵥ rv (b₀.1.val *ᵥ F.w₀))) * C.mu (F.τ (S₀ * t)).1 =
      ((C'.χ₁ S₀ : ℂ) / C'.χ₂ S₀) * (F.pull Ψ ![ideleToAdele (principalIdele₂ L (r₀ * a * s₀) * t), ideleToAdele t⁻¹] * ((C'.χ₁ t : ℂ) / C'.χ₂ t)) := by
    intro t
    have e1 := R_sym2 F a₀ (e a) R₀ (principalIdele₂ L a) (S₀ * t) h0 (he a)
    have e2 := C_sym2 F b₀ S₀ (S₀ * t) h1
    rw [← e1, ← e2, mu_τ F hN]
    have e3 : R₀ * principalIdele₂ L a * (S₀ * t) = principalIdele₂ L (r₀ * a * s₀) * t := by
      rw [show principalIdele₂ L (r₀ * a * s₀) = R₀ * principalIdele₂ L a * S₀ from by rw [map_mul, map_mul], mul_assoc (R₀ * principalIdele₂ L a) S₀ t]
    have e4 : S₀ * (S₀ * t)⁻¹ = t⁻¹ := by rw [_root_.mul_inv_rev, mul_comm t⁻¹, mul_inv_cancel_left]
    rw [e3, e4]
    show Ψ (Sum.elim (F.R.symm _) (F.Cc.symm _)) * _ = _ * (Ψ (Sum.elim (F.R.symm _) (F.Cc.symm _)) * _)
    have e5 : ((C'.χ₁ (S₀ * t) : ℂˣ) : ℂ) = C'.χ₁ S₀ * C'.χ₁ t := by simp
    have e6 : ((C'.χ₂ (S₀ * t) : ℂˣ) : ℂ) = C'.χ₂ S₀ * C'.χ₂ t := by simp
    rw [e5, e6]
    have := Units.ne_zero (C'.χ₂ t)
    have := Units.ne_zero (C'.χ₂ S₀)
    field_simp
    rfl
  simp only [key]
  rw [integral_const_mul]
  have e7 : ((C'.χ₁ (principalIdele₂ L (r₀ * a * s₀)) : ℂˣ) : ℂ) = C'.χ₁ (R₀ * S₀) * C'.χ₁ (principalIdele₂ L a) := by
    rw [map_mul, map_mul, map_mul, ← hR, ← hS]; simp; ring
  rw [e7]
  generalize (∫ t, F.pull Ψ ![ideleToAdele (principalIdele₂ L (r₀ * a * s₀) * t), ideleToAdele t⁻¹] * ((C'.χ₁ t : ℂ) / C'.χ₂ t) ∂m) = I
  have := Units.ne_zero (C'.χ₁ (R₀ * S₀))
  have := Units.ne_zero (C'.χ₂ S₀)
  field_simp
end fr
end VoronoiConjugation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace VoronoiConjugation
section bd
variable {F : Type} [NormedField F] {n : ℕ}
theorem eig_le {T : Matrix (Fin n) (Fin n) F} {x : Fin n → F} {z : F} {B : ℝ} (hx : x ≠ 0) (e : x ᵥ* T = z • x)
    (hB : ∀ (k : ℕ) i j, ‖(T ^ k) i j‖ ≤ B) : ‖z‖ ≤ 1 := by
  by_contra hz
  rw [not_le] at hz
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have hi' : 0 < ‖x i‖ := norm_pos_iff.2 hi
  have ep : ∀ k : ℕ, x ᵥ* T ^ k = z ^ k • x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, e, smul_smul, pow_succ]
  have bd : ∀ k : ℕ, ‖z‖ ^ k * ‖x i‖ ≤ ∑ j, ‖x j‖ * B := by
    intro k
    have := congrFun (ep k) i
    rw [← norm_pow, ← norm_mul]
    have e2 : z ^ k * x i = ∑ j, x j * (T ^ k) j i := by
      have h3 : (z ^ k • x) i = z ^ k * x i := rfl
      rw [← h3, ← this]; rfl
    rw [e2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB k j i) (norm_nonneg _)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ j, ‖x j‖ * B) / ‖x i‖) hz
  have := bd k
  rw [div_lt_iff₀ hi'] at hk
  linarith
theorem eig_one {T : GL (Fin n) F} {x : Fin n → F} {z : F} {B : ℝ} (hx : x ≠ 0) (e : x ᵥ* T.val = z • x)
    (hB : ∀ (k : ℕ) i j, ‖(T ^ k).val i j‖ ≤ B) (hB' : ∀ (k : ℕ) i j, ‖((T⁻¹) ^ k).val i j‖ ≤ B) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ≤ 1 := eig_le hx e fun k i j => by simpa using hB k i j
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at e
    apply hx
    have := congrArg (· ᵥ* (T⁻¹).val) e
    simpa [Matrix.vecMul_vecMul, ← Units.val_mul] using this
  have e' : x ᵥ* (T⁻¹).val = z⁻¹ • x := by
    have := congrArg (· ᵥ* (T⁻¹).val) e
    simp only [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one, Matrix.smul_vecMul] at this
    calc x ᵥ* (T⁻¹).val = z⁻¹ • (z • (x ᵥ* (T⁻¹).val)) := by rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
      _ = z⁻¹ • x := by rw [← this]
  have h2 : ‖z⁻¹‖ ≤ 1 := eig_le hx e' fun k i j => by simpa using hB' k i j
  rw [norm_inv] at h2
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  have : 1 ≤ ‖z‖ := by
    rw [inv_le_one₀ hp] at h2; exact h2
  linarith
theorem root_eig {T : Matrix (Fin n) (Fin n) F} {z : F} (h : z ∈ T.charpoly.roots) : ∃ x : Fin n → F, x ≠ 0 ∧ x ᵥ* T = z • x := by
  have h0 := (Polynomial.mem_roots'.1 h).2
  have h1 : (Matrix.scalar (Fin n) z - T).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact h0
  obtain ⟨x, hx, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h1
  refine ⟨x, hx, ?_⟩
  rw [Matrix.vecMul_sub, sub_eq_zero] at e
  rw [← e]
  funext i
  simp [Matrix.vecMul, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
end bd
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n}
theorem map_component_localInclusion_self {K : Type} [Field K] [NumberField K] (v : AdelicSymplecticBasics.Pl K) (t : GLv (Fin n) v) :
    (adelicMatrixHom₂ (finitePlaceEmbeddingGL v t)).map (LocalHarmonicAnalysis.FlathNumberField.eV v) = t.val := by
  refine Matrix.ext fun a b => ?_
  exact ev_update_self v _ _
theorem eV_φ {K : Type} [Field K] [NumberField K] (v : AdelicSymplecticBasics.Pl K) (γ : SquareMatrix₅ K n) :
    (γ.map (φK K)).map (LocalHarmonicAnalysis.FlathNumberField.eV v) = gL v γ := Matrix.ext fun a b => rfl
theorem comm_of (F : Fr h θ γ) {v : AutomorphicTensorProduct.Pl k} {s : IdeleGroup₃ L} {t : GLv (Fin n) v} (ht : (F.τ s).1 = finitePlaceEmbeddingGL v t) :
    Commute t.val (gL v γ) := by
  have c : Commute (adelicMatrixHom₂ (F.τ s).1) (γ.map (φK k)) := (F.τ s).2
  have := c.map (LocalHarmonicAnalysis.FlathNumberField.eV v).mapMatrix
  simp only [RingHom.mapMatrix_apply] at this
  rwa [ht, map_component_localInclusion_self, eV_φ] at this
theorem bdd (F : Fr h θ γ) (w : AutomorphicTensorProduct.Pl L) (v : AutomorphicTensorProduct.Pl k) : ∃ B : ℝ, ∀ (u : (Fv L w)ˣ) (t : GLv (Fin n) v), ‖u.val‖ = 1 →
    (F.τ (localIdeleEmbedding₂ w u)).1 = finitePlaceEmbeddingGL v t → ∀ i j, ‖t.val i j‖ ≤ B := by
  let f : IdeleGroup₃ L → ℝ := fun s => ∑ i, ∑ j, ‖LocalHarmonicAnalysis.FlathNumberField.eV v (adelicMatrixHom₂ (F.τ s).1 i j)‖
  have hf : Continuous f := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((LocalHarmonicAnalysis.FlathNumberField.eV_cont v).comp (((LocalHarmonicAnalysis.FlathNumberField.continuous_vG).comp (continuous_subtype_val.comp F.τ.continuous)).matrix_elem i j)).norm
  let A : Set (IdeleGroup₃ L) := (fun x => ((1 : (RP L → ℝˣ) × (CP L → ℂˣ)), x)) '' (IntegralFiniteAdeleUnits L : Set (FiniteAdeles₄ L)ˣ)
  have hA : IsCompact A := isCompact_UO.image (by fun_prop)
  obtain ⟨B, hB⟩ := hA.bddAbove_image hf.continuousOn
  refine ⟨B, fun u t hu ht i j => ?_⟩
  have hm : localIdeleEmbedding₂ w u ∈ A := by
    refine ⟨(localIdeleEmbedding₂ w u).2, ?_, rfl⟩
    refine mem_integralFiniteAdeleUnits_iff.2 fun v' => ?_
    by_cases e : v' = w
    · subst e; show ‖ev v' (upd v' 1 u.val)‖ = 1; rw [ev_update_self, hu]
    · show ‖ev v' (upd w 1 u.val)‖ = 1; rw [ev_update_ne e, map_one, norm_one]
  have h1 : f (localIdeleEmbedding₂ w u) ≤ B := hB ⟨_, hm, rfl⟩
  have h2 : ‖t.val i j‖ = ‖LocalHarmonicAnalysis.FlathNumberField.eV v (adelicMatrixHom₂ (F.τ (localIdeleEmbedding₂ w u)).1 i j)‖ := by
    rw [ht]; exact congrArg (fun x => ‖x‖) (congrFun (congrFun (map_component_localInclusion_self v t) i) j).symm
  rw [h2]
  refine le_trans ?_ h1
  exact (Finset.single_le_sum (f := fun j => ‖LocalHarmonicAnalysis.FlathNumberField.eV v (adelicMatrixHom₂ (F.τ (localIdeleEmbedding₂ w u)).1 i j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖LocalHarmonicAnalysis.FlathNumberField.eV v (adelicMatrixHom₂ (F.τ (localIdeleEmbedding₂ w u)).1 i j)‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
theorem roots_one (F : Fr h θ γ) {w : AutomorphicTensorProduct.Pl L} {v : AutomorphicTensorProduct.Pl k} {u : (Fv L w)ˣ} {t : GLv (Fin n) v} (hu : ‖u.val‖ = 1)
    (ht : (F.τ (localIdeleEmbedding₂ w u)).1 = finitePlaceEmbeddingGL v t) : ∀ z ∈ t.val.charpoly.roots, ‖z‖ = 1 := by
  intro z hz
  obtain ⟨x, hx, e⟩ := root_eig hz
  obtain ⟨B, hB⟩ := bdd F w v
  let J : (Fv L w)ˣ →* G k n := (AdelicCentraliser γ).subtype.comp (F.τ.toMulEquiv.toMonoidHom.comp (MonoidHom.mk' (localIdeleEmbedding₂ w) (localIdeleInclusion_mul w)))
  have hJ : J u = finitePlaceEmbeddingGL v t := ht
  have hJ' : J u⁻¹ = finitePlaceEmbeddingGL v t⁻¹ := by rw [map_inv, map_inv, hJ]
  have n1 : ‖(u⁻¹).val‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]
  refine eig_one hx e (B := B) (fun k i j => ?_) (fun k i j => ?_)
  · refine hB (u ^ k) (t ^ k) (by rw [Units.val_pow_eq_pow_val, norm_pow, hu, one_pow]) ?_ i j
    show J (u ^ k) = _
    rw [map_pow, hJ, map_pow]
  · refine hB (u⁻¹ ^ k) (t⁻¹ ^ k) (by rw [Units.val_pow_eq_pow_val, norm_pow, n1, one_pow]) ?_ i j
    show J (u⁻¹ ^ k) = _
    rw [map_pow, hJ', map_pow]
theorem iso_of (F : Fr h θ γ) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl L} {η : (Fv k v)ˣ →* ℂˣ} {Ψ : AdelicRowColumn k n → ℂ} (hv : IsTorusUnitEquivariant v η γ Ψ) (hw : w ∈ ov h v) :
    Iso w (cN h w η) (F.pull Ψ) := by
  intro u hu
  obtain ⟨t, ht, hd⟩ := F.τv v w hw u
  have hc := comm_of F ht
  have hr := roots_one F hu ht
  have hx := hv t hc hr
  have e1 : ∀ x, F.R.symm (x * ideleToAdele (localIdeleEmbedding₂ w u)) = F.R.symm x ᵥ* adelicMatrixHom₂ (finitePlaceEmbeddingGL v t) := fun x => by
    have := F.Rτ (F.R.symm x) (localIdeleEmbedding₂ w u)
    rw [ContinuousAddEquiv.apply_symm_apply, ht] at this
    rw [← this, ContinuousAddEquiv.symm_apply_apply]
  have e2 : ∀ x, F.Cc.symm (x * ideleToAdele (localIdeleEmbedding₂ w u)) = adelicMatrixHom₂ (finitePlaceEmbeddingGL v t) *ᵥ F.Cc.symm x := fun x => by
    have := F.Cτ (F.Cc.symm x) (localIdeleEmbedding₂ w u)
    rw [ContinuousAddEquiv.apply_symm_apply, ht] at this
    rw [← this, ContinuousAddEquiv.symm_apply_apply]
  have e3 : ((cN h w η u : ℂˣ) : ℂ) = η (GeneralLinearGroup.det t) := by rw [hd]; rfl
  constructor
  · funext p
    show Ψ (Sum.elim (F.R.symm (p 0 * ideleToAdele (localIdeleEmbedding₂ w u))) (F.Cc.symm (p 1))) = ((cN h w η u : ℂˣ) : ℂ) * Ψ _
    rw [e1, e3]; exact (hx _ _).1
  · funext p
    show Ψ (Sum.elim (F.R.symm (p 0)) (F.Cc.symm (p 1 * ideleToAdele (localIdeleEmbedding₂ w u)))) = ((cN h w η u : ℂˣ) : ℂ) * Ψ _
    rw [e2, e3]; exact (hx _ _).2
end fr
theorem exL (k : Fld) [NumberField k] (P : Polynomial k) (hP : Irreducible P) (hm : P.Monic) :
    ∃ (L : Fld) (_ : NumberField L) (h : k ≤ L) (θ : L), k.relfinrank L = P.natDegree ∧ P.eval₂ (incl h) θ = 0 := by
  obtain ⟨θ₀, hθ⟩ := IsAlgClosed.exists_aeval_eq_zero Qb P (by
    intro h0; exact hP.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.2 h0))
  let E : IntermediateField k Qb := IntermediateField.adjoin k {θ₀}
  let L : Fld := E.restrictScalars ℚ
  have h : k ≤ L := fun x hx => E.algebraMap_mem ⟨x, hx⟩
  have int : IsIntegral k θ₀ := ⟨P, hm, hθ⟩
  have mp : P = minpoly k θ₀ := minpoly.eq_of_irreducible_of_monic hP hθ hm
  have fr : Module.finrank k E = P.natDegree := by rw [mp]; exact IntermediateField.adjoin.finrank int
  have fd : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional int
  have fq : FiniteDimensional ℚ E := Module.Finite.trans k E
  have nf : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fq }
  have hmem : θ₀ ∈ L := IntermediateField.mem_adjoin_simple_self k θ₀
  refine ⟨L, nf, h, ⟨θ₀, hmem⟩, ?_, ?_⟩
  · rw [IntermediateField.relfinrank_eq_finrank_of_le h, ← fr]
    rfl
  · apply Subtype.val_injective
    have := Polynomial.hom_eval₂ P (incl h) L.val.toRingHom ⟨θ₀, hmem⟩
    exact this.trans hθ
theorem vT1 (fe : FrEx) (wf : TorusSumEqVoronoiSum) (ne : NEx) (sw : SchwartzTwoVariableClosure) : IrreducibleTorusStatement := by
  intro k _ _ C S n γ hirr hsp hV
  obtain ⟨L, _, h, θ, hr, hθ⟩ := exL k γ.charpoly hirr γ.charpoly_monic
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hr
  obtain ⟨F⟩ := fe k L h n θ γ hr hirr hθ
  obtain ⟨C', hN, -⟩ := ne k L h C
  intro η v₀ w₀ ν Ψ c hreg hν hΨ hS hc
  let m : Measure (IdeleGroup₃ L) := ν.map F.τ.symm
  have : m.IsHaarMeasure := F.τ.symm.isHaarMeasure_map ν
  have hm : m.map F.τ = ν := by
    have h1 : MeasurableEmbedding F.τ := F.τ.toHomeomorph.measurableEmbedding
    have h2 : MeasurableEmbedding F.τ.symm := F.τ.symm.toHomeomorph.measurableEmbedding
    show (ν.map F.τ.symm).map F.τ = ν
    rw [Measure.map_map h1.measurable h2.measurable]
    have : (F.τ ∘ F.τ.symm) = id := funext fun x => F.τ.apply_symm_apply x
    rw [this, Measure.map_id]
  obtain ⟨a, ha, ea⟩ := cyc_row (v := F.v₀) (v' := v₀) (γ := γ) F.reg.1 hreg.1
  obtain ⟨b, hb, eb⟩ := cyc_col (w := F.w₀) (w' := w₀) (γ := γ)
    (by have := F.reg.2; rwa [D2, show (of fun i : Fin n => (mt (mk γ F.v₀ F.w₀)) ^ i.val *ᵥ cl (mk γ F.v₀ F.w₀)) = _ from D2_eq γ F.w₀] at this)
    (by have := hreg.2; rwa [D2, show (of fun i : Fin n => (mt (mk γ v₀ w₀)) ^ i.val *ᵥ cl (mk γ v₀ w₀)) = _ from D2_eq γ w₀] at this)
  obtain ⟨κ, hκ⟩ := torusSum_translate_eq_mul_tsum_voronoiWhittaker F (C := C) (C' := C') m hN ⟨a, ha⟩ ⟨b, hb⟩
  have hs : ∀ v ∈ S, SplitIn h v := fun v hv => (F.spl v).1 (hsp v hv)
  have hI : ∀ v ∈ S, Ram (η v) := fun v hv => (hS v hv).1
  have hD : D0 C' (F.pull Ψ) := by
    refine hV L h hr hs C' η (fun w => cN h w (η (und h w))) (F.pull Ψ) hN hI ?_ ?_ ?_
    · intro v hv w hw
      obtain rfl := BaseChangeAndInduction.mem_placesOver₆.1 hw
      rfl
    · refine (F.sch _).2 ?_
      convert hΨ using 1
      funext p
      show Ψ _ = _
      congr 1
      exact (hE F).left_inv p
    · intro w hw
      obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 hw
      obtain rfl := BaseChangeAndInduction.mem_placesOver₆.1 hwv
      exact iso_of F (hS _ hv).2 hwv
  rw [ea, eb, ← hm, hκ, hκ, tsum_voronoiWhittaker_pull_rowColumnPairFourier F m hc]
  congr 1
  exact hD m inferInstance
end VoronoiConjugation
end CyclicBaseChange.E
end
end
