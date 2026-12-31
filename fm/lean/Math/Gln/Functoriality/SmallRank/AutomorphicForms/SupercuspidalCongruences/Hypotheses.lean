import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.StrongApproximation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.DepthZeroTypes
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.NonSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.OpenSubgroupsLocal
section

open scoped NumberField TensorProduct Topology DefiniteUnitaryGroup
open NumberField IsDedekindDomain AutomorphyLiftingStatement CharactersWithLocalConditions

namespace TameTaylorWilesSystems.SupercuspidalCongruence

def ExistsKneserDatum : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (C : AdConj E)
  (S : Finset (Pl E)), UnitaryLift.Unr E → n.Prime → n ≠ 2 → S.Nonempty →
  (∀ w ∈ S, conjPlace E w ≠ w ∧ conjPlace E w ∈ S) →
  ∃ (B : Type) (_ : DivisionRing B) (_ : Algebra E B) (_ : StarRing B) (_ : StarModule E B)
    (_ : FiniteDimensional E B), DefiniteUnitaryGroup.Datum B n C S ∧ DefiniteUnitaryGroup.ReducedNormSurjectiveNormOne n E B ∧ Nonempty (UnitaryTraceComparison.Arch n (E := E) B)

def HypU : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (w : Pl E), Odd n → UnitaryLift.Unr E → DefiniteUnitaryGroup.ReducedNormProperties n E B → conjPlace E w = w →
  Nonempty (DefiniteUnitaryGroup.LocalAlgebraAt B w ≃ₐ[DefiniteUnitaryGroup.Ew E w] Matrix (Fin n) (Fin n) (DefiniteUnitaryGroup.Ew E w)) → DefiniteUnitaryGroup.HypFacts n B C w

section
variable (n : ℕ) {E : Type} [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (S : Finset (Pl E))
structure UnitarySetup where
  F : DefiniteUnitaryGroup.Frame n B C S
  Q : DefiniteUnitaryGroup.Hk F
  L : ∀ w ∈ S, DefiniteUnitaryGroup.LocDiv n B w
  D : DefiniteUnitaryGroup.Datum B n C S
  N : DefiniteUnitaryGroup.ReducedNormProperties n E B
  H : DefiniteUnitaryGroup.FrameFacts F
  fc : ∃ X : Finset (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C), ∀ x, ∃ γ ∈ DefiniteUnitaryGroup.RationalPoints B C, ∃ a ∈ X, ∃ k ∈ F.K, x = γ * a * k
  fs : ∀ x : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C, {k | k ∈ F.K ∧ x * k * x⁻¹ ∈ DefiniteUnitaryGroup.RationalPoints B C}.Finite
  hyp : ∀ w, conjPlace E w = w → DefiniteUnitaryGroup.HypFacts n B C w
  ns : ∀ y : Ad E, y * C.c y = 1 → (∃ g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C, DefiniteUnitaryGroup.reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B) = y) ∧
    ((∀ w, Valued.v (y w) = 1) → ∃ g ∈ F.K, DefiniteUnitaryGroup.reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B) = y)
  nc : ∀ w ∉ S, conjPlace E w ≠ w →
    ¬ IsCompact {s : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C | s ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w ∧ DefiniteUnitaryGroup.reducedNorm₂ n (Ad E) (s.1 : Ad E ⊗[E] B) = 1}
variable {n B C S}
noncomputable def UnitarySetup.Nrd (Z : UnitarySetup n B C S) : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* (Ad E)ˣ := MonoidHom.toHomUnits
  { toFun := fun g => DefiniteUnitaryGroup.reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B)
    map_one' := Z.N.one _
    map_mul' := fun _ _ => Z.N.mul _ _ _ }
noncomputable def UnitarySetup.G1 (Z : UnitarySetup n B C S) (T : Set (Pl E)) : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) := DefiniteUnitaryGroup.TrivialComponentsSubgroup B C Tᶜ ⊓ Z.Nrd.ker
def UnitarySetup.StrongApproximationAt (Z : UnitarySetup n B C S) : Prop := ∀ w ∉ S, conjPlace E w ≠ w → ∀ x : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C, Z.Nrd x = 1 →
  x ∈ closure {y : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C | ∃ γ ∈ DefiniteUnitaryGroup.RationalPoints B C, ∃ s ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w, ∃ t ∈ Z.G1 S,
    Z.Nrd γ = 1 ∧ Z.Nrd s = 1 ∧ y = γ * s * t}
end

def UnitaryStrongApproximation : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (S : Finset (Pl E)) (Z : UnitarySetup n B C S), n.Prime → n ≠ 2 → UnitaryLift.Unr E → Z.StrongApproximationAt

def ActSplit : Prop := ∀ (m : ℕ) (K : Fld) [NumberField K] (T : Finset (Ideal Zb)) (t : Ideal Zb → ℕ)
  (θ : Ideal Zb → G → ℂˣ) (π y : AutomorphicRepresentationsGL.Cusp K (Fin m)) (σ : ℂ ≃+* ℂ), m.Prime → m ≠ 2 → PolarisedDeformation.Fd K →
  PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T → T.Nonempty → (∀ P ∈ T, PolarisedDeformation.Spl K P ∧ Dec P ≤ Gal K ∧ (t P).Prime) →
  PolarisedDeformation.IsWeightZeroTypedForm T t θ π → PolarisedDeformation.IsWeightZeroTypedForm T t θ y →
  (∀ P hP, PolarisedDeformation.Spl K P → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P →
    PolarisedDeformation.hp y (PolarisedDeformation.hf m) P hP = (PolarisedDeformation.hp π (PolarisedDeformation.hf m) P hP).map σ.toRingHom) → PolarisedDeformation.Act σ π y

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Filter DefiniteUnitaryGroup DefiniteUnitaryGroup.StrongApproximationClosure

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : UnitarySetup n B C S)

theorem UnitarySetup.Nrd_at (g) (w) : (Z.Nrd g : Ad E) w = reducedNorm₂ n (Ew E w) (prG C w g : LocalAlgebraAt B w) :=
  (Z.N.map _ _ (ev w) _).symm
theorem UnitarySetup.Nrd_mem (g) : Z.Nrd g ∈ U1 C := mem_U1.2 (Units.ext (by
  have := congrArg (reducedNorm₂ n (Ad E)) (g.2 : dag B _ g.1.1 * g.1.1 = 1)
  rw [Z.N.mul, Z.N.dag, Z.N.one, mul_comm] at this
  exact this))
include Z in
theorem UnitarySetup.reducedNorm_mul₂ (a b : B) : reducedNorm₂ n E (a * b) = reducedNorm₂ n E a * reducedNorm₂ n E b := by
  have := Z.N.mul E ((1 : E) ⊗ₜ a) (1 ⊗ₜ b)
  simpa [Z.N.rat] using this
noncomputable def UnitarySetup.unitaryReducedNorm : unitary B →* Eˣ := MonoidHom.toHomUnits
  { toFun := fun g => reducedNorm₂ n E (g : B)
    map_one' := by simpa [Algebra.TensorProduct.one_def, Z.N.rat] using Z.N.one E
    map_mul' := fun _ _ => Z.reducedNorm_mul₂ _ _ }
theorem UnitarySetup.Nrd_j (b) : Z.Nrd (jG B C b) = FiniteAdeleRing.unitEmbedding (𝓞 E) E (Z.unitaryReducedNorm b) :=
  Units.ext (Z.N.rat _ _)
theorem UnitarySetup.adelicReducedNorm_apply_eq_det {w : Pl E} (ψ : Spl B n w) (g : FiniteAdelicUnitaryGroup₄ B C) :
    (Z.Nrd g : Ad E) w = (splitPlaceProjection C ψ g).val.det := (Z.Nrd_at g w).trans (Z.N.cp _ ψ _).2
include Z in
theorem UnitarySetup.cS {w : Pl E} (hw : w ∉ S) : conjPlace E w ∉ S := fun h => hw (cPl_cPl w ▸ (Z.D.spl _ h).2)

namespace StrongApproximationProof
variable {T : Set (Pl E)}
include Z in
theorem exists_placeProjection (h : IsConjugationStablePlaceSet T) : ∃ p : FiniteAdelicUnitaryGroup₄ B C →* FiniteAdelicUnitaryGroup₄ B C, ∀ g w,
    prG C w (p g) = if w ∈ T then prG C w g else 1 := by
  choose p h1 h2 using Z.H.dec T h
  have e : ∀ g w, prG C w (p g) = if w ∈ T then prG C w g else 1 := fun g w => by
    split_ifs with a; exacts [h1 g w a, h2 g w a]
  exact ⟨MonoidHom.mk' p fun a b => Z.H.ext_unitaryComponent fun w => by
    rw [map_mul, e, e, e]; split_ifs <;> simp, e⟩

noncomputable def pj (h : IsConjugationStablePlaceSet T) : FiniteAdelicUnitaryGroup₄ B C →* FiniteAdelicUnitaryGroup₄ B C := (exists_placeProjection Z h).choose
theorem localComponent_placeProjection (h : IsConjugationStablePlaceSet T) (g w) : prG C w (pj Z h g) = if w ∈ T then prG C w g else 1 :=
  (exists_placeProjection Z h).choose_spec g w
theorem localComponent_placeProjection_of_mem (h : IsConjugationStablePlaceSet T) (g) {w} (hw : w ∈ T) : prG C w (pj Z h g) = prG C w g := by
  rw [localComponent_placeProjection, if_pos hw]
theorem localComponent_placeProjection_of_not_mem (h : IsConjugationStablePlaceSet T) (g) {w} (hw : w ∉ T) : prG C w (pj Z h g) = 1 := by
  rw [localComponent_placeProjection, if_neg hw]
theorem placeProjection_mem_trivialOutside (h : IsConjugationStablePlaceSet T) (g) : pj Z h g ∈ TrivialComponentsSubgroup B C Tᶜ := mem_trivialComponentsSubgroup_iff.2 fun _ hw => localComponent_placeProjection_of_not_mem Z h g hw
theorem placeProjection_eq_self (h : IsConjugationStablePlaceSet T) {g} (hg : g ∈ TrivialComponentsSubgroup B C Tᶜ) : pj Z h g = g := Z.H.ext_unitaryComponent fun w => by
  rw [localComponent_placeProjection]; split_ifs with a; exacts [rfl, (mem_trivialComponentsSubgroup_iff.1 hg w a).symm]
theorem reducedNorm_placeProjection_eq_one (h : IsConjugationStablePlaceSet T) {g} (hg : Z.Nrd g = 1) : Z.Nrd (pj Z h g) = 1 :=
  Units.ext (FiniteAdeleRing.ext _ fun w => by
    rw [Z.Nrd_at, localComponent_placeProjection]
    split_ifs
    · rw [← Z.Nrd_at, hg]
    · exact Z.N.one _)
theorem placeProjection_mem_normOne (h : IsConjugationStablePlaceSet T) {g} (hg : Z.Nrd g = 1) : pj Z h g ∈ Z.G1 T := ⟨placeProjection_mem_trivialOutside Z h g, reducedNorm_placeProjection_eq_one Z h hg⟩
theorem placeProjection_mem_level_iff (h : IsConjugationStablePlaceSet T) {g} : pj Z h g ∈ Z.F.K ↔ ∀ w ∈ T, (prG C w g : LocalAlgebraAt B w) ∈ Z.F.O w := by
  rw [Z.H.mem_K]
  refine ⟨fun a w hw => localComponent_placeProjection_of_mem Z h g hw ▸ a w, fun a w => ?_⟩
  rw [localComponent_placeProjection]; split_ifs with b; exacts [a w b, one_mem _]
theorem placeProjection_mem_level (h : IsConjugationStablePlaceSet T) {g} (hg : g ∈ Z.F.K) : pj Z h g ∈ Z.F.K :=
  (placeProjection_mem_level_iff Z h).2 fun w _ => (Z.H.mem_K _).1 hg w

theorem placeProjection_val {T : Finset (Pl E)} (h : IsConjugationStablePlaceSet (T : Set (Pl E))) (g) :
    (pj Z h g).1.1 = 1 + ∑ u ∈ T, singleAdelicAlgebra u (pr B u g.1.1 - 1) := ext_localComponent₂ fun w => by
  rw [localComponent_one_add_sum_single T fun u => pr B u g.1.1, ← coe_unitaryComponent, localComponent_placeProjection]
  by_cases a : w ∈ T <;> simp [a, coe_unitaryComponent]

theorem continuous_placeProjection {T : Finset (Pl E)} (h : IsConjugationStablePlaceSet (T : Set (Pl E))) : Continuous (pj Z h) := by
  rw [(emb_G (B := B) C).isInducing.continuous_iff]
  have : (fun g : FiniteAdelicUnitaryGroup₄ B C => (g.1.1 : Ad E ⊗[E] B)) ∘ pj Z h = _ := funext (placeProjection_val Z h)
  rw [this]
  exact continuous_const.add (continuous_finsetSum _ fun u _ => (cont_singleAdelicAlgebra u).comp
    (((continuous_auxiliary u).comp (emb_G C).continuous).sub continuous_const))

theorem isClosed_normOneSubgroup₃ (T : Set (Pl E)) : IsClosed (Z.G1 T : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  refine IsClosed.inter (s₁ := (TrivialComponentsSubgroup B C Tᶜ : Set (FiniteAdelicUnitaryGroup₄ B C))) (s₂ := (Z.Nrd.ker : Set (FiniteAdelicUnitaryGroup₄ B C))) ?_ ?_
  · simp only [TrivialComponentsSubgroup, Subgroup.coe_iInf]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => Z.H.closed_ker u
  · convert isClosed_eq ((Z.N.cont (Ad E)).comp (emb_G C).continuous) (continuous_const (y := 1)) using 1
    ext g
    exact Units.ext_iff

theorem exists_finset_mem_of_mem_nhds_one {V : Set (FiniteAdelicUnitaryGroup₄ B C)} (hV : V ∈ 𝓝 1) : ∃ T : Finset (Pl E),
    ∀ g ∈ Z.F.K, (∀ w ∈ T, prG C w g = 1) → g ∈ V := by
  obtain ⟨T, hT⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact (U := V)
    (V := fun T : Finset (Pl E) => ((Z.F.K ⊓ TrivialComponentsSubgroup B C T : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) : Set (FiniteAdelicUnitaryGroup₄ B C)))
    (fun T T' => ⟨T ∪ T', fun g hg => ⟨hg.1, mem_trivialComponentsSubgroup_iff.2 fun w hw => mem_trivialComponentsSubgroup_iff.1 hg.2 w (by simp_all)⟩,
      fun g hg => ⟨hg.1, mem_trivialComponentsSubgroup_iff.2 fun w hw => mem_trivialComponentsSubgroup_iff.1 hg.2 w (by simp_all)⟩⟩)
    (fun T => Z.H.cptA T) (fun g hg => by
      have : g = 1 := Z.H.ext_unitaryComponent fun u => by
        rw [map_one]; exact mem_trivialComponentsSubgroup_iff.1 (Set.mem_iInter.1 hg {u}).2 u (by simp)
      exact this ▸ hV)
  exact ⟨T, fun g hg h => hT ⟨hg, mem_trivialComponentsSubgroup_iff.2 h⟩⟩

theorem valuation_reducedNorm_le_one {u : Pl E} {x : LocalAlgebraAt B u} (hx : x ∈ Z.F.O u) : Valued.v (reducedNorm₂ n (Ew E u) x) ≤ 1 := by
  by_cases hu : u ∈ S
  · exact (Z.F.O_div u hu x).1 hx
  have h : x ∈ ordOf B (Z.F.ψ u hu) := Z.F.O_spl u hu ▸ hx
  rw [(Z.N.cp _ (Z.F.ψ u hu) x).2, Matrix.det_apply]
  exact sum_mem (S := (Valued.v : Valuation (Ew E u) _).integer) fun σ _ =>
    zsmul_mem (prod_mem fun i _ => h _ _) _

theorem valuation_reducedNorm_eq_one {k} (hk : k ∈ Z.F.K) (u : Pl E) : Valued.v ((Z.Nrd k : Ad E) u) = 1 := by
  have a := valuation_reducedNorm_le_one Z ((Z.H.mem_K _).1 hk u)
  have b := valuation_reducedNorm_le_one Z ((Z.H.mem_K _).1 (inv_mem hk) u)
  rw [← Z.Nrd_at] at a b
  have c : Valued.v ((Z.Nrd k : Ad E) u) * Valued.v ((Z.Nrd k⁻¹ : Ad E) u) = 1 := by
    rw [← map_mul, ← ad_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; exact map_one _
  exact le_antisymm a (by
    by_contra! h
    exact (mul_lt_one_of_lt_of_le h b).ne c)

theorem exists_finset_normOne_doubleCoset_cover : ∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x, Z.Nrd x = 1 → ∃ γ ∈ RationalPoints B C, Z.Nrd γ = 1 ∧
    ∃ a ∈ X, ∃ k ∈ Z.F.K, x = γ * a * k := by
  obtain ⟨X, hX⟩ := Z.fc
  refine cls_ker _ _ _ X hX ((unit_fin.image fun b : unitary E =>
    FiniteAdeleRing.unitEmbedding (𝓞 E) E (Unitary.toUnits b)).subset ?_)
  rintro _ ⟨⟨γ, hγ, rfl⟩, k, hk, e⟩
  obtain ⟨b, rfl⟩ := (range_jG_eq_rationalPoints (B := B) (C := C)).ge hγ
  have h1 : (Z.unitaryReducedNorm b : E) * star (Z.unitaryReducedNorm b : E) = 1 := by
    have := congrArg Units.val (mem_U1.1 (Z.Nrd_mem (jG B C b)))
    rw [Z.Nrd_j] at this
    change algebraMap E (Ad E) _ * C.c (algebraMap E (Ad E) _) = 1 at this
    rw [C.ext, ← map_mul] at this
    have := congrArg (fun z : Ad E => z (Classical.arbitrary _)) this
    exact (algebraMap E (Ew E _)).injective (this.trans (map_one _).symm)
  refine ⟨⟨Z.unitaryReducedNorm b, by rwa [mul_comm] at h1, h1⟩, fun v => ?_, Units.ext ?_⟩
  · have := valuation_reducedNorm_eq_one Z hk v
    rw [e, Z.Nrd_j] at this
    exact (v_alg v _).symm.trans this
  · rw [Z.Nrd_j]; rfl

noncomputable def ArithmeticSubgroup (h : IsConjugationStablePlaceSet T) : Subgroup (FiniteAdelicUnitaryGroup₄ B C) :=
  RationalPoints B C ⊓ Z.Nrd.ker ⊓ Z.F.K.comap (pj Z h.compl)
theorem mem_Gm (h : IsConjugationStablePlaceSet T) {g} : g ∈ ArithmeticSubgroup Z h ↔ (g ∈ RationalPoints B C ∧ Z.Nrd g = 1) ∧
    ∀ w ∉ T, (prG C w g : LocalAlgebraAt B w) ∈ Z.F.O w := and_congr Iff.rfl (placeProjection_mem_level_iff Z h.compl)
theorem Gm_mono {T'} (h : IsConjugationStablePlaceSet T) (h' : IsConjugationStablePlaceSet T') (e : T ⊆ T') : ArithmeticSubgroup Z h ≤ ArithmeticSubgroup Z h' := fun _ hg =>
  (mem_Gm Z h').2 ⟨hg.1, fun w hw => ((mem_Gm Z h).1 hg).2 w fun a => hw (e a)⟩

theorem cocpt (h : IsConjugationStablePlaceSet T) : ∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x ∈ Z.G1 T, ∃ γ ∈ ArithmeticSubgroup Z h,
    ∃ a ∈ X, ∃ k ∈ Z.F.K, x = γ * a * k := by
  obtain ⟨X, hX⟩ := exists_finset_normOne_doubleCoset_cover Z
  have c : ∀ a : FiniteAdelicUnitaryGroup₄ B C, ∃ γ₀ ∈ RationalPoints B C ⊓ Z.Nrd.ker, ∀ γ ∈ RationalPoints B C ⊓ Z.Nrd.ker, ∀ k ∈ Z.F.K,
      γ * a * k ∈ TrivialComponentsSubgroup B C Tᶜ → γ * γ₀⁻¹ ∈ ArithmeticSubgroup Z h := fun a => by
    by_cases e : ∃ γ ∈ RationalPoints B C ⊓ Z.Nrd.ker, ∃ k ∈ Z.F.K, γ * a * k ∈ TrivialComponentsSubgroup B C Tᶜ
    · obtain ⟨γ₀, h0, k₀, hk0, e0⟩ := e
      refine ⟨γ₀, h0, fun γ hγ k hk e => (mem_Gm Z h).2 ⟨mul_mem hγ (inv_mem h0), fun w hw => ?_⟩⟩
      have : γ * γ₀⁻¹ = (γ * a * k) * (k⁻¹ * k₀) * (γ₀ * a * k₀)⁻¹ := by group
      rw [this, map_mul, map_mul, map_inv, mem_trivialComponentsSubgroup_iff.1 e w hw, mem_trivialComponentsSubgroup_iff.1 e0 w hw, one_mul, inv_one, mul_one]
      exact (Z.H.mem_K _).1 (mul_mem (inv_mem hk) hk0) w
    · exact ⟨1, one_mem _, fun γ a k b c => (e ⟨γ, a, k, b, c⟩).elim⟩
  choose r hr hr' using c
  refine ⟨X.image fun a => r a * a, fun x hx => ?_⟩
  obtain ⟨γ, h1, h2, a, ha, k, hk, rfl⟩ := hX x hx.2
  exact ⟨_, hr' a γ ⟨h1, h2⟩ k hk hx.1, _, Finset.mem_image_of_mem _ ha, k, hk, by group⟩

theorem Gm_inf {w : Pl E} (hw : w ∉ S) (hc : conjPlace E w ≠ w) :
    (ArithmeticSubgroup Z (IsConjugationStablePlaceSet.pair w) : Set (FiniteAdelicUnitaryGroup₄ B C)).Infinite := fun hf => by
  obtain ⟨X, hX⟩ := cocpt Z (IsConjugationStablePlaceSet.pair w)
  have e : {s : FiniteAdelicUnitaryGroup₄ B C | s ∈ LocalUnitarySubgroup₂ B C w ∧ reducedNorm₂ n (Ad E) (s.1 : Ad E ⊗[E] B) = 1} = Z.G1 {w, conjPlace E w} := by
    ext s
    refine and_congr ?_ (Units.ext_iff (u := Z.Nrd s) (v := 1)).symm
    simp [mem_trivialComponentsSubgroup_iff, mem_Gv']
  refine Z.nc w hw hc (e ▸ (hf.isCompact_biUnion fun γ _ => X.finite_toSet.isCompact_biUnion fun a _ =>
    Z.H.K_cpt.image (continuous_const_mul (γ * a))).of_isClosed_subset (isClosed_normOneSubgroup₃ Z _) fun x hx => ?_)
  obtain ⟨γ, h1, a, h2, k, h3, rfl⟩ := hX x hx
  exact Set.mem_biUnion h1 (Set.mem_biUnion h2 ⟨k, h3, rfl⟩)

end StrongApproximationProof
end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Filter DefiniteUnitaryGroup DefiniteUnitaryGroup.StrongApproximationClosure

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence
namespace StrongApproximationProof
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : UnitarySetup n B C S)

variable {T : Finset (Pl E)}
theorem dense_unit (hS : ∀ w ∈ T, w ∉ S) (h : IsConjugationStablePlaceSet (T : Set (Pl E))) {g : FiniteAdelicUnitaryGroup₄ B C}
    (hg : g ∈ TrivialComponentsSubgroup B C (T : Set (Pl E))ᶜ) (hu : ∀ u ∈ T, IsUnit (1 + pr B u g.1.1)) :
    g ∈ closure ((RationalPoints B C).map (pj Z h) : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  have : CharZero B := (RingHom.charZero_iff (algebraMap E B).injective).1 inferInstance
  let i2 : Ad E ⊗[E] B := algebraMap E _ ((2 : ℕ) : E)⁻¹
  have hi : (2 : Ad E ⊗[E] B) * i2 = 1 := by
    have := N_mul_inv (A := Ad E ⊗[E] B) (E := E) (N := 2) two_pos
    rwa [Nat.cast_ofNat] at this
  have hi' : i2 * 2 = 1 := by rw [Algebra.commutes, hi]
  obtain ⟨X, hX⟩ := Z.H.glue (fun u => if u ∈ T then Ring.inverse (1 + pr B u g.1.1) else pr B u i2)
    (((Z.H.ae i2).union T.finite_toSet).subset fun u hu => by
      by_cases a : u ∈ T
      · exact .inr a
      · exact .inl (by simpa [a] using hu))
  have x12 : X * (1 + g.1.1) = 1 ∧ (1 + g.1.1) * X = 1 := by
    refine ⟨ext_localComponent₂ fun u => ?_, ext_localComponent₂ fun u => ?_⟩ <;> rw [map_mul, hX, map_add, map_one] <;>
      split_ifs with a
    · exact Ring.inverse_mul_cancel _ (hu u a)
    · rw [← coe_unitaryComponent, mem_trivialComponentsSubgroup_iff.1 hg u a, Units.val_one, one_add_one_eq_two, ← map_ofNat (pr B u), ← map_mul,
        hi', map_one]
    · exact Ring.mul_inverse_cancel _ (hu u a)
    · rw [← coe_unitaryComponent, mem_trivialComponentsSubgroup_iff.1 hg u a, Units.val_one, one_add_one_eq_two, ← map_ofNat (pr B u), ← map_mul,
        hi, map_one]
  have dX : dag B (adc C) X = 1 - X := by
    have a := congrArg (dag B (adc C)) x12.1
    rw [adjointInvolution_mul, map_add, dagger_one, dagger_eq_inv_of_unitary] at a
    have b : (1 - X) * (1 + (g⁻¹).1.1) = 1 := by
      have : 1 - X = X * g.1.1 := by rw [sub_eq_iff_eq_add', ← x12.1]; noncomm_ring
      rw [this, mul_assoc, mul_add, mul_one, show g.1.1 * (g⁻¹).1.1 = 1 from g.1.mul_inv, add_comm, x12.1]
    exact (left_inv_eq_right_inv b a).symm
  let Φ : Ad E ⊗[E] B → Ad E ⊗[E] B := fun x =>
    1 + ∑ u ∈ T, singleAdelicAlgebra u ((2 * Ring.inverse (pr B u (1 + (x - dag B (adc C) x))) - 1) - 1)
  have e2 : 1 + (X - dag B (adc C) X) = 2 * X := by rw [dX]; noncomm_ring
  have i1 : 2 * X * ((1 + g.1.1) * i2) = 1 := by
    rw [mul_assoc, ← mul_assoc X, x12.1, one_mul, hi]
  have i2' : ((1 + g.1.1) * i2) * (2 * X) = 1 := by
    rw [mul_assoc, ← mul_assoc i2, hi', one_mul, x12.2]
  have j1 : ∀ u, pr B u (2 * X) * pr B u ((1 + g.1.1) * i2) = 1 := fun u => by
    rw [← map_mul, i1, map_one]
  have j2 : ∀ u, pr B u ((1 + g.1.1) * i2) * pr B u (2 * X) = 1 := fun u => by
    rw [← map_mul, i2', map_one]
  have hΦ : Φ X = g.1.1 := by
    rw [← placeProjection_eq_self Z h hg, placeProjection_val]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun u _ => ?_)
    rw [e2, rinv (j1 u) (j2 u), ← map_ofNat (pr B u), ← map_mul, ← Algebra.commutes, ← mul_assoc, hi,
      one_mul, map_add, map_one, add_sub_cancel_left]
  have c : ContinuousAt Φ X := by
    refine continuousAt_const.add (tendsto_finsetSum _ fun u hu => (cont_singleAdelicAlgebra u).continuousAt.comp
      (((continuousAt_const.mul (ContinuousAt.comp (inv_cont (Z.F.ψ u (hS u hu)) ?_)
        ((continuous_auxiliary u).comp (continuous_const.add (continuous_id.sub (cont_groupAlgebraAdjoint C)))).continuousAt)).sub
        continuousAt_const).sub continuousAt_const))
    change IsUnit (pr B u (1 + (X - dag B (adc C) X)))
    rw [e2]
    exact ⟨⟨_, _, j1 u, j2 u⟩, rfl⟩
  rw [(emb_G (B := B) C).isInducing.closure_eq_preimage_closure_image, Set.mem_preimage, ← hΦ]
  refine closure_mono ?_ (c.continuousWithinAt.mem_closure_image (dense_B (E := E) (B := B) X))
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  obtain ⟨b1, b2⟩ := cay b
  refine ⟨_, ⟨jG B C ⟨_, b2⟩, (range_jG_eq_rationalPoints (B := B) (C := C)).le ⟨_, rfl⟩, rfl⟩, ?_⟩
  refine (placeProjection_val Z h _).trans (congrArg (1 + ·) (Finset.sum_congr rfl fun u _ => ?_))
  beta_reduce
  let f := (pr B u).comp (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B))
  have : pr B u (1 + ((1 : Ad E) ⊗ₜ[E] b - dag B (adc C) (1 ⊗ₜ b))) = f (1 + (b - star b)) := by
    simp [f, dagger_tmul₂, TensorProduct.tmul_sub, TensorProduct.tmul_add, Algebra.TensorProduct.one_def]
  rw [this, rinv (b := f (1 + (b - star b))⁻¹) (by rw [← map_mul, mul_inv_cancel₀ b1, map_one])
    (by rw [← map_mul, inv_mul_cancel₀ b1, map_one])]
  change singleAdelicAlgebra u (f (2 * (1 + (b - star b))⁻¹ - 1) - 1) = _
  rw [map_sub f, map_mul, map_one, map_ofNat]

theorem dense_G (hS : ∀ w ∈ T, w ∉ S) (h : IsConjugationStablePlaceSet (T : Set (Pl E))) :
    (TrivialComponentsSubgroup B C (T : Set (Pl E))ᶜ : Set (FiniteAdelicUnitaryGroup₄ B C)) ⊆ closure ((RationalPoints B C).map (pj Z h) : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  intro g hg
  have f : {t : E | ∃ u ∈ T, algebraMap E (Ew E u) t ∈ spectrum (Ew E u) (pr B u g.1.1)}.Finite := by
    refine (T.finite_toSet.biUnion (t := fun u => algebraMap E (Ew E u) ⁻¹'
      spectrum (Ew E u) (pr B u g.1.1)) fun u hu => ?_).subset fun t ⟨u, a, b⟩ => Set.mem_biUnion a b
    refine Set.Finite.preimage (algebraMap E _).injective.injOn ?_
    rw [← AlgEquiv.spectrum_eq (Z.F.ψ u (hS u hu))]
    exact Matrix.finite_spectrum _
  obtain ⟨t, ht, ht'⟩ := u1_inf.exists_notMem_finite f
  have st : ∀ a : E, star (algebraMap E B a) = algebraMap E B (star a) := fun a => by
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
  have hz : star (algebraMap E B (-star t)) * algebraMap E B (-star t) = 1 := by
    rw [st, ← map_mul, star_neg, star_star, neg_mul_neg, mul_comm, ht, map_one]
  let z := pj Z h (jG B C ⟨_, hz, mul_eq_one_comm.1 hz⟩)
  have zm : z ∈ (RationalPoints B C).map (pj Z h) := ⟨_, (range_jG_eq_rationalPoints (B := B) (C := C)).le ⟨_, rfl⟩, rfl⟩
  have := dense_unit Z hS h (g := z * g) (mul_mem (placeProjection_mem_trivialOutside Z h _) hg) fun u hu => by
    have a : IsUnit (algebraMap (Ew E u) (LocalAlgebraAt B u) (algebraMap E _ t) - pr B u g.1.1) := by
      by_contra a; exact ht' ⟨u, hu, a⟩
    have b : pr B u z.1.1 = algebraMap E _ (-star t) := by
      rw [← coe_unitaryComponent, localComponent_placeProjection_of_mem Z h _ hu]
      exact ((pr B u).comp (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B))).commutes _
    have t0 : star t ≠ 0 := left_ne_zero_of_mul_eq_one ht
    convert ((Ne.isUnit t0).map (algebraMap E (LocalAlgebraAt B u))).mul a using 1
    rw [← IsScalarTower.algebraMap_apply, mul_sub, ← map_mul, ht, map_one]
    change 1 + pr B u (z.1.1 * g.1.1) = _
    rw [map_mul, b, map_neg, neg_mul, sub_eq_add_neg]
  have k := ((RationalPoints B C).map (pj Z h)).topologicalClosure.mul_mem
    (Subgroup.le_topologicalClosure _ (inv_mem zm)) this
  rwa [inv_mul_cancel_left] at k

end StrongApproximationProof
end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix WithZero DefiniteUnitaryGroup

set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems.SupercuspidalCongruence
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {w : Pl E} (hw : conjPlace E w = w) {n : ℕ}

theorem std_conj' (ho : Odd n) (ψ ψ' : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w))
    (h : DaggerIsConjTranspose C hw ψ) (h' : DaggerIsConjTranspose C hw ψ') :
    ∃ g, localDagger C hw g * g = 1 ∧ g * localDagger C hw g = 1 ∧ ∀ x, ψ' x = ψ (localDagger C hw g * x * g) := by
  let _ := placeCompletionStarRing C hw
  let _ := localAlgebraStarRing (B := B) C hw
  have : StarModule (Ew E w) (LocalAlgebraAt B w) := ⟨localDagger_smul C hw⟩
  have ho' : Odd (Fintype.card (Fin n)) := by simpa using ho
  have : Nonempty (Fin n) := ⟨⟨0, ho.pos⟩⟩
  exact std_conj ho' h h'

theorem hyp_std (ho : Odd n) (hu : ∃ b : 𝓞 E, w.valuation E (star (b : E) - b) = 1) {H}
    (h : Hyp B n C w H) :
    ∃ ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w), DaggerIsConjTranspose C hw ψ ∧
      ∀ g, g ∈ H ↔ g ∈ LocalUnitarySubgroup₂ B C w ∧ pr B w g.1.1 ∈ ordOf B ψ := by
  obtain ⟨ψ, h1, h2⟩ := h
  obtain ⟨ψ', h3, h4⟩ := UnitaryBaseChange.LandherrOddDegree.std_stab C hw ho hu ψ fun x hx => by
    simpa [pr_dagger_eq_localDagger C hw] using h1 (singleAdelicAlgebra w x) (by rwa [pr_singleAdelicAlgebra])
  exact ⟨ψ', h3, h4 ▸ h2⟩

end

theorem hypU : HypU := by
  intro n E _ _ _ B _ _ _ _ _ C w ho hU hn hw ⟨ψ₀⟩
  have hu := hU w hw
  refine ⟨?_, fun H H' h h' => ?_, fun H h y hy => ?_⟩
  · obtain ⟨ψ, hψ⟩ := UnitaryBaseChange.LandherrOddDegree.std_ex C hw ho hu ψ₀
    have st : ∀ x ∈ ordOf B ψ, localDagger C hw x ∈ ordOf B ψ := fun x hx i j => by
      rw [hψ, map_apply, valuation_localConj]; exact hx j i
    refine ⟨{ carrier := {g | g ∈ LocalUnitarySubgroup₂ B C w ∧ pr B w g.1.1 ∈ ordOf B ψ}
              one_mem' := ⟨one_mem _, fun i j => ?_⟩
              mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, ?_⟩
              inv_mem' := fun {a} ha => ⟨inv_mem ha.1, ?_⟩ }, ψ, fun x hx => ?_, fun g => Iff.rfl⟩
    · change IsIntegralMatrix₆ Valued.v (ψ (pr B w (a.1.1 * b.1.1)))
      rw [map_mul, map_mul]; exact IsIntegralMatrix₆.mul ha.2 hb.2
    · change Valued.v (ψ (pr B w 1) i j) ≤ 1
      rw [map_one, map_one, one_apply]; split_ifs <;> simp
    · rw [pr_inv C hw]; exact st _ ha.2
    · rw [pr_dagger_eq_localDagger C hw]; exact st _ hx
  · obtain ⟨ψ, h1, h2⟩ := hyp_std C hw ho hu h
    obtain ⟨ψ', h1', h2'⟩ := hyp_std C hw ho hu h'
    obtain ⟨a, a1, a2, a3⟩ := std_conj' C hw ho ψ ψ' h1 h1'
    obtain ⟨g, hg, rfl⟩ := exists_localUnitarySubgroup_component_eq C hw a a1 a2
    refine ⟨g, hg, fun x => ?_⟩
    rw [h2, h2', Subgroup.mul_mem_cancel_right _ hg, Subgroup.mul_mem_cancel_left _ (inv_mem hg)]
    refine and_congr_right fun _ => ?_
    change IsIntegralMatrix₆ Valued.v (ψ' _) ↔ IsIntegralMatrix₆ Valued.v (ψ (pr B w ((g⁻¹).1.1 * x.1.1 * g.1.1)))
    rw [a3, map_mul (pr B w), map_mul (pr B w), pr_inv C hw]
  · obtain ⟨ψ, h1, h2⟩ := hyp_std C hw ho hu h
    have hy' : y w * cw C hw (y w) = 1 := by rw [← c_apply, ← ad_mul, hy]; rfl
    have hv : Valued.v (y w) = 1 := by
      have := congrArg Valued.v hy'
      rwa [map_mul, valuation_localConj, map_one, ← sq, pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at this
    let i₀ : Fin n := ⟨0, ho.pos⟩
    let d : Fin n → Ew E w := fun i => if i = i₀ then y w else 1
    have hd : ∀ i, d i * cw C hw (d i) = 1 := fun i => by
      simp only [d]; split_ifs <;> simp [hy']
    have e : ψ (localDagger C hw (ψ.symm (diagonal d))) = diagonal fun i => cw C hw (d i) := by
      rw [h1, ψ.apply_symm_apply, diagonal_transpose, diagonal_map (map_zero _)]
    obtain ⟨g, hg, hg'⟩ := exists_localUnitarySubgroup_component_eq C hw (ψ.symm (diagonal d))
      (ψ.injective (by simp [e, mul_comm, hd])) (ψ.injective (by simp [e, hd]))
    refine ⟨g, (h2 g).2 ⟨hg, fun i j => ?_⟩, ?_⟩
    · rw [hg', ψ.apply_symm_apply, diagonal_apply]
      simp only [d]; split_ifs <;> simp [hv]
    · rw [coe_unitaryComponent, hg', (hn.cp _ ψ _).2, ψ.apply_symm_apply]; simp [d]

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct WithZeroTopology Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix WithZero Filter DefiniteUnitaryGroup DefiniteUnitaryGroup.StrongApproximationClosure DefiniteUnitaryGroup.UnitaryClosureOpenness

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}

def OpenAt (Z : UnitarySetup n B C S) : Prop := ∀ (T : Finset (Pl E)) (H Δ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)), (∀ w ∈ T, w ∉ S ∧ conjPlace E w ∈ T) →
  H ≤ Z.G1 T → IsClosed (H : Set (FiniteAdelicUnitaryGroup₄ B C)) → (TrivialComponentsSubgroup B C (T : Set (Pl E))ᶜ : Set (FiniteAdelicUnitaryGroup₄ B C)) ⊆ closure Δ →
  (∀ δ ∈ Δ, ∃ N : ℕ, 0 < N ∧ ∀ h ∈ H, δ * h ^ N * δ⁻¹ ∈ H) →
  (∀ w ∈ T, (prG (B := B) C w '' {h | h ∈ H ∧ h ∈ Z.F.K}).Infinite) →
  (∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x ∈ Z.G1 T, ∃ h ∈ H, ∃ a ∈ X, ∃ k ∈ Z.F.K, x = h * a * k) → Z.G1 T ≤ H

namespace StrongApproximationProof
theorem eps' {w : Pl E} (hw : conjPlace E w = w) (hu : ∃ b : 𝓞 E, w.valuation E (star (b : E) - b) = 1) :
    (∃ ε : Ew E w, cw C hw ε * ε = -1) ∧ ∃ δ : Ew E w, δ ≠ 0 ∧ cw C hw δ = -δ := by
  let _ := placeCompletionStarRing C hw
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  obtain ⟨b₀, hb₀⟩ := hu
  set b := algebraMap E (Ew E w) (b₀ : E)
  have hb : Valued.v b ≤ 1 := by rw [v_alg]; exact w.valuation_le_one b₀
  have hb' : Valued.v (star b - b) = 1 := by
    change Valued.v (cw C hw _ - _) = 1
    rw [cw_algebraMap_eq_algebraMap_star, ← map_sub, v_alg, hb₀]
  have hN := norm_onto hv hf (int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (continuous_localConj C hw) hb hb'
  exact ⟨hN (-1) (by simp) (by simp), star b - b, by rintro h; simp [h] at hb',
    show star (star b - b) = _ by simp⟩

variable (Z : UnitarySetup n B C S)
theorem loc_data (hU : UnitaryLift.Unr E) (ho : Odd n) (h3 : 3 ≤ n) {w : Pl E} (hS : w ∉ S) :
    ∃ (ψ : Spl B n w) (L g : Set (Matrix (Fin n) (Fin n) (Ew E w))), (Z.F.O w : Set (LocalAlgebraAt B w)) = ordOf B ψ ∧
      Good L g ∧ (∀ x, (splitPlaceProjection C ψ x).val ∈ L) ∧ (∀ x ∈ L, IsUnit x → ∃ a ∈ LocalUnitarySubgroup₂ B C w, (splitPlaceProjection C ψ a).val = x) ∧
      ∀ (t : ℕ → ℕ) (z : ℕ → Matrix (Fin n) (Fin n) (Ew E w)) X,
        Tendsto (fun j => (t j : Ew E w)) atTop (𝓝 0) → (∀ j, (t j : Ew E w) ≠ 0) → Tendsto z atTop (𝓝 X) →
        (∀ j, 1 + (t j : Ew E w) • z j ∈ L) → (∀ j, (1 + (t j : Ew E w) • z j).det = 1) → X ∈ g := by
  have := cz w
  by_cases hw : conjPlace E w = w
  · obtain ⟨ψ, h1, h2⟩ := UnitaryBaseChange.LandherrOddDegree.std_stab C hw ho (hU w hw) (Z.F.ψ w hS) fun x hx => by
      rw [← Z.F.O_spl] at hx ⊢
      have := Z.F.stab w (singleAdelicAlgebra w x) (by rwa [pr_singleAdelicAlgebra])
      rw [hw] at this
      simpa [pr_dagger_eq_localDagger C hw] using this
    obtain ⟨⟨ε, hε⟩, δ, δ0, hδ⟩ := eps' (C := C) hw (hU w hw)
    let _ := placeCompletionStarRing C hw
    have : ContinuousStar (Ew E w) := ⟨continuous_localConj C hw⟩
    have h1' : ∀ x, ψ (localDagger C hw x) = (ψ x)ᴴ := h1
    refine ⟨ψ, _, _, by rw [h2, Z.F.O_spl w hS], good_U hε δ0 hδ (by simpa using ho) (by simpa using h3),
      fun x => ?_, fun x hx _ => ?_, fun t z X a b c d e =>
        ⟨tr_lim a b c e, skew_lim a b (fun j => star_natCast _) c d⟩⟩
    · change (ψ (pr B w x.1.1))ᴴ * ψ (pr B w x.1.1) = 1
      rw [← h1', ← map_mul, (G_loc C hw x).1, map_one]
    · obtain ⟨g, hg, e⟩ := exists_localUnitarySubgroup_component_eq C hw (ψ.symm x) (ψ.injective (by simpa [h1'] using hx))
        (ψ.injective (by simpa [h1'] using mul_eq_one_comm.1 hx))
      exact ⟨g, hg, show ψ (pr B w g.1.1) = x by rw [e]; simp⟩
  · refine ⟨Z.F.ψ w hS, _, _, Z.F.O_spl w hS, good_GL (by simpa using h3), fun _ => trivial, ?_,
      fun t z X a b c _ e => tr_lim a b c e⟩
    rintro _ - ⟨x, rfl⟩
    obtain ⟨a, ha, e⟩ := exists_mem_Gv_iw_eq Z.H hw (Z.F.ψ w hS) x
    exact ⟨a, ha, by rw [e]⟩


theorem reducedNorm_eq_one_of_local {w : Pl E} {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalUnitarySubgroup₂ B C w) (h : (Z.Nrd g : Ad E) w = 1) : Z.Nrd g = 1 := by
  refine Units.ext (FiniteAdeleRing.ext _ fun u => ?_)
  change (Z.Nrd g : Ad E) u = 1
  by_cases a : u = w
  · exact a ▸ h
  by_cases b : u = conjPlace E w
  · subst b
    have := congrArg (fun z : (Ad E)ˣ => z.val (conjPlace E w)) (mem_U1.1 (Z.Nrd_mem g))
    change (Z.Nrd g : Ad E) _ * C.c (Z.Nrd g : Ad E) _ = 1 at this
    rwa [c_apply C rfl, h, map_one, mul_one] at this
  · rw [Z.Nrd_at, mem_Gv'.1 hg u a b]; exact Z.N.one _


theorem openAt (hU : UnitaryLift.Unr E) (ho : Odd n) (h3 : 3 ≤ n) : OpenAt Z := by
  classical
  intro T H Δ hT hH Hc hcl hΔ inf hX
  obtain ⟨T', sub, cov, dis⟩ := half T fun w hw => (hT w hw).2
  obtain ⟨m, m0, sm⟩ := ex_m T'
  choose ψ L 𝔤 hO good memL lift lie using fun w : T' => loc_data Z hU ho h3 (hT w (sub w.2)).1
  have := Z.H.top
  have := fun w : T' => cz w.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : FiniteAdelicUnitaryGroup₄ B C →* ∀ w : T', Matrix (Fin n) (Fin n) (Ew E w.1),
      ∀ g w, ρ g w = (splitPlaceProjection C (ψ w) g).val :=
    ⟨MonoidHom.pi fun w => (Units.coeHom _).comp (splitPlaceProjection C (ψ w)), fun _ _ => rfl⟩
  have hdet : ∀ g ∈ Z.G1 T, ∀ w, (ρ g w).det = 1 := fun g hg w => by
    rw [hρ, ← Z.adelicReducedNorm_apply_eq_det, show Z.Nrd g = 1 from hg.2]; rfl
  have hO' : ∀ g (w : T'), (prG C w.1 g : LocalAlgebraAt B w.1) ∈ Z.F.O w ↔
      ∀ a b, ρ g w a b ∈ Valued.integer (Ew E w.1) := fun g w => by
    rw [hρ, ← SetLike.mem_coe, hO]; rfl
  refine platonov (fun w : T' => Valued.integer (Ew E w.1)) (fun w => int_open w.1) (fun w => int_cpt w.1)
    m m0 (fun w => sm w w.2) ρ (continuous_pi fun w => ?_) (Z.G1 T) H Z.F.K Δ hH (isClosed_normOneSubgroup₃ Z _) Hc
    Z.H.K_cpt (fun g hg => ⟨fun h w => (hO' g w).1 ((Z.H.mem_K g).1 h w), fun h => (Z.H.mem_K g).2 fun u => ?_⟩)
    (fun g hg h => Z.H.ext_unitaryComponent fun u => ?_) L 𝔤 good (fun g w => hρ g w ▸ memL w g) hdet (fun w x hx hu => ?_)
    lie hΔ (D := fun w => (LocalAlgebraAt B w.1)ˣ) (fun w => prG C w.1) (fun w g h => splitMatrixComponent_eq_one_iff.1 (hρ g w ▸ h))
    (fun w => inf w (sub w.2)) hX
  · simp only [hρ]
    exact Units.continuous_val.comp (Z.H.continuous_splitMatrixComponent _)
  · by_cases a : u ∈ T
    swap
    · rw [mem_trivialComponentsSubgroup_iff.1 hg.1 u a]; exact one_mem _
    rcases cov u a with b | b
    · exact (hO' g ⟨u, b⟩).2 (h _)
    · have := Z.F.stab (conjPlace E u) (g⁻¹).1.1 ((hO' g⁻¹ ⟨_, b⟩).2 (inv_int _ (h ⟨_, b⟩) (hdet g hg _)
        (by rw [← Pi.mul_apply, ← map_mul]; simp)))
      rw [dagger_eq_inv_of_unitary, inv_inv, cPl_cPl] at this
      exact this
  · rw [map_one]
    have h' : ∀ w : T', prG C w.1 g = 1 := fun w => splitMatrixComponent_eq_one_iff.1 (hρ g w ▸ congrFun h w)
    by_cases a : u ∈ T
    swap
    · exact mem_trivialComponentsSubgroup_iff.1 hg.1 u a
    rcases cov u a with b | b
    · exact h' ⟨u, b⟩
    · exact cPl_cPl u ▸ unitaryComponent_conjPlace_eq_one (h' ⟨_, b⟩)
  · obtain ⟨a, ha, e⟩ := lift w x hx hu
    have hA : a ∈ TrivialComponentsSubgroup B C (T : Set (Pl E))ᶜ := mem_trivialComponentsSubgroup_iff.2 fun u hu => mem_Gv'.1 ha u
      (fun e => hu (e ▸ sub w.2)) fun e => hu (e ▸ (hT _ (sub w.2)).2)
    refine ⟨a, hcl hA, funext fun u => ?_, fun hd => ⟨hA, reducedNorm_eq_one_of_local Z ha (by rw [Z.adelicReducedNorm_apply_eq_det (ψ w), e, hd])⟩⟩
    by_cases c : u = w
    · subst c; rw [hρ, e, Pi.mulSingle_eq_same]
    · rw [hρ, Pi.mulSingle_eq_of_ne c]
      exact splitMatrixComponent_eq_one_iff.2 (mem_Gv'.1 ha u (fun e => c (Subtype.ext e)) fun e =>
        c (Subtype.ext (e.trans (dis w w.2 (e ▸ u.2)))))
end StrongApproximationProof
end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Filter DefiniteUnitaryGroup DefiniteUnitaryGroup.StrongApproximationClosure

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence
namespace StrongApproximationProof
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : UnitarySetup n B C S)

theorem normOne_le_closure_arithmeticSubgroup (hO : OpenAt Z) {w : Pl E} (hw : w ∉ S) (hc : conjPlace E w ≠ w) {T : Finset (Pl E)}
    (hS : ∀ u ∈ T, u ∉ S) (h : IsConjugationStablePlaceSet (T : Set (Pl E))) (hW : ∀ u ∈ T, u ∉ ({w, conjPlace E w} : Set (Pl E))) :
    Z.G1 T ≤ ((ArithmeticSubgroup Z (h.union (IsConjugationStablePlaceSet.pair w))).map (pj Z h)).topologicalClosure := by
  refine hO T _ ((RationalPoints B C).map (pj Z h)) (fun u hu => ⟨hS u hu, h u hu⟩)
    (Subgroup.topologicalClosure_minimal _ ?_ (isClosed_normOneSubgroup₃ Z _)) (Subgroup.isClosed_topologicalClosure _)
    (dense_G Z hS h) ?_ (fun u hu => ?_) ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    exact placeProjection_mem_normOne Z h hγ.1.2
  · rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨N, N0, hN⟩ := pow_conj _ Z.H.K_open Z.H.K_cpt (pj Z (h.union (IsConjugationStablePlaceSet.pair w)).compl δ)
    refine ⟨N, N0, fun x hx => map_mem_closure (f := fun x => pj Z h δ * x ^ N * (pj Z h δ)⁻¹)
      (by fun_prop) hx ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨δ * γ ^ N * δ⁻¹, ⟨⟨(RationalPoints B C).mul_mem ((RationalPoints B C).mul_mem hδ
      ((RationalPoints B C).pow_mem hγ.1.1 N)) ((RationalPoints B C).inv_mem hδ),
      (MonoidHom.normal_ker _).conj_mem _ (pow_mem hγ.1.2 N) δ⟩, ?_⟩, by simp⟩
    simpa using hN _ hγ.2
  · refine ((Gm_inf Z hw hc).image (f := prG C u) fun a ha b hb e => ?_).mono ?_
    · exact inv_mul_eq_one.1 (one_of_pr' (w := u) ((RationalPoints B C).mul_mem ((RationalPoints B C).inv_mem ha.1.1) hb.1.1) (by simp [e]))
    · rintro _ ⟨γ, hγ, rfl⟩
      exact ⟨pj Z h γ, ⟨Subgroup.le_topologicalClosure _
        ⟨γ, Gm_mono Z _ _ Set.subset_union_right hγ, rfl⟩,
        (placeProjection_mem_level_iff Z h).2 fun v hv => ((mem_Gm Z _).1 hγ).2 v (hW v hv)⟩, localComponent_placeProjection_of_mem Z h γ hu⟩
  · obtain ⟨X, hX⟩ := cocpt Z h
    refine ⟨X.image (pj Z h), fun x hx => ?_⟩
    obtain ⟨γ, h1, a, h2, k, h3, e⟩ := hX x hx
    exact ⟨pj Z h γ, Subgroup.le_topologicalClosure _ ⟨γ, Gm_mono Z _ _ Set.subset_union_left h1, rfl⟩,
      _, Finset.mem_image_of_mem _ h2, _, placeProjection_mem_level Z h h3, by
        rw [← map_mul, ← map_mul, ← e, placeProjection_eq_self Z h hx.1]⟩

theorem sa (hO : OpenAt Z) : Z.StrongApproximationAt := by
  intro w hw hc x hx
  rw [mem_closure_iff_nhds]
  intro V hV
  have c : Continuous fun p : FiniteAdelicUnitaryGroup₄ B C × FiniteAdelicUnitaryGroup₄ B C => x * (p.1 * p.2)⁻¹ := by fun_prop
  obtain ⟨U₁, h1, U₂, h2, hU⟩ := mem_nhds_prod_iff.1
    (c.continuousAt (x := (1, 1)) (by simpa using hV))
  obtain ⟨T', hT'⟩ := exists_finset_mem_of_mem_nhds_one Z h2
  let T₀ : Finset (Pl E) := T' ∪ (Z.H.ae x.1.1).toFinset
  let T : Finset (Pl E) := (T₀ ∪ T₀.image (conjPlace E)).filter fun u => u ∉ S ∧ u ∉ ({w, conjPlace E w} : Set (Pl E))
  have hSt : IsConjugationStablePlaceSet (S : Set (Pl E)) := fun u hu => (Z.D.spl u hu).2
  have hW := IsConjugationStablePlaceSet.pair w
  have h : IsConjugationStablePlaceSet (T : Set (Pl E)) := fun u hu => by
    obtain ⟨a, b, c⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_filter.2 ⟨?_, hSt.compl u b, hW.compl u c⟩
    rcases Finset.mem_union.1 a with a | a
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ a)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 a
      rw [cPl_cPl]; exact Finset.mem_union_left _ hv
  have k := normOne_le_closure_arithmeticSubgroup Z hO hw hc (fun u hu => (Finset.mem_filter.1 hu).2.1) h
    (fun u hu => (Finset.mem_filter.1 hu).2.2) (placeProjection_mem_normOne Z h hx)
  have c' : Continuous fun y : FiniteAdelicUnitaryGroup₄ B C => y⁻¹ * pj Z h x := by fun_prop
  obtain ⟨_, e, γ, hγ, rfl⟩ := mem_closure_iff_nhds.1 k _
    (c'.continuousAt (x := pj Z h x) (by simpa using h1))
  obtain ⟨⟨g1, g2⟩, g3⟩ := (mem_Gm Z _).1 hγ
  have n1 : Z.Nrd (γ⁻¹ * x) = 1 := by simp [g2, hx]
  have hg : ∀ u, u ∉ T → u ∉ S → u ∉ ({w, conjPlace E w} : Set (Pl E)) →
      (prG C u (γ⁻¹ * x) : LocalAlgebraAt B u) ∈ Z.F.O u := fun u a b c => by
    rw [map_mul, Units.val_mul]
    refine mul_mem (((mem_Gm Z _).1 (inv_mem hγ)).2 u fun e => e.elim a c) ?_
    by_contra e
    exact a (Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _
      ((Set.Finite.mem_toFinset _).2 e)), b, c⟩)
  rw [Set.mem_preimage, ← map_inv, ← map_mul] at e
  have ex : x = γ * (γ⁻¹ * x) := by simp
  generalize γ⁻¹ * x = g at *
  have SW : ∀ u ∈ ({w, conjPlace E w} : Set (Pl E)), u ∉ S := by
    rintro u (rfl | rfl); exacts [hw, Z.cS hw]
  let r := (pj Z h g)⁻¹ * ((pj Z hSt g)⁻¹ * (pj Z hW g)⁻¹ * g)
  have hr : ∀ u, prG C u r = if u ∈ T ∨ u ∈ S ∨ u ∈ ({w, conjPlace E w} : Set (Pl E)) then 1 else prG C u g :=
    fun u => by
      simp only [r, map_mul, map_inv, localComponent_placeProjection, Finset.mem_coe]
      by_cases a : u ∈ T
      · simp only [a, (Finset.mem_filter.1 a).2.1, (Finset.mem_filter.1 a).2.2]; simp
      by_cases c : u ∈ ({w, conjPlace E w} : Set (Pl E))
      · simp only [a, c, SW u c]; simp
      by_cases b : u ∈ S <;> simp only [a, b, c] <;> simp
  have hr' : r ∈ U₂ := hT' r ((Z.H.mem_K _).2 fun u => by
      rw [hr]; split_ifs with a
      · exact one_mem _
      · push Not at a; exact hg u a.1 a.2.1 a.2.2) fun u hu => by
    rw [hr, if_pos]
    by_contra! a
    exact a.1 (Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu), a.2⟩)
  refine ⟨_, hU (Set.mk_mem_prod e hr'), γ, g1, pj Z hW g, mem_Gv'.2 fun u a b => localComponent_placeProjection_of_not_mem Z _ _ (by
    simp [a, b]), pj Z hSt g, placeProjection_mem_normOne Z hSt n1, g2, reducedNorm_placeProjection_eq_one Z hW n1, ?_⟩
  simp only [r]
  rw [ex]
  group

end StrongApproximationProof

theorem sAU : UnitaryStrongApproximation := fun _ _ _ _ _ _ _ _ _ _ _ _ _ Z hn h2 hU =>
  StrongApproximationProof.sa Z (StrongApproximationProof.openAt Z hU (hn.odd_of_ne_two h2) (by have := hn.two_le; omega))

end TameTaylorWilesSystems.SupercuspidalCongruence
end
