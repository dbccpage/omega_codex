import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.Statements.Statements.AdmissibleFields.ExactLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.InducedCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.UnramifiedConstituents
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.UnitaryLifts
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.ExactLifts
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.ComplexSymmetricPowers
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.LowRankTransfers
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.LargestExponent
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.FiniteExponents
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.RamanujanAlgebraic
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.HypothesisExamples
import Gln.Functoriality.Statements.ArchimedeanExactness.WeakLifts
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.SegmentsOfLengthOne
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.ProductsOfSums
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.SplittingExtension
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.PrescribedCharacter
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.UnramifiedDescent
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.TensorProduct
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.TemperedFinitePlace
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.OneTemperedPlace
import Gln.Functoriality.Statements.PadicGroups.Segments.GeometricLemma
import Gln.Functoriality.Statements.PadicGroups.Segments.UnitsOnJacquetModules
import Gln.Functoriality.Statements.PadicGroups.Segments.SubquotientDuals
import Gln.Functoriality.Statements.PadicGroups.Segments.SwappingSegments
import Gln.Functoriality.Statements.PadicGroups.Segments.LineDominance
import Gln.Functoriality.Statements.PadicGroups.Segments.WhittakerDominance
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.TensorLineDominance
import Gln.Functoriality.Statements.PadicGroups.Segments.SegmentParameter
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.ComplexExponents
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField
namespace ConjugateSubfieldClosure
open CharactersWithLocalConditions AutomorphyLiftingStatement

def conjFld (g : G) (E : Fld) : Fld := E.map (g : Qb →ₐ[ℚ] Qb)

theorem mem_conjFld {g : G} {E : Fld} {x : Qb} : x ∈ conjFld g E ↔ g⁻¹ x ∈ E := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : g⁻¹ (g y) = y := g.symm_apply_apply y
    show g⁻¹ (g y) ∈ E
    rw [e]
    exact hy
  · intro h
    exact ⟨g⁻¹ x, h, g.apply_symm_apply x⟩

theorem apply_mem_conjFld {g : G} {E : Fld} {x : Qb} (h : x ∈ E) : g x ∈ conjFld g E :=
  mem_conjFld.2 (by rwa [show g⁻¹ (g x) = x from g.symm_apply_apply x])

theorem conjFld_one (E : Fld) : conjFld 1 E = E := by
  ext x
  rw [mem_conjFld]
  rfl

theorem conjFld_mono (g : G) {E E' : Fld} (h : E ≤ E') : conjFld g E ≤ conjFld g E' := fun _ hx => mem_conjFld.2 (h (mem_conjFld.1 hx))

theorem mem_gal_conjFld {g a : G} {E : Fld} : a ∈ Gal (conjFld g E) ↔ g⁻¹ * a * g ∈ Gal E := by
  constructor
  · intro h
    refine mem_Gal.2 fun x hx => ?_
    show g⁻¹ (a (g x)) = x
    rw [mem_Gal.1 h _ (apply_mem_conjFld hx)]
    exact g.symm_apply_apply x
  · intro h
    refine mem_Gal.2 fun x hx => ?_
    have e := mem_Gal.1 h _ (mem_conjFld.1 hx)
    have e' : g⁻¹ (a (g (g⁻¹ x))) = g⁻¹ x := e
    rw [show g (g⁻¹ x) = x from g.apply_symm_apply x] at e'
    exact g.symm.injective e'

theorem mem_Gal_iff_le {a : G} {K : Fld} : a ∈ Gal K ↔ K ≤ IntermediateField.fixedField (Subgroup.zpowers a) := by
  rw [IntermediateField.le_iff_le, Subgroup.zpowers_le]
  rfl

def conjugateCompositum (F E : Fld) : Fld := ⨆ g : Gal F, conjFld g E

theorem conjFld_le_conjugateCompositum {F : Fld} {g : G} (hg : g ∈ Gal F) (E : Fld) : conjFld g E ≤ conjugateCompositum F E :=
  le_iSup (fun g : Gal F => conjFld g E) ⟨g, hg⟩

theorem le_cl (F E : Fld) : E ≤ conjugateCompositum F E := by
  have := conjFld_le_conjugateCompositum (one_mem (Gal F)) E
  rwa [conjFld_one] at this

theorem mem_Gal_cl {F E : Fld} {a : G} : a ∈ Gal (conjugateCompositum F E) ↔ ∀ g ∈ Gal F, g⁻¹ * a * g ∈ Gal E := by
  constructor
  · exact fun h g hg => mem_gal_conjFld.1 (Gal_anti (conjFld_le_conjugateCompositum hg E) h)
  · intro h
    exact mem_Gal_iff_le.2 (iSup_le fun g => mem_Gal_iff_le.1 (mem_gal_conjFld.2 (h g g.2)))

theorem conj_mem_cl {F E : Fld} {g h : G} (hg : g ∈ Gal F) (hh : h ∈ Gal (conjugateCompositum F E)) : g * h * g⁻¹ ∈ Gal (conjugateCompositum F E) := by
  refine mem_Gal_cl.2 fun b hb => ?_
  have := mem_Gal_cl.1 hh (g⁻¹ * b) (mul_mem (inv_mem hg) hb)
  convert this using 1
  group

theorem cl_mono (F : Fld) {E E' : Fld} (h : E ≤ E') : conjugateCompositum F E ≤ conjugateCompositum F E' :=
  iSup_mono fun g => conjFld_mono _ h

theorem galOver_cl {F E : Fld} (h : F ≤ E) : GalOver F (conjugateCompositum F E) :=
  ⟨h.trans (le_cl F E), fun _ hg _ hh => conj_mem_cl hg hh⟩

theorem conjFld_le_normalClosure (g : G) (E : Fld) : conjFld g E ≤ IntermediateField.normalClosure ℚ E Qb := by
  have : Normal ℚ (IntermediateField.normalClosure ℚ E Qb) := normalClosure.normal ℚ E Qb
  rintro _ ⟨y, hy, rfl⟩
  have hE := IntermediateField.le_normalClosure E hy
  show g y ∈ _
  rw [show g y = algebraMap (IntermediateField.normalClosure ℚ E Qb) Qb
    (g.restrictNormal (IntermediateField.normalClosure ℚ E Qb) (⟨y, hE⟩ : IntermediateField.normalClosure ℚ E Qb)) from
      (AlgEquiv.restrictNormal_commutes g _ (⟨y, hE⟩ : IntermediateField.normalClosure ℚ E Qb)).symm]
  exact SetLike.coe_mem _

theorem fd_cl (F E : Fld) [FiniteDimensional ℚ E] : FiniteDimensional ℚ (conjugateCompositum F E) := by
  have : FiniteDimensional ℚ (IntermediateField.normalClosure ℚ E Qb) := inferInstance
  exact PolarisedDeformation.hf.fd_le (iSup_le fun g => conjFld_le_normalClosure g E)

theorem finiteDimensional_conjFld (g : G) (E : Fld) [FiniteDimensional ℚ E] : FiniteDimensional ℚ (conjFld g E) := by
  have : FiniteDimensional ℚ (IntermediateField.normalClosure ℚ E Qb) := inferInstance
  exact PolarisedDeformation.hf.fd_le (conjFld_le_normalClosure g E)

theorem fin_below (N : Fld) [FiniteDimensional ℚ N] : {X : Fld | X ≤ N}.Finite := by
  have h0 : Finite (IntermediateField ℚ N) :=
    (Field.exists_primitive_element_iff_finite_intermediateField ℚ N).1 ⟨inferInstance, Field.exists_primitive_element ℚ N⟩
  refine (@Set.finite_range _ _ (IntermediateField.lift (F := N)) ?_).subset fun X hX =>
    ⟨IntermediateField.restrict hX, IntermediateField.lift_restrict hX⟩
  convert h0

theorem finite_range_conjFld (F E : Fld) [FiniteDimensional ℚ E] : (Set.range fun g : Gal F => conjFld g E).Finite := by
  have : FiniteDimensional ℚ (IntermediateField.normalClosure ℚ E Qb) := inferInstance
  refine (fin_below (IntermediateField.normalClosure ℚ E Qb)).subset ?_
  rintro _ ⟨g, rfl⟩
  exact conjFld_le_normalClosure g E

theorem conj_conj {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) (g : G) : PolarisedDeformation.GreenbergWilesCohomology.Conj (g⁻¹ * c * g) := by
  obtain ⟨φ, hφ⟩ := hc
  refine ⟨φ.comp (g : Qb →+* Qb), fun x => ?_⟩
  have e : g (g⁻¹ (c (g x))) = c (g x) := g.apply_symm_apply _
  show φ (g (g⁻¹ (c (g x)))) = _
  rw [e, hφ]
  rfl

theorem tr_cl (F E : Fld) (h : TR E) : TR (conjugateCompositum F E) := by
  have := h.1
  exact PolarisedDeformation.hf.tr_of (fd_cl F E) fun c hc => mem_Gal_cl.2 fun g _ => PolarisedDeformation.hf.tr_conj h (conj_conj hc g)

end ConjugateSubfieldClosure
end AdmissibleField
end
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField
namespace ConjugateSubfieldClosure
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem solv_inf {Γ : Type*} [Group Γ] (N₁ N₂ : Subgroup Γ) [N₁.Normal] [N₂.Normal]
    (s₁ : Group.IsSolvable (Γ ⧸ N₁)) (s₂ : Group.IsSolvable (Γ ⧸ N₂)) : Group.IsSolvable (Γ ⧸ (N₁ ⊓ N₂)) := by
  let f : Γ ⧸ (N₁ ⊓ N₂) →* (Γ ⧸ N₁) × (Γ ⧸ N₂) :=
    QuotientGroup.lift _ ((QuotientGroup.mk' N₁).prod (QuotientGroup.mk' N₂)) fun x hx => by
      refine Prod.ext ?_ ?_
      · exact (QuotientGroup.eq_one_iff x).2 hx.1
      · exact (QuotientGroup.eq_one_iff x).2 hx.2
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_one f).2 fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H x =>
      intro h
      have h1 : (x : Γ ⧸ N₁) = 1 := congrArg Prod.fst h
      have h2 : (x : Γ ⧸ N₂) = 1 := congrArg Prod.snd h
      exact (QuotientGroup.eq_one_iff x).2 ⟨(QuotientGroup.eq_one_iff x).1 h1, (QuotientGroup.eq_one_iff x).1 h2⟩
  exact Group.isSolvable_of_isSolvable_injective hf

theorem sol_self {k : Fld} (fk : FiniteDimensional ℚ k) : SolStep k k := by
  refine ⟨le_rfl, fk, ?_⟩
  rw [Subgroup.subgroupOf_self]
  have : Subsingleton (Gal k ⧸ (⊤ : Subgroup (Gal k))) := QuotientGroup.subsingleton_quotient_top
  exact ⟨inferInstance, Group.isSolvable_of_top_eq_bot _ (Subsingleton.elim _ _)⟩

theorem sol_sup {k A B : Fld} (a : SolStep k A) (b : SolStep k B) : SolStep k (A ⊔ B) := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  have e : (Gal (A ⊔ B)).subgroupOf (Gal k) = (Gal A).subgroupOf (Gal k) ⊓ (Gal B).subgroupOf (Gal k) := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_Gal_sup]
  refine ⟨a1.trans le_sup_left, inferInstance, ?_⟩
  rw [e]
  exact ⟨inferInstance, solv_inf _ _ a4 b4⟩

theorem solubleStep_conjFld (g : G) {k K : Fld} (h : SolStep k K) : SolStep (conjFld g k) (conjFld g K) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hN : ((Gal (conjFld g K)).subgroupOf (Gal (conjFld g k))).Normal := by
    refine ⟨fun n hn c => Subgroup.mem_subgroupOf.2 (mem_gal_conjFld.2 ?_)⟩
    have a := Subgroup.mem_subgroupOf.1 hn
    have b := mem_gal_conjFld.1 a
    have c1 := mem_gal_conjFld.1 c.2
    have := h3.conj_mem (⟨_, Gal_anti h1 b⟩ : Gal k) (Subgroup.mem_subgroupOf.2 b) ⟨_, c1⟩
    convert Subgroup.mem_subgroupOf.1 this using 1
    simp only [InvMemClass.coe_inv, MulMemClass.coe_mul]
    group
  have hm : ∀ x : Gal k, g * (x : G) * g⁻¹ ∈ Gal (conjFld g k) := fun x => mem_gal_conjFld.2 (by
    convert x.2 using 1
    group)
  let φ : Gal k →* Gal (conjFld g k) := MonoidHom.mk' (fun x => ⟨g * (x : G) * g⁻¹, hm x⟩) fun x y => Subtype.ext (by
    simp only [MulMemClass.coe_mul]
    group)
  let f : Gal k ⧸ (Gal K).subgroupOf (Gal k) →* Gal (conjFld g k) ⧸ (Gal (conjFld g K)).subgroupOf (Gal (conjFld g k)) :=
    QuotientGroup.lift _ ((QuotientGroup.mk' _).comp φ) fun x hx => by
      refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 (mem_gal_conjFld.2 ?_))
      convert Subgroup.mem_subgroupOf.1 hx using 1
      show g⁻¹ * (g * (x : G) * g⁻¹) * g = x
      group
  have hf : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H y =>
      refine ⟨((⟨g⁻¹ * (y : G) * g, mem_gal_conjFld.1 y.2⟩ : Gal k) : Gal k ⧸ (Gal K).subgroupOf (Gal k)), ?_⟩
      have e : φ ⟨g⁻¹ * (y : G) * g, mem_gal_conjFld.1 y.2⟩ = y := Subtype.ext (by
        show g * (g⁻¹ * (y : G) * g) * g⁻¹ = y
        group)
      exact congrArg (QuotientGroup.mk' ((Gal (conjFld g K)).subgroupOf (Gal (conjFld g k)))) e
  have fk : FiniteDimensional ℚ K := h2
  exact ⟨conjFld_mono g h1, finiteDimensional_conjFld g K, hN, Group.isSolvable_of_surjective hf⟩

theorem sol_sSup {k : Fld} (fk : FiniteDimensional ℚ k) {S : Set Fld} (hS : S.Finite)
    (h : ∀ x ∈ S, SolStep k (x ⊔ k)) : SolStep k (k ⊔ sSup S) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simpa using sol_self fk
  | @insert a s _ _ ih =>
    have e := sol_sup (h a (Set.mem_insert a s)) (ih fun x hx => h x (Set.mem_insert_of_mem a hx))
    rw [sSup_insert, sup_sup_distrib_left, sup_comm k a]
    exact e

theorem sol_cl {F E k K : Fld} (fE : FiniteDimensional ℚ E) (hs : SolStep k K) (hk : k ≤ E) :
    SolStep (conjugateCompositum F E) (conjugateCompositum F E ⊔ conjugateCompositum F K) := by
  have fX := fd_cl F E
  have fK : FiniteDimensional ℚ K := hs.2.1
  have h1 : ∀ y ∈ Set.range (fun g : Gal F => conjFld g K), SolStep (conjugateCompositum F E) (y ⊔ conjugateCompositum F E) := by
    rintro _ ⟨g, rfl⟩
    have e := solStep_sup fX (solubleStep_conjFld g hs)
    rw [sup_eq_left.2 ((conjFld_mono g hk).trans (conjFld_le_conjugateCompositum g.2 E)), sup_comm] at e
    exact e
  have e := sol_sSup fX (finite_range_conjFld F K) h1
  rwa [sSup_range] at e

theorem galOver_sup {F A B : Fld} (a : GalOver F A) (b : GalOver F B) : GalOver F (A ⊔ B) :=
  ⟨a.1.trans le_sup_left, fun g hg h hh => mem_Gal_sup.2
    ⟨a.2 g hg h (mem_Gal_sup.1 hh).1, b.2 g hg h (mem_Gal_sup.1 hh).2⟩⟩

end ConjugateSubfieldClosure
end AdmissibleField
end
end
section
open NumberField
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory ConjugateSubfieldClosure

theorem mixAdm (T : SolubleTowers.TwF) : AdmissibleField.In.MixAdm := by
  intro K K' _ _ h a a'
  obtain ⟨F, L, _, tF, hF, hL, s⟩ := a
  obtain ⟨F', L', _, tF', hF', hL', s'⟩ := a'
  obtain ⟨n, -, tr⟩ := T.2.2.2.2.2.2 F F'
  obtain ⟨n2, -⟩ := T.2.2.2.2.2.2 K (F ⊔ F')
  have le : K ⊔ (F ⊔ F') ≤ K' := sup_le h (sup_le (hF.trans h) hF')
  have e : L' ⊔ (K ⊔ (F ⊔ F')) = L' := sup_eq_left.2 (le.trans hL')
  have st := (T.2.2.2.1 F' L' (K ⊔ (F ⊔ F')) inferInstance (le_sup_right.trans le_sup_right) s').1
  rw [e] at st
  exact ⟨F, F ⊔ F', inferInstance, n, tF, tr tF' tF, le_sup_left, ⟨hF, L, hL, s⟩, le, L', hL', st⟩

theorem radAdm (H : Prerequisites₂) : AdmissibleField.In.RadAdm := by
  intro K M _ _ h a a' n ρ hρ
  obtain ⟨F, L₁, _, tF, hF, hL, s⟩ := a
  obtain ⟨F', L', _, tF', hF', hL', s'⟩ := a'
  obtain ⟨n1, -, tr⟩ := H.twF.2.2.2.2.2.2 F F'
  have fE : FiniteDimensional ℚ (F ⊔ F' : Fld) := inferInstance
  have t0 : AutomorphyLiftingStatement.TR (conjugateCompositum F (F ⊔ F')) := tr_cl F _ ⟨fE, tr tF' tF⟩
  have n0 : NumberField (conjugateCompositum F (F ⊔ F')) := @CharactersWithLocalConditions.nf _ t0.1
  have sA := sol_cl (F := F) fE s le_sup_left
  have sB := sol_cl (F := F) fE s' le_sup_right
  have g0 : GalOver F (conjugateCompositum F (F ⊔ F')) := galOver_cl le_sup_left
  have gL : GalOver F ((conjugateCompositum F (F ⊔ F') ⊔ conjugateCompositum F L₁) ⊔ (conjugateCompositum F (F ⊔ F') ⊔ conjugateCompositum F L')) :=
    galOver_sup (galOver_sup g0 (galOver_cl (hF.trans hL))) (galOver_sup g0 (galOver_cl (hF.trans (h.trans hL'))))
  have hM : M ≤ (conjugateCompositum F (F ⊔ F') ⊔ conjugateCompositum F L₁) ⊔ (conjugateCompositum F (F ⊔ F') ⊔ conjugateCompositum F L') :=
    (hL'.trans (le_cl F L')).trans (le_sup_right.trans le_sup_right)
  exact ⟨F, conjugateCompositum F (F ⊔ F'), _, inferInstance, n0, tF, t0.2, g0, sol_sup sA sB, gL, ⟨hF, L₁, hL, s⟩,
    (hL.trans (le_cl F L₁)).trans (le_sup_right.trans le_sup_left), fun g hg => hρ g (Gal_anti hM hg)⟩

end AdmissibleField
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.TensorSphericalPlaces
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.InducedMonomialMatrices SolubleTowers.N
section
variable {F K : Fld} [NumberField F] [NumberField K]
theorem characterFunction_eq_restrict_extendZero (χ : Gal K →* ℂˣ) (x : Gal F) :
    ph ((Gal K).subgroupOf (Gal F)) (cg χ) x = restrictConjCharacter (Gal K) 1 (subgroupExtendByZero₃ fun g => (χ g : ℂ)) (x : G) := by
  by_cases m : (x : G) ∈ Gal K
  · rw [extendChar_of_mem _ _ (show x ∈ (Gal K).subgroupOf (Gal F) from m), restrictConjCharacter, subgroupExtendByZero₃, dif_pos m]
    have m' : 1⁻¹ * (x : G) * 1 ∈ Gal K := by simpa using m
    rw [subgroupExtendByZero₃, dif_pos m']
    simp [cg]
  · rw [ph_eq_zero_of_notMem _ _ (show x ∉ (Gal K).subgroupOf (Gal F) from m), restrictConjCharacter, subgroupExtendByZero₃, dif_neg m]
theorem ind_real (H : Prerequisites₂) {M : Fld} (le : F ≤ K) (hM : K ≤ M) (ss : SolStep F M) (a : Adm F) (η : Hecke K) (u : UH η)
    (fo : IsOfFinOrder η.χ) : ∃ A : Isob F, LocalLanglandsCorrespondence.Real A (LocalLanglandsCorrespondence.RR ({⟨K, le, η, u⟩} : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver F))) := by
  obtain ⟨χ, fl, ar⟩ := (H.art K).2.1 η fo
  have m1 := ((H.mA K 0 0 0 0 SolubleTowers.SolubleArtinAutomorphy.matchesAlmostEverywhere_zero₂).2.2.2.2.2.2.2.2.1 χ η fl ar).2.1
  have un : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric η) := m1.1
  obtain ⟨A, uA, W, -⟩ := (H.ew F K le a ⟨le, M, hM, ss⟩).2.1 _ un
  have m2 := ((H.mB F K le A (CMBaseChange.heckeCharIsobaric η) _).2 (SolubleTowers.SolubleArtinAutomorphy.charFn_chr χ fl) m1 uA).1 W
  obtain ⟨-, B, hB⟩ := m2
  refine ⟨A, uA, B, fun P hP o g hg => ?_⟩
  have gF : g ∈ Gal F := AutomorphyLiftingStatement.loc_le ((weil.le (PolarisedDeformation.pt F P hP)).2 hg)
  rw [← hB P hP o g hg]
  simp only [LocalLanglandsCorrespondence.RR, Multiset.map_singleton, Multiset.sum_singleton]
  rw [induceCharacter, subgroupExtendByZero₃, dif_pos gF]
  refine finsum_congr fun t => ?_
  rw [term H.art le fl ar hP hg t.out]
  exact characterFunction_eq_restrict_extendZero χ _
end
end AdmissibleField.TensorSphericalPlaces
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.TensorSphericalPlaces
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N
open LocalLanglandsCorrespondence (Sp sP RR hq)
open LocalLanglandsCorrespondence.gg InducedMonomialMatrices
theorem gen_K (H : Prerequisites₂) {F K M : Fld} [NumberField F] [NumberField K] (hK : F ≤ K) (hM : K ≤ M) (ss : SolStep F M)
    (a : Adm F) {P : Ideal Zb} (hP : P.IsMaximal) (χ₀ : Chr (PolarisedDeformation.pt K P hP)) (c₀ : Continuous χ₀) (ξ : Hecke K) (uξ : UH ξ) (fξ : IsOfFinOrder ξ.χ)
    (hξ : ∀ w, und hK w = (PolarisedDeformation.pt F P hP).v → w ≠ (PolarisedDeformation.pt K P hP).v → ξ.loc w = 1) (hqξ : hq ξ P = chQ (PolarisedDeformation.pt K P hP) χ₀) :
    ∃ p q, Sp (LocalLanglandsCorrespondence.Fam F P hP) p ∧ Sp (LocalLanglandsCorrespondence.Fam F P hP) q ∧ p.2 + induceCharacter (PolarisedDeformation.pt F P hP).W (PolarisedDeformation.pt K P hP).W (WeilDeligneTheory.triv (PolarisedDeformation.pt K P hP).W) =
      q.2 + induceCharacter (PolarisedDeformation.pt F P hP).W (PolarisedDeformation.pt K P hP).W (chQ (PolarisedDeformation.pt K P hP) χ₀) := by
  have uo : UH (Hecke.one K) := LocalLanglandsCorrespondence.mr.unitary_hecke_one
  have u₂ : UH ((Hecke.one K).mul ξ) := LocalLanglandsCorrespondence.mr.unitary_hecke_mul uo uξ
  obtain ⟨A₁, R₁⟩ := ind_real H hK hM ss a (Hecke.one K) uo IsOfFinOrder.one
  obtain ⟨A₂, R₂⟩ := ind_real H hK hM ss a ((Hecke.one K).mul ξ) u₂ (by
    have : ((Hecke.one K).mul ξ).χ = ξ.χ := MonoidHom.ext fun a => one_mul (ξ.χ a)
    rw [this]; exact fξ)
  have e : LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver.R ⟨K, hK, (Hecke.one K).mul ξ, u₂⟩ P + induceCharacter (PolarisedDeformation.pt F P hP).W (PolarisedDeformation.pt K P hP).W (hq (Hecke.one K) P) =
      LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver.R ⟨K, hK, Hecke.one K, uo⟩ P + induceCharacter (PolarisedDeformation.pt F P hP).W (PolarisedDeformation.pt K P hP).W (hq (Hecke.one K) P * hq ξ P) :=
    (LocalLanglandsCorrespondence.M.ml F ⟨K, hK, Hecke.one K, uo⟩ P hP).2 ξ u₂ hξ
  have t₁ : hq (Hecke.one K) P = WeilDeligneTheory.triv (PolarisedDeformation.pt K P hP).W := by
    rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_one hP]; exact (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.2.2.2.1
  have t₂ : hq (Hecke.one K) P * hq ξ P = chQ (PolarisedDeformation.pt K P hP) χ₀ := by
    rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_one hP, hqξ, ← ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.2.2.1 1 χ₀ continuous_const).2.1]
    exact congrArg _ (MonoidHom.ext fun b => one_mul _)
  rw [t₂, t₁, SolubleTowers.InducedMonomialMatrices.character_local_eq_singleton ⟨K, hK, (Hecke.one K).mul ξ, u₂⟩, SolubleTowers.InducedMonomialMatrices.character_local_eq_singleton ⟨K, hK, Hecke.one K, uo⟩] at e
  exact fin2 R₂ R₁ hP e
theorem span_family_of_admissible₂ (H : Prerequisites₂) {F : Fld} [NumberField F] (a : Adm F) (P : Ideal Zb) (hP : P.IsMaximal) : LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam F P hP) := by
  refine LocalLanglandsCorrespondence.spanL LocalLanglandsCorrespondence.galA LocalLanglandsCorrespondence.M.is _ _ _ (LocalLanglandsCorrespondence.M.pg H.I F P hP) ?_
  intro y θ₀ n le ic npos hn
  obtain ⟨K, M, hK, hM, ss, hD⟩ := H.globL F P hP y le
  have fM : FiniteDimensional ℚ M := ss.2.1
  have fK : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hM).toLinearMap (IntermediateField.inclusion hM).injective
  have : NumberField K := { to_finiteDimensional := fK }
  obtain ⟨eW, eI⟩ := LocalLanglandsCorrespondence.ga.congr (y := y) (y' := PolarisedDeformation.pt K P hP) le.2.symm hD.symm
  obtain ⟨χ₀, c₀, rfl⟩ := (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 1 1 θ₀ 0).2.2.2.2.2.2.1 ((eI 1 θ₀).1 ic)
  have f₀ : IsOfFinOrder χ₀ := fin_of_pow npos fun g hg => hn g (eW ▸ hg)
  obtain ⟨ξ, fξ, uξ, lξ⟩ := H.xH K (BaseChangeAndInduction.ov hK (PolarisedDeformation.pt F P hP).v) (ch1 (vp K P hP) χ₀) fun w _ => continuous_and_isOfFinOrder_ch1 c₀ f₀ w
  have e₀ : und hK (vp K P hP) = (PolarisedDeformation.pt F P hP).v := PolarisedDeformation.ke.under_place_point_of_le F K P hP hK
  have hξ : ∀ w, und hK w = (PolarisedDeformation.pt F P hP).v → w ≠ (PolarisedDeformation.pt K P hP).v → ξ.loc w = 1 := fun w a b =>
    (lξ w (AutomorphicTensorProduct.mem_placesOver₅.2 a)).trans (ch1_ne _ b)
  have hqξ : hq ξ P = chQ (PolarisedDeformation.pt K P hP) χ₀ := by
    rw [hq_eq_chQ ξ hP]
    exact congrArg _ ((lξ _ (AutomorphicTensorProduct.mem_placesOver₅.2 e₀)).trans (ch1_self _ _))
  rw [eW]
  exact gen_K H hK hM ss a hP χ₀ c₀ ξ uξ fξ.1 hξ hqξ
section
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalLanglandsCorrespondence LocalLanglandsCorrespondence.virtualInductionSum_of_inputs LocalLanglandsCorrespondence.pg
theorem xV1 (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (rS : SpanningFamilyReciprocity) {k : Fld} [NumberField k] (S : Isob k) (F F' : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver k))
    (R : LocalLanglandsCorrespondence.Real S (fun P => LocalLanglandsCorrespondence.RR F P - LocalLanglandsCorrespondence.RR F' P)) (P : Ideal Zb) (hP : P.IsMaximal) (spn : LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam k P hP)) :
    wS S P + LocalLanglandsCorrespondence.RR F' P = LocalLanglandsCorrespondence.RR F P := by
  have A := galA
  have B := LocalLanglandsCorrespondence.M.gb
  have h1 := LocalLanglandsCorrespondence.M.ml
  have h2 := LocalLanglandsCorrespondence.M.mg
  have h3 := LocalLanglandsCorrespondence.M.me
  have h4 := LocalLanglandsCorrespondence.M.mm
  have RS : RecS := recS A
  obtain ⟨s, hs⟩ := Z (PolarisedDeformation.pt k P hP)
  have gp : GoodPsi (PolarisedDeformation.pt k P hP) (psi _) := WeilDeligneTheory.F.psi_good _
  have pre := LocalLanglandsCorrespondence.M.pg I k P hP
  have wS' : wI (PolarisedDeformation.pt k P hP) S = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP S P hP) := rect.isobaricChar_eq_sum_isobaricSupport Z I.glob RS (PolarisedDeformation.pt k P hP) S
  have iw : IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) S) := recs.isWeilChar_paramChar _
  have e₀ : wS S P = wI (PolarisedDeformation.pt k P hP) S := dif_pos hP
  rw [e₀]
  refine eq_of_pair A pre spn (isWeilChar_add_dim_add A iw (ic_dg_RR A h1 F' P hP)) (ic_dg_RR A h1 F P hP) ?_
  rintro _ ⟨Sg, Fg, Rg, rfl⟩ μ kμ
  obtain ⟨F₁, e₁⟩ := ex_mul h4 F' Fg
  obtain ⟨F₂, e₂⟩ := ex_mul h4 F Fg
  obtain ⟨a, b, a0, b0, e⟩ := deligneGamma_inducedCharSum_mul_proportional (P := P) (hP := hP) I A B h1 h2 h3 R.1 Rg.1 R Rg e₁ e₂
  have rg : RR Fg P = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP Sg P hP) := (rS _ _ _ pre spn _ (Sp.base _ ⟨Sg, Fg, Rg, rfl⟩)).2
  have cS := cus_sP_holds S P hP
  have cg := cus_sP_holds Sg P hP
  have gm : ∀ z, multisetGammaFactor ((sP S P hP).map (tw μ)) (sP Sg P hP) (psi _) z =
      gD (PolarisedDeformation.pt k P hP) (psi _) (wI (PolarisedDeformation.pt k P hP) S * RR Fg P * chQ _ μ) z := fun z => by
    rw [continuous_galois_character_reciprocity.gmM A B Z hs gp (cS.tw kμ) cg, continuous_galois_character_reciprocity.W_tw Z hs cS kμ, ← wS', ← rg]
    congr 1
    ring
  have ig := ic_dg_RR A h1 Fg P hP
  have i0 := isCharacter_chQ A kμ
  have i1 := isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A iw ig) i0
  have i2 := isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A (ic_dg_RR A h1 F' P hP) ig) i0
  refine virtualInductionSum_of_inputs.trivialMult_eq_of_deligneGamma_proportional A B gp (isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A (isWeilChar_add_dim_add A iw (ic_dg_RR A h1 F' P hP)) ig) i0)
    (isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A (ic_dg_RR A h1 F P hP) ig) i0) a0 b0 ((MeromorphicEq.of_eq fun z => ?_).trans (e μ kμ))
  rw [gm, add_mul, add_mul, iso.deligneGamma_add B gp i1 i2]
  rfl
end
end AdmissibleField.TensorSphericalPlaces
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.TensorSphericalPlaces
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N
open LocalLanglandsCorrespondence LocalLanglandsCorrespondence.t3s
variable {k : Fld} [NumberField k]
section main
variable (I : AutomorphicTensorProduct.In) (h : SupercuspidalCorrespondenceExists) (hR : SpanningFamilyReciprocity) (hS : ∀ P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam k P hP))
include I h hR hS
theorem weilCharacter_eq_of_realizes {P : Ideal Zb} (hP : P.IsMaximal) {X : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real X (RR F)) :
    wI (PolarisedDeformation.pt k P hP) X = RR F P := by
  have m : ((sP X P hP, RR F P) : SupportCharacterPair (PolarisedDeformation.pt k P hP)) ∈ Fam k P hP := ⟨X, F, R, rfl⟩
  have r := hR (PolarisedDeformation.pt k P hP) (psi _) (Fam k P hP) (LocalLanglandsCorrespondence.M.pg I k P hP) (hS P hP) _ (Sp.base _ m)
  exact (isobaricChar_eq_sum_bind_support h (PolarisedDeformation.pt k P hP) X).trans r.2.symm
theorem weilCharacter_weakTensor_eq_mul (t : TPw k) {P : Ideal Zb} (hP : P.IsMaximal) {Z Ag C : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real Ag (RR F))
    (W : IsWeakTensorProduct₂ Ag Z C) : wI (PolarisedDeformation.pt k P hP) C = RR F P * wI (PolarisedDeformation.pt k P hP) Z := by
  have ic : ∀ Y : Isob k, IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) Y) := fun Y => recs.isWeilChar_paramChar _
  refine eq_of_span galA (LocalLanglandsCorrespondence.M.pg I k P hP) (hS P hP) (ic C)
    ((weilCharacter_eq_of_realizes I h hR hS hP R) ▸ iso.isWeilChar_mul_of_properties galA (ic Ag) (ic Z)) fun p hp μ kμ => ?_
  obtain ⟨A', F', R', rfl⟩ := hp
  obtain ⟨D, uD, WD⟩ := t Ag A' R.1 R'.1 (sat_norm I R)
  obtain ⟨F'', eF⟩ := pg.ex_mul LocalLanglandsCorrespondence.M.mm F F'
  have RD := real_of_wTen R R' uD WD eF
  have gD' := weilCharacter_eq_of_realizes I h hR hS hP RD
  have gA := weilCharacter_eq_of_realizes I h hR hS hP R'
  have e : ∀ᶠ v in cofinite, tens (satI C v) (satI A' v) = tens (satI Z v) (satI D v) := by
    filter_upwards [W, WD] with v a c
    rw [a, c, ← tens_assoc]
    congr 1
    simp only [tens, ← Multiset.bind_singleton]
    rw [Multiset.bind_bind]
    simp only [mul_comm]
  have key := gam_m1 galA LocalLanglandsCorrespondence.M.gb h ExactTensorProducts.rf (finitePlaceGammaComparison_of_inputs I) e P hP μ kμ
  rw [gD', eF P hP, gA] at key
  convert key using 2 <;> ring
theorem tenSp (t : TPw k) {P : Ideal Zb} (hP : P.IsMaximal) {X Z Bf : Isob k} (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z Bf) :
    wI (PolarisedDeformation.pt k P hP) Bf = wI (PolarisedDeformation.pt k P hP) X * wI (PolarisedDeformation.pt k P hP) Z := by
  have ic : ∀ Y : Isob k, IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) Y) := fun Y => recs.isWeilChar_paramChar _
  refine eq_of_span galA (LocalLanglandsCorrespondence.M.pg I k P hP) (hS P hP) (ic Bf) (iso.isWeilChar_mul_of_properties galA (ic X) (ic Z))
    fun p hp μ kμ => ?_
  obtain ⟨A', F', R', rfl⟩ := hp
  obtain ⟨C, -, WC⟩ := t A' Z R'.1 uZ (sat_norm I R')
  have gC := weilCharacter_weakTensor_eq_mul I h hR hS t hP R' WC
  have gA := weilCharacter_eq_of_realizes I h hR hS hP R'
  have e : ∀ᶠ v in cofinite, tens (satI Bf v) (satI A' v) = tens (satI X v) (satI C v) := by
    filter_upwards [W, WC] with v a c
    rw [a, c, tens_assoc]
    congr 1
    simp only [tens, ← Multiset.bind_singleton]
    rw [Multiset.bind_bind]
    simp only [mul_comm]
  have key := gam_m1 galA LocalLanglandsCorrespondence.M.gb h ExactTensorProducts.rf (finitePlaceGammaComparison_of_inputs I) e P hP μ kμ
  rw [gC, gA] at key
  convert key using 2 <;> ring
end main
end AdmissibleField.TensorSphericalPlaces
end
end
section
open NumberField
namespace AdmissibleField
open CharactersWithLocalConditions SolubleTowers SolubleTowers.N
theorem familiesSpanAdmissible_of_prerequisites (H : Prerequisites₂) : In.FamiliesSpanAdmissible := fun _ _ a P hP => TensorSphericalPlaces.span_family_of_admissible₂ H a P hP
theorem xVA (H : Prerequisites₂) : In.VirtualRealisationExact := fun _ _ a A R R' h P hP =>
  TensorSphericalPlaces.xV1 H.I H.Z H.recSp A R R' h P hP (TensorSphericalPlaces.span_family_of_admissible₂ H a P hP)
theorem t3A (H : Prerequisites₂) : In.T3A := by
  intro K _ a X Y B uX uY W
  have t : TPw K := by
    obtain ⟨F, L, _, -, hF, hL, s⟩ := id a
    exact (H.ew K K le_rfl a ⟨le_rfl, L, hL, TotallyRealAndCMFunctoriality.solStep_mid hF hL s⟩).1
  refine funext fun P => ?_
  by_cases hP : P.IsMaximal
  · rw [Pi.mul_apply, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal B hP, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal X hP, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal Y hP]
    exact TensorSphericalPlaces.tenSp H.I H.Z H.recSp (TensorSphericalPlaces.span_family_of_admissible₂ H a) t hP uY W
  · rw [Pi.mul_apply, ExactTensorProducts.weilSystem_eq_zero_of_not_isMaximal B hP, ExactTensorProducts.weilSystem_eq_zero_of_not_isMaximal X hP, zero_mul]
end AdmissibleField
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open AdmissibleField.In (isobaricFamily ArtFin IsArtinInfiniteComponent)
namespace SingleCuspFormFamily
theorem fam_one {K : Fld} [NumberField K] (σ : UC K) : isobaricFamily ({TotallyRealFunctoriality.ofUnitaryCusp σ} : AutomorphicTensorProduct.Isob K) = TotallyRealAndCMFunctoriality.cuspidalLocalParameters σ := by
  unfold isobaricFamily TotallyRealAndCMFunctoriality.cuspidalLocalParameters TotallyRealFunctoriality.realParameterOfSum TotallyRealFunctoriality.coI LocalLanglandsCorrespondence.parI
  simp only [Multiset.singleton_bind]
  rfl
end SingleCuspFormFamily
theorem exArt (H : Prerequisites₂) (X : AdmissibleField.In.VirtualRealisationExact) : AdmissibleField.In.ArtinMatchingEverywhere := by
  intro k _ a N ρ S fl mt v
  have cρ : Continuous ρ := SolubleTowers.UnramifiedConstituents.continuous_of_hasFiniteLevel fl
  obtain ⟨F, F', e⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.exists_inducedCharSum_sub_eq_artin LocalLanglandsCorrespondence.galA (LocalLanglandsCorrespondence.mLoc LocalLanglandsCorrespondence.galA) cρ
  obtain ⟨uS, B, hB⟩ := mt
  have R' : LocalLanglandsCorrespondence.Real S fun P => LocalLanglandsCorrespondence.RR F P - LocalLanglandsCorrespondence.RR F' P := ⟨uS, B, fun P hP o g hg => by
    show (LocalLanglandsCorrespondence.RR F P - LocalLanglandsCorrespondence.RR F' P) g = _
    rw [e P hP, WeilDeligneTheory.restrictConjCharacter_of_mem hg]
    simp only [inv_one, one_mul, mul_one]
    exact hB P hP o g hg⟩
  have key := X k a S F F' R' (ptV k v).P (ptV k v).max
  have key' : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) S + LocalLanglandsCorrespondence.RR F' (ptV k v).P = LocalLanglandsCorrespondence.RR F (ptV k v).P := by
    simpa only [SolubleTowers.N.wS, dif_pos (ptV k v).max] using key
  have w : LocalLanglandsCorrespondence.wI (ptV k v) S = restrictConjCharacter (ptV k v).W 1 (WeilDeligneTheory.ch ρ) := by
    have a' : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) S = LocalLanglandsCorrespondence.wI (ptV k v) S :=
      LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.isobaricChar_congr_place S (ptV k v).P (ptV k v).max _ v (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).ov (ptV k v).ov (LocalLanglandsCorrespondence.pg.place_point_of_placePoint v)
    rw [← a', eq_sub_of_add_eq key']
    exact e (ptV k v).P (ptV k v).max
  have Wl : WW k (ptV k v).P ≤ Gal k := fun g hg => ((weil.le (ptV k v)).2 hg).2
  obtain ⟨L, fd, -, -, t⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.open_L cρ
  let σ : WW k (ptV k v).P →* Mat N ℂ := ρ.comp (Subgroup.inclusion Wl)
  have sm : Smooth σ := ⟨L, fd, fun g _ hg => t _ hg⟩
  have bd : Bdd σ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.bdd_of t Wl
  let Vv : WeilDeligneRep₂ k (ptV k v).P ℂ N := ⟨σ, 0, sm, IsNilpotent.zero, fun w => by simp⟩
  refine ⟨Vv, rfl, fun w g e => ?_, ?_⟩
  · show ρ _ = ρ g
    exact congrArg ρ (Subtype.ext e.symm)
  have s1 : SymmetricPowerDeduction.Loc.Small (LocalLanglandsCorrespondence.parI (ptV k v) S) := fun a m => by
    obtain ⟨π, hπ, ha⟩ := Multiset.mem_bind.1 m
    exact ((H.smf H.Z).2 k π v (uS π hπ)).1 a ha
  have s2 : SymmetricPowerDeduction.Loc.Small (l := locOf (ptV k v)) Vv.par := fun a m => by
    rw [LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.charParam_snd_eq_zero_of_bounded (x := ptV k v) ⟨σ, sm, fun _ => bd, rfl⟩ a (WeilDeligneTheory.P.par_N0 (x := ptV k v) Vv rfl ▸ m)]
    norm_num
  refine (H.smf H.Z).1 (ptV k v) _ _ s1 s2 (((H.recS H.Z _).2 _ _).1.1 ?_)
  rw [WeilDeligneTheory.P.character_par (x := ptV k v) Vv]
  refine w.trans (funext fun g => ?_)
  by_cases hg : g ∈ (ptV k v).W
  · rw [WeilDeligneTheory.restrictConjCharacter_of_mem hg]
    simp only [inv_one, one_mul, mul_one]
    rw [show WeilDeligneTheory.ch ρ g = (ρ ⟨g, Wl hg⟩).trace from WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (Wl hg)]
    exact (WeilDeligneTheory.subgroupExtendByZero_of_mem₂ (fun w : WW k (ptV k v).P => (σ w).trace) hg).symm
  · rw [WeilDeligneTheory.restrictConjCharacter_of_not_mem hg]
    exact (WeilDeligneTheory.subgroupExtendByZero_of_not_mem (fun w : WW k (ptV k v).P => (σ w).trace) hg).symm
theorem strongArtinClause_of_artinMatching (H : Prerequisites₂) (R : AdmissibleField.In.RadAdm) (E : AdmissibleField.In.ArtinMatchingEverywhere) (I : AdmissibleField.In.InfAll) : AdmissibleField.In.StrongArtinClause := by
  intro K M _ _ h aK aM N ρ ir t
  obtain ⟨π, m, -⟩ := H.am K N ρ ir (R K M h aK aM N ρ t)
  have fl : SolubleTowers.HasFiniteLevel₅ ρ := ⟨M, inferInstance, t⟩
  have rk : π.rk = N := by
    have e := (H.mA K {π} 0 _ 0 m).2.1
    have c : WeilDeligneTheory.ch ρ 1 = (N : ℂ) := by
      rw [show WeilDeligneTheory.ch ρ 1 = (ρ 1).trace from WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (one_mem _)]
      simp
    rw [c] at e
    have : AutomorphicTensorProduct.rank ({π} : AutomorphicTensorProduct.Isob K) = π.rk := by simp [AutomorphicTensorProduct.rank]
    rw [this] at e
    exact_mod_cast e
  let σ : UC K := ⟨π.1, π.2, m.1 π (Multiset.mem_singleton_self π)⟩
  have eσ : TotallyRealFunctoriality.ofUnitaryCusp σ = π := rfl
  have f := SingleCuspFormFamily.fam_one σ
  rw [eσ] at f
  refine ⟨σ, rk, ?_, ?_⟩
  · rw [← f]
    exact E K aK N ρ {π} fl m
  · rw [← f]
    exact I.2.2.2 K N ρ {π} fl m
end AdmissibleField
end
end
section
namespace AdmissibleField.AdmissibleFieldTransfers
open AdmissibleField.In
variable (H : Prerequisites₂)
include H
theorem mixA : MixAdm := mixAdm H.twF
theorem lift : Lifts := lifts H (mixA H)
theorem exactRestriction_holds : ExRes := exRes H (mixA H)
theorem exactInduction_holds : ExInd := exInd H (mixA H)
theorem artinMatchingEverywhere_holds : ArtinMatchingEverywhere := exArt H (xVA H)
theorem clause3 : TemperednessClause := temperednessClause_of_goodPlaces H (congruenceClassTemperedness_holds H.I H.sym H.sh) (hasGoodPlaces_of_prerequisites H) (finiteExponentInvariant_holds H (t3A H)) (infiniteExponentInvariant_holds H)
theorem endT : EndTr := endTr H (mixA H)
theorem artinForAdmissibleKernel_holds : ArtinForAdmissibleKernel := endArt H (radAdm H)
variable (J : InfAll)
include J
theorem exactA : Exact := exact H J (lift H) (exactRestriction_holds H) (exactInduction_holds H) (t3A H)
theorem exactSymmetricPower_holds : ExSym := exSym H (exactA H J)
theorem clause1 : AutomorphicInductionClause := automorphicInductionClause_of_lifts H (lift H) (exactA H J)
theorem clause6 : BaseChangeClause := baseChangeClause_of_lifts H (lift H) (exactA H J)
theorem clause2 : TensorProductClause := tensorProductClause_of_exact H (weakTensorProductsExist_holds H) (exactA H J)
theorem clause4 : SymmetricPowerClause := symmetricPowerClause_of_exact H (exactA H J)
theorem clause5 : StrongArtinClause := strongArtinClause_of_artinMatching H (radAdm H) (artinMatchingEverywhere_holds H) J
end AdmissibleField.AdmissibleFieldTransfers
end
section
namespace AdmissibleField.AdmissibleFieldTransfers
open AdmissibleField.In
variable (H : Prerequisites₂)
include H
theorem clauses : AllAdm fun K _ _ => Clauses K := fun K _ _ a =>
  have t := endT H K a
  have c := ramanujanAlgebraicAdmissible_of_temperedness H (clause3 H) K a
  ⟨t.1, t.2.2.2, c.1, c.2, t.2.2.1, artinForAdmissibleKernel_holds H K a⟩
theorem weakFunctorialityOverAdmissibleFields_holds : WeakTransfersOverAdmissibleFields := fun K _ _ a => ⟨(endT H K a).2.1, clauses H K a⟩
theorem exactAll : Exact ∧ ExRes ∧ ExInd ∧ ExSym ∧ ArtinMatchingEverywhere ∧ Lifts ∧ WeakTensorProductsExist ∧ T3A :=
  ⟨exactA H ArchimedeanWeilGroup.infAll, exactRestriction_holds H, exactInduction_holds H, exactSymmetricPower_holds H ArchimedeanWeilGroup.infAll, artinMatchingEverywhere_holds H, lift H, weakTensorProductsExist_holds H, t3A H⟩
end AdmissibleField.AdmissibleFieldTransfers
end
section
open NumberField
namespace AdmissibleField.AdmissibleFieldTransfers
open AdmissibleField.In
theorem unramifiedLineDominance_holds : UnramifiedLineDominance.LineDom := lineDom dualOfSubquotient_holds front upU geometric_lemma_units units_act_on_segment_jacquet_modules
variable (H : Prerequisites₂)
include H
theorem tensor_dominance_unramified_lines : TensorDominanceUnramifiedLines := tensor_line_dominance_of_converse H (converse_theorem_of_lineDominance unramifiedLineDominance_holds)
theorem tensor_products_of_sums : In.TensorDominanceAbelianParameters := tensorProduct_over_baseField H (hgD H) parameterRestrictionLaws_holds (lift H) (exactRestriction_holds H)
theorem tenSp : TenOf := tenOf H (weakTensorProductsExist_holds H) (t3A H) jensen_supportEqOfDominance_holds
theorem tensorCM : TensorProductOverCMFields := fun K _ _ _ => by
  obtain ⟨k, -, _, -, -, s, -, -, -, -, -, ad, -⟩ := H.model₂ K K
  have a := ad (checkFields.1 K (.inr inferInstance))
  have : IsCMField k := GT.Tr.cm_of s
  exact classicalTensorClause_of_prerequisites H K k s a (tenSp H k a (tensorDominanceCM_holds H (tensor_products_of_sums H) (hgD H) (lift H) (exactRestriction_holds H) parameterRestrictionLaws_holds k))
variable (D : DominanceOverSolubleExtension)
include D
theorem domAll : TensorDominanceAdmissible := tensorDominanceAdmissible_holds H (splittingExtensionExists_of_prerequisites H) D (lift H) (exactRestriction_holds H) parameterRestrictionLaws_holds
theorem clause2x : TensorExactOfMonodromyZero := tensorExactOfMonodromyZero_holds H (weakTensorProductsExist_holds H) (exactA H ArchimedeanWeilGroup.infAll) (domAll H D) jensen_supportEqOfDominance_holds
theorem functorialityOverAdmissibleFields_holds : TransfersOverAdmissibleFields := fun K _ _ a => by
  obtain ⟨k, -, _, -, -, s, -, -, -, -, -, ad, -⟩ := H.model₂ K K
  exact ⟨classicalTensorClause_of_prerequisites H K k s (ad a) (tenSp H k (ad a) (domAll H D k (ad a))), clauses H K a⟩
theorem oneFin : TemperedOfOneFinitePlace := temperedOfOneFinitePlace_holds H (largestExponentGoodPlaces_holds H.I) (classPowersGoodPlaces_holds H.I) (hasGoodPlaces_of_prerequisites H) (finiteExponentInvariant_holds H (t3A H))
  (noTypeOneAtFinitePlace_holds H (domAll H D) (hgD H) (weakTensorProductsExist_holds H) (largestExponentGoodPlaces_holds H.I) (hasGoodPlaces_of_prerequisites H) (finiteExponentInvariant_holds H (t3A H)))
theorem thmOne (T : ComplexExponentBound) (J : ArchimedeanDominanceAdmissible) : OneTemperedPlaceSuffices := endOne H (oneFin H D) (onePlace_archimedean_exponent_statement H (largestExponentGoodPlaces_holds H.I) (classPowersGoodPlaces_holds H.I) (hasGoodPlaces_of_prerequisites H) (infiniteExponentInvariant_holds H)
  (notAllExponentsQuarter_of_dominance H (weakTensorProductsExist_holds H) (congruenceClassTemperedness_holds H.I H.sym H.sh) (hasGoodPlaces_of_prerequisites H) (infiniteExponentInvariant_holds H) T J))
end AdmissibleField.AdmissibleFieldTransfers
end
