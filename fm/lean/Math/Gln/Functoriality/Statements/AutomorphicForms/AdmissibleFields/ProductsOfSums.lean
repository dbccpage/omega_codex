import Gln.Functoriality.Statements.Statements.AdmissibleFields.TensorDominance
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanMultisets
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.PrincipalSeriesReduction
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.TensorProductOfSums
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open AdmissibleField.In
open LocalHarmonicAnalysis.LinkedSegments (Cl supp dm)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass unramifiedSegments RamifiedProductsRamified)
section loc
variable {x : Pt}
theorem hgP_add (θ : ℝ) (φ ψ : Par x) : hgP θ (φ + ψ) = hgP θ φ + hgP θ ψ := by
  simp [hgP, Multiset.map_add, Multiset.sum_add]
theorem hgP_zero (θ : ℝ) : hgP θ (0 : Par x) = 0 := by simp [hgP]
theorem unramifiedLinePart_add_parameters (φ ψ : Par x) : unramifiedLinePart (φ + ψ) = unramifiedLinePart φ + unramifiedLinePart ψ := by simp [unramifiedLinePart, Multiset.filter_add]
theorem unramifiedLinePart_zero : unramifiedLinePart (0 : Par x) = 0 := by simp [unramifiedLinePart]
theorem tensor_parameter_add_left (φ φ' ψ : Par x) : tenP (φ + φ') ψ = tenP φ ψ + tenP φ' ψ := by
  simp [tenP, Multiset.add_bind]
theorem tensor_parameter_add_right (φ ψ ψ' : Par x) : tenP φ (ψ + ψ') = tenP φ ψ + tenP φ ψ' := by
  simp [tenP, Multiset.add_bind, Multiset.bind_add]
theorem tensor_parameter_zero_left (ψ : Par x) : tenP (0 : Par x) ψ = 0 := by simp [tenP]
theorem tensor_parameter_zero_right (φ : Par x) : tenP φ (0 : Par x) = 0 := by simp [tenP]
theorem ramifiedProductsRamified_of_le {S T : Multiset (Cl x)} (h : S ≤ T) (i : RamifiedProductsRamified T) : RamifiedProductsRamified S := fun U hU n =>
  i U (hU.trans (Multiset.monotone_filter_left _ h)) n
end loc
variable {k : Fld} [NumberField k]
theorem fam_add (A C : AutomorphicTensorProduct.Isob k) (v : AutomorphicTensorProduct.Pl k) : (isobaricFamily (A + C)).fin v = (isobaricFamily A).fin v + (isobaricFamily C).fin v :=
  Multiset.add_bind A C _
theorem fam_zero (v : AutomorphicTensorProduct.Pl k) : (isobaricFamily (0 : AutomorphicTensorProduct.Isob k)).fin v = 0 :=
  Multiset.zero_bind (α := CF k) fun π => π.f.par (ptV k v)
theorem isobaricSupport_add₂ (A C : AutomorphicTensorProduct.Isob k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport (A + C) v = isobaricSupport A v + isobaricSupport C v := by
  simp [isobaricSupport, Multiset.add_bind]
theorem satakeIsobaric_add (A C : AutomorphicTensorProduct.Isob k) (v : AutomorphicTensorProduct.Pl k) : satI (A + C) v = satI A v + satI C v := by
  simp [satI, Multiset.add_bind]
theorem satakeTensor_add_left (s s' t : Multiset ℂ) : tens (s + s') t = tens s t + tens s' t := by
  simp [tens, Multiset.add_bind]
theorem satakeTensor_add_right (s t t' : Multiset ℂ) : tens s (t + t') = tens s t + tens s t' := by
  simp [tens, Multiset.bind_add]
theorem weakTensor_add_left_unique (I : AutomorphicTensorProduct.In) {X X' Z B B' C : AutomorphicTensorProduct.Isob k} (h : IsWeakTensorProduct₂ X Z B) (h' : IsWeakTensorProduct₂ X' Z B') (c : IsWeakTensorProduct₂ (X + X') Z C) : C = B + B' :=
  AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I k _ _ (by
    filter_upwards [h, h', c] with v a b d
    rw [d, satakeIsobaric_add, satakeIsobaric_add, satakeTensor_add_left, a, b])
theorem weakTensor_add_right_unique (I : AutomorphicTensorProduct.In) {X Z Z' B B' C : AutomorphicTensorProduct.Isob k} (h : IsWeakTensorProduct₂ X Z B) (h' : IsWeakTensorProduct₂ X Z' B') (c : IsWeakTensorProduct₂ X (Z + Z') C) : C = B + B' :=
  AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I k _ _ (by
    filter_upwards [h, h', c] with v a b d
    rw [d, satakeIsobaric_add, satakeIsobaric_add, satakeTensor_add_right, a, b])
theorem eq_zero_of_weakTensor_zero_left (I : AutomorphicTensorProduct.In) {Z C : AutomorphicTensorProduct.Isob k} (c : IsWeakTensorProduct₂ 0 Z C) : C = 0 :=
  AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I k _ _ (by
    filter_upwards [c] with v d
    rw [d]; simp [satI, tens])
theorem eq_zero_of_weakTensor_zero_right (I : AutomorphicTensorProduct.In) {X C : AutomorphicTensorProduct.Isob k} (c : IsWeakTensorProduct₂ X 0 C) : C = 0 :=
  AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I k _ _ (by
    filter_upwards [c] with v d
    rw [d]; simp [satI, tens])
end AdmissibleField.TensorProductOfSums
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField.TensorProductOfSums
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open AdmissibleField.In
open LocalHarmonicAnalysis.LinkedSegments (Cl supp dm)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass unramifiedSegments RamifiedProductsRamified)
variable {k : Fld} [NumberField k] [IsCMField k]
def GoodM (w : AutomorphicTensorProduct.Pl k) (π : CF k) : Prop :=
  π.f.Unitary ∧ (∀ u, Split u ∨ (π.f.loc u).Sph) ∧ PS (isobaricSupport {π} w) ∧ PS (isobaricSupport {π} (cv w))
def TensorDominanceAt (w : AutomorphicTensorProduct.Pl k) (X Z B : AutomorphicTensorProduct.Isob k) : Prop :=
  ParameterMajorizedBy (tenP ((isobaricFamily X).fin w) ((isobaricFamily Z).fin w)) ((isobaricFamily B).fin w) ∧
  (TensorDominanceUnramifiedLines → RamifiedProductsRamified (isobaricSupport B w) → ParameterMajorizedBy (unramifiedLinePart (tenP ((isobaricFamily X).fin w) ((isobaricFamily Z).fin w))) (unramifiedLinePart ((isobaricFamily B).fin w)))
theorem tensorDominanceAt_add_left {w : AutomorphicTensorProduct.Pl k} {X X' Z B B' : AutomorphicTensorProduct.Isob k} (c : TensorDominanceAt w X Z B) (c' : TensorDominanceAt w X' Z B') : TensorDominanceAt w (X + X') Z (B + B') := by
  refine ⟨fun θ => ?_, fun t i θ => ?_⟩
  · have a := c.1 θ
    have b := c'.1 θ
    rw [fam_add, fam_add, tensor_parameter_add_left, hgP_add, hgP_add]
    linarith
  · have a := c.2 t (ramifiedProductsRamified_of_le (by rw [isobaricSupport_add₂]; exact Multiset.le_add_right _ _) i) θ
    have b := c'.2 t (ramifiedProductsRamified_of_le (by rw [isobaricSupport_add₂]; exact Multiset.le_add_left _ _) i) θ
    rw [fam_add, fam_add, tensor_parameter_add_left, unramifiedLinePart_add_parameters, unramifiedLinePart_add_parameters, hgP_add, hgP_add]
    linarith
theorem tensorDominanceAt_add_right {w : AutomorphicTensorProduct.Pl k} {X Z Z' B B' : AutomorphicTensorProduct.Isob k} (c : TensorDominanceAt w X Z B) (c' : TensorDominanceAt w X Z' B') : TensorDominanceAt w X (Z + Z') (B + B') := by
  refine ⟨fun θ => ?_, fun t i θ => ?_⟩
  · have a := c.1 θ
    have b := c'.1 θ
    rw [fam_add, fam_add, tensor_parameter_add_right, hgP_add, hgP_add]
    linarith
  · have a := c.2 t (ramifiedProductsRamified_of_le (by rw [isobaricSupport_add₂]; exact Multiset.le_add_right _ _) i) θ
    have b := c'.2 t (ramifiedProductsRamified_of_le (by rw [isobaricSupport_add₂]; exact Multiset.le_add_left _ _) i) θ
    rw [fam_add, fam_add, tensor_parameter_add_right, unramifiedLinePart_add_parameters, unramifiedLinePart_add_parameters, hgP_add, hgP_add]
    linarith
theorem tensorDominanceAt_zero_left (w : AutomorphicTensorProduct.Pl k) (Z : AutomorphicTensorProduct.Isob k) : TensorDominanceAt w 0 Z 0 := by
  refine ⟨fun θ => ?_, fun t i θ => ?_⟩ <;> rw [fam_zero, tensor_parameter_zero_left]
theorem tensorDominanceAt_zero_right (w : AutomorphicTensorProduct.Pl k) (X : AutomorphicTensorProduct.Isob k) : TensorDominanceAt w X 0 0 := by
  refine ⟨fun θ => ?_, fun t i θ => ?_⟩ <;> rw [fam_zero, tensor_parameter_zero_right]
theorem ps_pair {v : AutomorphicTensorProduct.Pl k} {π τ : CF k} (a : PS (isobaricSupport {π} v)) (b : PS (isobaricSupport {τ} v)) : PS (isobaricSupport {π, τ} v) := by
  have e : ({π, τ} : AutomorphicTensorProduct.Isob k) = {π} + {τ} := rfl
  rw [e, isobaricSupport_add₂]
  exact fun c m => (Multiset.mem_add.1 m).elim (a c) (b c)
theorem unit_one {π : CF k} (u : π.f.Unitary) : AutomorphicTensorProduct.Unit ({π} : AutomorphicTensorProduct.Isob k) := fun τ m => by
  rw [Multiset.mem_singleton.1 m]; exact u
theorem pair (H : AdmissibleField.Prerequisites₂) (HgD : HgD) (bk : Base k) {w : AutomorphicTensorProduct.Pl k} {π τ : CF k} (g : GoodM w π) (g' : GoodM w τ) {B : AutomorphicTensorProduct.Isob k}
    (c : IsWeakTensorProduct₂ {π} {τ} B) : TensorDominanceAt w {π} {τ} B := by
  have ps : CyclicBaseChange.IsSplitPrincipalSeriesAt {π, τ} w := ⟨fun u => by
      rcases g.2.1 u with s | a
      · exact .inl s
      rcases g'.2.1 u with s | b
      · exact .inl s
      refine .inr fun ρ m => ?_
      rcases Multiset.mem_cons.1 m with rfl | m
      · exact a
      · rw [Multiset.mem_singleton.1 m]; exact b, ps_pair g.2.2.1 g'.2.2.1, ps_pair g.2.2.2 g'.2.2.2⟩
  refine ⟨fun θ => ?_, fun t i θ => ?_⟩
  · have d := H.nonunitaryTensor k bk π τ B w g.1 g'.1 c ps θ
    have e := (HgD k {π} {τ} w θ).2.2.2 g.2.2.1
    rw [(e.2 g'.2.2.1).1, (HgD k B B w θ).1] at d
    exact d
  · have d := t k bk π τ B w g.1 g'.1 c ps i θ
    have e := (HgD k {π} {τ} w θ).2.2.2 g.2.2.1
    rw [(e.2 g'.2.2.1).2, (HgD k B B w θ).2.1] at d
    exact d
theorem wtEx (H : AdmissibleField.Prerequisites₂) (bk : Base k) {X Z : AutomorphicTensorProduct.Isob k} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) : ∃ B, IsWeakTensorProduct₂ X Z B := by
  obtain ⟨B, s⟩ := H.t1 k X Z bk uX uZ
  exact ⟨B, CMBaseChange.weakTensor_of_isTensorAtGoodPlaces₂ H.I (CMBaseChange.tensorAtGoodPlaces_of_satakeTensor s)⟩
theorem tensorDominanceAt_singleton_left (H : AdmissibleField.Prerequisites₂) (HgD : HgD) (bk : Base k) {w : AutomorphicTensorProduct.Pl k} {π : CF k} (g : GoodM w π) (Z : AutomorphicTensorProduct.Isob k) :
    (∀ τ ∈ Z, GoodM w τ) → ∀ B, IsWeakTensorProduct₂ {π} Z B → TensorDominanceAt w {π} Z B := by
  induction Z using Multiset.induction_on with
  | empty =>
    intro _ B c
    rw [eq_zero_of_weakTensor_zero_right H.I c]
    exact tensorDominanceAt_zero_right w _
  | cons τ Z ih =>
    intro gZ B c
    have g₁ : GoodM w τ := gZ τ (Multiset.mem_cons_self _ _)
    have g₂ : ∀ ρ ∈ Z, GoodM w ρ := fun ρ m => gZ ρ (Multiset.mem_cons_of_mem m)
    obtain ⟨B₁, w₁⟩ := wtEx H bk (unit_one g.1) (unit_one g₁.1)
    obtain ⟨B₂, w₂⟩ := wtEx H bk (unit_one g.1) (fun ρ m => (g₂ ρ m).1)
    have e : τ ::ₘ Z = {τ} + Z := (Multiset.singleton_add _ _).symm
    rw [e] at c ⊢
    rw [weakTensor_add_right_unique H.I w₁ w₂ c]
    exact tensorDominanceAt_add_right (pair H HgD bk g g₁ w₁) (ih g₂ B₂ w₂)
theorem tensorDominanceAt_of_good_members (H : AdmissibleField.Prerequisites₂) (HgD : HgD) (bk : Base k) {w : AutomorphicTensorProduct.Pl k} (X : AutomorphicTensorProduct.Isob k) :
    (∀ π ∈ X, GoodM w π) → ∀ Z : AutomorphicTensorProduct.Isob k, (∀ τ ∈ Z, GoodM w τ) → ∀ B, IsWeakTensorProduct₂ X Z B → TensorDominanceAt w X Z B := by
  induction X using Multiset.induction_on with
  | empty =>
    intro _ Z _ B c
    rw [eq_zero_of_weakTensor_zero_left H.I c]
    exact tensorDominanceAt_zero_left w _
  | cons π X ih =>
    intro gX Z gZ B c
    have g₁ : GoodM w π := gX π (Multiset.mem_cons_self _ _)
    have g₂ : ∀ ρ ∈ X, GoodM w ρ := fun ρ m => gX ρ (Multiset.mem_cons_of_mem m)
    have uZ : AutomorphicTensorProduct.Unit Z := fun ρ m => (gZ ρ m).1
    obtain ⟨B₁, w₁⟩ := wtEx H bk (unit_one g₁.1) uZ
    obtain ⟨B₂, w₂⟩ := wtEx H bk (fun ρ m => (g₂ ρ m).1) uZ
    have e : π ::ₘ X = {π} + X := (Multiset.singleton_add _ _).symm
    rw [e] at c ⊢
    rw [weakTensor_add_left_unique H.I w₁ w₂ c]
    exact tensorDominanceAt_add_left (tensorDominanceAt_singleton_left H HgD bk g₁ Z gZ B₁ w₁) (ih g₂ Z gZ B₂ w₂)
end AdmissibleField.TensorProductOfSums
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField.TensorProductOfSums
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open AdmissibleField.In
open LocalHarmonicAnalysis.LinkedSegments (Cl supp dm)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass unramifiedSegments RamifiedProductsRamified)
section
variable {k k₂ : Fld} [NumberField k] [NumberField k₂]
theorem splitD (h : k ≤ k₂) (w : AutomorphicTensorProduct.Pl k₂) (sp : SplitIn h (und h w)) : ∀ g ∈ (ptV k (und h w)).D,
    mv (ptV k (und h w)) (ptV k₂ w) * g * (mv (ptV k (und h w)) (ptV k₂ w))⁻¹ ∈ Gal (ptV k₂ w).k := by
  intro g hg
  have o := _root_.AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (CyclicBaseChange.ExponentsOverExtension.over_placeBelow h w)
  generalize mv (ptV k (und h w)) (ptV k₂ w) = s at o ⊢
  have e : (PolarisedDeformation.pt k (ptV k (und h w)).P (ptV k (und h w)).max).v = und h w :=
    HeightOneSpectrum.ext (ptV k (und h w)).ov
  have q := (PolarisedDeformation.ke.splitIn_iff k k₂ (ptV k (und h w)).P (ptV k (und h w)).max h).1 (e.symm ▸ sp) s o.mem
  refine q ⟨?_, (Gal k).mul_mem ((Gal k).mul_mem o.mem hg.2) ((Gal k).inv_mem o.mem)⟩
  refine mem_Dec.2 ?_
  have d : g • (ptV k (und h w)).P = (ptV k (und h w)).P := mem_Dec.1 hg.1
  rw [mul_smul, mul_smul, inv_smul_smul, d]
theorem abelianParameter_restrict_of_split (ResL : ParameterRestrictionLaws) (h : k ≤ k₂) (w : AutomorphicTensorProduct.Pl k₂) (sp : SplitIn h (und h w)) {A : AutomorphicTensorProduct.Isob k} {A' : AutomorphicTensorProduct.Isob k₂}
    (ex : ResFin h (isobaricFamily A) (isobaricFamily A')) (a : AbP ((isobaricFamily A).fin (und h w))) : AbP ((isobaricFamily A').fin w) := by
  have ow := CyclicBaseChange.ExponentsOverExtension.over_placeBelow h w
  rw [ex _ _ ow]
  exact ((ResL _ _ _ (_root_.AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver ow) _ 0).2.2.2 (splitD h w sp)).2.1.2 a
theorem ps_mem {A : AutomorphicTensorProduct.Isob k} {π : CF k} (m : π ∈ A) {v : AutomorphicTensorProduct.Pl k} (p : PS (isobaricSupport A v)) : PS (isobaricSupport {π} v) := fun c q => by
  refine p c (Multiset.mem_bind.2 ⟨π, m, ?_⟩)
  simpa [isobaricSupport] using q
end
variable {k k₂ : Fld} [NumberField k] [IsCMField k] [NumberField k₂] [IsCMField k₂]
theorem weakBaseChange_add₄ {h : k ≤ k₂} {X Z : AutomorphicTensorProduct.Isob k} {X₂ Z₂ : AutomorphicTensorProduct.Isob k₂} (a : WBC h X X₂) (b : WBC h Z Z₂) : WBC h (X + Z) (X₂ + Z₂) := by
  filter_upwards [a, b] with w p q
  rw [satakeIsobaric_add, satakeIsobaric_add, p, q, Multiset.map_add]
theorem principalSeries_tensor (H : AdmissibleField.Prerequisites₂) (b₂ : Base k₂) {X Z B : AutomorphicTensorProduct.Isob k₂} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z B) {w : AutomorphicTensorProduct.Pl k₂}
    (pX : PS (isobaricSupport X w)) (pZ : PS (isobaricSupport Z w)) : PS (isobaricSupport B w) := by
  obtain ⟨B', s⟩ := H.t1 k₂ X Z b₂ uX uZ
  have W' := CMBaseChange.weakTensor_of_isTensorAtGoodPlaces₂ H.I (CMBaseChange.tensorAtGoodPlaces_of_satakeTensor s)
  obtain rfl : B' = B := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds H.I k₂ _ _ (by
    filter_upwards [W, W'] with v a b
    rw [a, b])
  intro c m
  rw [s.2.2 w pX pZ] at m
  obtain ⟨a, ma, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
  rw [rank_class_twist (cc_cont (AutomorphicTensorProduct.TensorLocalData.cuspidal_of_mem_isobaric_support H.I ma).pos) b]
  exact pZ b mb
theorem core (H : AdmissibleField.Prerequisites₂) (HgD : HgD) (ResL : ParameterRestrictionLaws) (h : k ≤ k₂) (b₂ : Base k₂)
    (ex : ∀ (A : AutomorphicTensorProduct.Isob k) (A' : AutomorphicTensorProduct.Isob k₂), WBC h A A' → ResFin h (isobaricFamily A) (isobaricFamily A'))
    {X Z B : AutomorphicTensorProduct.Isob k} {X₂ Z₂ B₂ : AutomorphicTensorProduct.Isob k₂} (wX : WBC h X X₂) (wZ : WBC h Z Z₂) (wB : WBC h B B₂) (uX : AutomorphicTensorProduct.Unit X₂) (uZ : AutomorphicTensorProduct.Unit Z₂)
    (W : IsWeakTensorProduct₂ X₂ Z₂ B₂) (w : AutomorphicTensorProduct.Pl k₂) (sp : ∀ u, Split u ∨ SphI (X₂ + Z₂) u) (s₁ : SplitIn h (und h w)) (s₂ : SplitIn h (cv (und h w)))
    (aV : AbP ((isobaricFamily (X + Z)).fin (und h w))) (aC : AbP ((isobaricFamily (X + Z)).fin (cv (und h w)))) :
    ParameterMajorizedBy (tenP ((isobaricFamily X).fin (und h w)) ((isobaricFamily Z).fin (und h w))) ((isobaricFamily B).fin (und h w)) ∧
    (TensorDominanceUnramifiedLines → RamifiedSupportIndependent ((isobaricFamily B).fin (und h w)) →
      ParameterMajorizedBy (unramifiedLinePart (tenP ((isobaricFamily X).fin (und h w)) ((isobaricFamily Z).fin (und h w)))) (unramifiedLinePart ((isobaricFamily B).fin (und h w)))) := by
  rw [← placeBelow_conjPlace] at aC s₂
  have wS := weakBaseChange_add₄ wX wZ
  have a₁ := abelianParameter_restrict_of_split ResL h w s₁ (ex _ _ wS) aV
  have a₂ := abelianParameter_restrict_of_split ResL h (cv w) s₂ (ex _ _ wS) aC
  have p₁ : PS (isobaricSupport (X₂ + Z₂) w) := (HgD k₂ (X₂ + Z₂) (X₂ + Z₂) w 0).2.2.1.2 a₁
  have p₂ : PS (isobaricSupport (X₂ + Z₂) (cv w)) := (HgD k₂ (X₂ + Z₂) (X₂ + Z₂) (cv w) 0).2.2.1.2 a₂
  have gd : ∀ π ∈ X₂ + Z₂, π.f.Unitary → GoodM w π := fun π m u =>
    ⟨u, fun t => (sp t).imp_right fun q => q π m, ps_mem m p₁, ps_mem m p₂⟩
  have gX : ∀ π ∈ X₂, GoodM w π := fun π m => gd π (Multiset.mem_add.2 (.inl m)) (uX π m)
  have gZ : ∀ π ∈ Z₂, GoodM w π := fun π m => gd π (Multiset.mem_add.2 (.inr m)) (uZ π m)
  have C := tensorDominanceAt_of_good_members H HgD b₂ X₂ gX Z₂ gZ B₂ W
  have ow := CyclicBaseChange.ExponentsOverExtension.over_placeBelow h w
  have L := ResL _ _ _ (_root_.AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver ow)
  have D := splitD h w s₁
  have eX := ex _ _ wX _ _ ow
  have eZ := ex _ _ wZ _ _ ow
  have eB := ex _ _ wB _ _ ow
  refine ⟨fun θ => ?_, fun t i θ => ?_⟩
  · have c := C.1 θ
    rw [eX, eZ, eB, ← (L _ _).2.1, (L _ 0).1, (L _ 0).1] at c
    exact c
  · have pX : PS (isobaricSupport X₂ w) := fun c m => p₁ c (by rw [isobaricSupport_add₂]; exact Multiset.mem_add.2 (.inl m))
    have pZ : PS (isobaricSupport Z₂ w) := fun c m => p₁ c (by rw [isobaricSupport_add₂]; exact Multiset.mem_add.2 (.inr m))
    have pB := principalSeries_tensor H b₂ uX uZ W pX pZ
    have iB : RamifiedSupportIndependent ((isobaricFamily B₂).fin w) := by
      rw [eB]
      exact ((L _ 0).2.2.2 D).2.2.2 i
    have c := C.2 t (((HgD k₂ B₂ B₂ w 0).2.2.2 pB).1 iB) θ
    rw [eX, eZ, eB, ← (L _ _).2.1, ((L _ 0).2.2.2 D).1, ((L _ 0).2.2.2 D).1, (L _ 0).1, (L _ 0).1] at c
    exact c
end AdmissibleField.TensorProductOfSums
namespace AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open AdmissibleField.In
theorem tensorProduct_over_baseField (H : AdmissibleField.Prerequisites₂) (HgD : In.HgD) (ResL : In.ParameterRestrictionLaws) (Lifts : In.Lifts) (ExRes : In.ExRes) : In.TensorDominanceAbelianParameters := by
  intro k _ _ bk X Z B v uX uZ W aV aC
  have fin : {u | ¬ SphI (X + Z) u}.Finite := sph_ev H.I (X + Z)
  have gal : GalOver k k := ⟨le_rfl, fun g hg x hx => (Gal k).mul_mem ((Gal k).mul_mem hg hx) ((Gal k).inv_mem hg)⟩
  obtain ⟨k₂, _, _, s, σ, ξ, Cy, ok, -, hB, -⟩ := AutomorphicTensorProduct.fl.quad k k (insert v (insert (cv v) fin.toFinset)) ∅ bk.1 inferInstance gal
  have T1 : Tower (ovr (↑(insert v (insert (cv v) fin.toFinset)) : Set (AutomorphicTensorProduct.Pl k))) k k₂ :=
    Tower.step k k k₂ 2 s σ ξ Cy (Tower.refl k) Nat.prime_two ok.1 fun u => by
      by_cases hv : u ∈ insert v (insert (cv v) fin.toFinset)
      · exact .inr (.inl (hB u hv).1)
      · exact (ok.2 u).elim .inl fun c => .inr (.inr ⟨c, disjoint_ovr_singleton_of_notMem (by simpa using hv)⟩)
  have b₂ : Base k₂ := (AutomorphicTensorProduct.towerF _ k k₂ T1).2.2.2.2 bk
  have ad : SolubleTowers.Adm k := (H.twF.2.2.2.2.2.1 k).1 (.inr inferInstance)
  have ad₂ : SolubleTowers.Adm k₂ := (H.twF.2.2.2.2.2.1 k₂).1 (.inr inferInstance)
  have Lf := Lifts k k₂ Cy.le ad ad₂
  obtain ⟨X₂, wX, -, uX', sX⟩ := Lf.1 X
  obtain ⟨Z₂, wZ, -, uZ', sZ⟩ := Lf.1 Z
  obtain ⟨B₂, wB, -, -, -⟩ := Lf.1 B
  have W₂ : IsWeakTensorProduct₂ X₂ Z₂ B₂ := wten_of_weak_base_change Cy.le W wX wZ wB
  obtain ⟨w, e⟩ := AutomorphicTensorProduct.exists_placeUnder_eq Cy.le v
  have sp : ∀ u, Split u ∨ SphI (X₂ + Z₂) u := fun u => by
    by_cases m : und Cy.le u ∈ insert v (insert (cv v) fin.toFinset)
    · exact .inl ((hB _ m).2 u rfl)
    · refine .inr ?_
      have q : SphI (X + Z) (und Cy.le u) := by
        by_contra c
        exact m (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (fin.mem_toFinset.2 c)))
      obtain ⟨a, b⟩ := CMBaseChange.isobaric_spherical_add_iff.1 q
      exact CMBaseChange.isobaric_spherical_add_iff.2 ⟨(sX u a).1, (sZ u b).1⟩
  subst e
  exact TensorProductOfSums.core H HgD ResL Cy.le b₂ (fun A A' b => (ExRes k k₂ Cy.le ad ad₂ A A' b).2) wX wZ wB (uX' uX) (uZ' uZ) W₂ w sp
    (hB _ (Finset.mem_insert_self _ _)).1 (hB _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1 aV aC
end AdmissibleField
end
end
