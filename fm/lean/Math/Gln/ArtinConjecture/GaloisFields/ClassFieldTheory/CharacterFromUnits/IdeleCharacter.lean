import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.GaloisOfHecke
import Gln.Functoriality.SmallRank.LFunctions.Hecke.FunctionalEquation
set_option autoImplicit false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.GaloisCharOfHecke

variable {k : Fld} [NumberField k]

lemma valued_eq_one_of_mem_localUnits {w : HeightOneSpectrum (𝓞 k)} {b : (FinitePlaceCompletion w)ˣ} (hb : b ∈ CompletionUnits w) : Valued.v (b : FinitePlaceCompletion w) = 1 := by
  have := completion_ord_eq_iff.1 (mem_completionUnits_iff_ord.1 hb)
  rw [this, neg_zero, WithZero.exp_zero]

lemma mem_OU_of_valued_eq_one {w : HeightOneSpectrum (𝓞 k)} {b : (FinitePlaceCompletion w)ˣ} (hb : Valued.v (b : FinitePlaceCompletion w) = 1) : b ∈ CompletionUnits w :=
  mem_completionUnits_iff_ord.2 (completion_ord_eq_iff.2 (by rw [hb, neg_zero, WithZero.exp_zero]))

def uo (w : HeightOneSpectrum (𝓞 k)) : CompletionUnits w →* (w.adicCompletionIntegers k)ˣ where
  toFun b := ⟨⟨((b : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w), (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2
      (valued_eq_one_of_mem_localUnits b.2).le⟩,
    ⟨(((b⁻¹ : CompletionUnits w) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w), (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2
      (valued_eq_one_of_mem_localUnits (b⁻¹).2).le⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  map_one' := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

lemma coe_uo (w : HeightOneSpectrum (𝓞 k)) (b : CompletionUnits w) :
    (((uo w b : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : FinitePlaceCompletion w) = ((b : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) :=
  rfl

lemma continuous_uo (w : HeightOneSpectrum (𝓞 k)) : Continuous (uo w) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Continuous.subtype_mk (Units.continuous_val.comp continuous_subtype_val) _
  · exact Continuous.subtype_mk ((Units.continuous_val.comp continuous_inv).comp continuous_subtype_val) _

def evU (w : HeightOneSpectrum (𝓞 k)) : IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k))) →* CompletionUnits w :=
  MonoidHom.codRestrict ((evI w).comp (IdelesUnitOutside₂ ∅).subtype) (CompletionUnits w) fun a =>
    mem_OU_of_valued_eq_one ((mem_idelesUnitOutside₂.1 a.2) w (Set.notMem_empty w))

lemma continuous_evU₃ (w : HeightOneSpectrum (𝓞 k)) : Continuous (evU (k := k) w) :=
  Continuous.subtype_mk ((continuous_ideleComponent₄ w).comp continuous_subtype_val) _

end ArtinGaloisProofs.GaloisCharOfHecke

namespace ArtinGaloisProofs.GaloisCharOfHecke
variable {k : Fld} [NumberField k] {M : Type} [CommGroup M] (S : Finset (HeightOneSpectrum (𝓞 k)))
  (χ : ∀ w : HeightOneSpectrum (𝓞 k), (w.adicCompletionIntegers k)ˣ →* M)

def unitIdeleCharacter : IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k))) →* M := ∏ w ∈ S, ((χ w).comp (uo w)).comp (evU w)

lemma unitIdeleCharacter_apply (a : IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k)))) :
    unitIdeleCharacter S χ a = ∏ w ∈ S, χ w (uo w (evU w a)) := by
  simp [unitIdeleCharacter]

lemma uo_evU_principal_unit (w : HeightOneSpectrum (𝓞 k)) (u : (𝓞 k)ˣ)
    (h : principalIdele₄ k (Units.map (algebraMap (𝓞 k) k).toMonoidHom u) ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k)))) :
    uo w (evU w ⟨_, h⟩) = Units.map (algebraMap (𝓞 k) (w.adicCompletionIntegers k)).toMonoidHom u :=
  Units.ext (Subtype.ext rfl)

variable {S χ}
omit [NumberField k] in
variable (S χ) in
def IsTrivialOnGlobalUnits : Prop :=
  ∀ u : (𝓞 k)ˣ, ∏ w ∈ S, χ w (Units.map (algebraMap (𝓞 k) (w.adicCompletionIntegers k)).toMonoidHom u) = 1

lemma psi0_principal_eq_one (hU : IsTrivialOnGlobalUnits S χ) (y : kˣ) (hy : principalIdele₄ k y ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k)))) :
    unitIdeleCharacter S χ ⟨principalIdele₄ k y, hy⟩ = 1 := by
  obtain ⟨u, rfl⟩ := ClassFieldsTheory.H.mem_integerUnitsSubgroup_iff.2 hy
  rw [unitIdeleCharacter_apply, ← hU u]
  exact Finset.prod_congr rfl fun w _ => congrArg _ (uo_evU_principal_unit w u hy)

lemma unitIdeleCharacter_eq_of_mul_principal_eq (hU : IsTrivialOnGlobalUnits S χ) {y y' : IdeleGroup₄ k} (hy : y ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k))))
    (hy' : y' ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k)))) {t t' : kˣ}
    (e : y * principalIdele₄ k t = y' * principalIdele₄ k t') : unitIdeleCharacter S χ ⟨y, hy⟩ = unitIdeleCharacter S χ ⟨y', hy'⟩ := by
  have h1 : y'⁻¹ * y = principalIdele₄ k (t' * t⁻¹) := by
    rw [map_mul, map_inv]
    calc y'⁻¹ * y = y'⁻¹ * (y * principalIdele₄ k t) * (principalIdele₄ k t)⁻¹ := by group
      _ = y'⁻¹ * (y' * principalIdele₄ k t') * (principalIdele₄ k t)⁻¹ := by rw [e]
      _ = principalIdele₄ k t' * (principalIdele₄ k t)⁻¹ := by group
  have hm : principalIdele₄ k (t' * t⁻¹) ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k))) := h1 ▸ mul_mem (inv_mem hy') hy
  have e2 : (⟨y, hy⟩ : IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k)))) = ⟨y', hy'⟩ * ⟨principalIdele₄ k (t' * t⁻¹), hm⟩ :=
    Subtype.ext (show y = y' * principalIdele₄ k (t' * t⁻¹) by rw [← h1]; group)
  rw [e2, map_mul, psi0_principal_eq_one hU, mul_one]

lemma dec_ex (a : IdeleGroup₄ k) : ∃ y ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k))), ∃ t : kˣ,
    y * principalIdele₄ k t = a ^ (ClassFieldsTheory.H.ZZ k).index := by
  obtain ⟨y, hy, z, ⟨t, rfl⟩, e⟩ := Subgroup.mem_sup.1
    (show a ^ (ClassFieldsTheory.H.ZZ k).index ∈ IdelesUnitOutside₂ ∅ ⊔ (principalIdele₄ k).range from Subgroup.pow_index_mem _ a)
  exact ⟨y, hy, t, e⟩

def muF (a : IdeleGroup₄ k) : M := unitIdeleCharacter S χ ⟨(dec_ex a).choose, (dec_ex a).choose_spec.1⟩

lemma muF_eq_of_mul_principal_eq_pow (hU : IsTrivialOnGlobalUnits S χ) (a : IdeleGroup₄ k) {y : IdeleGroup₄ k} (hy : y ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k)))) (t : kˣ)
    (e : y * principalIdele₄ k t = a ^ (ClassFieldsTheory.H.ZZ k).index) : muF (S := S) (χ := χ) a = unitIdeleCharacter S χ ⟨y, hy⟩ := by
  obtain ⟨-, t', e'⟩ := (dec_ex a).choose_spec
  exact unitIdeleCharacter_eq_of_mul_principal_eq hU _ hy (e'.trans e.symm)

def mu (hU : IsTrivialOnGlobalUnits S χ) :
    IdeleGroup₄ k →* M :=
  MonoidHom.mk' (muF (S := S) (χ := χ)) fun a b => by
    obtain ⟨ya, hya, ta, ea⟩ := dec_ex a
    obtain ⟨yb, hyb, tb, eb⟩ := dec_ex b
    rw [muF_eq_of_mul_principal_eq_pow hU a hya ta ea, muF_eq_of_mul_principal_eq_pow hU b hyb tb eb, muF_eq_of_mul_principal_eq_pow hU (a * b) (mul_mem hya hyb) (ta * tb)
      (by rw [mul_pow, ← ea, ← eb, map_mul]; ac_rfl), ← map_mul]
    rfl

lemma mu_eq (hU : IsTrivialOnGlobalUnits S χ) (a : IdeleGroup₄ k) {y : IdeleGroup₄ k} (hy : y ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k)))) (t : kˣ)
    (e : y * principalIdele₄ k t = a ^ (ClassFieldsTheory.H.ZZ k).index) : mu hU a = unitIdeleCharacter S χ ⟨y, hy⟩ :=
  muF_eq_of_mul_principal_eq_pow hU a hy t e

lemma mu_eq_unitIdeleCharacter_pow (hU : IsTrivialOnGlobalUnits S χ) (a : IdeleGroup₄ k) (ha : a ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k)))) :
    mu hU a = unitIdeleCharacter S χ ⟨a, ha⟩ ^ (ClassFieldsTheory.H.ZZ k).index := by
  rw [mu_eq hU a (pow_mem ha _) 1 (by rw [map_one, mul_one]), ← map_pow]
  rfl

lemma mu_principal (hU : IsTrivialOnGlobalUnits S χ) (u : kˣ) : mu hU (principalIdele₄ k u) = 1 := by
  rw [mu_eq hU _ (one_mem _) (u ^ (ClassFieldsTheory.H.ZZ k).index) (by rw [one_mul, map_pow])]
  exact map_one _

end ArtinGaloisProofs.GaloisCharOfHecke
