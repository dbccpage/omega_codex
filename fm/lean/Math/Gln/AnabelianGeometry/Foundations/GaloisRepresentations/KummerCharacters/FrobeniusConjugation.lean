import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.OpenNormalFixingSubgroup
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.EvaluationFrobeniusFixed

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem mem_levelGroup_iff_mem_fixingSubgroup {m b : ℕ} {g : GK K} :
    g ∈ GLa l D m b ↔ g ∈ fixingSubgroup (GK K) ((D.Km m : Set (Cl K)) ∪ {x | x ^ (l ^ b) = 1}) := by
  constructor
  · intro hg
    have h1 : g ∈ (D.Km m).fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone le_sup_left hg
    have h2 : g ∈ (adjRoots (K := K) l b).fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone le_sup_right hg
    rw [IntermediateField.fixingSubgroup, mem_fixingSubgroup_iff] at h1 h2
    rw [mem_fixingSubgroup_iff]
    rintro y (hy | hy)
    · exact h1 y hy
    · exact h2 y (IntermediateField.subset_adjoin K _ hy)
  · intro hg
    rw [mem_fixingSubgroup_iff] at hg
    have h1 : g ∈ (D.Km m).fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup, mem_fixingSubgroup_iff]
      intro y hy
      exact hg y (Or.inl hy)
    have hH : fixingSubgroup (GK K) {x : Cl K | x ^ (l ^ b) = 1} ≤
        (adjRoots (K := K) l b).fixingSubgroup := by
      rw [← IntermediateField.le_iff_le, adjRoots, IntermediateField.adjoin_le_iff]
      intro y hy
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      intro f hf
      exact (mem_fixingSubgroup_iff _).mp hf y hy
    have h2 : g ∈ (adjRoots (K := K) l b).fixingSubgroup := by
      apply hH
      rw [mem_fixingSubgroup_iff]
      intro y hy
      exact hg y (Or.inr hy)
    show g ∈ (D.Km m ⊔ adjRoots (K := K) l b).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_sup]
    exact ⟨h1, h2⟩

theorem conj_mem_levelGroup (hO : OmAx l D) {m b : ℕ} (s : GK K) {g : GK K} (hg : g ∈ GLa l D m b) :
    s * g * s⁻¹ ∈ GLa l D m b := by
  obtain ⟨_, _, _, _, _, _, _, hgal, _, _⟩ := hO
  have : IsGalois K (D.Km m) := (hgal m).2
  have hN := normal_fixingSubgroup_union_rootsOfUnity (D.Km m) (l ^ b)
  rw [mem_levelGroup_iff_mem_fixingSubgroup] at hg ⊢
  exact hN.conj_mem g hg s

theorem inv_conj_mem_levelGroup (hO : OmAx l D) {m b : ℕ} (s : GK K) {g : GK K} (hg : g ∈ GLa l D m b) :
    s⁻¹ * g * s ∈ GLa l D m b := by
  have := conj_mem_levelGroup hO s⁻¹ hg
  rwa [inv_inv] at this

theorem smul_mem_levelField (hO : OmAx l D) {m b : ℕ} (s : GK K) {x : D.Om} (hx : x ∈ LevelCompositumField l D m b) :
    s • x ∈ LevelCompositumField l D m b := by
  have hle : LevelCompositumField l D m b ≤ (LevelCompositumField l D m b).comap (MulSemiringAction.toRingHom (GK K) D.Om s) := by
    apply sup_le
    · intro y hy
      exact (le_sup_left : D.Omm m ≤ LevelCompositumField l D m b) (hO.2.2.2.1 m s y hy)
    · intro y hy
      exact (le_sup_right : rootsField D.Om l b ≤ LevelCompositumField l D m b) (rootsField_smul_mem b s hy)
  exact hle hx

theorem galois_apply_inv_apply (s : GK K) (y : Cl K) : s (s⁻¹ y) = y := by
  rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

theorem mem_act_inv_iff (s : GK K) (u : ValuationSubring (Cl K)) (a : Cl K) :
    a ∈ act s⁻¹ u ↔ s a ∈ u := by
  show (s⁻¹).symm a ∈ u ↔ s a ∈ u
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_symm]

theorem act_act_inv₃ (s : GK K) (u : ValuationSubring (Cl K)) : act s (act s⁻¹ u) = u := by
  ext a
  show s.symm a ∈ act s⁻¹ u ↔ a ∈ u
  rw [mem_act_inv_iff, AlgEquiv.apply_symm_apply]

theorem below_act₄ (g : GK K) (u : ValuationSubring (Cl K)) : below (act g u) = below u := by
  ext a
  show g.symm (algebraMap K (Cl K) a) ∈ u ↔ algebraMap K (Cl K) a ∈ u
  rw [AlgEquiv.commutes]

theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem₈ (u : ValuationSubring (Cl K)) {x : Cl K} (hx : x ∈ u) :
    u.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ u) := by
  by_cases h0 : x = 0
  · simp [h0]
  · have hv : u.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
    simp only [h0, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr hv),
      not_le]

theorem frobenius_conj_act_inv {ph : GK K} {u : ValuationSubring (Cl K)} {n : ℕ} (s : GK K)
    (hF : Fr p ph u n) : Fr p (s⁻¹ * ph * s) (act s⁻¹ u) n := by
  have hap : ∀ a, s ((s⁻¹ * ph * s) a) = ph (s a) := by
    intro a
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, galois_apply_inv_apply]
  refine ⟨hF.1, ?_, ?_⟩
  · intro a
    rw [mem_act_inv_iff, mem_act_inv_iff, hap]
    exact hF.2.1 (s a)
  · intro a ha
    have ha' : s a ∈ u := (mem_act_inv_iff s u a).mp ha
    have hpa : (s⁻¹ * ph * s) a ∈ act s⁻¹ u := by
      rw [mem_act_inv_iff, hap]
      exact (hF.2.1 (s a)).mpr ha'
    have hx : (s⁻¹ * ph * s) a - a ^ (p ^ n) ∈ act s⁻¹ u :=
      sub_mem hpa (pow_mem ha _)
    have hsx : s ((s⁻¹ * ph * s) a - a ^ (p ^ n)) = ph (s a) - (s a) ^ (p ^ n) := by
      rw [map_sub, map_pow, hap]
    have hsxu : ph (s a) - (s a) ^ (p ^ n) ∈ u := by
      rw [← hsx]
      exact (mem_act_inv_iff s u _).mp hx
    have h := hF.2.2 (s a) ha'
    rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₈ _ hsxu, ← hsx] at h
    rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₈ _ hx, mem_act_inv_iff, map_inv₀]
    rcases h with h | h
    · left
      exact (map_eq_zero_iff s s.injective).mp h
    · right
      exact h

end G
end PadicSections
