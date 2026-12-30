import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.DegreeLattice
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.DegreePoles
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.DegreeRamification

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
open SectionsAndComplements.FunctionField₂ IsLocalRing Module Forms
open scoped IntermediateField

namespace Degree
variable (K k : Type) {F : Type} [Field K] [Field k] [Field F] [Algebra K k] [Algebra k F] [Algebra K F]
  [IsScalarTower K k F] [FiniteDimensional K k]

def poleSpace (t : F) (N : ℕ) : Submodule k F where
  carrier := {f | PolesLE k f t N}
  zero_mem' P _ := by simp
  add_mem' hf hg P hP := P.valuation.map_add_le (hf P hP) (hg P hP)
  smul_mem' c f hf P hP := by
    rw [Algebra.smul_def, map_mul]
    exact mul_le_of_le_one_of_le ((P.valuation_le_one_iff _).2 (hP.mem c)) (hf P hP)

theorem polesLE_of_tower {f t : F} {N : ℕ} (h : PolesLE k f t N) : PolesLE K f t N := fun P hP =>
  h P ⟨hP.ne, fun c => (isIntegral_iff_forall_mem K _).1
    (Algebra.IsIntegral.isIntegral c).algebraMap P hP.mem⟩

theorem finrank_adjoin_le (t : F) [FiniteDimensional k⟮t⟯ F] :
    finrank K⟮t⟯ F ≤ finrank K k * finrank k⟮t⟯ F := by
  let j := IsScalarTower.toAlgHom K k F
  have : FiniteDimensional K j.fieldRange := j.toLinearMap.finiteDimensional_range
  let E := IntermediateField.adjoin K⟮t⟯ (j.fieldRange : Set F)
  have hle : k⟮t⟯ ≤ E.toSubfield.toIntermediateField fun c => IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩ :=
    IntermediateField.adjoin_simple_le_iff.2 (E.algebraMap_mem (IntermediateField.AdjoinSimple.gen K t))
  rw [← finrank_mul_finrank K⟮t⟯ E F]
  refine Nat.mul_le_mul (le_trans ?_ j.toLinearMap.finrank_range_le)
    (IntermediateField.finrank_le_of_le_left hle)
  exact Cardinal.toNat_le_toNat (IntermediateField.adjoin_rank_le_of_isAlgebraic_right _ j.fieldRange)
    (rank_lt_aleph0 K j.fieldRange)

theorem exists_finrank_le (hbound : ResidueBoundStep) {p : ℕ} [hp : Fact p.Prime] [Algebra ℚ_[p] F]
    {v : ValuationSubring F} {t : v} (hv : ∀ w, IsGauss p t.1 w ↔ w = v) (ht : Transcendental ℚ_[p] t.1)
    [FiniteDimensional ℚ_[p]⟮t.1⟯ F] {g d : ℕ} (hg : g ≤ residueGenus v)
    (hd : finrank (primeClosure (ResidueField v))⟮residue v t⟯ (ResidueField v) = d) :
    ∃ c N B : ℕ, c * d ≤ finrank ℚ_[p]⟮t.1⟯ F ∧ 0 < N ∧ N * d + 1 = g + B ∧
      ∀ V : Submodule ℚ_[p] F, (∀ f ∈ V, PolesLE ℚ_[p] f t.1 N) → finrank ℚ_[p] V ≤ c * B := by
  have h := (hv v).2 rfl
  have := charP_residueField h
  obtain ⟨hfin, abs, π, e, r, hc, habs, he, hπ, hκ, hle⟩ := fundamental_inequality h
  obtain ⟨N, hN, hN0⟩ :=
    ((hbound p _ _ g (not_isIntegral_residue h) hfin hg).and (Filter.eventually_gt_atTop 0)).exists
  rw [hd] at hN hle
  have hgN := hN 1 0 1 Fin.elim0 one_pos one_ne_zero linearIndependent_empty_type fun i => i.elim0
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_of_le (zero_add g ▸ hgN)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by simp [h, hp.out.ne_one] at he
  obtain ⟨u, hu, hu0⟩ : ∃ u : v, u.1 = (p : ℚ_[p])⁻¹ • π ^ e ∧ residue v u ≠ 0 := by
    have h1 : abs ((p : ℚ_[p])⁻¹ • π ^ e) = 1 := by
      rw [Algebra.smul_def, map_mul, hc, map_pow, he]
      simp [hp.out.ne_zero]
    refine ⟨⟨_, (habs _).2 h1.le⟩, rfl, ?_⟩
    rw [Ne, residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff, v.mem_nonunits_iff_or, habs _⁻¹,
      map_inv₀, ← abs.eq_zero, h1]
    simp
  refine ⟨e * r, N, B, hle, hN0, hB, fun V hV => ?_⟩
  rw [mul_assoc]
  refine finrank_le_of_graded hc habs he hπ V fun j =>
    exists_generators hκ (fun a : {a : v // π ^ j * a ∈ V} => residue v a.1) fun n f hf => ?_
  suffices n + g ≤ N * d + 1 by omega
  refine hN e n (residue v u ^ j) _ he0 (pow_ne_zero j hu0) hf fun i => ?_
  rw [Function.comp_apply, ← map_pow, ← map_pow, ← map_mul]
  refine polesLE_residue hv ht ?_
  have hpow : (u ^ j * (f i).1 ^ e : v).1 = (p : ℚ_[p])⁻¹ ^ j • (π ^ j * (f i).1) ^ e := by
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hu, Algebra.smul_def, map_pow]
    ring
  rw [hpow]
  refine (poleSpace ℚ_[p] t.1 (e * N)).smul_mem _ fun P hP => ?_
  rw [map_pow, pow_mul']
  exact pow_le_pow_left' (hV _ (f i).2 P hP) e

end Degree

open Degree in
theorem degreeStep_of (hRiemann : RiemannStep) (hbound : ResidueBoundStep) : DegreeStep := by
  intro p _ X _ _ v t ht _ hv hgenus
  generalize hd : finrank (primeClosure (ResidueField v))⟮residue v t⟯ (ResidueField v) = d
  rcases (finrank X.k⟮t.1⟯ X.F).eq_zero_or_pos with h0 | h0
  · omega
  have := finite_of_finrank_pos h0
  obtain ⟨g, -, -, hg, -⟩ := hRiemann p X t.1 0 ht
  have hg2 : 2 ≤ g := by exact_mod_cast hg ▸ X.two_le_genus
  obtain ⟨c, N, B, hc, hN, hB, hV⟩ := exists_finrank_le hbound hv
    (ht.restrictScalars (algebraMap ℚ_[p] X.k).injective) (hg ▸ hgenus) hd
  obtain ⟨g', n, f, hg', hf, hpoles, hn⟩ := hRiemann p X t.1 N ht
  obtain rfl : g = g' := Nat.cast_injective (hg.symm.trans hg')
  have hspan : Submodule.span X.k (Set.range f) ≤ poleSpace X.k t.1 N :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hpoles)
  have hdim : finrank ℚ_[p] (Submodule.span X.k (Set.range f)) ≤ c * B :=
    hV (.restrictScalars ℚ_[p] (.span X.k (Set.range f))) fun a ha => polesLE_of_tower _ X.k (hspan ha)
  rw [← finrank_mul_finrank ℚ_[p] X.k, finrank_span_eq_card hf, Fintype.card_fin] at hdim
  replace hc := hc.trans (finrank_adjoin_le ℚ_[p] X.k t.1)
  have hm : 0 < finrank ℚ_[p] X.k := finrank_pos
  generalize finrank ℚ_[p] X.k = m at hm hc hdim
  generalize finrank X.k⟮t.1⟯ X.F = n₀ at hc hn
  have hcg : c * g + m ≤ m * g + c := by
    linarith [Nat.mul_le_mul_left m hn, Nat.mul_le_mul_left N hc, Nat.mul_le_mul_left c hB.ge]
  have hcm : c ≤ m := by clear * - hcg hg2; nlinarith
  have hnB : n ≤ B := Nat.le_of_mul_le_mul_left (hdim.trans (Nat.mul_le_mul_right B hcm)) hm
  exact Nat.le_of_mul_le_mul_left (by omega) hN

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
