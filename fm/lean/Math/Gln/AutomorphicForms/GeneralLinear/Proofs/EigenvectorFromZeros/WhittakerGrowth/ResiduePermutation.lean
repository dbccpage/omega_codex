import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.ColumnShift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.WhittakerLevelInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

open GeneralLinearForms.Proofs₂.UnitEntryDecomposition GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation

noncomputable def I (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (i : ℕ) (F : G k (J + 1) → ℂ) (g : G k (J + 1)) (c : Fin J → 𝓞 k ⧸ u.asIdeal) : ℂ :=
  hecke u (blockScalarDiagonal i ϖ) (fun y : G k J => F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J (lf u c)) * uh y)) 1

theorem mirabolicHecke_eq_finsum (hc : St_cmp) (ϖ : (u.adicCompletion k)ˣ) (i : ℕ) (F : G k (J + 1) → ℂ) (g : G k (J + 1)) :
    IwahoriHeckeOperator₇ u ϖ i F g = ∑ᶠ c, I u ϖ i F g c := by
  unfold IwahoriHeckeOperator₇ I hecke
  refine finsum_congr fun c => finsum_mem_congr rfl fun h _ => ?_
  rw [one_mul]
  show _ = F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J (lf u c)) * uh (finitePlaceEmbedding u h.out))
  rw [adelicBlockEmbed_localEmbed hc, map_mul, mul_assoc]

def Rel (M' : (Ad k)ˣ) (κ : GL (Fin (J + 1)) (u.adicCompletion k)) (c c' : Fin J → 𝓞 k ⧸ u.asIdeal) : Prop :=
  ∃ (c₂ : Fin J → u.adicCompletion k) (d : u.adicCompletion k), (∀ i, ‖c₂ i‖ ≤ 1) ∧ ‖d - 1‖ ≤ ‖pv u M'.val‖ ∧
    d = (κ * RankinSelbergDefinitions.col J (lf u c)).val (Fin.last J) (Fin.last J) ∧ (∀ i, c₂ i * d = (κ * RankinSelbergDefinitions.col J (lf u c)).val i.castSucc (Fin.last J)) ∧
    ∀ i, ‖c₂ i - lf u c' i‖ < 1

theorem step (K : AdelicBasicFacts) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {i : ℕ} (hi : i ≤ J) {M' : (Ad k)ˣ} (hε : ‖pv u M'.val‖ < 1)
    {F : G k (J + 1) → ℂ} (hF : K1F u M' F) {κ : GL (Fin (J + 1)) (u.adicCompletion k)} (hκ : K1 u M' κ) (c : Fin J → 𝓞 k ⧸ u.asIdeal) :
    ∃ c' : Fin J → 𝓞 k ⧸ u.asIdeal, (∀ g, (∑ᶠ h ∈ MulAction.orbit (KO u J) ((blockScalarDiagonal i ϖ : GL (Fin J) _) : _ ⧸ KO u J),
      F (g * finitePlaceEmbedding u κ * finitePlaceEmbedding u (RankinSelbergDefinitions.col J (lf u c) * up J.le_succ h.out))) = I u ϖ i F g c') ∧ Rel M' κ c c' := by
  have hb := K.bas
  have hc := K.cmp
  have hm := K.mat
  obtain ⟨c₂, A, d, h1, hA, h3, h4, h5, h6⟩ := key hb hc hm hε hF hκ (norm_residueLift_le_one hb c)
  choose c' hc' using fun i => res_ex hb K.sa (c₂ i) (h1 i)
  refine ⟨c', fun g => ?_, c₂, d, h1, h3, h4, h5, hc'⟩
  have hpos : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  have hAk := ((hc k J).ko u _).1 hA
  have hφ : ∀ x ∈ KO u J, ∀ y : G k J, F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J (lf u c')) * uh (y * finitePlaceEmbedding u x)) = F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J (lf u c')) * uh y) := by
    intro x hx y
    rw [map_mul, adelicBlockEmbed_localEmbed hc, ← mul_assoc, fix_up hm hF hx]
  have h7 := (K.hcm k J u ϖ i (fun y : G k J => F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J (lf u c')) * uh y)) hϖ hi hφ).1 A hA 1
  rw [one_mul] at h7
  unfold I
  rw [← h7]
  unfold hecke
  refine finsum_mem_congr rfl fun h hh => ?_
  obtain ⟨o1, o2⟩ := orb hb hc K.q1 hϖ i hh
  rw [h6 _ o1, shift hb hm hF hpos (c' := lf u c') (fun i => disc hb hϖ (hc' i)) (by
    rw [_root_.mul_inv_rev, Units.val_mul]
    exact bd_mul_l hb (inv_nonneg.2 hpos.le) o2 fun a b => (hAk a b).2), ← map_mul (finitePlaceEmbedding u)]
  show _ = F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J (lf u c')) * uh (finitePlaceEmbedding u (A * h.out)))
  rw [adelicBlockEmbed_localEmbed hc, map_mul, mul_assoc]

theorem col_last {R : Type} [CommRing R] (x : Fin J → R) : (∀ i : Fin J, (RankinSelbergDefinitions.col J x : GL (Fin (J + 1)) R).val i.castSucc (Fin.last J) = x i) ∧
    (RankinSelbergDefinitions.col J x : GL (Fin (J + 1)) R).val (Fin.last J) (Fin.last J) = 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, if_neg (Fin.castSucc_lt_last i).ne, dif_pos ⟨i.2, rfl⟩, zero_add]; rfl
  · rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, if_pos rfl, dif_neg (by simp), add_zero]

theorem norm_add_le_of_le₇ (hb : St_bas) {η : ℝ} {x y : u.adicCompletion k} (hx : ‖x‖ ≤ η) (hy : ‖y‖ ≤ η) : ‖x + y‖ ≤ η :=
  ((((hb k).nrm u x).2.2 y).2).trans (max_le hx hy)

theorem norm_sub_le_of_le₄ (hb : St_bas) {η : ℝ} {x y : u.adicCompletion k} (hx : ‖x‖ ≤ η) (hy : ‖y‖ ≤ η) : ‖x - y‖ ≤ η := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le₇ hb hx (by rwa [norm_neg])

theorem rel_inj (hb : St_bas) (hc : St_cmp) (hq : NumberFieldPlaces.St_q1) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {M' : (Ad k)ˣ} (hε : ‖pv u M'.val‖ < 1)
    {κ : GL (Fin (J + 1)) (u.adicCompletion k)} (hκ : K1 u M' κ) {c₁ c₂ c' : Fin J → 𝓞 k ⧸ u.asIdeal} (r1 : Rel M' κ c₁ c') (r2 : Rel M' κ c₂ c') : c₁ = c₂ := by
  obtain ⟨x₁, d₁, a1, a2, a3, a4, a5⟩ := r1
  obtain ⟨x₂, d₂, b1, b2, b3, b4, b5⟩ := r2
  have hη := disc hb hϖ hε
  have hlt := pi_lt hb hq hϖ
  set w₁ : Fin (J + 1) → u.adicCompletion k := fun b => (RankinSelbergDefinitions.col J (lf u c₁) : GL (Fin (J + 1)) _).val b (Fin.last J) with hw1
  set w₂ : Fin (J + 1) → u.adicCompletion k := fun b => (RankinSelbergDefinitions.col J (lf u c₂) : GL (Fin (J + 1)) _).val b (Fin.last J) with hw2
  have m1 : ∀ a, (κ * RankinSelbergDefinitions.col J (lf u c₁)).val a (Fin.last J) = (κ.val *ᵥ w₁) a := fun a => by rw [Units.val_mul, Matrix.mul_apply]; rfl
  have m2 : ∀ a, (κ * RankinSelbergDefinitions.col J (lf u c₂)).val a (Fin.last J) = (κ.val *ᵥ w₂) a := fun a => by rw [Units.val_mul, Matrix.mul_apply]; rfl
  have hdd : ‖d₁ - d₂‖ ≤ ‖ϖ.val‖ := by
    have : d₁ - d₂ = (d₁ - 1) - (d₂ - 1) := by ring
    rw [this]; exact norm_sub_le_of_le₄ hb (a2.trans hη) (b2.trans hη)
  have hz : ∀ a, ‖(κ.val *ᵥ (w₁ - w₂)) a‖ ≤ ‖ϖ.val‖ := by
    intro a
    rw [Matrix.mulVec_sub, Pi.sub_apply, ← m1, ← m2]
    induction a using Fin.lastCases with
    | last => rw [← a3, ← b3]; exact hdd
    | cast i =>
      rw [← a4, ← b4]
      have e : x₁ i * d₁ - x₂ i * d₂ = (x₁ i - x₂ i) * d₁ + x₂ i * (d₁ - d₂) := by ring
      rw [e]
      refine norm_add_le_of_le₇ hb ?_ ?_
      · rw [norm_mul, norm_d hb hε a2, mul_one]
        have : x₁ i - x₂ i = (x₁ i - lf u c' i) - (x₂ i - lf u c' i) := by ring
        rw [this]; exact norm_sub_le_of_le₄ hb (disc hb hϖ (a5 i)) (disc hb hϖ (b5 i))
      · rw [norm_mul]
        exact (mul_le_mul (b1 i) hdd (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hk := (k1_iff hc M' κ).1 hκ
  have hw := bd_vec hb zero_le_one (norm_nonneg _) hk.2.1 hz
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec, one_mul] at hw
  funext i
  apply res_inj hb
  have := hw i.castSucc
  rw [Pi.sub_apply, hw1, hw2] at this
  simp only [(col_last _).1] at this
  exact lt_of_le_of_lt this hlt

end GeneralLinearForms.Proofs₂.WhittakerLevelInvariance
