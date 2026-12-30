import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Polynomial Module
section
variable {K E : Type} [Field K] [Field E] [Algebra K E] (p : ℕ) [hp : Fact p.Prime] [CharP K p] [CharP E p] {n : ℕ}
omit [CharP K p] in
theorem sum_smul_pow_char_pow (r : Fin n → K) (u : Fin n → E) (m : ℕ) : (∑ i, r i • u i) ^ p ^ m = ∑ i, r i ^ p ^ m • u i ^ p ^ m := by
  rw [sum_pow_char_pow]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow]
omit [CharP K p] in
theorem top_le_span_basis_pow_char_pow (β u : Basis (Fin n) K E) (b : Fin n → E) (hb : ∀ j, β j = b j ^ p) (m : ℕ) : ⊤ ≤ Submodule.span K (Set.range fun j => u j ^ p ^ m) := by
  induction m with
  | zero => simp [u.span_eq]
  | succ m ih =>
    intro z _
    rw [← β.sum_repr z]
    refine sum_mem fun j _ => Submodule.smul_mem _ _ ?_
    obtain ⟨s, e⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (ih (Submodule.mem_top (x := b j)))
    have := sum_smul_pow_char_pow p s (fun i => u i ^ p ^ m) 1
    rw [pow_one, e] at this
    rw [hb, this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp only [← pow_mul, ← pow_succ]⟩)
theorem exists_monic_coeff_eq_pow_char_pow (β : Basis (Fin n) K E) (b : Fin n → E) (hb : ∀ j, β j = b j ^ p) (a : E) (h : ∀ m, ∃ c : E, a = c ^ p ^ m) :
    ∃ f : K[X], f.Monic ∧ aeval a f = 0 ∧ ∀ i m, ∃ d : K, f.coeff i = d ^ p ^ m := by
  have := Module.Finite.of_basis β
  have : ExpChar K p := .prime hp.out
  refine ⟨(Algebra.lmul K E a).charpoly, LinearMap.charpoly_monic _, Algebra.lmul_injective (R := K) ?_, fun i m => ?_⟩
  · rw [← aeval_algHom_apply, LinearMap.aeval_self_charpoly, map_zero]
  obtain ⟨c, rfl⟩ := h m
  let U := basisOfTopLeSpanOfCardEqFinrank _ (top_le_span_basis_pow_char_pow p β β b hb m) (by rw [finrank_eq_card_basis β])
  have eU : ∀ j, U j = β j ^ p ^ m := fun j => by simp [U]
  have : Algebra.leftMulMatrix U (c ^ p ^ m) = (Algebra.leftMulMatrix β c).map (iterateFrobenius K p m) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, eU, ← mul_pow, ← β.sum_repr (c * β j), sum_smul_pow_char_pow]
    simp only [← eU]
    rw [U.repr_sum_self, β.sum_repr, iterateFrobenius_def]
  rw [← LinearMap.charpoly_toMatrix _ U, ← Algebra.leftMulMatrix_apply, this, Matrix.charpoly_map, coeff_map, iterateFrobenius_def]
  exact ⟨_, rfl⟩
end
section
open ProPGrothendieck.CurveTowers.M ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F k κ : Type} [Field F] [Algebra (Qb p) F] [Field k] [Field κ] [Algebra (unitBallValuationSubring₂ p) k] [Algebra (unitBallValuationSubring₂ p) κ] {v : AbsoluteValue F ℝ} {Γ : Subalgebra (unitBallValuationSubring₂ p) (F × κ)}
theorem sum_prod_mk_mem {ι : Type} (s : Finset ι) (f : ι → F) (g : ι → κ) (h : ∀ i ∈ s, (f i, g i) ∈ Γ) : (∑ i ∈ s, f i, ∑ i ∈ s, g i) ∈ Γ := by
  convert sum_mem h using 1
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
variable (S : cmS k v Γ)
include S
theorem exists_residue_subfield (L : Subfield F) : ∃ R : Subfield κ, ∀ b, b ∈ R ↔ ∃ a ∈ L, (a, b) ∈ Γ := by
  refine ⟨{ (Γ.toSubring ⊓ L.toSubring.comap (.fst _ _)).map (.snd _ _) with
    inv_mem' := by
      rintro _ ⟨⟨a, b⟩, h, rfl⟩
      by_cases o : b = 0
      · exact ⟨0, ⟨Γ.zero_mem, L.zero_mem⟩, by simp [o]⟩
      · exact ⟨_, ⟨cm_inv S h.1 o, inv_mem (show a ∈ L from h.2)⟩, rfl⟩ }, fun b => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨a, b⟩, h, rfl⟩; exact ⟨a, h.2, h.1⟩
  · rintro ⟨a, m, h⟩; exact ⟨(a, b), ⟨h, m⟩, rfl⟩
theorem exists_val_sub_algebraMap_lt_one_of_orthonormal [Algebra k κ] [IsScalarTower (unitBallValuationSubring₂ p) k κ] [IsAlgClosed k] [CharP κ p] {L : IntermediateField (Qb p) F} (E : IntermediateField L F) {n : ℕ} (b : Fin n → E) (β : Basis (Fin n) L E)
    (vb : ∀ j, v (b j) ≤ 1) (hb : ∀ j, β j = b j ^ p) (bd : ∀ (a : E) j, v (β.repr a j) ≤ v a)
    (c3 : ∀ a, v a ≤ 1 → (∀ n, ∃ b ∈ L, v (a - b ^ p ^ n) < 1) → ∃ c, v (a - algebraMap (Qb p) F c) < 1) (a : F) (va : v a ≤ 1) (h : ∀ n, ∃ b ∈ E, v (a - b ^ p ^ n) < 1) :
    ∃ c, v (a - algebraMap (Qb p) F c) < 1 := by
  obtain ⟨R0, h0⟩ := exists_residue_subfield S L.toSubfield
  obtain ⟨R1, h1⟩ := exists_residue_subfield S E.toSubfield
  have le : R0 ≤ R1 := fun b m => let ⟨a, x, y⟩ := (h0 b).1 m; (h1 b).2 ⟨a, E.algebraMap_mem ⟨a, x⟩, y⟩
  let _ : Algebra R0 R1 := (Subfield.inclusion le).toAlgebra
  have : CharP R0 p := R0.subtype.charP R0.subtype.injective p
  have : CharP R1 p := R1.subtype.charP R1.subtype.injective p
  have sd : ∀ (r : R0) (y : R1), (r • y : R1).1 = r.1 * y.1 := fun r y => rfl
  choose b' hb' using fun j => S.ex (vb j)
  let B : Fin n → R1 := fun j => ⟨b' j, (h1 _).2 ⟨_, (b j).2, hb' j⟩⟩
  have key : ∀ (G : Fin n → L) (g : Fin n → R0), (∀ i, ((G i).1, (g i).1) ∈ Γ) → ((∑ i, G i • β i : E).1, (∑ i, g i • B i ^ p : R1).1) ∈ Γ := fun G g m => by
    rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
    refine sum_prod_mk_mem _ _ _ fun i _ => ?_
    rw [hb]
    exact cm_mul (m i) (pow_mem_reductionGraph (hb' i) p)
  have li : LinearIndependent R0 fun j => B j ^ p := Fintype.linearIndependent_iff.2 fun g e i => by
    choose G G1 G2 using fun i => (h0 _).1 (g i).2
    have := key (fun i => ⟨G i, G1 i⟩) g G2
    rw [e] at this
    have l := (bd (∑ i, (⟨G i, G1 i⟩ : L) • β i) i).trans_lt ((S.z this).1 rfl)
    rw [β.repr_sum_self] at l
    exact Subtype.ext ((S.z (G2 i)).2 l)
  have sp : ⊤ ≤ Submodule.span R0 (Set.range fun j => B j ^ p) := fun y _ => by
    obtain ⟨z, m, o⟩ := (h1 _).1 y.2
    choose g hg using fun j => S.ex ((bd ⟨z, m⟩ j).trans (S.le o))
    have := key (β.repr ⟨z, m⟩) (fun j => ⟨g j, (h0 _).2 ⟨_, (β.repr ⟨z, m⟩ j).2, hg j⟩⟩) hg
    rw [β.sum_repr] at this
    rw [show y = _ from Subtype.ext ((cm_eq S o this).2 (by simp))]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨a', o⟩ := S.ex va
  have rt : ∀ m, ∃ c ∈ R1, a' = c ^ p ^ m := fun m => by
    obtain ⟨y, y1, y2⟩ := h m
    obtain ⟨y', o'⟩ := S.ex (et_le1 (pow_ne_zero m hp.out.ne_zero) (et_int S.hv y2 va))
    exact ⟨y', (h1 _).2 ⟨y, y1, o'⟩, (cm_eq S o (pow_mem_reductionGraph o' _)).2 y2⟩
  have am : a' ∈ R1 := by obtain ⟨c, m, e⟩ := rt 0; simpa [e] using m
  obtain ⟨f, f1, f2, f3⟩ := exists_monic_coeff_eq_pow_char_pow p (Basis.mk li sp) B (fun j => by simp) ⟨a', am⟩ fun m => (rt m).elim fun c x => ⟨⟨c, x.1⟩, Subtype.ext x.2⟩
  have cf : ∀ i, (f.coeff i).1 ∈ (algebraMap k κ).range := fun i => by
    obtain ⟨e, e1, e2⟩ := (h0 _).1 (f.coeff i).2
    obtain ⟨c, hc⟩ := c3 e (S.le e2) fun m => by
      obtain ⟨d, q⟩ := f3 i m
      obtain ⟨z, z1, z2⟩ := (h0 _).1 d.2
      exact ⟨z, z1, (cm_eq S e2 (pow_mem_reductionGraph z2 _)).1 (congrArg Subtype.val q)⟩
    have c1 : ‖c‖ ≤ 1 := S.hc c ▸ et_int S.hv hc (S.le e2)
    exact ⟨algebraMap _ k (⟨c, mem_unitBallValuationSubring_iff.2 c1⟩ : unitBallValuationSubring₂ p), (IsScalarTower.algebraMap_apply _ _ _ _).symm.trans ((cm_eq S e2 (cm_c ⟨c, mem_unitBallValuationSubring_iff.2 c1⟩)).2 hc).symm⟩
  obtain ⟨q, q1, -, q2⟩ := lifts_and_natDegree_eq_and_monic (p := f.map R0.subtype) ((lifts_iff_coeff_lifts _).2 fun i => by rw [coeff_map]; exact cf i) (f1.map _)
  have int : IsIntegral k a' := ⟨q, q2, by
    rw [← eval_map, q1, eval_map]
    have := congrArg R1.subtype f2
    rwa [aeval_def, hom_eval₂, map_zero] at this⟩
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one k a' (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible int))
  obtain ⟨c, rfl⟩ := S.rs c
  exact ⟨c, (cm_eq S o (cm_c c)).1 (e.symm.trans (IsScalarTower.algebraMap_apply _ _ _ c).symm)⟩
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
