import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms.Values
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.LocalZetaFunction (TA)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.IwahoriForms (NormalizedWhittakerSequence IwahoriHeckeOperator₇)
open GeneralLinearForms.EigenvectorFromZeros (K1F nt)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k} {L : Loc F v}

theorem esymm_zero_of_lt {β : Multiset ℂ} {i : ℕ} (h : β.card < i) : β.esymm i = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty i h]; rfl

theorem coeffs {n : ℕ} {β : Multiset ℂ} {s : ℂ} {f : Finset (Fin n) → ℂ} (h : ∀ X, eulerFactorPolynomial β X * s = ∑ H, (-X) ^ H.card * f H) (i : ℕ) :
    β.esymm i * s = ∑ H ∈ Finset.powersetCard i Finset.univ, f H := by
  have e : ∑ r ∈ Finset.range (β.card + 1), Polynomial.monomial r (β.esymm r * s) = ∑ H : Finset (Fin n), Polynomial.monomial H.card (f H) := by
    refine Polynomial.funext fun X => ?_
    have := h (-X)
    rw [CompleteHomogeneousBounds.eul_sum, Finset.sum_mul] at this
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    convert this using 2 with r _ H
    · rw [mul_right_comm ((-1) ^ r), ← mul_pow]; simp only [mul_neg, neg_mul, one_mul, neg_neg]; ring
    · rw [neg_neg, mul_comm]
  have := congrArg (Polynomial.coeff · i) e
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range] at this
  rw [Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter, ← this]
  split_ifs with c
  · rfl
  · rw [esymm_zero_of_lt (by omega), zero_mul]

theorem S_snoc (l : ℕ) (φ : G k (m + 1) → ℂ) (y) (x : Fin m → ℤ) : L.S l φ y (Fin.snoc x 0) = NormalizedWhittakerSequence v L.c L.ϖ φ y x := by
  rw [Loc.S, ite_eq_left (Or.inr (Fin.snoc_last ..)), NormalizedWhittakerSequence, RadiusFactorisation.twoRho_snoc_zero, mul_comm,
    NewformTheorem.blockEmbedding_succ_diagonal_eq_diagonal (s_EigenvectorFromZeros_adelicBasicFactsHold.mat _ _)]
  congr 5
  funext i
  refine Fin.lastCases (by simp) (fun i => ?_) i
  simp

theorem S_zero (l : ℕ) (φ : G k (m + 1) → ℂ) (y) : L.S l φ y 0 = co L.c 0 φ y := by
  have : (dg fun _ : Fin (m + 1) => (1 : (kv v)ˣ)) = 1 := Units.ext (by simp [dg])
  simp [Loc.S, twoRhoPairing, this]

theorem snoc_nonneg {x : Fin m → ℤ} (h : 0 ≤ x) : 0 ≤ (Fin.snoc x 0 : Fin (m + 1) → ℤ) := fun i =>
  Fin.lastCases (by simp) (fun i => by simpa using h i) i

theorem snoc_anti {x : Fin m → ℤ} (h : Antitone x) (h0 : 0 ≤ x) : Antitone (Fin.snoc x 0 : Fin (m + 1) → ℤ) := fun a b hab => by
  induction b using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact snoc_nonneg h0 a
  | cast b =>
    induction a using Fin.lastCases with
    | last => exact absurd hab (Fin.castSucc_lt_last b).not_ge
    | cast a => simpa using h (Fin.castSucc_le_castSucc_iff.1 hab)

theorem eq_zero {φ : G k (m + 1) → ℂ} {M} (hφ : F.V φ) (hK : K1F v M φ)
    (h : ∀ y x, gv v y = 1 → Antitone x → 0 ≤ x → NormalizedWhittakerSequence v L.c L.ϖ φ y x = 0) : φ = 0 := by
  obtain rfl | ⟨c, -⟩ := hφ
  · rfl
  obtain ⟨y, x, hy, ne⟩ := s_EigenvectorFromZeros_St_gNz k v m L.c L.ϖ M φ L.un.1 L.unif c hK
  refine absurd ?_ ne
  by_cases a : Antitone x ∧ 0 ≤ x
  · exact h y x hy a.1 a.2
  · exact (shintani_recursion_mirabolic k v m L.c L.ϖ φ y L.un L.unif c.cont (fun γ g _ => c.inv γ g) hK.1 hy).1 x a

theorem modulus (B : L.Base) (l : ℕ) : ∃ M : (Ad k)ˣ, pv v M.val = L.ϖ.val ^ l := by
  obtain ⟨M, -, h⟩ := s_LocalZetaFunction_modulusWithGivenComponent k v (L.ϖ.val ^ l) (pow_ne_zero _ L.ϖ.ne_zero)
    (by rw [B.pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ B.q1.le))
  exact ⟨M, h⟩

theorem co_sum (B : L.Base) {ι : Type} (s : Finset ι) (c : ι → ℂ) (φ : ι → G k (m + 1) → ℂ) (h : ∀ i, F.V (φ i)) (g) :
    F.V (∑ i ∈ s, c i • φ i) ∧ co L.c 0 (∑ i ∈ s, c i • φ i) g = ∑ i ∈ s, c i * co L.c 0 (φ i) g := by
  obtain ⟨U, -, hU⟩ := B.sub
  obtain ⟨W, hW⟩ := B.existsWhittakerLinearMap L.c
  have V := (hU _).1 (U.sum_mem fun i (_ : i ∈ s) => U.smul_mem (c i) ((hU _).2 (h i)))
  refine ⟨V, ?_⟩
  rw [← hW _ V, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hW _ (h i)]; rfl

theorem co_sub (B : L.Base) (c : ℂ) {φ ψ : G k (m + 1) → ℂ} (h : F.V φ) (h' : F.V ψ) :
    F.V (φ - c • ψ) ∧ ∀ g, co L.c 0 (φ - c • ψ) g = co L.c 0 φ g - c * co L.c 0 ψ g := by
  obtain ⟨U, -, hU⟩ := B.sub
  obtain ⟨W, hW⟩ := B.existsWhittakerLinearMap L.c
  have V := (hU _).1 (U.sub_mem ((hU _).2 h) (U.smul_mem c ((hU _).2 h')))
  refine ⟨V, fun g => ?_⟩
  rw [← hW _ V, map_sub, map_smul, hW _ h, hW _ h']; rfl

theorem box (B : L.Base) (O : L.Ops) (T : L.TamagawaFormula) (D : L.Deg) (a0 : 0 ≤ L.a) (hb : St_box) {j : ℕ} {φ} (hφ : F.V φ) (fx : Fix v (L.a.toNat + j) φ)
    {y} (hy : gv v y = 1) : ((∀ x : Fin (m + 1) → ℤ, 0 ≤ x → (∀ i, x i ≤ j) → L.S (L.a.toNat + j) φ y x = 0) → ∀ x, 0 ≤ x → L.S (L.a.toNat + j) φ y x = 0) ∧
      (j = 0 → ∀ x, 0 ≤ x → L.S (L.a.toNat + j) φ y x = L.S (L.a.toNat + j) φ y 0 * schur L.β x) := by
  obtain ⟨p1, -, p3⟩ := O.poly (L.a.toNat + j) φ hφ
  have V := fun r => ((B.local_span_stable φ hφ).2 _ (p1 r).1).1
  refine hb m j L.β _ (fun i x => ((L.vol (L.a.toNat + j))⁻¹ * (√(q v) : ℂ) ^ ((m + 2) * i.val)) *
    L.S (L.a.toNat + j) (TA v L.μ L.β (L.LevelIndicator₂ (L.a.toNat + j)) i.val φ) y x) L.roots.1 (fun x hx => ⟨((T _ φ 0 hφ fx).2 y x hy).1 hx, fun i => ?_⟩) fun x X hx h0 => ?_
  · rw [((T _ _ 0 (V _) (p1 _).2).2 y x hy).1 hx, mul_zero]
  · rw [((T _ φ X hφ fx).2 y x hy).2 hx h0, p3 j fun r hr => (D _).1 φ hφ fx r (by push_cast; omega)]
    refine Finset.sum_congr rfl fun H _ => congrArg _ ?_
    simp only [smul_smul, Loc.S]
    rw [(co_sum B _ _ _ (fun i : ℕ => V i) _).2, Finset.sum_range]
    split_ifs
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    · simp

theorem vanish (B : L.Base) (O : L.Ops) (T : L.TamagawaFormula) (D : L.Deg) (a0 : 0 ≤ L.a) (hb : St_box) (j : ℕ) (φ) (hφ : F.V φ) (fx : Fix v (L.a.toNat + j) φ)
    (h : ∀ y (x : Fin m → ℤ), gv v y = 1 → Antitone x → 0 ≤ x → (∀ i, x i ≤ j) → NormalizedWhittakerSequence v L.c L.ϖ φ y x = 0) : φ = 0 := by
  obtain ⟨M, hM⟩ := modulus B (L.a.toNat + j)
  refine eq_zero (L := L) hφ ((B.fix_lev _ φ fx).2.2 M (by rw [hM])) fun y x hy _ h0 => ?_
  rw [← S_snoc (L.a.toNat + j)]
  refine (box B O T D a0 hb hφ fx hy).1 (fun z z0 zj => ?_) _ (snoc_nonneg h0)
  by_cases za : Antitone z
  · by_cases zl : z (Fin.last m) = 0
    · rw [← Fin.snoc_init_self z, zl, S_snoc]
      exact h y _ hy (fun a b hab => za (Fin.castSucc_le_castSucc_iff.2 hab)) (fun i => z0 _) fun i => zj _
    · have := zj (Fin.last m)
      have : 0 ≤ z (Fin.last m) := z0 _
      exact ite_eq_right (by omega)
  · exact ((T _ φ 0 hφ fx).2 y z hy).1 za

theorem pieri (O : L.Ops) (T : L.TamagawaFormula) (D : L.Deg) (a0 : 0 ≤ L.a) {φ} (N : L.New φ) {y} (hy : gv v y = 1) {x} (hx : Antitone x) (h0 : 0 ≤ x) (i : ℕ) :
    L.β.esymm i * L.S L.a.toNat φ y x = ∑ H ∈ Finset.powersetCard i Finset.univ, L.S L.a.toNat φ y (x + ind H) := by
  refine coeffs (fun X => ?_) i
  obtain ⟨-, p2, p3⟩ := O.poly L.a.toNat φ N.1
  obtain ⟨r, r0, hr⟩ := (O.ft L.a.toNat).2.2.2
  have : L.vol L.a.toNat ≠ 0 := by rw [hr]; exact_mod_cast r0.ne'
  rw [((T _ φ X N.1 N.2).2 y x hy).2 hx h0, p3 0 fun r hr => (D _).1 φ N.1 N.2 r (by omega)]
  simp [p2, (O.proj _ φ).2 N.2, smul_smul, this]

end GeneralLinearForms.Newforms.Values
