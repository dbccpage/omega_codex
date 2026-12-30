import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.LevelsIsobaricSums
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TruncatedZetaOperators

open NumberField IsDedekindDomain RamanujanSelberg Complex Matrix
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.LocalEmbeddingUnipotent

theorem localEmbedding_val_apply₂ {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (y : GL (Fin n) (v.adicCompletion k)) (a b : Fin n) :
    (finitePlaceEmbedding v y : G k n).val a b = (1 : Matrix (Fin n) (Fin n) (Ad k)) a b + ev v (y.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b) := rfl

theorem ev0 {k : Type} [Field k] [NumberField k] (v : Pl k) : ev v (0 : v.adicCompletion k) = 0 :=
  Prod.ext rfl (RestrictedProduct.single_zero ..)

theorem localToAdele_add {k : Type} [Field k] [NumberField k] (v : Pl k) (x y : v.adicCompletion k) : ev v (x + y) = ev v x + ev v y :=
  Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)

theorem unipotent_localEmbedding {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (y : GL (Fin n) (v.adicCompletion k)) (hy : Uni y) : Uni (finitePlaceEmbedding v y : G k n) := by
  intro a b hab
  rw [localEmbedding_val_apply₂, hy a b hab]
  by_cases h : a = b
  · subst h; simp [ev0]
  · simp [h, Matrix.one_apply, ev0]

theorem superdiagonal_localEmbedding {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (y : GL (Fin n) (v.adicCompletion k)) : sup 0 (finitePlaceEmbedding v y : G k n) = ev v (sup 0 y) := by
  unfold sup
  have hs : ∀ (s : Finset (Fin n)) (f : Fin n → v.adicCompletion k), ev v (∑ i ∈ s, f i) = ∑ i ∈ s, ev v (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [ev0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, localToAdele_add, ih]
  rw [hs]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : 0 ≤ a.val ∧ a.val + 1 = b.val
  · rw [if_pos h, if_pos h, localEmbedding_val_apply₂]
    have hne : a ≠ b := fun e => by rw [e] at h; omega
    simp [Matrix.one_apply, hne]
  · rw [if_neg h, if_neg h, ev0]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → EisensteinSums.MirabolicCoefficientProperties → LocalZetaFunction.LevelIffLocalLevel → LocalWhittakerFactorHasLevel := by
  intro _ hcmp hmat hco1 hcoC hlevj k _ _ _ v n c Φ w κ M hcont hinv hLev hFk hκ
  obtain ⟨y₀, hy₀⟩ : ∃ y, κ y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hκ (funext h)
  have hC := hcmp k n
  have hj := hC.jF v
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = y₀ * finitePlaceEmbedding v (gv v y₀)⁻¹ := ⟨_, rfl⟩
  have hg1 : gv v y₁ = 1 := by
    rw [hy₁, map_mul, (hj _).2.1, mul_inv_cancel]
  have hk1 : ∀ g, κ (y₁ * finitePlaceEmbedding v g) = κ y₀ := fun g => by rw [hFk.2, hy₁, hFk.2]
  have hw : ∀ g, co c 0 Φ (y₁ * finitePlaceEmbedding v g) = w g * κ y₀ := by
    intro g
    have e := hFk.1 (y₁ * finitePlaceEmbedding v g)
    rwa [map_mul, hg1, one_mul, (hj g).2.1, hk1] at e
  have hcomm : ∀ y, y₁ * finitePlaceEmbedding v y = finitePlaceEmbedding v y * y₁ := by
    intro y
    apply hC.ext
    · rw [map_mul, map_mul, (hj y).1, mul_one, one_mul]
    · intro u
      rw [map_mul, map_mul]
      by_cases hu : u = v
      · subst hu; rw [hg1, mul_one, one_mul]
      · rw [(hj y).2.2 u hu, mul_one, one_mul]
  constructor
  · intro y g hy
    have h1 := hw (y * g)
    rw [map_mul, ← mul_assoc, hcomm, mul_assoc] at h1
    have hZ : IsUnipotentTrivialColumns₂ 1 (finitePlaceEmbedding v y : G k n) := ((hmat (Ad k) n).z0 _).2.2.1.mp (unipotent_localEmbedding v y hy)
    rw [(hcoC k n c Φ n hcont hinv 0 (Nat.zero_le _)).2.2.1 _ _ hZ, superdiagonal_localEmbedding, hw g] at h1
    apply mul_right_cancel₀ hy₀
    rw [← h1]; ring
  · have hLv : Lev {v} M (co c 0 Φ) := by
      intro y g hy
      have hy' : Near Set.univ 0 M y := ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, hy.2.2⟩
      rw [← (hco1 k n c).rt 0 Φ y g]
      congr 1
      funext x
      exact hLev y x hy'
    have hLj := (hlevj k v n M (co c 0 Φ)).mp hLv
    refine ⟨pv v M.val, ?_, ?_⟩
    · have : IsUnit (pv v M.val) := M.isUnit.map (pv v)
      exact this.ne_zero
    · intro κ' hκ' hle g
      apply mul_right_cancel₀ hy₀
      rw [← hw, ← hw, map_mul, ← mul_assoc]
      exact hLj κ' ⟨hκ', hle⟩ _

end GeneralLinearForms.Proofs₂.LocalEmbeddingUnipotent
