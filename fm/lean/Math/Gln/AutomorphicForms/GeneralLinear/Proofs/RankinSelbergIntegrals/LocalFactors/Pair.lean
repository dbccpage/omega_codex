import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.LocalFactors.PairDiagonal
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.MatrixBlockEmbedding

theorem prod_zpow' {Gp : Type} [CommGroup Gp] {ι : Type} (s : Finset ι) (x : Gp) (l : ι → ℤ) :
    ∏ i ∈ s, x ^ l i = x ^ ∑ i ∈ s, l i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, _root_.zpow_add, ih]

theorem character_det_diagonal_uniformizer_eq_zpow_sum (hP : TwistsAndConjugates.UniformiserAndDetCompatibility) (hM : St_mat) {k : Type} [Field k] [NumberField k] {n : ℕ} (v : Pl k) (χ : (Ad k)ˣ →* ℂ) (e : ℂ)
    (h : IsUnramifiedWithValueAt χ v e) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (l : Fin n → ℤ) :
    χ (GeneralLinearGroup.det (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) : G k n)) = e ^ ∑ j, l j := by
  have h1 := (hP k n v).2.1 (dg fun j => ϖ ^ l j)
  have h2 : GeneralLinearGroup.det (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) : G k n) =
      GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 (GeneralLinearGroup.det (dg fun j => ϖ ^ l j))) : G k 1) := by
    rw [← h1, det_scalarBlock_fin_one]
  rw [h2]
  apply h
  rw [(hM _ n).dg.2.1, prod_zpow', Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul]
  simp

theorem up_jFin {k : Type} [Field k] [NumberField k] {m n : ℕ} (h : m ≤ n) (v : Pl k) (y : GL (Fin m) (v.adicCompletion k)) :
    up h (finitePlaceEmbedding v y) = finitePlaceEmbedding v (up h y) := up_emb h _ y

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_fac → ExtensionEmbeddingPropertiesHold → PairLocalPieriSeries → PairIntegrandLocalFactors := by
  intro hq hpl _ hmat hfac hext hloc k _ _ _ m n h X η η' χ S A B t t' D e a φ' hm hι hD hW hIn hB' hB hch ha0 hw0 v hv
  have hv' : v ∉ (S : Set (Pl k)) := by simpa using hv
  obtain ⟨ϖ, hϖ⟩ := (hpl k m v).1
  obtain ⟨s, hs⟩ := hfac k n X.c D v ϖ (A v) hD hϖ (hch v hv).2.1
  obtain ⟨s', hs'⟩ := hfac k m (-1) D v ϖ (B v) hD hϖ (hch v hv).2.2
  have hj : ∀ g : G k m, X.j h g = up h g := fun g => by
    change up h (GeneralLinearGroup.map X.ι g) = _
    rw [hι, map_id']
  have hjF : ∀ l : Fin m → ℤ, X.j h (finitePlaceEmbedding v (dg fun j => ϖ ^ l j)) = finitePlaceEmbedding v (dg fun j => ϖ ^ padWithZeros n l j) := fun l => by
    rw [hj, up_jFin, upperBlock_diagonalGL_zpow]
  have e0 : v ∈ placesOver₉ k ({v} : Set (Pl k)) := by rw [placesOver_self_pairDiagonal]; rfl
  have hko : ∀ g : G k m, gv v g ∈ KO v m → gv v (X.j h g) ∈ KO v n := fun g hg => by
    have E := hext k k X.toExt m n h
    rw [E.fin v v e0]
    exact E.ko v v e0 _ hg
  have hA : ∀ g, gv v g ∈ KO v m → (a (dg t * g) ≠ 0 → Pieri (A v) s ∧ s 0 = 1) ∧
      ∀ l : Fin m → ℤ, a (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) =
        if 0 ≤ lastEntry l ∨ m < n then s (padWithZeros n l) / (√(q v) : ℂ) ^ twoRhoPairing (padWithZeros n l) * a (dg t * g) else 0 := by
    intro g hg
    obtain ⟨φ, hφ, hφ'⟩ := hW v hv g hg
    have hSat : Sat v φ (A v) := hφ.2.2 v (by rw [placesOver_self_pairDiagonal]; exact hv')
    have F := hs φ (S : Set (Pl k)) t' (X.j h g) hφ.1.1 hSat hv' hB' (hko g hg)
    have h0 : a (dg t * g) = co X.c 0 φ (dg t' * X.j h g) := by
      have := hφ' ϖ 0 hϖ
      simp only [Pi.zero_apply, zpow_zero, diagonalGL_fun_one, map_one, mul_one] at this
      rw [this, if_pos (Or.inl (by simp [lastEntry]))]
    refine ⟨fun hne => F.1 (h0 ▸ hne), fun l => ?_⟩
    rw [hφ' ϖ l hϖ, hjF, F.2, h0]
  have hBB : ∀ g, gv v g ∈ KO v m → (co (-1) 0 φ' (dg t * g) ≠ 0 → Pieri (B v) s' ∧ s' 0 = 1) ∧
      ∀ l : Fin m → ℤ, co (-1) 0 φ' (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) =
        s' l / (√(q v) : ℂ) ^ twoRhoPairing l * co (-1) 0 φ' (dg t * g) := fun g hg =>
    hs' φ' (S : Set (Pl k)) t g hIn.1.1 (hIn.2.2 v hv') hv' hB hg
  have h1 : gv v (1 : G k m) ∈ KO v m := by rw [map_one]; exact one_mem _
  obtain ⟨pA, sA⟩ := (hA 1 h1).1 (by rwa [mul_one])
  obtain ⟨pB, sB⟩ := (hBB 1 h1).1 (by rwa [mul_one])
  refine ⟨ϖ, fun l => if 0 ≤ lastEntry l ∨ m < n then s (padWithZeros n l) / (√(q v) : ℂ) ^ twoRhoPairing (padWithZeros n l) *
    (s' l / (√(q v) : ℂ) ^ twoRhoPairing l) * e v ^ ∑ j, l j else 0, hϖ, fun g l hg => ?_, fun Y L _ hL => ?_⟩
  · simp only
    rw [(hA g hg).2 l, (hBB g hg).2 l, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      character_det_diagonal_uniformizer_eq_zpow_sum hpl hmat v χ (e v) (hch v hv).1 ϖ hϖ l]
    split_ifs
    · ring
    · ring
  · exact hloc m n (A v) (B v) s s' (q v) (e v) Y L hm h (lt_of_lt_of_le two_pos ((hq k).1 v)) pA pB sA sB hL

end GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors
