import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.ShintaniFormula
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.IwasawaCells
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.CentralAction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {J n : ℕ}

theorem unipotent_localEmbed (v : Pl k) (y : GL (Fin n) (v.adicCompletion k)) (hy : Uni y) : Uni (finitePlaceEmbedding v y : G k n) := by
  intro a b hab
  have e : (finitePlaceEmbedding v y : G k n).val a b = _ := GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors.emb_entry _ y a b
  rw [e, hy a b hab]
  simp

theorem split (K : AdelicBasicFacts) (v : Pl k) (g : G k n) : ∃ g0 : G k n, gv v g0 = 1 ∧ g = g0 * finitePlaceEmbedding v (gv v g) ∧
    (∀ x, finitePlaceEmbedding v x * g0 = g0 * finitePlaceEmbedding v x) ∧ glInfiniteComponent g0 = glInfiniteComponent g ∧ ∀ w ≠ v, gv w g0 = gv w g := by
  have C := K.cmp k n
  have h1 : gv v (g * (finitePlaceEmbedding v (gv v g))⁻¹) = 1 := by rw [map_mul, map_inv, (C.jF v _).2.1, mul_inv_cancel]
  have h2 : g = g * (finitePlaceEmbedding v (gv v g))⁻¹ * finitePlaceEmbedding v (gv v g) := by rw [inv_mul_cancel_right]
  have h3 : glInfiniteComponent (g * (finitePlaceEmbedding v (gv v g))⁻¹) = glInfiniteComponent g := by rw [map_mul, map_inv, (C.jF v _).1, inv_one, mul_one]
  have h4 : ∀ w ≠ v, gv w (g * (finitePlaceEmbedding v (gv v g))⁻¹) = gv w g := fun w hw => by
    rw [map_mul, map_inv, (C.jF v _).2.2 w hw, inv_one, mul_one]
  generalize g * (finitePlaceEmbedding v (gv v g))⁻¹ = g0 at h1 h2 h3 h4
  refine ⟨g0, h1, h2, fun x => ?_, h3, h4⟩
  · refine C.ext _ _ ?_ fun w => ?_
    · rw [map_mul, map_mul, (C.jF v x).1, one_mul, mul_one]
    · rw [map_mul, map_mul]
      by_cases hw : w = v
      · subst hw; rw [h1, one_mul, mul_one]
      · rw [(C.jF v x).2.2 w hw, one_mul, mul_one]

theorem apply_localEmbed_diagonal_mul_of_unipotent_compact (K : AdelicBasicFacts) (v : Pl k) (B : G k n → ℂ) (hZ : IsInvariantUnipotentTrivialColumns 0 B) (t : Fin n → (v.adicCompletion k)ˣ) (cB : ℂ)
    (h1 : ∀ h0, gv v h0 = 1 → ∀ κ ∈ KO v n, B (h0 * finitePlaceEmbedding v (dg t * κ)) = cB * B h0 ∧ B (h0 * finitePlaceEmbedding v κ) = B h0)
    (h : G k n) (hh : NK v h) : B (finitePlaceEmbedding v (dg t) * h) = cB * B h := by
  obtain ⟨y, hy, hκ⟩ := hh
  obtain ⟨h0, g0, e0, cm, -, -⟩ := split K v h
  have A := K.mat (v.adicCompletion k) n
  have A' := K.mat (Ad k) n
  have e1 : h = finitePlaceEmbedding v y⁻¹ * (h0 * finitePlaceEmbedding v (y * gv v h)) := by
    rw [← mul_assoc, cm, mul_assoc, ← map_mul, inv_mul_cancel_left]; exact e0
  have e2 : finitePlaceEmbedding v (dg t) * h = finitePlaceEmbedding v (dg t * y⁻¹ * (dg t)⁻¹) * (h0 * finitePlaceEmbedding v (dg t * (y * gv v h))) := by
    rw [← mul_assoc, cm, mul_assoc, ← map_mul]
    conv_lhs => rw [e0, ← mul_assoc, cm, mul_assoc, ← map_mul]
    congr 2
    group
  have u1 : IsUnipotentTrivialColumns₂ 0 (finitePlaceEmbedding v y⁻¹ : G k n) := ((A'.z0 _).2.1).1 (unipotent_localEmbed v _ (GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_inv A hy))
  have u2 : IsUnipotentTrivialColumns₂ 0 (finitePlaceEmbedding v (dg t * y⁻¹ * (dg t)⁻¹) : G k n) :=
    ((A'.z0 _).2.1).1 (unipotent_localEmbed v _ (GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_cj' A t (GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_inv A hy)))
  rw [e2, hZ _ _ u2, (h1 h0 g0 _ hκ).1]
  conv_rhs => rw [e1, hZ _ _ u1, (h1 h0 g0 _ hκ).2]

theorem blockEmbed_mem_maximalCompact (v : Pl k) {m : ℕ} (κ : GL (Fin m) (v.adicCompletion k)) (hκ : κ ∈ KO v m) : up m.le_succ κ ∈ KO v (m + 1) := by
  obtain ⟨κ0, rfl⟩ := hκ
  exact ⟨up m.le_succ κ0, map_up _ _ _⟩

theorem mul_localEmbed_mem_centreMirabolicSet_of_notMem (K : AdelicBasicFacts) {S : Finset (Pl k)} {v : Pl k} (hv : v ∉ S) {X : G k (J + 1)} (hX : X ∈ CentreMirabolicLocus S) (x) : X * finitePlaceEmbedding v x ∈ CentreMirabolicLocus S := by
  have C := K.cmp k (J + 1)
  refine ⟨?_, fun u hu => ?_⟩
  · rw [map_mul, (C.jF v x).1, mul_one]; exact hX.1
  · rw [map_mul, (C.jF v x).2.2 u (fun e => hv (e ▸ hu)), mul_one]; exact hX.2 u hu

theorem whittakerRestriction_unramified_torus_value [AdeleTopologyProperties k] (K : AdelicBasicFacts) {c : k} {S : Finset (Pl k)} {F : G k (J + 1 + 1) → ℂ} (v : Pl k) (hv : v ∉ S) (ϖ : (v.adicCompletion k)ˣ)
    (s : (Fin (J + 1 + 1) → ℤ) → ℂ)
    (w1 : ∀ X ∈ CentreMirabolicLocus S, ∀ κ ∈ KO v (J + 1 + 1), co c 0 F (X * finitePlaceEmbedding v κ) = co c 0 F X)
    (w2 : ∀ X ∈ CentreMirabolicLocus S, gv v X = 1 → ∀ l, co c 0 F (X * finitePlaceEmbedding v (dg fun j => ϖ ^ l j)) * (√(q v) : ℂ) ^ twoRhoPairing l = s l * co c 0 F X)
    (g : G k (J + 1 + 1)) (hg : g ∈ Y1 S) (hgv : gv v g ∈ KO v (J + 1 + 1)) (h0 : G k (J + 1)) (hh : gv v h0 = 1) (κ) (hκ : κ ∈ KO v (J + 1))
    (l : Fin (J + 1) → ℤ) :
    RestrictedWhittakerTranslate c F g (h0 * finitePlaceEmbedding v ((dg fun j => ϖ ^ l j) * κ)) * (√(q v) : ℂ) ^ twoRhoPairing (padWithZeros (J + 1 + 1) l) = s (padWithZeros (J + 1 + 1) l) * RestrictedWhittakerTranslate c F g h0 ∧
      RestrictedWhittakerTranslate c F g (h0 * finitePlaceEmbedding v κ) = RestrictedWhittakerTranslate c F g h0 := by
  obtain ⟨g0, e1, e2, cm, e3, e4⟩ := split K v g
  have hX : uh h0 * g0 ∈ CentreMirabolicLocus S := by
    refine ⟨?_, fun u hu => ?_⟩
    · rw [map_mul, archComponent_adelicBlockEmbed, e3]; exact GeneralLinearForms.Proofs₂.LocalRayVector.centreMirabolic_mul (GeneralLinearForms.Proofs₂.LocalRayVector.centreMirabolic_blockEmbed K.mat _) hg.1
    · rw [map_mul, localComponent_adelicBlockEmbed₂, e4 u (fun e => hv (e ▸ hu)), hg.2 u hu, mul_one]; exact GeneralLinearForms.Proofs₂.LocalRayVector.centreMirabolic_blockEmbed K.mat _
  have hX1 : gv v (uh h0 * g0) = 1 := by rw [map_mul, localComponent_adelicBlockEmbed₂, hh, e1, map_one, one_mul]
  have f : ∀ x, RestrictedWhittakerTranslate c F g (h0 * finitePlaceEmbedding v x) = co c 0 F (uh h0 * g0 * finitePlaceEmbedding v (up (J + 1).le_succ x * gv v g)) := by
    intro x
    unfold RestrictedWhittakerTranslate
    congr 1
    conv_lhs => rw [e2]
    rw [map_mul, GeneralLinearForms.Proofs₂.LocalRayVector.blockEmbed_localInclusion, map_mul, mul_assoc, ← mul_assoc _ g0, cm]
    simp only [mul_assoc]
  have f0 : RestrictedWhittakerTranslate c F g h0 = co c 0 F (uh h0 * g0) := by
    have := f 1
    rw [map_one, map_one, mul_one, one_mul, w1 _ hX _ hgv] at this
    exact this
  refine ⟨?_, ?_⟩
  · have e : up (J + 1).le_succ ((dg fun j => ϖ ^ l j) * κ) * gv v g =
        up (J + 1).le_succ (dg fun j => ϖ ^ l j) * (up (J + 1).le_succ κ * gv v g) := by rw [map_mul, mul_assoc]
    rw [f, f0, e, map_mul (finitePlaceEmbedding v), ← mul_assoc, w1 _ (mul_localEmbed_mem_centreMirabolicSet_of_notMem K hv hX _) _ (mul_mem (blockEmbed_mem_maximalCompact v κ hκ) hgv),
      GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors.upperBlock_diagonalGL_zpow]
    exact w2 _ hX hX1 _
  · rw [f, f0, w1 _ hX _ (mul_mem (blockEmbed_mem_maximalCompact v κ hκ) hgv)]

theorem whittakerCoeff_unramified_torus_value [AdeleTopologyProperties k] (K : AdelicBasicFacts) (c : k) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (φ : G k n → ℂ) (b : Multiset ℂ) (hs : Sat v φ b)
    (t : (Fin n → ℤ) → ℂ)
    (w2 : ∀ y, gv v y = 1 → ∀ l, co c 0 φ (y * finitePlaceEmbedding v (dg fun j => ϖ ^ l j)) * (√(q v) : ℂ) ^ twoRhoPairing l = t l * co c 0 φ y)
    (h0 : G k n) (hh : gv v h0 = 1) (κ) (hκ : κ ∈ KO v n) (l : Fin n → ℤ) :
    co c 0 φ (h0 * finitePlaceEmbedding v ((dg fun j => ϖ ^ l j) * κ)) * (√(q v) : ℂ) ^ twoRhoPairing l = t l * co c 0 φ h0 ∧
      co c 0 φ (h0 * finitePlaceEmbedding v κ) = co c 0 φ h0 := by
  refine ⟨?_, co_K K c v φ b hs κ hκ h0⟩
  rw [map_mul, ← mul_assoc, co_K K c v φ b hs κ hκ]
  exact w2 h0 hh l

end GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃
