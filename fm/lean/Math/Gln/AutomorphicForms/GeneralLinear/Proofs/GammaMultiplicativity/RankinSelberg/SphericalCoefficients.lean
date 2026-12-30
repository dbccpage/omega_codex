import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.LocalSmoothness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem comm1 (hc : St_cmp) (v : Pl k) (g0 : G k n) (h1 : gv v g0 = 1) (x) : finitePlaceEmbedding v x * g0 = g0 * finitePlaceEmbedding v x := by
  have C := hc k n
  refine C.ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, (C.jF v x).1, one_mul, mul_one]
  · rw [map_mul, map_mul]
    by_cases hw : w = v
    · subst hw; rw [h1, one_mul, mul_one]
    · rw [(C.jF v x).2.2 w hw, one_mul, mul_one]

theorem split1 (hc : St_cmp) (v : Pl k) (g : G k n) : ∃ g0 : G k n, gv v g0 = 1 ∧ g = g0 * finitePlaceEmbedding v (gv v g) := by
  have C := hc k n
  exact ⟨g * (finitePlaceEmbedding v (gv v g))⁻¹, by rw [map_mul, map_inv, (C.jF v _).2.1, mul_inv_cancel], by rw [inv_mul_cancel_right]⟩

theorem diagonal_mul_eigen_of_unipotentCompact (hc : St_cmp) (hm : St_mat) (v : Pl k) (B : G k n → ℂ) (hZ : IsInvariantUnipotentTrivialColumns 0 B) (t : Fin n → (v.adicCompletion k)ˣ) (cB : ℂ)
    (h1 : ∀ h0, gv v h0 = 1 → ∀ κ ∈ KO v n, B (h0 * finitePlaceEmbedding v (dg t * κ)) = cB * B h0 ∧ B (h0 * finitePlaceEmbedding v κ) = B h0)
    (h : G k n) (hh : NK v h) : B (finitePlaceEmbedding v (dg t) * h) = cB * B h := by
  obtain ⟨y, hy, hκ⟩ := hh
  obtain ⟨h0, g0, e0⟩ := split1 hc v h
  have cm := comm1 hc v h0 g0
  have A := hm (v.adicCompletion k) n
  have A' := hm (Ad k) n
  have e1 : h = finitePlaceEmbedding v y⁻¹ * (h0 * finitePlaceEmbedding v (y * gv v h)) := by
    rw [← mul_assoc, cm, mul_assoc, ← map_mul, inv_mul_cancel_left]; exact e0
  have e2 : finitePlaceEmbedding v (dg t) * h = finitePlaceEmbedding v (dg t * y⁻¹ * (dg t)⁻¹) * (h0 * finitePlaceEmbedding v (dg t * (y * gv v h))) := by
    rw [← mul_assoc, cm, mul_assoc, ← map_mul]
    conv_lhs => rw [e0, ← mul_assoc, cm, mul_assoc, ← map_mul]
    congr 2
    group
  have u1 : IsUnipotentTrivialColumns₂ 0 (finitePlaceEmbedding v y⁻¹ : G k n) := ((A'.z0 _).2.1).1 (GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.unipotent_localEmbed v _ (GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_inv A hy))
  have u2 : IsUnipotentTrivialColumns₂ 0 (finitePlaceEmbedding v (dg t * y⁻¹ * (dg t)⁻¹) : G k n) :=
    ((A'.z0 _).2.1).1 (GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.unipotent_localEmbed v _ (GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_cj' A t (GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_inv A hy)))
  rw [e2, hZ _ _ u2, (h1 h0 g0 _ hκ).1]
  conv_rhs => rw [e1, hZ _ _ u1, (h1 h0 g0 _ hκ).2]

theorem unramified_neg₂ {c : k} {T : Set (Pl k)} (h : IsUnramifiedCharacterOff c T) : IsUnramifiedCharacterOff (-c) T :=
  ⟨neg_ne_zero.2 h.1, fun D hD u hu => by rw [map_neg, map_neg, norm_neg]; exact h.2 D hD u hu⟩

theorem coRel [AdeleTopologyProperties k] (hc : St_cmp) (hm : St_mat) (hd : St_dif) (hfac : EisensteinSums.WhittakerFactorisationAtPlace) (h5 : EisensteinSums.FourierCoefficientKeepsSatake) (hC : EisensteinSums.MirabolicCoefficientProperties) (hi : LocalIwasawaDecomposition₃)
    (c : k) (T : Finset (Pl k)) (hU : IsUnramifiedCharacterOff c (T : Set (Pl k))) (v : Pl k) (hv : v ∉ T) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ)
    (a : Multiset ℂ) (ha : (0 : ℂ) ∉ a) (φ : G k n → ℂ) (hφ : Continuous φ) (hq : IsInvariantRationalUnipotentFromRow n φ) (hs : Sat v φ a) :
    ∃ s : (Fin n → ℤ) → ℂ, ((∃ g, co c 0 φ g ≠ 0) → Pieri a s ∧ s 0 = 1) ∧ ∀ g0, gv v g0 = 1 → ∀ κ ∈ KO v n, ∀ l : Fin n → ℤ,
      co c 0 φ (g0 * finitePlaceEmbedding v ((dg fun j => ϖ ^ l j) * κ)) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * co c 0 φ g0 ∧ co c 0 φ (g0 * finitePlaceEmbedding v κ) = co c 0 φ g0 := by
  have C := hc k n
  obtain ⟨D, hD⟩ := hd k
  obtain ⟨s, hs'⟩ := hfac k n c D v ϖ a hD hϖ (Multiset.prod_ne_zero ha)
  have sp := fun g hg => hs' φ (T : Set (Pl k)) (fun _ => 1) g hφ hq hs (fun h => hv (Finset.mem_coe.1 h)) (GeneralLinearForms.Proofs₂.EisensteinShintaniFormula.base_one hU hD) hg
  simp only [GeneralLinearForms.Proofs₂.EisensteinShintaniFormula.diagonal_const_one, one_mul] at sp
  have kin := (h5 k n c φ 0 v a hφ hs).2.1
  have rel : ∀ g0, gv v g0 = 1 → ∀ κ ∈ KO v n, ∀ l : Fin n → ℤ,
      co c 0 φ (g0 * finitePlaceEmbedding v ((dg fun j => ϖ ^ l j) * κ)) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * co c 0 φ g0 := by
    intro g0 h0 κ hκ l
    rw [map_mul, ← mul_assoc, ← comm1 hc v g0 h0, mul_assoc,
      (sp (g0 * finitePlaceEmbedding v κ) (by rw [map_mul, h0, one_mul, (C.jF v κ).2.1]; exact hκ)).2 l, kin κ hκ]
  refine ⟨s, ?_, fun g0 h0 κ hκ l => ⟨rel g0 h0 κ hκ l, kin κ hκ g0⟩⟩
  rintro ⟨g, hg⟩
  obtain ⟨g0, h0, e0⟩ := split1 hc v g
  obtain ⟨l, ⟨y, x, hy, hx, e⟩, -⟩ := hi k v n ϖ hϖ (gv v g)
  refine (sp g0 (by rw [h0]; exact one_mem _)).1 fun hz => hg ?_
  rw [e0, e, mul_assoc, map_mul, ← mul_assoc, ← comm1 hc v g0 h0, mul_assoc,
    (hC k n c φ n hφ hq 0 (Nat.zero_le _)).2.2.1 _ _ ((((hm (Ad k) n).z0 _).2.2.1).1 (GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.unipotent_localEmbed v y hy)), rel g0 h0 x hx l, hz]
  simp

end GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
